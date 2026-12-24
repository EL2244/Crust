//! Prints one line for each case: a label, the arguments, a colon and the results, all as strings of bytes in hex.
//! The first argument holds the parameters. A list of numbers or blocks is the string of their little-endian encodings.
use mqom::challenge::Challenge;
use mqom::equations::{Vectors, interleave};
use mqom::field::{Field, embed, embed_all};
use mqom::hash::{self, Prefix};
use mqom::line::{self, Line};
use mqom::tree::{self, Use};
use mqom::{FAST, Params, Presignature, Public, PublicKey, SHORT, SecretKey};
use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_core::{Gf128, Prg};

mod rounds;
use threshold::answer;

type Bytes = Vec<u8>;

fn case(label: &str, p: &Params, arguments: &[&[u8]], run: impl FnOnce() -> Vec<Bytes>) {
    let hex = |bytes: &[u8]| bytes.iter().fold(" x".to_string(), |text, byte| format!("{text}{byte:02x}"));
    let results: String = match catch_unwind(AssertUnwindSafe(run)) {
        Ok(results) => results.iter().map(|result| hex(result)).collect(),
        Err(_) => " panic".into(),
    };
    let arguments: String = arguments.iter().map(|argument| hex(argument)).collect();
    println!("{label}{}{arguments} :{results}", hex(&params(p)));
}

fn params(p: &Params) -> Bytes {
    vec![p.tau as u8, p.depth as u8, (p.field == Field::Gf65536).into(), p.grinding as u8]
}

fn array<T: Copy, const N: usize>(items: &[T]) -> [T; N] {
    items.try_into().unwrap()
}

fn arrays<T: Copy, const N: usize>(items: &[T]) -> Vec<[T; N]> {
    items.as_chunks().0.to_vec()
}

fn block(bytes: &[u8]) -> Gf128 {
    Gf128::from_bytes(array(bytes))
}

fn blocks(bytes: &[u8]) -> Vec<Gf128> {
    arrays(bytes).into_iter().map(Gf128::from_bytes).collect()
}

fn shorts(bytes: &[u8]) -> Vec<u16> {
    arrays(bytes).into_iter().map(u16::from_le_bytes).collect()
}

fn of_blocks(blocks: &[Gf128]) -> Bytes {
    blocks.iter().flat_map(|x| x.to_bytes()).collect()
}

fn of_shorts(shorts: &[u16]) -> Bytes {
    shorts.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn of_sizes(sizes: &[usize]) -> Bytes {
    sizes.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn of_challenge(challenge: Option<Challenge>) -> Vec<Bytes> {
    challenge.map_or(vec![], |c| vec![c.id.to_vec(), c.nonce.to_le_bytes().to_vec(), of_sizes(&c.hidden)])
}

fn small(tau: usize, depth: usize, field: Field, grinding: u32) -> Params {
    Params { tau, depth, field, grinding }
}

struct Coins(Prg);

impl Coins {
    fn bytes(&mut self, length: usize) -> Bytes {
        let mut bytes = vec![0; length];
        self.0.fill(&mut bytes);
        bytes
    }

    /// Elements of the field, as numbers of 16 bits.
    fn elements(&mut self, p: &Params, count: usize) -> Bytes {
        of_shorts(&p.field.parse(&self.bytes(count * p.field.bits() / 8)))
    }

    fn leaves(&mut self, p: &Params) -> Vec<usize> {
        shorts(&self.bytes(2 * p.tau)).iter().map(|&x| usize::from(x) % p.leaves()).collect()
    }
}

fn fields(p: &Params, coins: &mut Coins) {
    let field = p.field;
    let edges = [0, 1, 2, 0x80, 0xff, 0x100, 0x8000, 0xffff];
    for (a, b) in edges.iter().flat_map(|&a| edges.map(|b| (a, b))) {
        case("mul", p, &[&of_shorts(&[a, b])], || vec![of_shorts(&[field.mul(a, b)])]);
    }
    for lengths in [[0, 0, 0], [1, 1, 1], [64, 64, 64], [200, 200, 200], [3, 3, 2], [3, 2, 2], [2, 3, 2]] {
        let [sum, a, b] = lengths.map(|length| coins.elements(p, length));
        case("dot", p, &[&a, &b], || vec![of_shorts(&[field.dot(&shorts(&a), &shorts(&b))])]);
        case("add_products", p, &[&sum, &a, &b], || {
            let mut sum = shorts(&sum);
            field.add_products(&mut sum, &shorts(&a), &shorts(&b));
            vec![of_shorts(&sum)]
        });
    }
    for length in [0, 1, 2, 33, 64] {
        let bytes = coins.bytes(length);
        case("parse", p, &[&bytes], || vec![of_shorts(&field.parse(&bytes)), field.serialize(&shorts(&bytes))]);
    }
    for factor in [&[0, 0][..], &[1, 0], &coins.elements(p, 1), &coins.bytes(2)] {
        let vector = coins.bytes(16);
        case("scale", p, &[factor, &vector], || {
            vec![of_blocks(&[line::scale(p, shorts(factor)[0], block(&vector))])]
        });
    }
    let (rows, columns) = (p.eta(), p.equations());
    for (size, length) in [(rows * columns, columns), (rows * columns - 1, columns), (rows * columns, columns + 1)] {
        let (matrix, z) = (coins.elements(p, size), coins.elements(p, length));
        case("batch", p, &[&matrix, &z], || vec![of_blocks(&[line::batch(p, &shorts(&matrix), &shorts(&z))])]);
    }
    let digest = coins.bytes(32);
    case("batching_matrix", p, &[&digest], || vec![of_shorts(&hash::batching_matrix(p, &array(&digest)))]);
}

fn trees(p: &Params, coins: &mut Coins) {
    let (salt, root, delta, e) = (coins.bytes(16), coins.bytes(16), coins.bytes(16), [coins.bytes(1)[0] % 20]);
    case("roots", p, &[&salt, &root], || vec![of_blocks(&tree::roots(p, block(&salt), block(&root)))]);
    case("expand", p, &[&salt, &e, &root, &delta], || {
        let (leaves, sums) = tree::expand(p, block(&salt), e[0].into(), block(&root), block(&delta));
        vec![of_blocks(&leaves), of_blocks(&sums)]
    });
    let last = p.leaves() - 1;
    for (hidden, sums, length) in [(0, 0, 0), (last, 1, 0), (last / 3, 1, 1), (last + 1, 0, 0), (0, 1, -1)] {
        let path = coins.bytes(16 * p.depth.saturating_add_signed(length));
        case("expand_except", p, &[&salt, &e, &of_sizes(&[hidden]), &path, &[sums]], || {
            let mut path = blocks(&path);
            let leaves = tree::expand_except(p, block(&salt), e[0].into(), hidden, &mut path, sums == 1);
            vec![of_blocks(&leaves), of_blocks(&path)]
        });
    }
    for count in [0, p.leaves(), p.leaves() + 3] {
        let streams = coins.bytes(48 * count);
        case("fold", p, &[&streams], || vec![of_blocks(line::fold(p, &arrays(&blocks(&streams))).as_flattened())]);
    }
    for count in [0, 1, p.depth + 1, 18] {
        let folds = coins.bytes(48 * count);
        case("line", p, &[&folds], || {
            let line = Line::new(p, &arrays(&blocks(&folds)));
            vec![of_blocks(&line.key_sum), of_shorts(&line.x0), of_blocks(&line.u)]
        });
    }
}

fn select(p: &Params, coins: &mut Coins) {
    for (fewer, more) in [(0, 0), (1, 0), (0, 1)] {
        let (hidden, table) = (&coins.leaves(p)[fewer..], coins.bytes(16 * (p.table_rows() + more)));
        case("select", p, &[&of_sizes(hidden), &table], || vec![of_blocks(&tree::select(p, hidden, &blocks(&table)))]);
    }
}

fn hashes(p: &Params, coins: &mut Coins) {
    for (more_leaves, more_corrections) in [(0, 0), (1, 0), (0, 1)] {
        let leaves = coins.bytes(32 * p.tau * p.leaves() + more_leaves);
        let (salt, corrections) = (coins.bytes(16), coins.bytes(16 * (p.tau + more_corrections)));
        case("commitments", p, &[&salt, &leaves, &corrections], || {
            vec![hash::commitments(p, block(&salt), &leaves, &blocks(&corrections)).concat()]
        });
    }
}

fn prefixes(p: &Params, coins: &mut Coins) {
    let (key, hidden, message) = (coins.bytes(64), coins.bytes(64), coins.bytes(32));
    for (more_commitments, more_answers) in [(0, 0), (1, 0), (0, 1)] {
        let commitments = coins.bytes(32 * (p.tau + more_commitments));
        let answers = coins.bytes(16 * (2 * p.tau.saturating_sub(2) + more_answers));
        case("prefix", p, &[&key, &commitments, &answers, &hidden, &message], || {
            let key = PublicKey::from_bytes(p, &array(&key));
            let prefix = Prefix::new(&key, &arrays(&commitments), &blocks(&answers));
            let again = Prefix::from_bytes(p, &array(&prefix.to_bytes()));
            let id = |prefix: &Prefix| prefix.signature_id(&array(&blocks(&hidden)), &array(&message)).to_vec();
            vec![key.to_bytes().to_vec(), prefix.to_bytes(), id(&prefix), id(&again)]
        });
    }
}

fn presignatures(p: &Params, coins: &mut Coins) {
    let (key, salt, leaves) = (coins.bytes(64), coins.bytes(16), coins.bytes(32 * p.tau * p.leaves()));
    let (corrections, commitments) = (coins.bytes(16 * p.tau), coins.bytes(32 * p.tau));
    let answers = coins.bytes(32 * (p.tau - 2));
    for leaves in [&leaves[..], &leaves[1..]] {
        case("public", p, &[&key, &salt, leaves, &corrections, &commitments, &answers], || {
            let (key, commitments) = (PublicKey::from_bytes(p, &array(&key)), arrays(&commitments));
            let (salt, answers) = (block(&salt), blocks(&answers));
            let public = Public::new(&key, salt, leaves, blocks(&corrections), &commitments, &answers);
            vec![public.to_bytes(), public.states().to_bytes()]
        });
    }
    for (more_public, more_table) in [(0, 0), (1, 0), (0, 16)] {
        let public = coins.bytes(Public::bytes(p) + more_public);
        let (table, hidden, message) = (coins.bytes(16 * p.table_rows() + more_table), coins.bytes(64), coins.bytes(32));
        case("finish", p, &[&public, &hidden, &table, &message], || {
            let Some(public) = Public::from_bytes(p, &public) else { return vec![] };
            let bytes = public.to_bytes();
            let presignature = Presignature { public, hidden: array(&blocks(&hidden)), table: blocks(&table) };
            vec![bytes, presignature.finish(&array(&message)).unwrap()]
        });
    }
    for more in [0, 16] {
        let (public, hidden, id) = (coins.bytes(Public::bytes(p)), coins.bytes(64), coins.bytes(32));
        let (leaves, selected) = (coins.leaves(p), coins.bytes(16 * p.tau * p.depth + more));
        case("encode", p, &[&public, &hidden, &id, &of_sizes(&leaves), &selected], || {
            let challenge = Challenge { id: array(&id), nonce: 0x0102_0304, hidden: leaves.clone() };
            let public = Public::from_bytes(p, &public).unwrap();
            vec![public.encode(&array(&blocks(&hidden)), &challenge, &blocks(&selected))]
        });
    }
}

fn challenges(p: &Params, coins: &mut Coins) {
    let id = coins.bytes(32);
    let found = Challenge::find(p, array(&id)).unwrap().nonce;
    if p.grinding < 8 {
        case("find", p, &[&id], || of_challenge(Challenge::find(p, array(&id))));
    }
    for nonce in [found, found + 1, u32::MAX] {
        case("derive", p, &[&id, &nonce.to_le_bytes()], || of_challenge(Challenge::derive(p, array(&id), nonce)));
    }
}

/// Each of these cases but two expands the equations, which takes 4288 encryptions.
fn signatures(p: &Params, coins: &mut Coins, presign: bool) {
    let (x, seed, master, salt, message) =
        (coins.bytes(32), coins.bytes(32), coins.bytes(16), coins.bytes(16), coins.bytes(50));
    let key = SecretKey::new(p, array(&x), array(&seed));
    let public = key.public_key().to_bytes();
    case("new", p, &[&x, &seed], || vec![public.to_vec(), key.solution().to_vec()]);
    let signature = key.sign_with(block(&master), block(&salt), &message);
    if presign {
        let roots = coins.bytes(16 * p.tau);
        case("presign", p, &[&public, &x, &roots, &salt], || {
            let presignature = key.presign(&blocks(&roots), block(&salt));
            vec![presignature.public.to_bytes(), of_blocks(&presignature.hidden), of_blocks(&presignature.table)]
        });
    } else {
        case("sign", p, &[&public, &x, &master, &salt, &message], || vec![signature.clone()]);
    }
    let verify = |message: &[u8], signature: &[u8], valid: bool| {
        assert_eq!(key.public_key().verify(message, signature), valid);
        case("verify", p, &[&public, message, signature], || vec![vec![valid.into()]]);
    };
    verify(&message, &signature, true);
    verify(&message, &signature[1..], false);
    let id = array(&signature[..32]);
    let nonce = (0..).find(|&nonce| Challenge::derive(p, id, nonce).is_none()).unwrap();
    verify(&message, &[&signature[..48], &nonce.to_le_bytes(), &signature[52..]].concat(), false);
    if presign {
        verify(&message[1..], &signature, false);
    }
}

fn rounds(coins: &mut Coins) {
    for (pads, quorum, me, masks) in [
        (13, &[0, 1, 2][..], 1, 14),
        (7, &[0], 0, 0),
        (19, &[4, 0, 255], 255, 18),
        (15, &[3, 3, 1], 1, 5),
        (10, &[1, 2], 0, 6),
        (4, &[], 0, 4),
        (3, &[0, 1], 0, 0),
    ] {
        let (pads, digest, masks) = (coins.bytes(16 * pads), coins.bytes(32), coins.bytes(16 * masks));
        case("first", &FAST, &[&pads, &digest, quorum, &[me], &masks], || {
            vec![of_blocks(&answer::first(&blocks(&pads), &array(&blocks(&digest)), quorum, me, &blocks(&masks)))]
        });
    }
    for change in [0, 0, 1, 1 << 127] {
        let (key, a, digest) = (blocks(&coins.bytes(112)), blocks(&coins.bytes(64)), blocks(&coins.bytes(32)));
        let terms = a.iter().chain(&digest).zip(&key).map(|(&x, &k)| x * k);
        let mac = terms.fold(key[6] ^ Gf128::new(change), |sum, term| sum ^ term);
        case("authentic", &FAST, &[&of_blocks(&key), &of_blocks(&a), &of_blocks(&digest), &mac.to_bytes()], || {
            vec![vec![answer::authentic(&array(&key), &array(&a), &array(&digest), mac).into()]]
        });
    }
}

fn main() {
    use Field::{Gf256, Gf65536};
    std::panic::set_hook(Box::new(|_| {}));
    let coins = &mut Coins(Prg::new([8; 32]));
    signatures(&small(3, 2, Gf256, 3), coins, false);
    signatures(&small(2, 3, Gf65536, 2), coins, true);

    case("sets", &FAST, &[], || vec![params(&FAST), params(&SHORT)]);
    for p in [FAST, SHORT, small(1, 0, Gf256, 1), small(255, 63, Gf256, 1), small(2, 64, Gf65536, 1)] {
        case("sizes", &p, &[], || {
            let sizes = [p.equations(), p.eta(), p.table_rows(), p.signature_bytes(), Public::bytes(&p)];
            vec![of_sizes(&sizes), of_sizes(&[p.field.bits(), p.field.nibbles(), p.leaves()])]
        });
    }
    let all: Bytes = (0..=255).collect();
    case("embed", &FAST, &[&all], || {
        vec![of_shorts(&all.iter().map(|&x| embed(x)).collect::<Vec<_>>()), of_shorts(&embed_all(&all))]
    });
    for i in [0, 1, 2, 255, 2047, 65535, 65536, 0x1_8000, usize::MAX] {
        case("point", &FAST, &[&of_sizes(&[i])], || vec![of_shorts(&[line::point(i)])]);
    }
    for (e, index) in [(0, 0), (1, 1), (16, 10), (63, 255), (64, 256), (usize::MAX, 0), (0, 1 << 58), (1 << 62, 0)] {
        let salt = coins.bytes(16);
        case("key", &FAST, &[&salt, &of_sizes(&[e, index])], || {
            let uses = [Use::Commit(index as u8), Use::Derive(index), Use::Expand(index)];
            vec![of_blocks(&[tree::psi(block(&salt))]), of_blocks(&uses.map(|u| tree::key(block(&salt), e, u)))]
        });
    }
    for count in [0, 1, 8, 19] {
        let (salt, leaves) = (coins.bytes(16), coins.bytes(16 * count));
        case("leaves", &FAST, &[&salt, &[5], &leaves], || {
            let (salt, leaves) = (block(&salt), blocks(&leaves));
            let (commitments, streams) = (tree::commit(salt, 5, &leaves), tree::streams(salt, 5, &leaves));
            vec![of_blocks(commitments.as_flattened()), of_blocks(streams.as_flattened())]
        });
    }
    for count in [0, 1, 3] {
        let vectors = coins.bytes(128 * count);
        case("interleave", &FAST, &[&vectors], || vec![of_shorts(&interleave(&arrays(&shorts(&vectors))))]);
    }
    for length in [0, 63, 65] {
        let coordinates = coins.elements(&SHORT, length);
        case("vectors", &SHORT, &[&coordinates], || {
            Vectors::new(Gf65536, &shorts(&coordinates));
            vec![]
        });
    }
    for length in [0, 1, 166, 167, 168, 400] {
        let message = coins.bytes(length);
        case("message", &FAST, &[&message], || vec![hash::message(&message).to_vec()]);
    }
    let id = coins.bytes(32);
    for grinding in [0, 128, 129] {
        let p = small(2, 2, Gf256, grinding);
        case("derive", &p, &[&id, &[0; 4]], || of_challenge(Challenge::derive(&p, array(&id), 0)));
    }
    for p in [FAST, SHORT] {
        fields(&p, coins);
        select(&p, coins);
        prefixes(&p, coins);
        challenges(&p, coins);
    }
    for p in [small(2, 0, Gf256, 1), small(2, 1, Gf65536, 1), small(3, 3, Gf256, 1), small(1, 5, Gf65536, 1)] {
        trees(&p, coins);
        select(&p, coins);
    }
    for p in [small(0, 1, Gf256, 1), small(1, 3, Gf256, 1), small(8, 1, Gf256, 1), small(17, 1, Gf65536, 1)] {
        hashes(&p, coins);
        prefixes(&p, coins);
    }
    for p in [small(2, 1, Gf256, 1), small(3, 3, Gf65536, 4), small(5, 2, Gf256, 6), small(9, 4, Gf256, 7)] {
        presignatures(&p, coins);
        challenges(&p, coins);
    }
    rounds(coins);
    rounds::all(coins);
}
