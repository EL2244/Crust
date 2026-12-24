//! Prints cases for the translation of the crate faest, in the form of main.rs. The first argument names the scheme.
use faest::challenge::Chall3;
use faest::signature::Signature;
use faest::{Coins, PublicKey, Scheme, SecretKey};
use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_core::{BitMatrix, Gf128, Prg};

fn case(label: &str, scheme: Scheme, arguments: &[&[u8]], run: impl FnOnce() -> Vec<Vec<u8>>) {
    let hex = |bytes: &[u8]| bytes.iter().fold(" x".to_string(), |text, byte| format!("{text}{byte:02x}"));
    let results: String = match catch_unwind(AssertUnwindSafe(run)) {
        Ok(results) => results.iter().map(|result| hex(result)).collect(),
        Err(_) => " panic".into(),
    };
    let arguments: String = arguments.iter().map(|argument| hex(argument)).collect();
    println!("{label}{}{arguments} :{results}", hex(&scheme.id()));
}

fn numbers(list: impl IntoIterator<Item = usize>) -> Vec<u8> {
    list.into_iter().flat_map(|x| (x as u32).to_le_bytes()).collect()
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut prg = Prg::new([9; 32]);
    for scheme in Scheme::all() {
        let p = &scheme.params;
        case("sizes", scheme, &[], || {
            let vectors = (0..p.tau()).flat_map(|i| [p.columns(i).end, p.leaf_node(i, p.vector_leaves(i) - 1), p.leaf_index(i, 3)]);
            vec![numbers([p.ell(), p.t_open(), p.nodes(), p.stream_bits(), p.signature_bytes(), p.constraints()]), numbers(vectors)]
        });
        case("tables", scheme, &[], || {
            let t = p.tables();
            let shape = |m: &BitMatrix| [numbers([m.rows(), m.lanes()]), m.to_bytes()].concat();
            let matrices = [&t.w_crt, &t.w_mask, &t.w_tree, &t.w_gate, &t.f, &t.g].map(shape);
            [numbers(t.moduli.iter().map(|&x| x.into()))].into_iter().chain(matrices).collect()
        });
        let random = u128::from_le_bytes(prg.bytes());
        for bits in [0, u128::MAX >> p.w_grind(), 1 << p.n_delta(), 1 << 127, random >> 8, random >> 30] {
            let bytes = bits.to_le_bytes();
            case("nodes", scheme, &[&bytes], || {
                let Some(chall3) = Chall3::from_bytes(p, bytes) else { return Vec::new() };
                let hidden = chall3.hidden_nodes().into_iter().enumerate().filter(|x| x.1).map(|x| x.0);
                vec![numbers(chall3.revealed_nodes()), numbers(hidden)]
            });
        }

        let (message, mut k): ([u8; 40], [u8; 16]) = (prg.bytes(), prg.bytes());
        k[0] &= 0xfe;
        let x = prg.bytes();
        for low in 0..4 {
            let k = [&[k[0] & 0xfc | low][..], &k[1..]].concat();
            case("key", scheme, &[&k, &x], || {
                let key = SecretKey::new(scheme, k[..].try_into().unwrap(), x);
                key.map(|key| key.public_key().to_bytes().to_vec()).into_iter().collect()
            });
        }
        let secret = SecretKey::new(scheme, k, x).unwrap();
        let key = secret.public_key().to_bytes();
        // A signature whose opening leaves two places free.
        let (signature, end) = loop {
            let signature = secret.sign_with(&message, &prg.bytes());
            let end = signature.len() - 36;
            if signature[end - 32..end] == [0; 32] {
                break (signature, end);
            }
        };
        let altered = |place: usize, bit: u8| {
            let mut bytes = signature.clone();
            bytes[place] ^= bit;
            bytes
        };
        let refused = [
            Vec::new(),
            signature[1..].to_vec(),
            [&signature[..], &[0]].concat(),
            altered(end - 1, 0x80),
            altered(end - 32, 1),
            altered(end + 15, 0x80),
            [&signature[..end], &(random >> 8).to_le_bytes(), &signature[end + 16..]].concat(),
        ];
        let public = || PublicKey::from_bytes(scheme, &key);
        for bytes in refused.iter().chain([&signature]) {
            case("parse", scheme, &[&key, &message, bytes], || {
                let Some(s) = Signature::parse(&public(), &public().mu(&message), bytes) else { return Vec::new() };
                let blocks = [&s.u_tilde[..], &s.a, &s.opening.nodes].map(|x| x.iter().flat_map(|y| y.to_bytes()).collect());
                let rest = [s.opening.hidden_commitments, s.iv_pre.to_vec(), s.ctr.to_le_bytes().to_vec()];
                [s.c, s.c_mult, s.d].iter().map(|m| m.to_bytes()).chain(blocks).chain(rest).collect()
            });
        }
        // The trees of the short sets are too large for the translation, whose vectors are lists.
        let whole = if p.name().ends_with('f') { vec![signature.clone(), altered(end + 32, 1)] } else { Vec::new() };
        let (rho, mu, root, iv_pre): (_, _, [u8; 16], _) = (prg.bytes(), prg.bytes(), prg.bytes(), prg.bytes());
        if !whole.is_empty() {
            case("sign", scheme, &[&k, &x, &message, &rho], || vec![secret.sign_with(&message, &rho)]);
            case("coins", scheme, &[&k, &x, &mu, &root, &iv_pre], || {
                vec![secret.sign_with_coins(&mu, Coins { root: Gf128::from_bytes(root), iv_pre })]
            });
        }
        for bytes in refused[..6].iter().chain(&whole) {
            case("verify", scheme, &[&key, &message, bytes], || vec![vec![public().verify(&message, bytes).into()]]);
        }
    }
}
