//! Prints one line per case: a label, the arguments, a colon and the results, all as hex byte strings.
use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_core::shake::{Shake128, keccak_f};
use tf_core::aes::{Aes128, RCON, encrypt_once, last_round, round};
use tf_core::ct::{mask, wipe};
use tf_core::guard::{guarded, guarded_deep};
use tf_core::{BitMatrix, Gf128, Prg};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold("x".into(), |text, byte| format!("{text}{byte:02x}"))
}

fn case(label: &str, arguments: &[&[u8]], run: impl FnOnce() -> Vec<Vec<u8>>) {
    let show = |fields: &[&[u8]]| fields.iter().map(|field| hex(field)).collect::<Vec<_>>().join(" ");
    let results = match catch_unwind(AssertUnwindSafe(run)) {
        Ok(results) => show(&results.iter().map(|result| &result[..]).collect::<Vec<_>>()),
        Err(_) => "panic".into(),
    };
    println!("{label} {} : {results}", show(arguments));
}

fn block(bytes: &[u8]) -> Gf128 {
    Gf128::new(u128::from_le_bytes(bytes.try_into().unwrap()))
}

fn number(x: Gf128) -> Vec<u8> {
    x.to_u128().to_le_bytes().to_vec()
}

fn encrypt<const N: usize>(key: [u8; 16], blocks: [[u8; 16]; N]) {
    let arguments: Vec<&[u8]> = std::iter::once(&key).chain(&blocks).map(|x| &x[..]).collect();
    case("aes", &arguments, || Aes128::new(block(&key)).encrypt(blocks.map(|x| block(&x))).map(number).to_vec());
    case("once", &arguments, || encrypt_once(block(&key), blocks.map(|x| block(&x))).map(number).to_vec());
}

fn dot<const N: usize>(blocks: &[[u8; 16]]) {
    let (a, b) = (&blocks[..N], &blocks[N..2 * N]);
    let vector = |x: &[[u8; 16]]| std::array::from_fn::<_, N, _>(|i| block(&x[i]));
    case("dot", &[a.as_flattened(), b.as_flattened()], || vec![number(Gf128::dot(&vector(a), &vector(b)))]);
}

/// Two bytes each for the counts of rows and lanes, followed by the rows. Padding, absent from every model, must be zero.
fn shown(m: &BitMatrix) -> Vec<u8> {
    if *m != BitMatrix::from_bytes(m.rows(), m.lanes(), &m.to_bytes()) {
        return Vec::new();
    }
    [&index(m.rows())[..], &index(m.lanes()), &m.to_bytes()].concat()
}

fn index(x: usize) -> [u8; 2] {
    (x as u16).to_le_bytes()
}

fn matrices(prg: &mut Prg) {
    let shapes = [(0, 0), (0, 5), (3, 0), (1, 1), (2, 8), (3, 63), (2, 64), (5, 65), (10, 312), (65, 128), (130, 70), (2, 960)];
    for (rows, lanes) in shapes {
        let (m, length) = (prg.matrix(rows, lanes), rows * lanes.div_ceil(8));
        for length in [length, length + 1, length.saturating_sub(1)] {
            let mut bytes = vec![0; length];
            prg.fill(&mut bytes);
            case("matrix", &[&index(rows), &index(lanes), &bytes], || vec![shown(&BitMatrix::from_bytes(rows, lanes, &bytes))]);
        }
        case("transpose", &[&shown(&m)], || vec![shown(&m.transpose())]);
        case("elements", &[&shown(&m)], || {
            let elements = m.to_elements();
            vec![shown(&BitMatrix::from_elements(&elements)), elements.into_iter().flat_map(number).collect()]
        });
        for row in [0, rows / 2, rows.saturating_sub(1), rows, rows + 1] {
            case("row", &[&shown(&m), &index(row)], || vec![m.row_bytes(row).to_vec()]);
            for lane in [0, lanes / 2, lanes.saturating_sub(1), lanes] {
                case("get", &[&shown(&m), &index(row), &index(lane)], || vec![vec![m.get(row, lane).into()]]);
            }
            for (others, width) in [(2, lanes), (2, lanes / 2), (2, lanes + 1), (1, lanes), (0, 0)] {
                let other = prg.matrix(others, width);
                case("add", &[&shown(&m), &index(row), &shown(&other), &index(1)], || {
                    let mut sum = m.clone();
                    sum.xor_row(row, &other, 1);
                    vec![shown(&sum)]
                });
            }
        }
        for (from, to) in [(0, lanes), (0, lanes + 1), (lanes / 3, lanes), (1, lanes / 2), (lanes, lanes), (lanes + 2, lanes / 2)] {
            case("slice", &[&shown(&m), &index(from), &index(to)], || vec![shown(&m.slice_lanes(from..to))]);
        }
        for other in [prg.matrix(rows, lanes), prg.matrix(rows + 1, lanes), prg.matrix(rows, lanes + 1)] {
            case("sum", &[&shown(&m), &shown(&other)], || vec![shown(&(m.clone() ^ &other))]);
        }
        let sparse = BitMatrix::from_fn(3, rows, |row, lane| lane % 7 == row);
        for public in [prg.matrix(3, rows), prg.matrix(40, rows), sparse, BitMatrix::zero(2, rows), prg.matrix(3, rows + 1)] {
            case("mix", &[&shown(&m), &shown(&public)], || vec![shown(&m.mix_rows(&public))]);
        }
    }
    let wide = prg.matrix(9, 4700);
    for public in [prg.matrix(70, 9), BitMatrix::from_fn(3, 9, |row, lane| lane % 4 == row)] {
        case("mix", &[&shown(&wide), &shown(&public)], || vec![shown(&wide.mix_rows(&public))]);
    }
    for params in faest::Params::ALL {
        let t = params.tables();
        // The products and transpositions of the verifier.
        for (public, lanes) in [(&t.w_crt, params.ell()), (&t.w_crt, 1), (&t.w_tree, 10), (&t.w_gate, 10), (&t.g, 128), (&t.g, 1)] {
            let m = prg.matrix(public.lanes(), lanes);
            case("mix", &[&shown(&m), &shown(public)], || vec![shown(&m.mix_rows(public))]);
            case("transpose", &[&shown(&m)], || vec![shown(&m.transpose())]);
        }
    }
}

/// Absorbs each part, then reads the given lengths, then 0, 2, 16 and 32 bytes as arrays, and 200 bytes after one more input.
fn shake(parts: &[Vec<u8>], reads: &[u8]) {
    let arguments: Vec<&[u8]> = std::iter::once(reads).chain(parts.iter().map(|x| &x[..])).collect();
    case("shake", &arguments, || {
        let mut sponge = Shake128::new();
        for part in parts {
            sponge.absorb(part);
        }
        let (mut stream, mut results) = (sponge.finish(), Vec::new());
        for &length in reads {
            results.push(vec![0xa5; length.into()]);
            stream.fill(results.last_mut().unwrap());
        }
        results.extend([stream.bytes::<0>().to_vec(), stream.bytes::<2>().to_vec()]);
        results.extend([stream.bytes::<16>().to_vec(), stream.bytes::<32>().to_vec()]);
        // The sponge is not spent.
        results.push(sponge.clone().absorb(&[7]).finish().bytes::<200>().to_vec());
        results
    });
}

/// Absorbs a common prefix, then groups of eight parts.
fn times8<const N: usize>(prefix: &[u8], parts: &[Vec<u8>]) {
    let length = [N as u8];
    let arguments: Vec<&[u8]> = [&length, prefix].into_iter().chain(parts.iter().map(|x| &x[..])).collect();
    case("times8", &arguments, || {
        let mut sponges = Shake128::new().absorb(prefix).times8();
        for group in parts.chunks(8) {
            sponges.absorb(std::array::from_fn(|i| &group[i][..]));
        }
        sponges.finish::<N>().map(|output| output.to_vec()).to_vec()
    });
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut prg = Prg::new([6; 32]);
    let mut random = |length: usize| {
        let mut bytes = vec![0; length];
        prg.fill(&mut bytes);
        bytes
    };

    let mut blocks: Vec<[u8; 16]> = [0, 1, 0x87, 1 << 63, 1 << 64, 1 << 127, u128::MAX].map(u128::to_le_bytes).to_vec();
    blocks.extend((0..20).map(|_| <[u8; 16]>::try_from(random(16)).unwrap()));
    case("zero", &[], || vec![number(Gf128::ZERO), number(Gf128::default()), number(Gf128::ONE)]);
    for (i, a) in blocks.iter().enumerate() {
        let b = &blocks[(5 * i + 3) % blocks.len()];
        case("bytes", &[a], || vec![number(Gf128::from_bytes(*a)), block(a).to_bytes().to_vec()]);
        case("xor", &[a, b], || {
            let mut sum = Clone::clone(&block(a));
            sum ^= block(b);
            vec![number(block(a) ^ block(b)), number(sum)]
        });
        encrypt(*a, [*b]);
        case("guard", &[a, b], || vec![number(guarded_deep(|| block(a) ^ block(b)))]);
        case("barrier", &[a, b], || vec![number(guarded(|| std::hint::black_box(block(a)) ^ block(b)))]);
        case("round", &[a, b], || vec![number(round(block(a), block(b))), number(last_round(block(a), block(b)))]);
        case("keys", &[a], || Aes128::new(block(a)).round_keys().map(number).to_vec());
        case("bit", &[a], || {
            [false, true].map(|bit| [number(block(a).times_bit(bit)), mask(bit).to_le_bytes().to_vec()]).concat()
        });
        case("inverse", &[a], || vec![number(block(a).inverse())]);
        for b in &blocks[..9] {
            case("carryless", &[a, b], || block(a).carryless_mul(block(b)).map(number).to_vec());
            let words = std::array::from_fn(|i| u32::from_le_bytes(b.as_chunks().0[i]));
            case("words", &[a, b], || vec![number(block(a).add_words(words))]);
            case("mul", &[a, b], || vec![number(block(a) * block(b)), vec![(block(a) == block(b)).into()]]);
        }
    }
    case("guard", &[], || guarded_deep(|| panic!()));
    case("barrier", &[], || guarded(|| panic!()));
    for shape in [[0, 0], [0, 9], [3, 0], [2, 70], [16, 128]] {
        case("empty", &[&shape[..1], &shape[1..]], || vec![shown(&BitMatrix::zero(shape[0].into(), shape[1].into()))]);
    }
    case("rcon", &[], || vec![RCON.to_vec()]);
    case("cell", &[&[1, 2]], || {
        let cell = std::sync::OnceLock::new();
        [0, 1].map(|_| cell.get_or_init(|| vec![1, 2]).clone()).to_vec()
    });
    matrices(&mut Prg::new([7; 32]));
    dot::<0>(&blocks);
    dot::<1>(&blocks[5..]);
    dot::<2>(&blocks[5..]);
    dot::<4>(&blocks[6..]);
    dot::<13>(&blocks);
    encrypt(blocks[7], []);
    encrypt(blocks[8], std::array::from_fn::<_, 8, _>(|i| blocks[i]));
    encrypt(blocks[6], std::array::from_fn::<_, 3, _>(|i| blocks[9 + i]));

    for x in (0..64).flat_map(|i| [1usize << i, usize::MAX << i, 5 << i]).chain(0..20) {
        case("trailing", &[&x.to_le_bytes()], || vec![x.trailing_zeros().to_le_bytes().to_vec()]);
    }
    for length in [0, 1, 2, 33] {
        let bytes = random(16 * length);
        case("wipe", &[&bytes], || {
            let mut shorts: Vec<_> = bytes.as_chunks().0.iter().map(|&x| u16::from_le_bytes(x)).collect();
            let mut blocks: Vec<_> = bytes.chunks(16).map(block).collect();
            wipe(&mut shorts);
            wipe(&mut blocks);
            let mut plain = bytes.clone();
            wipe(&mut plain);
            vec![shorts.iter().flat_map(|x| x.to_le_bytes()).collect(), blocks.into_iter().flat_map(number).collect(), plain]
        });
    }

    let one_bit = |i: usize| (0..200).map(|j| u8::from(j == i / 8) << (i % 8)).collect();
    let mut states = vec![vec![0; 200], vec![255; 200], one_bit(0), one_bit(63), one_bit(64), one_bit(1599)];
    states.extend((0..6).map(|_| random(200)));
    for state in &states {
        case("keccak", &[state], || {
            let mut words = std::array::from_fn(|i| u64::from_le_bytes(state[8 * i..][..8].try_into().unwrap()));
            keccak_f(&mut words);
            vec![words.map(u64::to_le_bytes).concat()]
        });
    }

    shake(&[], &[]);
    for length in [0, 1, 7, 8, 9, 166, 167, 168, 169, 335, 336, 337, 600] {
        shake(&[random(length)], &[]);
    }
    for lengths in [[0, 0, 0], [1, 166, 1], [1, 167, 0], [167, 2, 167], [168, 168, 168], [100, 100, 100], [5, 3, 161]] {
        shake(&lengths.map(&mut random), &[12, 12]);
    }
    for reads in [&[0][..], &[118], &[150], &[167, 1], &[168, 0, 168], &[169], &[1, 255, 80], &[166], &[255, 255]] {
        shake(&[random(33)], reads);
    }

    times8::<32>(&[], &[]);
    for (prefix, lengths) in [
        (0, &[18, 128, 16][..]),
        (0, &[18, 150, 0]),
        (0, &[167]),
        (1, &[167]),
        (1, &[168, 168]),
        (3, &[1, 2, 7, 9]),
        (167, &[1, 5]),
        (168, &[337]),
        (170, &[13, 200]),
    ] {
        let parts: Vec<_> = lengths.iter().flat_map(|&length| [length; 8]).map(&mut random).collect();
        times8::<32>(&random(prefix), &parts);
    }
    let parts: Vec<_> = (0..8).map(|_| random(21)).collect();
    times8::<0>(&[1], &parts);
    times8::<1>(&[1], &parts);
    times8::<35>(&[1], &parts);
    times8::<168>(&[1], &parts);
    for (place, length) in [(0, 20), (3, 22), (7, 0), (7, 20)] {
        let mut parts = parts.clone();
        parts[place].resize(length, 0);
        times8::<32>(&[], &parts);
    }
}
