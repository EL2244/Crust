//! The steps of registration against their definitions.
extern crate std;
use super::*;
use crate::field::tests::Draws;
use crate::oracle::Stream;
use lanes::Cosets;

/// Runs jobs on all cores.
pub(crate) struct Threads;
impl Runner for Threads {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        let n = std::thread::available_parallelism().map_or(1, usize::from);
        std::thread::scope(|s| (0..n).for_each(|t| drop(s.spawn(move || (t..jobs).step_by(n).for_each(f)))))
    }
}

fn keys(n: usize) -> Vec<[u8; PK_BYTES]> {
    let mut r = Draws(n as u64);
    (0..n).map(|_| core::array::from_fn(|_| r.next() as u8)).collect()
}

#[test]
fn reductions_keep_their_classes_and_bounds() {
    let mut r = Draws(4);
    for md in [fq::Md::of(fq::Q), fq::Md::of(fq::P2)] {
        let m = u64::from(md.m);
        for round in 0..2000 {
            let (a, b) = (if round == 0 { u32::MAX } else { r.next() as u32 }, (r.next() % m) as u32);
            let (low, product) = (u64::from(md.lower(a)), u64::from(md.mont(a, md.to_mont(b))));
            assert!(low < 2 * m && low % m == u64::from(a) % m);
            assert!(product < 2 * m && product % m == u64::from(a) * u64::from(b) % m);
            assert_eq!(u64::from(md.canon(low as u32)), low % m);
        }
        assert_eq!(u64::from(md.pow(md.root(), 1 << 12)), m - 1);
    }
}

#[test]
fn a_coset_holds_the_values_of_its_columns() {
    let (ln, k, mut r) = (8, 37, Draws(5));
    let rows =
        |r: &mut Draws, n: usize, m: u32| (0..256 * n).map(|_| (r.next() % u64::from(m)) as u32).collect();
    let [key, low, high]: [Vec<u32>; 3] =
        [rows(&mut r, NP, fq::Q), rows(&mut r, 36, fq::Q), rows(&mut r, 36, fq::P2)];
    let mut table = lanes::Columns::<36, 3>::new(lanes::Msg::zero(ln));
    table.keys.put(200, &key);
    table.pairs[0].put(200, &low);
    table.pairs[1].put(200, &high);
    let (width, powers) = (table.cols(), cols(ln) - KCOLS);
    let value = |m: u32, y: usize, run: &[u32]| {
        let md = fq::Md::of(m);
        let point = md.pow(md.generator, k as u64 + u64::from((m - 1) >> 13) * fq::brv(y, 13) as u64);
        let term = |(l, &c): (usize, &u32)| u64::from(c) * u64::from(md.pow(point, (64 * 200 + l) as u64));
        (point, (run.iter().enumerate().map(term).fold(0, |s, t| (s + t) % u64::from(m))) as u32)
    };
    let mut first = None;
    crate::keccak::tests::at_each_path(|level| {
        let mut all = Vec::new();
        table.coset(k, &mut table.work(), &mut |_, values| all.extend_from_slice(values));
        for y in [0, 1, 511, 512, 8191] {
            let (row, second) = (&all[y * width..][..width], 144 + powers + KCOLS);
            assert_eq!((row[144], row[143]), value(fq::Q, y, &low[64 * 143..][..64]), "path {level}");
            assert_eq!(row[second - 1], value(fq::Q, y, &key[64 * 147..][..64]).1, "path {level}");
            assert_eq!((row[second + 144], row[second]), value(fq::P2, y, &high[..64]), "path {level}");
        }
        assert!(*first.get_or_insert_with(|| all.clone()) == all, "path {level}");
    })
}

#[test]
fn a_runner_that_does_nothing_changes_nothing() {
    struct Idle;
    impl Runner for Idle {
        fn run(&self, _: usize, _: &(dyn Fn(usize) + Sync)) {}
    }
    let addresses: Vec<u64> = (0..11).collect();
    assert_eq!(matrix::matrices(&addresses, &Idle), matrix::matrices(&addresses, &Serial));
    let (par, rows) = ([6, 2, 1, 1, 4, 2, 1], alloc::vec![1; (32 * 256) << 6]);
    let table = |r: &dyn Runner| fast::base_from_pairs::<4>(&par, &[0; 7], [&rows, &rows], r).unwrap();
    assert_eq!(table(&Idle), table(&Serial));
}

#[test]
fn a_runner_that_names_jobs_past_the_last_changes_nothing() {
    struct Past;
    impl Runner for Past {
        fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
            (0..jobs + 2).chain([usize::MAX]).for_each(f)
        }
    }
    let addresses: Vec<u64> = (0..11).collect();
    assert_eq!(matrix::matrices(&addresses, &Past), matrix::matrices(&addresses, &Serial));
    let (par, rows) = ([6, 2, 1, 1, 4, 2, 1], alloc::vec![1; (32 * 256) << 6]);
    let table = |r: &dyn Runner| fast::base_from_pairs::<4>(&par, &[0; 7], [&rows, &rows], r).unwrap();
    assert_eq!(table(&Past), table(&Serial));
}

#[test]
fn draws_from_the_product_of_the_primes_on_are_left_out() {
    let values = [draws::BIG_P - 1, draws::BIG_P, (1 << 46) + 5, (1 << 46) - 1];
    let mut out = [0; 2];
    assert_eq!(draws::keep_n(|i| (values[i / 6] >> (8 * (i % 6))) as u8, 4, &mut out), 2);
    assert_eq!(out, [draws::BIG_P - 1, 5]);
}

#[test]
fn repeats_name_the_least_pair() {
    assert_eq!((first_repeat(&[1, 2, 3]), first_repeat(&[7, 1, 2, 1, 7])), (None, Some((1, 3))));
    let k = keys(3);
    let trs = tr_many(&[&k[0], &k[1], &k[2], &k[1]]);
    assert_eq!((trs[2], duplicate(&trs)), (::mldsa::hash::tr(&k[2]), Some((1, 3))));
}

/// Scheme, section 12, and variants, section 4.
#[test]
fn the_streams_of_one_key() {
    let key = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &[0; 32]).public_key();
    let address = draws::address(&::mldsa::hash::tr(&key));
    assert_eq!(address.swap_bytes(), 0x119c_7cbe_3b3b_489f);
    let (matrix, pair) = (matrix::matrices(&[address], &Serial), draws::pairs(&[address], &Serial));
    let ends = |v: Vec<u64>| [v[0], v[v.len() - 1]];
    assert_eq!(ends(matrix.unwrap()), [38_291_361_699_017, 28_141_307_598_136]);
    assert_eq!(ends(pair.unwrap()), [45_033_496_934_686, 63_716_363_293_281]);
    let needs = |stream, draws, need| draws::draw(&draws::Draws { stream, draws, need }, &[address], &Serial);
    assert_eq!([matrix::DRAWS, draws::DRAWS], [9656, 8600]);
    for (stream, draws, kept) in [(Stream::Matrix, 9656, 9480), (Stream::RingPair, 8600, 8439)] {
        assert!(needs(stream, draws, kept).is_ok() && needs(stream, draws, kept + 1) == Err(0))
    }
}

#[test]
fn the_least_short_stream_is_named() {
    let addresses: Vec<u64> = (0..40).collect();
    let form = draws::Draws { stream: Stream::RingPair, draws: 64, need: 62 };
    let short = |a: &&u64| draws::draw(&form, &[**a], &Serial).is_err();
    let least = *addresses.iter().find(short).unwrap() as usize;
    assert!(least > 8 && addresses.iter().filter(short).count() > 1);
    assert_eq!(draws::draw(&form, &addresses, &Threads), Err(least));
    let draw: Draw = |_, _| Err(1);
    let k = keys(2);
    let com =
        shard_com::<4, 32, 1>(&[8, 512, 25, 19, 4, 2, 1], &[0; 7], &[&k[0], &k[1]], &Serial, draw, |_, _| {
            Vec::new()
        });
    assert_eq!(com, Ok(Err(1)))
}

/// The trusted constants of the form for unregistered keys, made again (unregistered keys, section 2).
#[test]
fn the_top_of_the_first_pair_table() {
    tops(0..1)
}
#[test]
#[cfg_attr(not(feature = "vector"), ignore = "a minute")]
fn the_tops_of_the_larger_pair_tables() {
    tops(1..3)
}
fn tops(sizes: core::ops::Range<usize>) {
    use crate::pins::{TABLE_DIGESTS, TABLE_SALT};
    assert_eq!(TABLE_SALT, crate::oracle::any_salt());
    let salt = crate::header::salt_of(&TABLE_SALT);
    assert!(TABLE_DIGESTS.iter().map(|t| t.0).eq([6, 8, 10]));
    for &(nu, top) in &TABLE_DIGESTS[sizes] {
        let par = crate::key_list::par(nu).unwrap_or([6, 512, 20, 19, 4, 2, 1]);
        let slots: Vec<u64> = (16..1 << nu).collect();
        let pairs = draws::pairs_under(&TABLE_SALT, &slots, &Threads).unwrap();
        let rows = [fq::Q, fq::P2].map(|prime| {
            let drawn = pairs.chunks(2 * draws::RING).flat_map(|pair| draws::pair_rows(pair, prime));
            core::iter::repeat_n(0, 16 * 2 * draws::RING).chain(drawn).collect::<Vec<u32>>()
        });
        let (com, _) = fast::base_from_pairs::<4>(&par, &salt, [&rows[0], &rows[1]], &Threads).unwrap();
        let described = [&prefix(&par)[..], &com].concat();
        assert_eq!(aggregate_registry::hash(&described, crate::domains::SHARD, 0, &salt), top, "2^{nu} slots")
    }
}
