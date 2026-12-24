//! After Deal no live block of the heap holds the one-time key, the dealer's coins or a link secret.
#![allow(unsafe_code)]
mod common;
use common::{committee, evil, keygen};
use harness::Meter;
use harness::seed::Seeds;
use range_keys::{Shape, label};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::{Mutex, OnceLock};

/// The live blocks of 16 bytes or more, by address and size, in a table that needs no block of its own.
static LIVE: Mutex<[(usize, usize); PLACES]> = Mutex::new([(0, 0); PLACES]);
const PLACES: usize = 1 << 18;
const FREED: usize = 1;
static SOUGHT: OnceLock<[[u8; 16]; 4]> = OnceLock::new();

/// The first place from that of the address whose entry passes.
fn place(live: &[(usize, usize)], block: usize, passes: impl Fn(usize) -> bool) -> usize {
    (0..PLACES).map(|i| (block / 16 + i) % PLACES).find(|&i| passes(live[i].0)).unwrap()
}

struct Listed;

unsafe impl GlobalAlloc for Listed {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if layout.size() >= 16 {
            let mut live = LIVE.lock().unwrap();
            let at = place(&live[..], block as usize, |x| x <= FREED);
            live[at] = (block as usize, layout.size());
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= 16 {
            let mut live = LIVE.lock().unwrap();
            let at = place(&live[..], block as usize, |x| x == block as usize);
            live[at] = (FREED, 0);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static LISTED: Listed = Listed;

/// One bit for each string that a live block holds. No step runs meanwhile, but idle pool threads may write.
fn found() -> u8 {
    let (sought, live) = (SOUGHT.get().unwrap(), LIVE.lock().unwrap());
    let blocks = live.iter().filter(|x| x.0 > FREED);
    let bytes = blocks.map(|x| unsafe { std::slice::from_raw_parts(x.0 as *const u8, x.1) });
    let bits = |w: &[u8]| (0..4).fold(0, |out, i| out | ((sought[i] == w) as u8) << i);
    bytes.flat_map(|b| b.windows(16)).fold(0, |out, w| out | bits(w))
}

#[test]
fn deal_leaves_no_key_of_its_step() {
    let c = committee(4, Seeds::Fixed("live"));
    let shape = Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 };
    let cut = |bytes: &[u8]| -> [u8; 16] { bytes[..16].try_into().unwrap() };
    let sought = SOUGHT.get_or_init(|| {
        let sid = evil::sid(&c, shape, &evil::lives(&c));
        let lasting = |i: usize| c.seeds.get::<32>("lasting", i, 0);
        let once = label::once_seed(&c.seeds.get("hello", 0, 0), &lasting(0), &c.group.list().hash, 1);
        let set = mldsa::Set::MlDsa87;
        let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
        assert!(mldsa::keygen(set, once[..].try_into().unwrap(), &mut pk, &mut sk));
        assert!(label::key(&pk)[..] == evil::lives(&c)[..64]);
        // The link from dealer 1 to party 3.
        let seed = label::kem_seed(&c.seeds.get("join", 2, 0), &lasting(2), &sid, 3, 1);
        let request = &evil::invites(&c, shape, None)[0];
        let (coins, _) = label::dealer(&c.seeds.get("deal", 0, 0), &lasting(0), &sid, 1, request, 4, 1);
        let key = kem::public_key(kem::Set::MlKem1024, &seed);
        let link = kem::encapsulate(kem::Set::MlKem1024, &key, coins[64..96].try_into().unwrap()).unwrap();
        [cut(&once), cut(&sk[32..]), cut(&coins[64..]), cut(&link.1[..])]
    });
    // No value of the test itself is left on the heap, and a copy is found.
    let copy = std::hint::black_box(sought.concat());
    assert_eq!(found(), 15);
    drop(copy);
    assert_eq!(found(), 0);

    let (mut meter, (seen, log)) = (Meter::new(4), std::sync::mpsc::channel());
    meter.tamper(move |hop, bytes| {
        if hop.party == 0 && !hop.from_party {
            seen.send(found()).unwrap();
        }
        Some(bytes)
    });
    keygen(&mut meter, &c, shape, 0).unwrap();
    // The seed lives from Hello to Deal.
    assert_eq!(log.try_iter().take(5).collect::<Vec<_>>(), [0, 1, 1, 0, 0]);
}
