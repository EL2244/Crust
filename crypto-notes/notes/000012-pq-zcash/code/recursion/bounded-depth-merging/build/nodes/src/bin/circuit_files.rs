//! circuit_files DIR (without hooks): compiles DIR/p.ID, and writes what Lean's check reads: the circuits c.ID, the advice a.ID and t.ID, the block data k and the key.
//! As a control, DROP=ID,MATRIX,ROW empties that row of that matrix in the file of circuit ID.
use nodes::{base::*, registry::capped, Registry};
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let drop: Vec<usize> = std::env::var("DROP").unwrap_or_default().split(',').flat_map(|x| x.parse()).collect();
    let r = Registry::new(capped(&dir, ledger::net::Net::test().cv(1032)));
    let put = |f: String, w: &[u64]| std::fs::write(format!("{dir}/{f}"), bytes(w)).unwrap();
    for s in &r.cfg.specs {
        let c = r.c[s.id].as_ref().unwrap();
        let mut f = c.clone();
        if let [i, q, n] = drop[..] {
            if i == s.id {
                let m = &mut f.top[q];
                let (a, b) = (m.ptr[n - 1], m.ptr[n]);
                m.ent.drain(a as usize..b as usize);
                m.ptr[n..].iter_mut().for_each(|p| *p -= b - a);
            }
        }
        put(format!("c.{}", s.id), &f.file(s.id));
        put(format!("a.{}", s.id), &r.advice[s.id][0]);
        put(format!("t.{}", s.id), &r.advice[s.id][1]);
        println!(
            "{}: {} calls of {}, rows {:?} of {}, {} entries",
            s.name,
            r.n[s.id].hash,
            c.sh.cap() - c.sh.zb() - 1,
            [0, 3, 8].map(|q| c.base(q) + c.top[q].ptr.len()),
            1 << c.sh.ng(),
            c.nnz()
        );
    }
    put("k".into(), &prover::wide::block_data());
    put("key".into(), &r.key);
    println!("key {:016x?}", r.key);
}
