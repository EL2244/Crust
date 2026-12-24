//! lay DIR [ID..]: reads the parts p.ID, and writes the circuit c.ID, the advice a.ID (parts) and t.ID (frame,
//! verifiers and fold), and the plan w.ID by which the prover fills the parts. Without ids it does all sixteen, and
//! also writes the block file k and the registry key.
//! lay setting VARIANT DIR: names the variant in DIR, for this program and for Lean's tools.
use circuits::{advice, compile::*, fill::Plan, program::*, variant};
use prover::{cx::Part as Region, hash::bytes_of, matrix::Csr, node::*, registry};
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let put = |dir: &str, x: &str, w: &[u64]| std::fs::write(format!("{dir}/{x}"), bytes_of(w)).unwrap();
    if a[1] == "setting" {
        std::fs::write(format!("{}/variant", a[3]), &a[2]).unwrap();
        if a[2] != "seeded" && a[2] != "join" {
            put(&a[3], "setting", &variant::setting(variant::named(&a[2])));
        }
        return;
    }
    let dir = &a[1];
    let read = |x: &str| words(&std::fs::read(format!("{dir}/{x}")).unwrap());
    let frames = Frames { specs: variant::specs(dir), consts: Constants::new(&read("tag1032")[..].try_into().unwrap()) };
    let all: Vec<u64> = frames.specs.iter().map(|s| s.id).collect();
    let ids = if a.len() > 2 { a[2..].iter().map(|x| x.parse().unwrap()).collect() } else { all };
    let one = |id: u64| {
        let parts = parse(&read(&format!("p.{id}")));
        let (mut cx, ports) = frames.setup(id);
        let zone = cx.one() & !255;
        let frame: Vec<u32> = ports.columns().iter().map(|c| c - zone).collect();
        let k = cx.copies().0;
        let left = |cx: &prover::cx::Cx| cx.left(Region::Main)[0] + if k > 1 { k * cx.left(Region::Copies)[0] } else { 0 };
        let before = left(&cx);
        let mut t = Target::new(&mut cx);
        let c = compile(&mut t, &parts, &frame);
        let copies = t.copies();
        put(dir, &format!("a.{id}"), &advice::write(&parts, &c, copies));
        put(dir, &format!("t.{id}"), &trace_words(&cx, &ports));
        put(dir, &format!("w.{id}"), &Plan::new(&c, copies).to_words());
        let (after, rows, calls) = (left(&cx), cx.rows(), c.calls);
        let c = cx.finish(id).1.unwrap();
        c.save(&format!("{dir}/c.{id}")).unwrap();
        let n = |m: &[Csr]| m.iter().map(|x| x.ent.len()).sum::<usize>();
        let room = c.sh.cap() - c.sh.zb() - 1;
        let counts = [
            room,
            room - before,
            before - after,
            rows[0],
            rows[1],
            rows[2],
            (n(&c.rep) << c.kb) + n(&c.top),
            n(&c.rep) + n(&c.top),
        ];
        (c, counts, calls)
    };
    let done: Vec<_> = std::thread::scope(|s| {
        let jobs: Vec<_> = ids.iter().map(|&id| s.spawn(move || one(id))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    });
    println!("circuit, id: room for calls, calls of the frame, of the relation; rows of products, linear, sums; entries, stored");
    for (c, n, _) in &done {
        println!("{:>4} {:>2}: {n:?}", frames.spec(c.id).name, c.id);
    }
    println!("calls by part (kid and slots: in each copy; a hash that two parts open is counted with the first)");
    for (c, _, p) in done.iter().filter(|d| !d.2.is_empty()) {
        let p: Vec<_> = p.iter().filter(|x| x.1 > 0).map(|x| format!("{} {}", x.0, x.1)).collect();
        println!("{:>4}: {}", frames.spec(c.id).name, p.join(", "));
    }
    println!("entries {}, stored {}", done.iter().map(|d| d.1[6]).sum::<usize>(), done.iter().map(|d| d.1[7]).sum::<usize>());
    if a.len() == 2 {
        let line = |c| {
            let s = frames.spec(c);
            (s.rank, s.slots.len(), s.iota)
        };
        let lines: Vec<_> = done
            .iter()
            .map(|d| (line(d.0.id), &d.0))
            .map(|((rank, slots, iota), circuit)| registry::Line { rank, slots, iota, circuit })
            .collect();
        let key = registry::key(&lines);
        println!("registry key {}", bytes_of(&key).iter().map(|b| format!("{b:02x}")).collect::<String>());
        put(dir, "key", &key);
        put(dir, "k", &registry::block_file());
    }
}
