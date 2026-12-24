//! bench M B K [one-trip] : sizes and times per statement for full batches of the demonstration relation. Run it on one
//! core.
use deal::{class::*, hash::CALLS, lead::*, link::*, server::*, verify::*, wallet::*};
use std::{cell::RefCell, time::Instant};

extern "C" {
    fn mallopt(p: i32, v: i32) -> i32;
}
struct Timed<'a>(&'a mut Session, &'a RefCell<[f64; 6]>);
impl Link for Timed<'_> {
    fn call(&mut self, msg: &[u8], d: &[&[u8]], out: &mut dyn FnMut(&[u8])) -> bool {
        let t = Instant::now();
        let r = self.0.send(msg, d, out);
        self.1.borrow_mut()[msg[0] as usize] += t.elapsed().as_secs_f64();
        r
    }
}
fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    unsafe {
        mallopt(-4, 0);
        mallopt(-1, i32::MAX);
    } // keep freed memory, so that later batches find their buffers warm
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize| a[i].parse::<usize>().unwrap();
    let (m, b, k, one) = (n(1), n(2), n(3), a.len() > 4);
    let c = Class::demo(1, m, b, k, one);
    let servers: Vec<Server> = (0..k).map(|_| Server::new()).collect();
    let per = |s: f64| s * 1e3 / (b - 1) as f64;
    let t = Instant::now();
    let inst: Vec<_> = (1..b as u64).map(|s| demo_instance(m, s)).collect();
    let witness = per(t.elapsed().as_secs_f64());
    let wallet = |s: usize| Wallet::new(*blake3::hash(&s.to_le_bytes()).as_bytes());
    let (mut tw, mut ta, mut td, mut tt, mut tv, mut steps, mut cold) =
        (vec![], vec![], vec![], vec![], vec![], vec![], 0.);
    let (mut len, mut calls, mut up, mut traffic) = (0, 0, 0, [0; 2]);
    for rep in 0..8 {
        let tcp = rep % 2 == 1;
        let t = Instant::now();
        let (mut ss, keys): (Vec<_>, Vec<_>) = servers.iter().enumerate().map(|(i, s)| s.open(&c, i)).unzip();
        let open = t.elapsed().as_secs_f64();
        let pks: Vec<&[u8]> = keys.iter().map(|k| &k.pk[..]).collect();
        let t = Instant::now();
        let mut deals = vec![];
        for (s, (x, w)) in inst.iter().enumerate() {
            deals.push(wallet(s).deal(&c, &keys, x, w).unwrap());
            if rep == 0 && s == 0 {
                cold = t.elapsed().as_secs_f64();
            }
        }
        tw.push(per(t.elapsed().as_secs_f64()));
        let mut waited = 0.;
        let mut answer = |s: usize, tau: &[deal::F]| {
            let t = Instant::now();
            let r = wallet(s - 1).answer(&c, &keys, &inst[s - 1].0, &inst[s - 1].1, tau);
            waited += t.elapsed().as_secs_f64();
            r
        };
        let st = RefCell::new([0.; 6]);
        let (xs, p);
        if tcp {
            let wire: Vec<Vec<u8>> = deals.drain(..).map(|d| [d.x, d.cts.concat(), d.delta].concat()).collect();
            up = wire[0].len() - c.statement;
            let mut rest: Vec<Channel> = ss.drain(1..).map(remote).collect();
            let (mut from, mut to) = Channel::pair();
            let t = Instant::now();
            std::thread::scope(|s| {
                s.spawn(|| {
                    for d in &wire {
                        to.send(d);
                    }
                });
                for _ in 1..b {
                    let d = from.recv().unwrap();
                    let (x, d) = d.split_at(c.statement);
                    let (ct, d) = d.split_at(k * deal::prims::CT);
                    deals.push(Deal {
                        x: x.to_vec(),
                        cts: ct.chunks(deal::prims::CT).map(|c| c.to_vec()).collect(),
                        delta: d.to_vec(),
                    });
                }
            });
            let mut l: Vec<Box<dyn Link>> = vec![Box::new(&mut ss[0])];
            l.extend(rest.iter_mut().map(|c| Box::new(c) as Box<dyn Link>));
            (xs, p) = prove(&c, &pks, &deals, &mut l, &mut answer, &Cheat::default()).unwrap();
            let e = t.elapsed().as_secs_f64();
            drop(l);
            tt.push(per(open + e - waited));
            if k > 1 {
                traffic = rest[0].bytes;
            }
        } else {
            let t = Instant::now();
            let mut l: Vec<Box<dyn Link>> = ss.iter_mut().map(|s| Box::new(Timed(s, &st)) as Box<dyn Link>).collect();
            (xs, p) = prove(&c, &pks, &deals, &mut l, &mut answer, &Cheat::default()).unwrap();
            let e = open + t.elapsed().as_secs_f64() - waited;
            td.push(per(e));
            let mut s = *st.borrow();
            s[0] = e - s.iter().sum::<f64>();
            steps.push(s);
        }
        ta.push(per(waited));
        CALLS.set(0);
        let t = Instant::now();
        let s = verify(&c, &xs, &p).unwrap();
        tv.push(per(t.elapsed().as_secs_f64()));
        assert!(s[1..].iter().all(|x| *x));
        (len, calls) = (p.len(), CALLS.get());
    }
    let q = |x: usize| (x as f64 / (b - 1) as f64).round();
    println!(
        "m {m} B {b} k {k}{}: proof {len} bytes ({} per statement), verifier {calls} calls ({:.1}), upload {} with ciphertexts, per other server {} bytes to the lead and {} from it",
        if one { " one-trip" } else { "" },
        q(len),
        calls as f64 / (b - 1) as f64,
        up + one as usize * c.e_len(),
        q(traffic[1]),
        q(traffic[0])
    );
    let step: Vec<String> =
        (0..6).map(|i| format!("{:.3}", per(median(steps[1..].iter().map(|s| s[i]).collect())))).collect();
    println!(
        "  ms per statement: witness {witness:.2} wallet {:.2} (first {:.2}, answer {:.2}) servers {:.2} (H1-H5 {}, lead {}) over TCP {:.2} verify {:.3}",
        median(tw),
        cold * 1e3,
        median(ta),
        median(td[1..].to_vec()),
        step[1..].join(" "),
        step[0],
        median(tt[1..].to_vec()),
        median(tv)
    );
}
