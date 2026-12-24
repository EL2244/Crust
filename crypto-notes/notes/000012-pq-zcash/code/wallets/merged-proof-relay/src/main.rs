//! The relay game of merged-proof-relay.md: scores runs of a rule against the reference rule.
mod attack;
mod base;
mod miner;
mod relay;
mod sim;
use attack::*;
use base::*;
use sim::*;
use std::sync::Mutex;

#[derive(Default, Clone)]
struct Score {
    n: f64,
    a: f64,
    f: f64,
    cost: [f64; 8],
    allow: [f64; 8],
    side: [(f64, f64); 6],
    mined: f64,
    uploads: f64,
    wait: [f64; 2],
}
const NAMES: [&str; 8] =
    ["miner bytes", "miner work", "relay bytes", "relay work", "merger bytes", "merger work", "wallets", "waiting"];
const SIDES: [&str; 6] = ["late", "passed over", "large", "memory", "mined again", "proofs"];
impl Score {
    fn bar(&self) -> f64 {
        4.0 * self.f + self.n / 10.0
    }
}

/// Units waiting for 75 s, late payments, raised fees passed over, large payments left, units made.
fn service(s: &Sim) -> [f64; 5] {
    let mut r = [0.0; 5];
    for p in s.pays.iter().filter(|p| p.t >= START && p.replay == 0) {
        let w = p.mined.min(END) - p.t;
        r[0] += p.u as f64 * w / BLOCK;
        r[1] += (w > 375.0) as u32 as f64;
        r[2] += p.passed as u32 as f64;
        r[3] += (p.u == 64 && p.mined > END) as u32 as f64;
        r[4] += p.u as f64;
    }
    r.map(|x| x / BLOCKS)
}
fn load(s: &Sim, role: Role, f: impl Fn(&Node) -> f64) -> f64 {
    let v: Vec<f64> = s.n[..23].iter().filter(|n| n.role == role && n.bytes > 0.0).map(f).collect();
    let worst = v.iter().copied().fold(0.0, f64::max);
    // Mergers that leave and those that follow them count as one.
    let k = if role == Role::Merger { 3.0 } else { v.len() as f64 };
    if role == Role::Miner { worst } else { (v.iter().sum::<f64>() / k).max(worst / 2.0) }
}
/// What the scoring reads from a run.
#[derive(Clone)]
struct Run {
    service: [f64; 5],
    mined: f64,
    made: f64,
    wallet: f64,
    uploads: f64,
    again: f64,
}
fn read(s: &Sim) -> Run {
    let count = |f: &dyn Fn(&Pay) -> bool| s.pays.iter().filter(|p| p.replay == 0 && f(p)).count() as f64;
    let again = count(&|p| p.undone == Some(true));
    Run {
        service: service(s),
        mined: count(&|p| p.mined >= START && p.mined < STOP) / BLOCKS,
        made: count(&|p| p.t >= START) / BLOCKS,
        wallet: s.wallet / BLOCKS,
        uploads: s.uploads / BLOCKS,
        again: again / (again + s.lost + count(&|p| p.undone == Some(false))).max(1.0),
    }
}
static SEEN: Mutex<Vec<(String, Run)>> = Mutex::new(vec![]);
fn reference(scene: Scene, rate: f64, seed: u64, attack: &Attack, replay: Vec<(f64, u32, u32)>) -> Run {
    let mute = attack.mode == Mode::Mute;
    let key = format!("{scene:?} {rate} {seed} {mute} {replay:?}");
    if let Some(r) = SEEN.lock().unwrap().iter().find(|r| r.0 == key) {
        return r.1.clone();
    }
    let idle = if mute { attack.clone() } else { Attack::default() };
    let r = read(&Sim::new(Setup { rule: Rule::Reference, scene, rate, seed, attack: idle, replay }).run());
    SEEN.lock().unwrap().push((key, r.clone()));
    r
}
fn score(rule: Rule, scene: Scene, rate: f64, seed: u64, attack: &Attack) -> Score {
    let s = Sim::new(Setup { rule, scene, rate, seed, attack: attack.clone(), replay: vec![] }).run();
    let (p, r) = (read(&s), reference(scene, rate, seed, attack, s.atk_mined.clone()));
    let (x, y) = (p.service, r.service);
    let units = s.atk_mined.iter().map(|m| m.1 as f64).sum::<f64>() / BLOCKS;
    let (n, a, f) = (r.mined + units, p.made + units, s.atk_mined.iter().map(|m| m.2).sum::<u32>() as f64 / BLOCKS);
    let bytes = |n: &Node| n.bytes / PROOF / BLOCKS;
    let work = |n: &Node| n.work / POINT / BLOCKS;
    let skipped = if scene == Scene::Swap { BLOCKS / (BLOCKS - 2.0) } else { 1.0 };
    let cost = [
        load(&s, Role::Miner, bytes) * skipped,
        load(&s, Role::Miner, work),
        load(&s, Role::Relay, bytes),
        load(&s, Role::Relay, work),
        load(&s, Role::Merger, bytes),
        load(&s, Role::Merger, work),
        p.wallet,
        x[0],
    ];
    let (mb, mw, wait) = match scene {
        Scene::Plain => (0.2, 0.7, 10.0),
        Scene::Swap => (0.2, 1.0, 10.0),
        Scene::Reorg => (0.3, 1.0, 10.0),
        Scene::NoMerger => (1e9, 1e9, 30.0),
    };
    let allow = [mb * n, mw * n, 2.5 * a, 0.2 * a, 3.0 * a, 3.0 * a, r.wallet + r.uploads, y[0] + wait / BLOCK * x[4]];
    let side = [
        (x[1], y[1] + f + n / 100.0),
        (x[2], y[2] + f + n / 100.0),
        (x[3], y[3] + 0.5 / BLOCKS),
        (s.n.iter().map(|n| n.peak).fold(0.0, f64::max), 1e9),
        (r.again - 0.02, p.again),
        (s.proofs, 2.0 * BLOCKS),
    ];
    Score {
        n,
        a,
        f,
        cost,
        allow,
        side,
        mined: p.mined / r.mined,
        uploads: p.uploads / p.made,
        wait: [x[0] / x[4] * BLOCK, y[0] / y[4] * BLOCK],
    }
}

type Case = (String, Scene, f64, Attack);
/// Scores every case on every seed, on all cores.
fn scores(rule: Rule, cases: &[Case], seeds: &[u64]) -> Vec<Vec<Score>> {
    let jobs: Vec<(usize, u64)> = (0..cases.len()).flat_map(|c| seeds.iter().map(move |&s| (c, s))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![Score::default(); jobs.len()]);
    std::thread::scope(|t| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            t.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&(c, seed)) = jobs.get(k) else { break };
                    let s = score(rule, cases[c].1, cases[c].2, seed, &cases[c].3);
                    out.lock().unwrap()[k] = s;
                }
            });
        }
    });
    out.into_inner().unwrap().chunks(seeds.len()).map(|c| c.to_vec()).collect()
}
fn mean(v: &[Score], f: impl Fn(&Score) -> f64) -> f64 {
    v.iter().map(f).sum::<f64>() / v.len() as f64
}
/// Costs and allowances are averaged over the seeds before they are compared.
fn over(v: &[Score], k: usize) -> f64 {
    (mean(v, |s| s.cost[k]) - mean(v, |s| s.allow[k])).max(0.0)
}
fn damage(v: &[Score]) -> f64 {
    (0..8).map(|k| over(v, k)).sum()
}
fn line(name: &str, v: &[Score]) -> String {
    let over: Vec<String> =
        (0..8).filter(|&k| over(v, k) >= 0.5).map(|k| format!("{} {:.0}", NAMES[k], over(v, k))).collect();
    let side: Vec<String> = (0..6)
        .map(|k| (k, mean(v, |s| s.side[k].0), mean(v, |s| s.side[k].1)))
        .filter(|s| s.1 > s.2)
        .map(|s| format!("{} {:.2}/{:.2}", SIDES[s.0], s.1, s.2))
        .collect();
    let seeds = v.iter().filter(|s| damage(std::slice::from_ref(s)) > s.bar()).count();
    format!(
        "{name:<34} F {:>4.0}  bar {:>4.0}  damage {:>5.0}  over on {seeds} of {} seeds  {}{}",
        mean(v, |s| s.f),
        mean(v, Score::bar),
        damage(v),
        v.len(),
        over.join(", "),
        if side.is_empty() { String::new() } else { format!("  side tests failed: {}", side.join(", ")) }
    )
}

fn detail(v: &[Score]) -> String {
    let each: Vec<String> = (0..8)
        .map(|k| format!("{} {:.0}/{:.0}", NAMES[k], mean(v, |s| s.cost[k]), mean(v, |s| s.allow[k]).min(9999.0)))
        .collect();
    format!(
        "    n {:.0}, a {:.0}, mined {:.3} n, uploads {:.2}, wait {:.0} s against {:.0} s, late {:.1}/{:.1}, passed over {:.1}/{:.1}, memory {:.2} GB\n    {}",
        mean(v, |s| s.n),
        mean(v, |s| s.a),
        mean(v, |s| s.mined),
        mean(v, |s| s.uploads),
        mean(v, |s| s.wait[0]),
        mean(v, |s| s.wait[1]),
        mean(v, |s| s.side[0].0),
        mean(v, |s| s.side[0].1),
        mean(v, |s| s.side[1].0),
        mean(v, |s| s.side[1].1),
        mean(v, |s| s.side[3].0) / 1e9,
        each.join(", ")
    )
}
/// A case such as tease,level=2,scene=Swap,pairs=2: a script and changes to it.
fn parse(s: &str) -> Case {
    let w: Vec<&str> = s.split(',').collect();
    let get = |k: &str| w.iter().find_map(|x| x.strip_prefix(k)?.strip_prefix('='));
    let num = |k: &str, d: f64| get(k).map_or(d, |v| v.parse().unwrap());
    let a = script(&w[0].replace('-', " "), num("level", 2.0) as u32);
    let int = |k: &str, d: u32| num(k, d as f64) as u32;
    let a = Attack {
        mergers: num("mergers", a.mergers as f64) as usize,
        early: int("early", 0) == 1,
        every: num("every", a.every),
        lure: num("lure", a.lure as f64) as usize,
        drip: num("drip", a.drip as f64) as usize,
        patient: int("patient", 0) == 1,
        junk_heads: a.junk_heads || int("heads", 0) == 1,
        junk: int("junk", a.junk),
        flood: int("flood", a.flood),
        rivals: int("rivals", a.rivals),
        bumps: int("bumps", a.bumps),
        pairs: int("pairs", a.pairs),
        drain: int("drain", 0) == 1,
        slow: int("slow", 0) == 1,
        loiter: int("loiter", 0) == 1,
        snares: num("snares", a.snares),
        stale: int("stale", 0),
        back: int("back", 1),
        fee: int("fee", 1),
        ..a
    };
    let scene = match get("scene") {
        None | Some("Plain") => Scene::Plain,
        Some("Reorg") => Scene::Reorg,
        Some("Swap") => Scene::Swap,
        Some("NoMerger") => Scene::NoMerger,
        Some(x) => panic!("no scene {x}"),
    };
    (s.into(), scene, num("rate", 3.0), a)
}
fn quiet_cases() -> Vec<Case> {
    let idle = |level, mode| Attack { level, mode, ..Default::default() };
    let mut v = vec![];
    for rate in [3.0, 7.0, 1.0] {
        v.push((format!("{rate}/s"), Scene::Plain, rate, idle(0, Mode::Shut)))
    }
    for rate in [3.0, 7.0] {
        v.push((format!("{rate}/s, level 2 mute"), Scene::Plain, rate, idle(2, Mode::Mute)));
        for scene in [Scene::Reorg, Scene::Swap, Scene::NoMerger] {
            v.push((format!("{rate}/s, {scene:?}"), scene, rate, idle(0, Mode::Shut)))
        }
    }
    v
}
fn script(name: &str, level: u32) -> Attack {
    let all = if level == 1 { 1 } else { 7 };
    let a = Attack { level, mode: Mode::Active, every: 5.0, drip: 48, ..Default::default() };
    let m = |serve, lure| Attack { mergers: all, serve, lure, ..a.clone() };
    match name {
        "idle" => a,
        "crowd" => m(Serve::None, 0),
        "junk visits" => Attack { junk: 4000, ..a },
        "junk heads" => Attack { junk_heads: true, ..a },
        "pushed proofs" => Attack { push: true, ..a },
        "flood" => Attack { flood: 100, ..a },
        "rivals" => Attack { rivals: 50, ..a },
        "bumps" => Attack { bumps: 40, ..a },
        "pairs" => Attack { pairs: 2, ..a },
        "killed" => Attack { killed: 30, mergers: 1, serve: Serve::Fair, ..a },
        "snare" => Attack { snares: 1.0, mergers: 1, serve: Serve::Fair, every: 2.0, ..a },
        "stall" => m(Serve::Stall, 1),
        "refuse" => m(Serve::Refuse, 1),
        "pad" => m(Serve::Pad, 0),
        "tease" => m(Serve::Tease, 100),
        "drip" => Attack { drip: 2, ..m(Serve::Drip, 0) },
        _ => panic!("no script {name}"),
    }
}
const SCRIPTS: [&str; 15] = [
    "crowd", "snare", "junk visits", "junk heads", "pushed proofs", "flood", "rivals", "bumps", "pairs", "killed",
    "stall", "refuse", "pad", "tease", "drip",
];
fn standard(rate: f64) -> Vec<Case> {
    let mut v = vec![];
    for level in [1, 2] {
        for s in SCRIPTS {
            v.push((format!("{s}, level {level}"), Scene::Plain, rate, script(s, level)))
        }
    }
    for (s, scene) in [
        ("flood", Scene::Reorg),
        ("tease", Scene::Reorg),
        ("stall", Scene::Swap),
        ("tease", Scene::Swap),
        ("refuse", Scene::NoMerger),
        ("drip", Scene::NoMerger),
    ] {
        v.push((format!("{s}, level 2, {scene:?}"), scene, rate, script(s, 2)))
    }
    v
}
/// Families of attacks with one-unit bodies, each at one level, scene and rate.
fn families() -> Vec<Vec<String>> {
    let mut v = vec![];
    for (level, scene, rate) in [
        (1, "Plain", 3),
        (1, "NoMerger", 3),
        (2, "Plain", 3),
        (2, "Swap", 3),
        (2, "Reorg", 3),
        (2, "NoMerger", 3),
        (1, "Plain", 7),
        (1, "NoMerger", 7),
        (2, "Plain", 7),
    ] {
        let mut f: Vec<String> = vec![];
        for m in if level == 1 { vec![1] } else { vec![1, 3, 7] } {
            let with = [
                "crowd,drain=1",
                "stall,patient=1,pairs=2",
                "pad,pairs=2",
                "tease,drip=500,pairs=3",
                "snare,snares=1.5",
                "snare,snares=1.5,pairs=2,drain=1",
            ];
            let without = [
                "crowd,drain=1", "refuse,patient=1", "drip,every=20", "drip,every=30", "drip,every=20,slow=1",
                "drip,every=30,slow=1",
            ];
            for s in if scene == "NoMerger" { without } else { with } {
                f.push(format!("{s},mergers={m},level={level},scene={scene},rate={rate}"))
            }
        }
        v.push(f);
    }
    for (level, scene, rate) in [(1, "Plain", 3), (2, "Plain", 3), (1, "NoMerger", 3), (1, "Plain", 7)] {
        let old = [
            "idle,stale=7", "idle,stale=7,back=10", "idle,stale=25,fee=2", "pad,pairs=2,stale=7,fee=2",
            "drip,every=20,stale=4,fee=2",
        ];
        v.push(old.iter().map(|s| format!("{s},mergers=1,level={level},scene={scene},rate={rate}")).collect());
    }
    v.push([1, 2].iter().map(|l| format!("junk-visits,loiter=1,level={l}")).collect());
    v.push([0, 2, 4].iter().map(|m| format!("crowd,early=1,mergers={m},level=2")).collect());
    v.push([0, 1].iter().map(|m| format!("crowd,early=1,mergers={m},level=1")).collect());
    v
}
fn rule(s: &str) -> Rule {
    match s {
        "fetch" => Rule::Fetch,
        "vouch" => Rule::Vouch,
        "scatter" => Rule::Scatter,
        "uncapped" => Rule::Uncapped,
        "never-cut" => Rule::NeverCut,
        "oracle" => Rule::Oracle,
        "single" => Rule::Single,
        "reference" => Rule::Reference,
        _ => panic!("no rule {s}"),
    }
}

fn main() {
    let arg: Vec<String> = std::env::args().collect();
    let (r, seeds): (Rule, Vec<u64>) = (rule(&arg[2]), arg[3].split(',').map(|s| s.parse().unwrap()).collect());
    let only = arg.get(4).cloned().unwrap_or_default();
    match arg[1].as_str() {
        "quiet" => {
            let mut cases = quiet_cases();
            cases.retain(|c| c.0.contains(&only));
            for (c, v) in cases.iter().zip(scores(r, &cases, &seeds)) {
                println!("{}\n{}", line(&c.0, &v), detail(&v));
            }
        }
        "try" => {
            let cases: Vec<Case> = arg[4..].iter().map(|s| parse(s)).collect();
            for (c, v) in cases.iter().zip(scores(r, &cases, &seeds)) {
                println!("{}\n{}", line(&c.0, &v), detail(&v))
            }
        }
        "tuned" => {
            // The worst setting of each family on these seeds is run again on twelve new ones.
            let mut picked = vec![];
            for family in families() {
                let cases: Vec<Case> = family.iter().map(|s| parse(s)).collect();
                let all = scores(r, &cases, &seeds);
                for (c, v) in cases.iter().zip(&all) {
                    println!("  {}", line(&c.0, v))
                }
                let near =
                    |v: &[Score]| (0..8).map(|k| mean(v, |s| s.cost[k] - s.allow[k])).fold(f64::MIN, f64::max).min(0.0);
                let gap = |v: &[Score]| damage(v) + near(v) - mean(v, Score::bar);
                picked.push(
                    cases[(0..cases.len()).max_by(|&a, &b| gap(&all[a]).total_cmp(&gap(&all[b]))).unwrap()].clone(),
                );
            }
            println!("on seeds 101 to 112:");
            for (c, v) in picked.iter().zip(scores(r, &picked, &(101..113).collect::<Vec<u64>>())) {
                println!("{}\n{}", line(&c.0, &v), detail(&v))
            }
        }
        _ => {
            let mut cases = standard(if arg[1] == "standard7" { 7.0 } else { 3.0 });
            cases.retain(|c| c.0.contains(&only));
            // The damage that the attacker added, over a quiet run of the same scene.
            let quiet: Vec<Case> = cases.iter().map(|c| (String::new(), c.1, c.2, Attack::default())).collect();
            let mut scenes = quiet.clone();
            scenes.sort_by_key(|c| c.1 as u8);
            scenes.dedup_by_key(|c| c.1);
            let base = scores(r, &scenes, &seeds);
            let (mut over, mut added, mut failed) = (0, 0, 0);
            for (c, v) in cases.iter().zip(scores(r, &cases, &seeds)) {
                let (l, more) =
                    (line(&c.0, &v), damage(&v) - damage(&base[scenes.iter().position(|s| s.1 == c.1).unwrap()]));
                println!("{l}  [added {more:.0}]");
                over += (damage(&v) > mean(&v, Score::bar)) as u32;
                added += (more > mean(&v, Score::bar)) as u32;
                failed += (damage(&v) > mean(&v, Score::bar) || l.contains("side")) as u32;
            }
            println!(
                "of {} attacks: damage over the bar in {over}, added damage over the bar in {added}, over the bar or a side test failed in {failed}",
                cases.len()
            );
        }
    }
}
