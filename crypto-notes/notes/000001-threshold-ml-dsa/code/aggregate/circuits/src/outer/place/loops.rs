//! The tree of loops: the named loops of a recording, with consecutive iterations of equal allocations merged
//! into runs.
use super::super::context::Ev;
use super::*;
use std::hash::Hash;
use std::hash::Hasher;

/// A part of a loop's body: a gap of items allocated outside any inner loop (counts before and after), or a
/// run of iterations of one inner loop that allocate alike.
pub(super) enum Part {
    Gap(Cnt, Cnt),
    Run(&'static str, Vec<Body>),
}
/// The body of an iteration: its parts, and a digest of its shape that equal bodies share.
pub(super) struct Body {
    pub(super) parts: Vec<Part>,
    pub(super) sig: u64,
}
/// Appends a gap, merged with a gap that ends where it starts.
pub(super) fn push_gap(p: &mut Vec<Part>, a: Cnt, b: Cnt) {
    if a == b {
        return;
    }
    if let Some(Part::Gap(_, e)) = p.last_mut()
        && *e == a
    {
        *e = b;
        return;
    }
    p.push(Part::Gap(a, b))
}
/// A body with the digest of its shape.
pub(super) fn body(sh: &Shape, parts: Vec<Part>) -> Body {
    let mut h = crate::det::Mix::default();
    for p in &parts {
        match p {
            Part::Gap(a, b) => {
                1u8.hash(&mut h);
                for k in 0..6 {
                    (b[k] - a[k]).hash(&mut h)
                }
                sh.wsz[a[KW] as usize..b[KW] as usize].hash(&mut h);
            }
            Part::Run(_, its) => {
                2u8.hash(&mut h);
                its.len().hash(&mut h);
                its[0].sig.hash(&mut h)
            }
        }
    }
    Body { parts, sig: h.finish() }
}
/// The body of the whole recording, with the runs of each loop.
pub(super) fn tree(sh: &Shape) -> Body {
    struct Open {
        site: &'static str,
        its: Vec<Body>,
        cur: Option<(Vec<Part>, Cnt)>,
    }
    let mut root: (Vec<Part>, Cnt) = (Vec::new(), [0; 6]);
    let mut st: Vec<Open> = Vec::new();
    for ev in &sh.ev {
        match *ev {
            Ev::Enter(site, _) => st.push(Open { site, its: Vec::new(), cur: None }),
            Ev::Iter(_, m) => {
                let (m, top) = (cnt(&m), st.len() - 1);
                match st[top].cur.take() {
                    Some((mut parts, s)) => {
                        push_gap(&mut parts, s, m);
                        let b = body(sh, parts);
                        st[top].its.push(b)
                    }
                    None => {
                        let p = if top == 0 {
                            &mut root
                        } else {
                            st[top - 1].cur.as_mut().expect("a loop inside no iteration")
                        };
                        push_gap(&mut p.0, p.1, m);
                        p.1 = m
                    }
                }
                st[top].cur = Some((Vec::new(), m));
            }
            Ev::Leave(m) => {
                let (m, mut o) = (cnt(&m), st.pop().expect("Leave outside a loop"));
                let Some((mut parts, s)) = o.cur.take() else {
                    continue;
                };
                push_gap(&mut parts, s, m);
                o.its.push(body(sh, parts));
                let p = match st.last_mut() {
                    Some(x) => x.cur.as_mut().expect("a loop inside no iteration"),
                    None => &mut root,
                };
                let mut its = o.its.into_iter().peekable();
                while let Some(b) = its.next() {
                    let mut run = vec![b];
                    while its.peek().is_some_and(|x| x.sig == run[0].sig) {
                        run.push(its.next().unwrap())
                    }
                    if run[0].parts.is_empty() {
                        continue;
                    }
                    if run.len() >= 2 {
                        p.0.push(Part::Run(o.site, run))
                    } else {
                        for q in run.pop().unwrap().parts {
                            match q {
                                Part::Gap(a, b) => push_gap(&mut p.0, a, b),
                                r => p.0.push(r),
                            }
                        }
                    }
                }
                p.1 = m;
            }
        }
    }
    assert!(st.is_empty(), "unbalanced loops");
    let end = cnt(&sh.mark());
    push_gap(&mut root.0, root.1, end);
    body(sh, root.0)
}
/// A level: its names for the memo (by site and shape, and with its rank among levels of that
/// name), its count of iterations and the levels in its body.
pub(super) struct Lv {
    pub(super) name: u64,
    pub(super) uniq: u64,
    pub(super) n: u32,
    pub(super) children: Vec<usize>,
}
/// The levels of a body, depth first; returns the index of the first.
pub(super) fn levels(b: &Body, up: u64, n: u32, out: &mut Vec<Lv>) -> usize {
    let id = out.len();
    let mut h = crate::det::Mix::default();
    (up, out.iter().filter(|l| l.name == up).count()).hash(&mut h);
    out.push(Lv { name: up, uniq: h.finish(), n, children: Vec::new() });
    for p in &b.parts {
        if let Part::Run(s, its) = p {
            let mut h = crate::det::Mix::default();
            (s, own_sig(&its[0])).hash(&mut h);
            let k = levels(&its[0], h.finish(), its.len() as u32, out);
            out[id].children.push(k);
        }
    }
    id
}
/// The shape of a body without the counts of its inner loops.
pub(super) fn own_sig(b: &Body) -> Vec<[u32; 6]> {
    b.parts
        .iter()
        .map(|p| match p {
            Part::Gap(a, e) => core::array::from_fn(|k| e[k] - a[k]),
            Part::Run(..) => [NONE; 6],
        })
        .collect()
}

/// The site paths, and for every item the index of its path.
pub(super) fn sites(ev: &[Ev], end: Cnt) -> (Vec<String>, [Vec<u32>; 6]) {
    let (mut names, mut st, mut at) = (vec![String::new()], vec![0u32], [0u32; 6]);
    let mut ids: HashMap<(u32, &str), u32> = HashMap::default();
    let mut out: [Vec<u32>; 6] = core::array::from_fn(|k| vec![0; end[k] as usize]);
    let mut first = false;
    for ev in ev {
        let (m, top) = match *ev {
            Ev::Enter(s, _) => {
                let up = *st.last().unwrap();
                let id = *ids.entry((up, s)).or_insert_with(|| {
                    names.push(format!("{}/{s}", names[up as usize]));
                    names.len() as u32 - 1
                });
                st.push(id);
                first = true;
                continue;
            }
            Ev::Iter(_, m) => (m, st[st.len() - 1 - first as usize]),
            Ev::Leave(m) => {
                let t = st.pop().unwrap();
                (m, if first { *st.last().unwrap() } else { t })
            }
        };
        first = false;
        for (k, e) in cnt(&m).into_iter().enumerate() {
            for i in at[k]..e.min(end[k]) {
                out[k][i as usize] = top
            }
            at[k] = e
        }
    }
    (names, out)
}
