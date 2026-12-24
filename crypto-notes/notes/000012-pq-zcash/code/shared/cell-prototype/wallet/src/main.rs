//! wallet worlds N [from] | mutants N [prefix or a+b ..] | one SEED [check ..] | custody N (none or a+b) .. | games N [a+b ..] | aimed (a or a+b) .. | cases N [check ..] | walks N [check ..]
//! Named checks on the command line are deleted for the run; variant.skip makes the retry model skip the ties of named entries past their deadline.
use wallet::{adversary::campaign, prim::*};
fn main() { let a: Vec<String> = std::env::args().collect(); #[cfg(not(feature = "crates"))] if a[1] == "aimed" { return wallet::aimed::cli(&a[2..]) }
  let n: u64 = a[2].parse().unwrap(); let (steps, r) = (110, &a[3..]); match &a[1][..] {
  "worlds" => { let f: u64 = r.first().map_or(0, |x| x.parse().unwrap()); let (mut t, mut bad) = (std::collections::BTreeMap::new(), 0); for x in par(n.div_ceil(10) as usize, |i| campaign(&[], f + 10 * i as u64, (n - 10 * i as u64).min(10), steps)) { if let Some(e) = x.0 { println!("FAIL {e:?}"); bad += 1; } for (k, v) in x.1 { *t.entry(k).or_insert(0) += v; } }
    println!("{n} worlds, {bad} violations"); for (k, v) in t { println!("{k} {v}"); } #[cfg(feature = "crates")] println!("cell: accepted, refused witnesses; cells replayed; verdicts; signatures; pool calls {:?}", wallet::crates::N); }
  "mutants" => { std::panic::set_hook(Box::new(|_| {})); SEEN.set(Some(Default::default())); campaign(&[], 0, 6, steps); let mut l: Vec<String> = SEEN.take().unwrap().into_iter().map(|s| s.to_string()).collect(); if !r.is_empty() { l.retain(|x| r.iter().any(|p| x.starts_with(p))); l.extend(r.iter().filter(|x| x.contains('+')).cloned()); }
    let o = par(l.len(), |i| campaign(&l[i].split('+').collect::<Vec<_>>(), 0, n, steps).0); println!("{} of {} mutants killed within {n} worlds", o.iter().flatten().count(), l.len());
    for (x, o) in l.iter().zip(o) { match o { Some((s, e)) => println!("killed {x} @{s}: {e}"), None => println!("SURVIVED {x}") } } }
  "one" => println!("{:?}", campaign(&r.iter().map(|s| &s[..]).collect::<Vec<_>>(), n, 1, steps)),
  "custody" => { std::panic::set_hook(Box::new(|_| {})); for (x, o) in r.iter().zip(par(r.len(), |i| std::panic::catch_unwind(|| wallet::enrol::custody(&r[i].split('+').collect::<Vec<_>>(), n as usize)).ok())) { match o { Some(o) => if x == "none" { println!("{x} {o:?}") } else { println!("{x} {:?}", o.0) }, _ => println!("{x} panic") } } }
  "games" => wallet::left_right::cli(n, r),
  "cases" => { println!("per cent of trials; no log | log; deleted {r:?}"); wallet::retry::table(n, r, &[false, true]) }
  "walks" => for (i, t) in wallet::retry::walks(n, r).iter().enumerate() { println!("deleted {r:?}, lost entries {}: {}", i == 1, t.iter().map(|x| format!("{} {}", x.0, x.1)).collect::<Vec<_>>().join(", ")); },
  _ => panic!("command") } }
