mod attack; use attack::*;
#[test] fn ideal() { suite(&|p| Box::new(Ideal::new(p))) }
/// ROWS, SHAPE choose the rows (default ap)
#[test] fn real() { let (r, s) = rows_env(); suite(&|p| Box::new(Leaves::new(p, &r, &s))) }
/// every named check of the crate has an attack
#[test] fn coverage() { let l: Vec<Atk> = cells::list().into_iter().chain(chain::list()).chain(relay::list()).collect(); for a in &l { let _ = run(&|p| Box::new(Ideal::new(p)), a, &a.del); }
    let s = seen(); println!("{} checks", s.len()); assert_eq!(s.into_iter().filter(|n| !l.iter().any(|a| a.del.contains(n))).collect::<Vec<_>>(), [""; 0]); }
