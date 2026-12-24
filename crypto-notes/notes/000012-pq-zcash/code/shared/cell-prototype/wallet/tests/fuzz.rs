use wallet::adversary::campaign;
#[test] fn clean() { assert_eq!(campaign(&[], 0, if cfg!(feature = "crates") { 2 } else { 40 }, 110).0, None); }
/// every "killed" line of mutants.out fails an invariant at its seed once the check is deleted
#[cfg(not(feature = "crates"))] #[test] fn mutants_die() { std::panic::set_hook(Box::new(|_| {})); let l: Vec<&str> = include_str!("../mutants.out").lines().filter_map(|l| l.strip_prefix("killed ")).collect();
  wallet::prim::par(l.len(), |i| { let (r, s) = l[i].split_once(" @").unwrap(); let s: u64 = s.split(':').next().unwrap().parse().unwrap(); let f = if l[i].ends_with("order is fixed") { 0 } else { s }; assert!(campaign(&[r], f, s + 1 - f, 110).0.is_some(), "{r}"); }); }
