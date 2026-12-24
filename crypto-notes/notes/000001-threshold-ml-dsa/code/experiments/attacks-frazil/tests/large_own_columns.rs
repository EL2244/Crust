//! The engine for large groups: the holders whose messages read their own key of a batch. A change of the 32 bytes at the
//! start moves a message exactly where a frame takes a column of its dealer.
use harness::seed::Seeds;
use large_engine::base::Ring;
use large_engine::keys::{self, Keys, Request, Salt};
use large_engine::points::Terms;
use large_engine::program::{Form, Program, Shape};
use large_engine::relay::Relay;
use large_engine::run::Run;

/// The messages of two rounds, on a gate and a lift that all members deal. One holder may take other bytes.
fn two(n: usize, f: usize, members: &[usize], slots: usize, other: Option<usize>) -> Vec<Vec<u8>> {
    let t = Terms::most(n, f).among(members, slots);
    let mut p = Program::new(&t);
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 8 * (t.n - f)));
    p.keep(Form { products: vec![(a, b)], ..Form::default() });
    p.lift(Ring::Wide, 64, None, 8 * (t.n - f));
    let (plan, bytes) = (p.finish().unwrap(), Seeds::Fixed("own"));
    let all = keys::deal(&Terms::most(n, f), &[5; 64]);
    let keys: Vec<Keys> = members.iter().map(|&j| all[j].among(&t).unwrap()).collect();
    let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[1; 64], &bytes.get("salt", k.me(), 0))).collect();
    let request = Request {
        kid: [1; 64],
        setup: keys[0].name(),
        body: vec![],
        salts: salts.iter().map(Salt::bytes).collect(),
    };
    let start = |(k, salt): (&Keys, Salt)| {
        let fresh = bytes.get("own", k.me(), (other == Some(k.me())) as u64);
        Run::start(k, plan.clone(), &request, salt, (vec![], vec![]), &fresh).unwrap()
    };
    let (mut runs, dealt): (Vec<_>, Vec<_>) = keys.iter().zip(salts).map(start).unzip();
    let first = Relay::new(plan.clone(), &request).unwrap().round(&dealt).unwrap();
    let sent: Vec<_> =
        (0..members.len()).map(|j| runs[j].step(&keys[j], &first[j], &[8; 32]).unwrap().unwrap()).collect();
    [dealt, sent].concat()
}

#[test]
fn own_columns() {
    for (n, f, k, want) in
        [(7, 2, 2, vec![1, 5, 6]), (13, 4, 3, vec![0]), (25, 8, 5, vec![]), (50, 16, 9, vec![])]
    {
        let all: Vec<_> = (0..n).collect();
        let base = two(n, f, &all, k, None);
        assert_eq!((0..n).filter(|&j| two(n, f, &all, k, Some(j)) != base).collect::<Vec<usize>>(), want);
    }
    let part: Vec<_> = (0..49).collect();
    assert!(two(50, 16, &part, 2, Some(0)) != two(50, 16, &part, 2, None));
}
