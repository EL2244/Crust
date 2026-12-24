//! The roles of a batch.
use nunatak::Roles;

#[test]
fn roles_are_0_1_and_2_in_some_order() {
    for (dealer, first, second) in (0..125).map(|n| (n / 25, n / 5 % 5, n % 5)) {
        let mut sorted = [dealer, first, second];
        sorted.sort();
        let (roles, due) = (Roles { dealer, first, second }, sorted == [0, 1, 2]);
        assert_eq!(roles.valid(), due, "{roles:?}");
        assert_eq!(Roles::new(dealer, first, second), due.then_some(roles));
    }
}
