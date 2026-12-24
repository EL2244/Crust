//! A step runs a relation on the roots of its children and gives one root.
use crate::circuit::*;
use std::{any::Any, sync::Arc};

pub type Wit = dyn Any + Sync;
/// (circuit, roots of the children, witness) -> root. Set-up passes &().
pub type App = Arc<dyn Fn(&mut Cx, &[Dv], &Wit) -> Dv + Send + Sync>;
pub fn mk<W: Default + 'static>(f: impl Fn(&mut Cx, &[Dv], &W) -> Dv + Send + Sync + 'static) -> App {
    Arc::new(move |c, k, w| {
        let w: &dyn Any = w;
        match w.downcast_ref::<W>() {
            Some(w) => f(c, k, w),
            None => {
                assert!(w.is::<()>(), "witness type");
                f(c, k, &W::default())
            }
        }
    })
}
/// Passes on the root of the only child.
pub fn id_app() -> App {
    mk(|_, k, _: &()| k[0].clone())
}
/// One circuit.
#[derive(Clone)]
pub struct Spec {
    pub name: &'static str,
    /// Ids below 16 can be children.
    pub id: u64,
    pub shape: Shape,
    /// For each slot, the names of the circuits that it accepts, all of one shape.
    pub slots: Vec<Vec<&'static str>>,
    /// The first copied block and the number of copies, for circuits with many equal slots.
    pub par: Option<(usize, usize)>,
    pub app: App,
}
#[derive(Clone)]
pub struct Cfg {
    pub specs: Vec<Spec>,
}
impl Cfg {
    pub fn get(&self, n: &str) -> &Spec {
        self.specs.iter().find(|s| s.name == n).expect("circuit name")
    }
}
