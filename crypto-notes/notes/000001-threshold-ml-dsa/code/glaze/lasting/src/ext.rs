//! The one call whose result is not a function of its arguments.
use std::sync::Arc;

/// What tells one load from all others. Sessions and writes keep it, and no other load takes it while they do.
pub(crate) struct Load(Arc<()>);

impl Load {
    /// A name that no living value holds.
    pub(crate) fn fresh() -> Load {
        Load(Arc::new(()))
    }

    /// The same name.
    pub(crate) fn copy(&self) -> Load {
        Load(self.0.clone())
    }

    /// Whether both are one name.
    pub(crate) fn same(&self, other: &Load) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
