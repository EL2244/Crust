//! Public constants that are formed at their first use.
use std::collections::HashMap;
use std::hash::Hash;
use std::sync::{Arc, Mutex, PoisonError};

pub struct Cache<K, V>(Mutex<HashMap<K, Arc<V>>>);

impl<K, V> Default for Cache<K, V> {
    fn default() -> Self {
        Self(Mutex::default())
    }
}

impl<K: Hash + Eq, V> Cache<K, V> {
    /// The value under this name. The lock is free while a value is formed, since forming can start tasks
    /// that ask the same cache. Two threads may then form one value, and the first to finish is kept.
    pub fn get(&self, name: K, form: impl FnOnce() -> V) -> Arc<V> {
        let values = || self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let known = values().get(&name).cloned();
        known.unwrap_or_else(|| {
            let value = Arc::new(form());
            values().entry(name).or_insert(value).clone()
        })
    }
}
