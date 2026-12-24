//! The context of one validator: a runtime's own tasks, timers and metrics, with the run's cores,
//! connections and store.
use crate::{
    cpu::Cores,
    fabric::{Fabric, Listener, Sink, Stream},
    store::{Blob, Store},
};
use commonware_runtime::{
    BlobVersion, Clock, Error, Handle, Metrics, Name, Network, Resolver, Spawner, Storage, Supervisor,
    deterministic,
    signal::Signal,
    telemetry::metrics::{Metric, Registered},
    tokio,
};
use futures::future::Either;
use rand::{TryCryptoRng, TryRng};
use std::{
    convert::Infallible,
    future::Future,
    net::{IpAddr, SocketAddr},
    ops::RangeInclusive,
    sync::Arc,
    time::{Duration, SystemTime},
};

/// What a validator keeps across restarts.
#[derive(Clone)]
pub struct Host {
    /// Its number in the run.
    pub index: usize,
    /// The clock and the connections.
    pub fabric: Arc<Fabric>,
    /// Its cores.
    pub cores: Arc<Cores>,
    /// Its store.
    pub store: Arc<Store>,
}

/// The runtime under a context.
pub enum Runtime {
    /// The deterministic runtime, with its simulated clock.
    Simulated(deterministic::Context),
    /// The tokio runtime, with the real clock.
    Real(tokio::Context),
}

/// Makes one call on the runtime, whichever it is. The second form wraps the result in the given names.
macro_rules! on {
    ($runtime:expr, $inner:ident => $call:expr) => {
        match $runtime {
            Runtime::Simulated($inner) => $call,
            Runtime::Real($inner) => $call,
        }
    };
    ($runtime:expr, $inner:ident => $call:expr, $simulated:path, $real:path) => {
        match $runtime {
            Runtime::Simulated($inner) => $simulated($call),
            Runtime::Real($inner) => $real($call),
        }
    };
}

/// A runtime's context on a simulated host.
pub struct Context {
    inner: Runtime,
    host: Host,
    engine: bool,
}

impl Context {
    /// Puts a context on a host.
    pub fn new(inner: Runtime, host: Host) -> Self {
        Self { inner, host, engine: false }
    }

    /// Marks the tasks under this context as those of the consensus engine.
    pub fn engine(self) -> Self {
        Self { engine: true, ..self }
    }

    /// The host.
    pub fn host(&self) -> &Host {
        &self.host
    }
}

impl Supervisor for Context {
    fn name(&self) -> Name {
        on!(&self.inner, inner => inner.name())
    }

    fn child(&self, label: &'static str) -> Self {
        let inner = on!(&self.inner, inner => inner.child(label), Runtime::Simulated, Runtime::Real);
        Self { inner, host: self.host.clone(), engine: self.engine }
    }

    fn with_attribute(self, key: &'static str, value: impl std::fmt::Display) -> Self {
        let inner =
            on!(self.inner, inner => inner.with_attribute(key, value), Runtime::Simulated, Runtime::Real);
        Self { inner, ..self }
    }
}

impl Spawner for Context {
    fn shared(self, blocking: bool) -> Self {
        Self {
            inner: on!(self.inner, inner => inner.shared(blocking), Runtime::Simulated, Runtime::Real),
            ..self
        }
    }

    fn dedicated(self) -> Self {
        Self { inner: on!(self.inner, inner => inner.dedicated(), Runtime::Simulated, Runtime::Real), ..self }
    }

    fn spawn<F, Fut, T>(self, f: F) -> Handle<T>
    where
        F: FnOnce(Self) -> Fut + Send + 'static,
        Fut: Future<Output = T> + Send + 'static,
        T: Send + 'static,
    {
        let Self { inner, host, engine } = self;
        let task = move |inner| host.cores.clone().task(f(Self { inner, host, engine }), engine);
        match inner {
            Runtime::Simulated(inner) => inner.spawn(move |inner| task(Runtime::Simulated(inner))),
            Runtime::Real(inner) => inner.spawn(move |inner| task(Runtime::Real(inner))),
        }
    }

    async fn stop(self, value: i32, timeout: Option<Duration>) -> Result<(), Error> {
        on!(self.inner, inner => inner.stop(value, timeout).await)
    }

    fn stopped(&self) -> Signal {
        on!(&self.inner, inner => inner.stopped())
    }
}

impl Clock for Context {
    fn current(&self) -> SystemTime {
        on!(&self.inner, inner => inner.current())
    }

    fn sleep(&self, duration: Duration) -> impl Future<Output = ()> + Send + 'static + use<> {
        on!(&self.inner, inner => inner.sleep(duration), Either::Left, Either::Right)
    }

    fn sleep_until(&self, deadline: SystemTime) -> impl Future<Output = ()> + Send + 'static + use<> {
        on!(&self.inner, inner => inner.sleep_until(deadline), Either::Left, Either::Right)
    }
}

impl governor::clock::Clock for Context {
    type Instant = SystemTime;

    fn now(&self) -> SystemTime {
        self.current()
    }
}

impl governor::clock::ReasonablyRealtime for Context {}

impl Metrics for Context {
    fn register<N: Into<String>, H: Into<String>, M: Metric>(
        &self,
        name: N,
        help: H,
        metric: M,
    ) -> Registered<M> {
        on!(&self.inner, inner => inner.register(name, help, metric))
    }

    fn encode(&self) -> String {
        on!(&self.inner, inner => inner.encode())
    }
}

impl TryRng for Context {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        on!(&mut self.inner, inner => inner.try_next_u32())
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        on!(&mut self.inner, inner => inner.try_next_u64())
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Infallible> {
        on!(&mut self.inner, inner => inner.try_fill_bytes(bytes))
    }
}

impl TryCryptoRng for Context {}

impl Network for Context {
    type Listener = Listener;

    async fn bind(&self, socket: SocketAddr) -> Result<Listener, Error> {
        Ok(self.host.fabric.bind(self.host.index, socket))
    }

    async fn dial(&self, socket: SocketAddr) -> Result<(Sink, Stream), Error> {
        self.host.fabric.dial(self.host.index, socket).await
    }
}

impl Resolver for Context {
    async fn resolve(&self, host: &str) -> Result<Vec<IpAddr>, Error> {
        Err(Error::ResolveFailed(host.into()))
    }
}

impl Storage for Context {
    type Blob = Blob;

    async fn open_versioned(
        &self,
        partition: &str,
        name: &[u8],
        versions: RangeInclusive<BlobVersion>,
    ) -> Result<(Blob, u64, BlobVersion), Error> {
        self.host.store.open(partition, name, versions)
    }

    async fn remove(&self, partition: &str, name: Option<&[u8]>) -> Result<(), Error> {
        self.host.store.remove(partition, name)
    }

    async fn scan(&self, partition: &str) -> Result<Vec<Vec<u8>>, Error> {
        self.host.store.scan(partition)
    }
}
