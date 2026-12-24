//! Emulation of a slower network between processes on one machine.
//!
//! Each party has one uplink, shared by all its channels, that carries records in the order they
//! are sent. The sender stamps each record with the time its last bit would arrive, and the
//! receiver sleeps until then before decrypting it. There is no loss, jitter, congestion control or
//! packet header in this model, and no limit on a party's downlink.

use crate::sys;
use std::fmt;
use std::num::NonZeroU64;
use std::str::FromStr;
use std::sync::Mutex;
use std::time::Duration;
use tf_net::meter::machine_time;

/// The network to emulate. As text: `loopback`, `lan`, `wan`, or for instance `100mbit-80ms`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    /// Each party's total sending rate, if it is limited.
    pub bits_per_second: Option<NonZeroU64>,
    /// The round-trip time between any two parties.
    pub round_trip: Duration,
}

impl Profile {
    /// No emulation. This is the only profile that works between different machines.
    pub const LOOPBACK: Self = Self::new(0, Duration::ZERO);
    /// 10 Gbit/s and a round trip of 0.2 ms.
    pub const LAN: Self = Self::new(10_000_000_000, Duration::from_micros(200));
    /// 1 Gbit/s and a round trip of 50 ms.
    pub const WAN: Self = Self::new(1_000_000_000, Duration::from_millis(50));

    const NAMES: [(&str, Self); 3] = [("loopback", Self::LOOPBACK), ("lan", Self::LAN), ("wan", Self::WAN)];

    /// A rate of zero means no limit.
    pub const fn new(bits_per_second: u64, round_trip: Duration) -> Self {
        Self { bits_per_second: NonZeroU64::new(bits_per_second), round_trip }
    }

    /// The time for which `bytes` occupy an uplink.
    pub fn transmission_time(&self, bytes: usize) -> Duration {
        let seconds = self.bits_per_second.map_or(0.0, |rate| 8.0 * bytes as f64 / rate.get() as f64);
        Duration::from_secs_f64(seconds)
    }
}

impl FromStr for Profile {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let named = Self::NAMES.iter().find(|(name, _)| *name == text).map(|&(_, profile)| profile);
        let custom = || {
            let (megabits, milliseconds) = text.strip_suffix("ms")?.split_once("mbit-")?;
            let number = |text: &str| text.parse().ok().filter(|value| (0.0..1e7).contains(value));
            let millionths = |value: f64| (value * 1e6).round() as u64;
            Some(Self::new(
                millionths(number(megabits)?),
                Duration::from_nanos(millionths(number(milliseconds)?)),
            ))
        };
        named.or_else(custom).ok_or("expected loopback, lan, wan, or a rate and round trip like 100mbit-80ms")
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some((name, _)) = Self::NAMES.iter().find(|(_, profile)| profile == self) {
            return f.write_str(name);
        }
        let megabits = self.bits_per_second.map_or(0, NonZeroU64::get) as f64 / 1e6;
        write!(f, "{megabits}mbit-{}ms", self.round_trip.as_nanos() as f64 / 1e6)
    }
}

/// The length of a record's arrival time, which is not counted as traffic.
pub(crate) const STAMP: usize = 8;

/// One party's emulated network interface.
pub(crate) struct Uplink {
    profile: Profile,
    busy_until: Mutex<Duration>,
}

impl Uplink {
    pub(crate) fn new(profile: Profile) -> Self {
        sys::request_precise_sleeps();
        Self { profile, busy_until: Mutex::new(Duration::ZERO) }
    }

    /// Queues `bytes` behind whatever is still being transmitted, and returns their arrival time.
    pub(crate) fn transmit(&self, bytes: usize) -> [u8; STAMP] {
        let mut busy_until = self.busy_until.lock().expect("no holder panics");
        *busy_until = machine_time().max(*busy_until) + self.profile.transmission_time(bytes);
        ((*busy_until + self.profile.round_trip / 2).as_nanos() as u64).to_le_bytes()
    }
}

/// Sleeps until the arrival time `stamp`, but no longer than `limit`.
pub(crate) fn await_arrival(stamp: [u8; STAMP], limit: Duration) {
    let arrival = Duration::from_nanos(u64::from_le_bytes(stamp));
    std::thread::sleep(arrival.saturating_sub(machine_time()).min(limit));
}
