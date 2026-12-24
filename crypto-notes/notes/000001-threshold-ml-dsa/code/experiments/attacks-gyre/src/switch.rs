//! The switches of the copied source. Each thread has its own setting, and all are off at its start.
use std::cell::Cell;

include!(concat!(env!("OUT_DIR"), "/switches.rs"));

thread_local! {
    static SETTING: [Cell<usize>; SWITCHES] = const { [const { Cell::new(0) }; SWITCHES] };
}

impl Switch {
    /// Whether the switch is on. A play cannot ask, and meets a setting only through the copied code.
    pub(crate) fn on(self) -> bool {
        self.number() != 0
    }

    /// The number to which the switch is set, or 0.
    pub(crate) fn number(self) -> usize {
        SETTING.with(|setting| setting[self as usize].get())
    }

    /// Runs the call for each number below count on four threads, which take the setting of this one.
    pub(crate) fn spread<T: Send>(count: u64, call: impl Fn(u64) -> T + Sync) -> Vec<T> {
        let now = SETTING.with(|setting| setting.each_ref().map(Cell::get));
        let lane = |k: u64| {
            SETTING.with(|setting| setting.iter().zip(now).for_each(|(cell, number)| cell.set(number)));
            (count * k / 4..count * (k + 1) / 4).map(&call).collect::<Vec<_>>()
        };
        std::thread::scope(|scope| {
            let start =
                |k| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, move || lane(k));
            let lanes: Vec<_> = (0..4).map(|k| start(k).unwrap()).collect();
            lanes.into_iter().flat_map(|lane| lane.join().unwrap()).collect()
        })
    }

    pub(crate) fn set(self, number: usize) {
        SETTING.with(|setting| setting[self as usize].set(number));
    }
}
