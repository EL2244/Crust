//! Compares the channels with the emulation's model, and shows what they cost in CPU time.
//!
//! Three parties pass messages around a ring, as replicated MPC does, and compute nothing.

use std::time::{Duration, Instant};
use tf_net::meter::process_cpu_time;
use tf_net::{Net, Result};
use tf_tcp::Profile;

#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

const PARTIES: usize = 3;

/// The elapsed time, and the CPU time per party, of one round.
fn ring(mut net: Net, length: usize, rounds: u32) -> Result<(Duration, Duration)> {
    let mut message = vec![1; length];
    net.exchange(&[])?;
    let (start, cpu) = (Instant::now(), process_cpu_time());
    for _ in 0..rounds {
        net.send((net.me() + 1) % PARTIES, &message)?;
        net.recv_into((net.me() + PARTIES - 1) % PARTIES, &mut message)?;
    }
    Ok((start.elapsed() / rounds, (process_cpu_time() - cpu) / rounds / PARTIES as u32))
}

fn measure(profile: Profile, length: usize, rounds: u32) -> Result<(Duration, Duration)> {
    let party = |(listener, config)| {
        std::thread::spawn(move || {
            ring(tf_tcp::connect(&listener, &tf_tcp::Config { profile, ..config })?, length, rounds)
        })
    };
    let threads: Vec<_> = tf_tcp::local_mesh(PARTIES)?.into_iter().map(party).collect();
    threads.into_iter().try_fold(Default::default(), |slowest, thread| {
        Ok(thread.join().expect("a party panicked")?.max(slowest))
    })
}

fn main() -> Result<()> {
    println!("| network | message (B) | model (µs) | measured (µs) | CPU per party (µs) |");
    println!("| --- | ---: | ---: | ---: | ---: |");
    for profile in [Profile::LOOPBACK, Profile::LAN, Profile::WAN] {
        for length in [64, 16 << 10, 256 << 10, 4 << 20, 32 << 20] {
            let model = profile.round_trip / 2 + profile.transmission_time(length);
            let expected = model.as_secs_f64() + 1e-4 + 1e-9 * length as f64;
            let (wall, cpu) = measure(profile, length, ((0.4 / expected) as u32).max(4))?;
            println!(
                "| {profile} | {length} | {} | {} | {} |",
                model.as_micros(),
                wall.as_micros(),
                cpu.as_micros()
            );
        }
    }
    Ok(())
}
