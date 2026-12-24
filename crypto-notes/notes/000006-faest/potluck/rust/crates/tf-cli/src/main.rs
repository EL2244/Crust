//! Threshold FAEST from the command line.

use std::process::ExitCode;
use tf_cli::{Result, commands, lifecycle, options::Options, service};
use tf_core::alloc::WipingAllocator;

#[global_allocator]
static ALLOCATOR: WipingAllocator = WipingAllocator;

fn run() -> Result<()> {
    let mut arguments = std::env::args().skip(1);
    let command = match arguments.next().as_deref() {
        Some("channel-key") => commands::channel_key,
        Some("keygen") => commands::keygen,
        Some("import") => commands::import,
        Some("split") => lifecycle::split,
        Some("reshare") => lifecycle::reshare,
        Some("confirm") => lifecycle::confirm,
        Some("presign") => commands::presign,
        Some("list") => commands::list,
        Some("discard") => commands::discard,
        Some("sign") => commands::sign,
        Some("sign-v3") => commands::sign_v3,
        Some("serve") => service::party::serve,
        Some("coordinate") => service::coordinator::coordinate,
        Some("verify") => commands::verify,
        Some("single-keygen") => commands::single_keygen,
        Some("single-sign") => commands::single_sign,
        Some("help" | "--help") => {
            print!("{}", include_str!("usage.txt"));
            return Ok(());
        }
        _ => return Err("expected a command; see 'tfaest help'".into()),
    };
    command(Options::from_arguments(arguments)?)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("tfaest: {error}");
            ExitCode::FAILURE
        }
    }
}
