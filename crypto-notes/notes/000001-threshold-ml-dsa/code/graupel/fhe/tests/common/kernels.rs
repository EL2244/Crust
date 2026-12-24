//! Runs a test once on each kernel that the build and the processor have.
use std::process::Command;

/// A process chooses its kernel once. So with GRAUPEL_KERNEL unset this call runs the test of this name again in a
/// process of its own for each kernel, the best first and one at a time, and gives false. With the variable set, also
/// to the empty string, it gives true, and the caller runs the test on that kernel. The best kernel alone may write
/// vectors, so that the others are held against them.
pub fn chosen(test: &str) -> bool {
    let (all, here) = (["avx512", "avx2", "portable"], graupel_fhe::kernel_name());
    if let Ok(asked) = std::env::var("GRAUPEL_KERNEL") {
        println!("kernel {here}, asked for {asked:?}");
        return true;
    }
    for kernel in all.into_iter().skip_while(|&kernel| kernel != here) {
        let mut run = Command::new(std::env::current_exe().unwrap());
        run.args([test, "--exact", "--nocapture"])
            .env("GRAUPEL_KERNEL", if kernel == here { "" } else { kernel });
        if kernel != here {
            run.env_remove("WRITE_VECTORS");
        }
        let out = run.output().unwrap();
        let (text, errors) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        print!("{text}");
        assert!(out.status.success(), "{test} fails on the kernel {kernel}\n{errors}");
        let ran = text.contains(&format!("kernel {kernel},")) && text.contains(" 1 passed;");
        assert!(ran, "{test} did not run on the kernel {kernel}");
    }
    false
}
