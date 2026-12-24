//! The syncs that a program asks of the system. This file defines fsync, so each call of the standard library comes
//! here. A call is noted with what stands on the disk at this time, reaches no disk, and fails where a test asks.
#![allow(unsafe_code)]
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// The path and the note of each call.
static SEEN: Mutex<Vec<(PathBuf, String)>> = Mutex::new(Vec::new());
/// Folders, each with the count of calls that pass before one fails.
static FAIL: Mutex<Vec<(PathBuf, usize)>> = Mutex::new(Vec::new());

unsafe extern "C" {
    fn __errno_location() -> *mut i32;
}

/// A file by its name and length, with a star if it holds zeros alone. A folder by the names in it, rising.
fn note(path: &Path) -> String {
    let name = |x: &Path| x.file_name().unwrap_or_default().to_string_lossy().into_owned();
    match fs::read_dir(path) {
        Ok(all) => {
            let mut names = Vec::from_iter(all.flatten().map(|x| name(&x.path())));
            names.sort();
            format!("({})", names.join(" "))
        }
        Err(_) => {
            let bytes = fs::read(path).unwrap_or_default();
            format!("{} {}{}", name(path), bytes.len(), if bytes.iter().all(|&b| b == 0) { "*" } else { "" })
        }
    }
}

#[unsafe(no_mangle)]
extern "C" fn fsync(file: i32) -> i32 {
    let path = fs::read_link(format!("/proc/self/fd/{file}")).unwrap_or_default();
    let mut all = FAIL.lock().expect("the list");
    let due = all.iter_mut().position(|x| {
        path.starts_with(&x.0) && {
            x.1 = x.1.wrapping_sub(1);
            x.1 == usize::MAX
        }
    });
    SEEN.lock().expect("the list").push((path.clone(), note(&path)));
    if let Some(at) = due {
        all.remove(at);
        // SAFETY: the system gives each thread this place. 5 is the number of an error of input or output.
        unsafe { *__errno_location() = 5 };
        return -1;
    }
    0
}

/// The notes on this folder and all that lies in it since the last call, in their order.
pub fn taken(folder: &Path) -> Vec<String> {
    let folder = folder.canonicalize().expect("a folder");
    let mut all = SEEN.lock().expect("the list");
    Vec::from_iter(all.extract_if(.., |x| x.0.starts_with(&folder)).map(|x| x.1))
}

/// So many syncs in this folder pass, and the next one fails.
pub fn fail_after(folder: &Path, count: usize) {
    FAIL.lock().expect("the list").push((folder.canonicalize().expect("a folder"), count));
}
