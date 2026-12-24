//! A replay gives fresh seeds by their whole name, and new folders.
use harness::seed::{Seeds, folder};

/// The test runs itself in further processes. In the replay the names are drawn in another order.
#[test]
fn a_replay_follows_purpose_party_and_counter() {
    if let Ok(turn) = std::env::var("REPLAY_TURN") {
        let names = [("x", 0, 0), ("x", 1, 0), ("y", 0, 0), ("x", 0, 1)];
        let draw =
            |(purpose, party, counter)| [(); 2].map(|_| Seeds::Fresh.get::<8>(purpose, party, counter));
        let mut all = [0, 1, 2, 3].map(|i| i ^ (3 * turn.len())).map(|i| (i, draw(names[i])));
        all.sort();
        println!("\ndrawn {all:?}\nfolder {}", folder("x").display());
        return;
    }
    let run = |turn| {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child.args(["a_replay", "--nocapture"]).env("REPLAY_TURN", turn).env("HARNESS_SEED", "replay");
        let text = String::from_utf8(child.output().unwrap().stdout).unwrap();
        ["drawn ", "folder "]
            .map(|word| text.lines().find_map(|l| l.strip_prefix(word)).expect(word).to_string())
    };
    let (first, again) = (run(""), run("1"));
    assert!(first[0] == again[0] && first[1] != again[1]);
}
