//! The commands of `tfaest`, with each party in its own process.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};
use tf_cli::service::party::MAX_CONNECTIONS;
use tf_cli::service::wire::{self, Call};
use tf_net::Link;
use tf_tcp::{Peer, Profile, Switchboard};
use tf_threshold::potluck::{Order, Ticket};
use tf_threshold::{PartySet, Request};

/// A directory with one subdirectory per party, named by its number.
struct Group(PathBuf);

impl Group {
    fn new(test: &str, backend: &str, parties: usize) -> Self {
        Self::with_settings(test, &with_rule(&format!("backend = {backend}")), parties)
    }

    fn with_settings(test: &str, settings: &str, parties: usize) -> Self {
        let group =
            Self(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{test}-{}", std::process::id())));
        // On an address of the group's own, nobody else takes a port. The ports are not probed, since
        // another test's child could inherit the listener.
        let [a, b, c] = tf_core::prg::os_random();
        let addresses: Vec<_> =
            (0..parties).map(|i| format!("127.{}.{b}.{c}:{}", 1 + a % 250, 21_000 + i)).collect();
        let members = (0..parties).map(|i| format!("member-{i}")).collect::<Vec<_>>().join(", ");
        for i in 0..parties {
            fs::create_dir_all(group.0.join(i.to_string())).unwrap();
            let config = format!(
                "party = {i}\naddresses = {}\nmembers = {members}\n{settings}\n",
                addresses.join(", ")
            );
            group.write(&format!("{i}/config"), config);
            for j in 0..i {
                group.run(&format!("channel-key --output {i}/channel-{j}.key")).unwrap();
                group.write(&format!("{j}/channel-{i}.key"), group.read(&format!("{i}/channel-{j}.key")));
            }
        }
        group.write("message", "hello");
        group.write("other", "goodbye");
        group
    }

    fn read(&self, name: &str) -> Vec<u8> {
        fs::read(self.0.join(name)).unwrap()
    }

    fn write(&self, name: &str, contents: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), contents).unwrap();
    }

    /// The directory of `party`, as a command run in any group can name it.
    fn home(&self, party: usize) -> String {
        format!("../{}/{party}", self.0.file_name().unwrap().display())
    }

    fn start(&self, arguments: &str) -> Child {
        let mut command = Command::new(env!("CARGO_BIN_EXE_tfaest"));
        command.args(arguments.split(' ')).current_dir(&self.0);
        command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
    }

    /// Starts a copy of `tfaest` that has another source checksum.
    fn start_other_build(&self, arguments: &str) -> Child {
        let (checksum, binary) = (tf_threshold::SOURCE_CHECKSUM, env!("CARGO_BIN_EXE_tfaest"));
        self.install("build", &format!("LC_ALL=C sed s/{checksum}/0123456789abcdef/g '{binary}'"));
        self.shell(&format!("exec ./build {arguments}"))
    }

    /// Makes a program of what `command` prints. If this process wrote it, another test's child could
    /// inherit the open file, which could then not be run.
    fn install(&self, name: &str, command: &str) {
        finish(self.shell(&format!("{command} > {name} && chmod +x {name}"))).unwrap();
    }

    fn shell(&self, script: &str) -> Child {
        Command::new("sh").args(["-c", script]).current_dir(&self.0).stdout(Stdio::piped()).spawn().unwrap()
    }

    fn run(&self, arguments: &str) -> Result<String, String> {
        finish(self.start(arguments))
    }

    /// Runs a command at each of `parties` and returns what the last one printed.
    fn together(&self, parties: &[usize], arguments: &str) -> Result<String, String> {
        let children: Vec<_> =
            parties.iter().map(|i| self.start(&format!("{arguments} --home {i}"))).collect();
        children.into_iter().map(finish).reduce(Result::and).unwrap()
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

/// Adds the rule against reuse that most of these tests use, unless there is one.
fn with_rule(settings: &str) -> String {
    if settings.contains("reuse-rule") {
        settings.into()
    } else {
        format!("{settings}\nreuse-rule = overlap")
    }
}

fn finish(child: Child) -> Result<String, String> {
    let output = child.wait_with_output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap().trim().to_string();
    if output.status.success() { Ok(text(output.stdout)) } else { Err(text(output.stderr)) }
}

/// Checks that a party gets no session with those that are waiting, and stops it.
fn assert_is_kept_out(mut party: Child) {
    std::thread::sleep(Duration::from_secs(2));
    assert!(party.try_wait().unwrap().is_none(), "it should still be calling");
    party.kill().and_then(|()| party.wait()).unwrap();
}

const SCHEME: &str = "--params EM-128f --variant prime";

fn verify(group: &Group, scheme: &str, message: &str) -> bool {
    group
        .run(&format!("verify {scheme} --public-key 0/public.key --message {message} --signature signature"))
        .is_ok()
}

fn sign(name: &str, message: &str) -> String {
    format!("sign --presignature {name} --message {message} --signature signature")
}

#[test]
fn every_pair_signs_and_a_presignature_works_once() {
    let group = Group::new("pairs", "rep3", 3);
    let keygen = format!("keygen {SCHEME} --threshold 2");
    group.together(&[0, 1, 2], &keygen).unwrap();
    assert!(group.together(&[0], &keygen).unwrap_err().contains("already holds"));

    for [i, j] in [[0, 1], [0, 2], [1, 2]] {
        group.together(&[0, 1, 2], &format!("presign --signers {i},{j}")).unwrap();
        let name = group.together(&[i], "list").unwrap();
        let public_part = group.read(&format!("{i}/presignatures/{name}"));
        group.together(&[i, j], &sign(&name, "message")).unwrap();
        assert!(verify(&group, SCHEME, "message") && !verify(&group, SCHEME, "other"));

        assert_eq!(group.together(&[i], "list").unwrap(), "");
        for signer in [i, j] {
            group.write(&format!("{signer}/presignatures/{name}"), &public_part);
        }
        assert!(group.together(&[i, j], &sign(&name, "other")).unwrap_err().contains("refused"));
    }
}

#[test]
fn an_allotted_presignature_is_listed_with_the_only_quorum_that_can_use_it() {
    let group = Group::new("listed", "rep3\nreuse-rule = allot", 3);
    group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    group.together(&[0, 1, 2], "presign").unwrap();
    let listed = group.together(&[0], "list").unwrap();
    let (name, quorum) = listed.split_once(' ').unwrap();
    for other in ["0,1", "0,2", "1,2", "0,1,2"].into_iter().filter(|&other| other != quorum) {
        let command = format!("{} --signers {other} --home {}", sign(name, "other"), &other[..1]);
        assert!(group.run(&command).unwrap_err().contains("rule against reuse"));
    }
    let quorum: Vec<_> = quorum.split(',').map(|party| party.parse().unwrap()).collect();
    group.together(&quorum, &sign(name, "message")).unwrap();
    assert!(verify(&group, SCHEME, "message"));
}

#[test]
fn a_party_built_from_other_sources_is_not_let_in() {
    let group = Group::new("sources", "rep3", 3);
    let keygen = |party| format!("keygen {SCHEME} --threshold 2 --home {party}");

    let waiting = [0, 1].map(|party| group.start(&keygen(party)));
    assert_is_kept_out(group.start_other_build(&keygen(2)));
    group.run(&keygen(2)).unwrap();
    assert!(waiting.map(finish).iter().all(Result::is_ok));
}

#[test]
fn an_upgrade_erases_the_presignatures_and_keeps_the_key() {
    let group = Group::new("upgrade", "rep3", 3);
    group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    group.together(&[0, 1, 2], "presign").unwrap();
    assert_eq!(group.secrets_at(0), 1);
    assert_eq!(finish(group.start_other_build("list --home 0")).unwrap(), "");
    assert_eq!(group.secrets_at(0), 0);

    let name = group.together(&[0, 1, 2], "presign").unwrap();
    group.together(&[0, 1, 2], &sign(&name, "message")).unwrap();
    assert!(verify(&group, SCHEME, "message"));
}

#[test]
fn a_party_with_another_list_of_members_is_not_let_in() {
    let group = Group::new("members", "rep3", 3);
    let keygen = |party| format!("keygen --threshold 2 --home {party}");
    let config = String::from_utf8(group.read("2/config")).unwrap();
    for (members, complaint) in
        [("member-1", "one name for each"), ("member-1, member-1", "a name of its own")]
    {
        group.write("2/config", config.replace("member-0, member-1", members));
        assert!(group.run(&keygen(2)).unwrap_err().contains(complaint));
    }

    let waiting = [0, 1].map(|party| group.start(&keygen(party)));
    group.write("2/config", config.replace("member-0", "stranger"));
    assert_is_kept_out(group.start(&keygen(2)));
    group.write("2/config", config);
    group.run(&keygen(2)).unwrap();
    assert!(waiting.map(finish).iter().all(Result::is_ok));
}

#[test]
fn no_public_key_is_written_unless_every_share_was_saved() {
    let group = Group::new("unsaved", "rep3", 3);
    // A dangling link looks like no file, but stops party 2 from creating one.
    std::os::unix::fs::symlink("nowhere", group.0.join("2/share.key")).unwrap();
    let parties = [0, 1, 2].map(|i| group.start(&format!("keygen {SCHEME} --threshold 2 --home {i}")));
    for (i, result) in parties.map(finish).into_iter().enumerate() {
        assert!(result.is_err() && !group.0.join(format!("{i}/public.key")).exists());
        // The others keep theirs: neither can tell whether party 2 confirmed to the other one.
        assert_eq!(group.0.join(format!("{i}/share.key")).exists(), i != 2);
    }
}

#[test]
fn a_signature_is_not_written_through_a_link() {
    let group = Group::new("link", "rep3", 3);
    group.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    let (name, share) = (group.together(&[0, 1, 2], "presign").unwrap(), group.read("0/share.key"));
    std::os::unix::fs::symlink("0/share.key", group.0.join("signature")).unwrap();
    assert!(group.together(&[0, 1, 2], &sign(&name, "message")).unwrap_err().contains("symbolic link"));
    assert!(group.read("0/share.key") == share);
}

#[test]
fn a_presignature_can_be_discarded_with_or_without_its_public_part() {
    let group = Group::new("discard", "rep3", 3);
    group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    let name = group.together(&[0, 1, 2], "presign --signers 1,2").unwrap();
    fs::remove_file(group.0.join(format!("2/presignatures/{name}"))).unwrap();
    let discard = format!("discard --presignature {name}");
    for signer in [1, 2] {
        group.together(&[signer], &discard).unwrap();
        assert_eq!(group.together(&[signer], "list").unwrap(), "");
        assert!(!group.0.join(format!("{signer}/presignatures/{name}")).exists());
        assert!(group.together(&[signer], &discard).is_err());
    }
    group.together(&[0, 1, 2], "presign --count 2").unwrap();
    group.together(&[0], "discard --presignature all").unwrap();
    assert_eq!([0, 1].map(|party| group.secrets_at(party)), [0, 2]);
}

#[test]
fn two_holders_presign_with_a_helper_and_sign_without_it() {
    let group = Group::new("helper", "rep3", 3);
    group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2 --helpers 1")).unwrap();
    assert!(group.together(&[0, 1, 2], "presign --signers 0,2").unwrap_err().contains("helper"));
    let name = group.together(&[2, 1, 0], "presign").unwrap();
    assert_eq!(group.together(&[2], "list").unwrap(), "");
    assert!(!group.0.join(format!("2/presignatures/{name}")).exists());
    group.together(&[0, 1], &format!("{} --report report", sign(&name, "message"))).unwrap();
    assert!(group.read("report").starts_with(br#"{"party":"#));
    assert!(verify(&group, SCHEME, "message"));
}

#[test]
fn an_imported_key_keeps_its_public_key() {
    let group = Group::new("import", "rep3", 3);
    group.run(&format!("single-keygen {SCHEME} --public-key public --secret-key secret")).unwrap();
    let import = format!("import {SCHEME} --threshold 2 --public-key public --owner 0");
    let owner = group.start(&format!("{import} --home 0 --secret-key secret"));
    group.together(&[1, 2], &import).and(finish(owner)).unwrap();
    assert_eq!(group.read("0/public.key"), group.read("public"));

    group.run("single-sign --secret-key secret --message other --signature signature").unwrap();
    assert!(verify(&group, SCHEME, "other"));
    let name = group.together(&[0, 1, 2], "presign --signers 1,2").unwrap();
    group.together(&[1, 2], &sign(&name, "message")).unwrap();
    assert!(verify(&group, SCHEME, "message"));
}

/// Runs `command` at every party of `new`, adding `option` and the old directory at each of `dealers`.
fn with_old(
    new: &Group,
    old: &Group,
    command: &str,
    option: &str,
    dealers: &[usize],
) -> [Result<String, String>; 3] {
    let own = |i| if dealers.contains(&i) { format!("{option} {}", old.home(i)) } else { String::new() };
    with_options(new, old, command, [0, 1, 2].map(own))
}

/// Runs `command` for the public key of `old` at the first parties of `new`, each with its own options.
fn with_options<const N: usize>(
    new: &Group,
    old: &Group,
    command: &str,
    options: [String; N],
) -> [Result<String, String>; N] {
    let common = format!("{command} {SCHEME} --public-key {}/public.key", old.home(0));
    std::array::from_fn(|i| new.start(format!("{common} --home {i} {}", options[i]).trim_end())).map(finish)
}

fn is_erased(group: &Group, party: usize) -> bool {
    let home = group.0.join(party.to_string());
    let is_zeroed = |name| fs::read(home.join(name)).is_ok_and(|bytes| bytes.iter().all(|&byte| byte == 0));
    let gone = ["share.key", "presignatures", "channel-0.key", "channel-1.key", "channel-2.key"];
    is_zeroed("store") && is_zeroed("share.retired") && !gone.iter().any(|name| home.join(name).exists())
}

#[test]
fn split_refuses_a_group_without_an_honest_majority() {
    let group = Group::new("split-majority", "rep3", 3);
    group.run("single-keygen --secret-key secret --public-key public").unwrap();
    let error = group.run("split --secret-key secret --threshold 3 --homes 0,1,2").unwrap_err();
    assert!(error.contains("honest majority"));
}

#[test]
fn split_refuses_homes_that_list_different_members() {
    let group = Group::new("split-members", "rep3", 3);
    group.run(&format!("single-keygen {SCHEME} --public-key public --secret-key secret")).unwrap();
    let split = || group.run("split --secret-key secret --threshold 2 --homes 0,1,2");
    for party in 0..3 {
        let path = format!("{party}/config");
        let config = String::from_utf8(group.read(&path)).unwrap();
        group.write(&path, config.replace(&format!("member-{}", (party + 1) % 3), "alias"));
        assert!(split().unwrap_err().contains("different members"));
        assert!((0..3).all(|i| !group.0.join(format!("{i}/share.key")).exists()));
        group.write(&path, config);
    }
    split().unwrap();
}

#[test]
fn a_refresh_keeps_the_public_key_and_erases_shares_and_presignatures() {
    let (old, new) = (Group::new("before-refresh", "rep3", 3), Group::new("after-refresh", "rep3", 3));
    old.run(&format!("single-keygen {SCHEME} --public-key public --secret-key secret")).unwrap();
    assert!(
        old.run("split --secret-key secret --threshold 2 --homes 0,2,1").unwrap_err().contains("in order")
    );
    old.run("split --secret-key secret --threshold 2 --homes 0,1,2").unwrap();
    let stale = old.together(&[0, 1, 2], "presign --signers 1,2").unwrap();

    // Party 2 leaves its old directory out of the refresh, and retires it later.
    assert!(with_old(&new, &old, "reshare --threshold 2", "--old-home", &[0, 1]).iter().all(Result::is_ok));
    assert_eq!([0, 1, 2].map(|party| is_erased(&old, party)), [true, true, false]);
    assert!(with_old(&new, &old, "confirm", "--old-homes", &[1, 2]).iter().all(Result::is_ok));
    assert!(is_erased(&old, 2));
    assert!(old.together(&[1, 2], &sign(&stale, "message")).is_err());
    assert!(old.together(&[0], &format!("keygen {SCHEME} --threshold 2")).unwrap_err().contains("once did"));

    // A sharing cannot retire itself.
    assert!(with_old(&new, &new, "confirm", "--old-homes", &[0, 1, 2]).iter().all(Result::is_err));
    let name = new.together(&[0, 1, 2], "presign --signers 1,2").unwrap();
    new.together(&[1, 2], &sign(&name, "message")).unwrap();
    assert!(new.read("0/public.key") == old.read("public") && verify(&new, SCHEME, "message"));
}

#[test]
fn the_new_share_survives_if_the_old_directorys_name_comes_to_mean_the_new_one() {
    for name in ["link", "0"] {
        let (old, new) = (Group::new("before-move", "rep3", 3), Group::new("after-move", "rep3", 3));
        old.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
        new.write("public", old.read("0/public.key"));
        std::os::unix::fs::symlink("0", old.0.join("link")).unwrap();
        let start = |party, name| {
            let home = format!("{}/../{name}", old.home(1));
            new.start(&format!("reshare --threshold 2 --public-key public --home {party} --old-home {home}"))
        };

        let first = start(0, name);
        eventually(|| new.0.join("0/presignatures").exists());
        fs::rename(old.0.join(name), old.0.join("aside")).unwrap();
        std::os::unix::fs::symlink(new.0.join("0"), old.0.join(name)).unwrap();
        assert!([start(1, "1"), start(2, "2")].map(finish).iter().all(Result::is_ok));
        assert_eq!(finish(first).is_ok(), name == "link");
        new.run("list --home 0").unwrap();
    }
}

#[test]
fn a_refresh_needs_fresh_channel_keys() {
    let (old, new) = (Group::new("before-reuse", "rep3", 3), Group::new("after-reuse", "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    for [i, j, k] in [[0, 1, 2], [1, 2, 0], [2, 0, 1]] {
        new.write(&format!("{i}/channel-{j}.key"), old.read(&format!("{i}/channel-{k}.key")));
    }
    for result in with_old(&new, &old, "reshare --threshold 2", "--old-home", &[0, 1, 2]) {
        assert!(result.unwrap_err().contains("fresh channel keys"));
    }
}

#[test]
fn a_refresh_does_not_promote_a_helper_by_default() {
    let (old, new) = (Group::new("before-helped", "rep3", 3), Group::new("after-helped", "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2 --helpers 1")).unwrap();
    let refresh = |command| with_old(&new, &old, command, "--old-home", &[0, 1, 2]);
    for result in refresh("reshare --threshold 2") {
        assert!(result.unwrap_err().contains("--helpers"));
    }
    old.run("channel-key --output 2/channel-coordinator.key").unwrap();
    assert!(refresh("reshare --threshold 2 --helpers 1").iter().all(Result::is_ok));
    assert!((0..3).all(|party| is_erased(&old, party)) && !old.0.join("2/channel-coordinator.key").exists());
    assert!(new.together(&[0, 1, 2], "presign --signers 0,2").unwrap_err().contains("helper"));
}

#[test]
fn a_channel_key_that_cannot_be_erased_spares_no_share() {
    let (old, new) = (Group::new("before-stuck", "rep3", 3), Group::new("after-stuck", "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    // This stands in for a read-only file, which root could overwrite.
    std::os::unix::fs::symlink("/dev/null", old.0.join("0/channel-3.key")).unwrap();
    let options = [
        format!("--old-home {} --also-erase {}", old.home(0), old.home(2)),
        format!("--old-home {}", old.home(1)),
        String::new(),
    ];
    let [result, ..] = with_options(&new, &old, "reshare --threshold 2", options);
    assert_eq!([0, 1, 2].map(|party| is_erased(&old, party)), [true; 3], "{result:?}");
    let error = result.unwrap_err();
    assert!(error.contains("channel-3.key") && error.contains("is confirmed"), "{error}");
}

#[test]
fn nothing_is_erased_unless_every_new_share_was_saved() {
    let (old, new) = (Group::new("before-failure", "rep3", 3), Group::new("after-failure", "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    let name = old.together(&[0, 1, 2], "presign --signers 0,2").unwrap();
    for result in with_old(&new, &old, "reshare --threshold 3", "--old-home", &[0, 1, 2]) {
        assert!(result.unwrap_err().contains("no honest majority"));
    }
    std::os::unix::fs::symlink("nowhere", new.0.join("2/share.key")).unwrap();
    assert!(
        with_old(&new, &old, "reshare --threshold 2", "--old-home", &[0, 1, 2]).iter().all(Result::is_err)
    );
    assert!(with_old(&new, &old, "confirm", "--old-homes", &[0, 1, 2]).iter().all(Result::is_err));
    old.together(&[0, 2], &sign(&name, "message")).unwrap();
    assert!(verify(&old, SCHEME, "message"));
}

/// Otherwise a thief could make one attempt fail, keep its share of it, and later rob another party.
#[test]
fn a_repeated_resharing_erases_the_shares_of_the_failed_attempt() {
    let [old, failed, new] = ["before-retry", "failed-try", "retry"].map(|name| Group::new(name, "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    std::os::unix::fs::symlink("nowhere", failed.0.join("2/share.key")).unwrap();
    let results = with_old(&failed, &old, "reshare --threshold 2", "--old-home", &[0, 1, 2]);
    assert!(results[0].as_ref().unwrap_err().contains("--also-erase"));

    let options = [
        format!("--also-erase {},{}", old.home(0), failed.home(0)),
        format!("--old-home {} --also-erase {}", old.home(1), failed.home(1)),
        format!("--old-home {}", old.home(2)),
    ];
    assert!(with_options(&new, &old, "reshare --threshold 2", options).iter().all(Result::is_ok));
    assert!((0..3).all(|party| is_erased(&old, party)) && (0..2).all(|party| is_erased(&failed, party)));
}

#[test]
fn a_leaving_holder_deals_as_a_guest_and_erases_only_a_replaced_share() {
    let (old, new) = (Group::new("before-leaving", "rep3", 3), Group::new("after-leaving", "rep3", 4));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    let config = |party| String::from_utf8(new.read(&format!("{party}/config"))).unwrap();
    let guest = config(0).lines().nth(1).unwrap().rsplit(", ").next().unwrap().to_string();
    (0..4).for_each(|i| {
        new.write(
            &format!("{i}/config"),
            config(i).replace(&format!(", {guest}"), "").replace(", member-3", ""),
        )
    });

    let deal = |party| format!("--old-home {}", old.home(party));
    let options = [deal(0), String::new(), String::new(), deal(2)];
    let reshare = format!("reshare --threshold 2 --guests member-3@{guest}");
    assert!(with_options(&new, &old, &reshare, options).iter().all(Result::is_ok));
    assert!(is_erased(&old, 2));
    assert!(
        !["share.key", "public.key", "presignatures"].iter().any(|name| new.0.join("3").join(name).exists())
    );

    fs::create_dir(new.0.join("copy")).unwrap();
    for name in ["config", "share.key"] {
        new.write(&format!("copy/{name}"), new.read(&format!("0/{name}")));
    }
    let options = ["", "", "", "--old-homes copy"].map(String::from);
    let [.., result] = with_options(&new, &old, &format!("confirm --guests member-3@{guest}"), options);
    assert!(result.unwrap_err().contains("does not replace") && new.0.join("copy/share.key").exists());
}

#[test]
fn an_old_share_stays_locked_and_an_interrupted_erasure_is_finished() {
    let (old, new) = (Group::new("before-crash", "rep3", 3), Group::new("after-crash", "rep3", 3));
    old.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    old.together(&[0, 1, 2], "presign --signers 0,2").unwrap();
    let share = old.read("0/share.key");

    let reshare = format!("reshare {SCHEME} --threshold 2 --public-key {}/public.key", old.home(0));
    let mut dealers = [0, 1].map(|i| new.start(&format!("{reshare} --home {i} --old-home {}", old.home(i))));
    // A dealer makes this directory after it has locked the old share, and then waits for party 2.
    while !new.0.join("0/presignatures").exists() && dealers[0].try_wait().unwrap().is_none() {
        std::thread::yield_now();
    }
    let meanwhile = old.together(&[0], "list");
    assert!(new.together(&[2], &reshare).is_ok() && dealers.map(finish).iter().all(Result::is_ok));
    assert!(meanwhile.unwrap_err().contains("already open"));

    fs::rename(old.0.join("2/share.key"), old.0.join("2/share.retired")).unwrap();
    assert!(with_old(&new, &old, "confirm", "--old-homes", &[2]).iter().all(Result::is_ok));
    assert!(is_erased(&old, 2));

    // A store that cannot be reached is reported, and the share is erased all the same.
    old.write("0/share.retired", share);
    fs::remove_file(old.0.join("0/store")).unwrap();
    let [result] = with_options(&new, &old, "confirm", [format!("--old-homes {}", old.home(0))]);
    assert!(result.unwrap_err().contains("0/store"));
    assert!(old.read("0/share.retired").iter().all(|&byte| byte == 0));
}

/// A later `confirm` would vouch for such a file.
#[test]
fn only_the_owner_can_read_a_secret() {
    let group = Group::new("mode", "rep3", 2);
    finish(group.shell(&format!("umask 0; {} channel-key --output key", env!("CARGO_BIN_EXE_tfaest"))))
        .unwrap();
    let mode = std::os::unix::fs::MetadataExt::mode(&fs::metadata(group.0.join("key")).unwrap());
    assert_eq!(mode & 0o7777, 0o600);
}

#[test]
fn a_secret_that_could_not_be_saved_leaves_no_file() {
    let group = Group::new("disk-full", "rep3", 2);
    let script = "trap '' XFSZ; ulimit -f 0; exec \"$0\" channel-key --output secret";
    let mut shell = Command::new("sh");
    shell.args(["-c", script, env!("CARGO_BIN_EXE_tfaest")]).current_dir(&group.0);
    assert!(shell.output().unwrap().stderr.starts_with(b"tfaest: secret: "));
    assert!(!group.0.join("secret").exists());
}

#[test]
fn three_of_five_sign_a_batch() {
    let (group, everyone) = (Group::new("batch", "shamir", 5), [0, 1, 2, 3, 4]);
    let scheme = "--params 128f";
    group.together(&everyone, &format!("keygen {scheme} --threshold 3")).unwrap();
    let names = group.together(&everyone, "presign --signers 0,2,4 --count 2").unwrap();
    let (first, second) = names.split_once('\n').unwrap();

    // Whoever stores the public parts cannot make a signer spend another presignature.
    let [own, other] = [first, second].map(|name| group.read(&format!("0/presignatures/{name}")));
    group.write(&format!("0/presignatures/{first}"), other);
    assert!(group.together(&[0], &sign(first, "message")).unwrap_err().contains("another presignature"));
    group.write(&format!("0/presignatures/{first}"), own);

    for name in names.lines() {
        group.together(&[0, 2, 4], &sign(name, "message")).unwrap();
        assert!(verify(&group, scheme, "message"));
    }
}

#[test]
fn everything_has_a_default_but_the_rule_against_reuse() {
    let group = Group::with_settings("defaults", "", 3);
    group.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    let configs = [0, 1, 2].map(|party| String::from_utf8(group.read(&format!("{party}/config"))).unwrap());
    let set =
        |party: usize, line: &str| group.write(&format!("{party}/config"), configs[party].clone() + line);

    // Only presigning brings the whole pool together, so the rules have to be compared then.
    assert!(group.together(&[0, 1, 2], "presign").unwrap_err().contains("reuse-rule is missing"));
    (0..3).for_each(|party| set(party, "reuse-rule = external"));
    let command = sign(&group.together(&[0, 1, 2], "presign").unwrap(), "message") + " --signers 0,2";
    set(0, "");
    for command in [&command, "serve --policy sign-everything"] {
        assert!(group.together(&[0], command).unwrap_err().contains("reuse-rule is missing"));
    }
    set(0, "reuse-rule = external");
    group.together(&[0, 2], &command).unwrap();
    assert!(verify(&group, SCHEME, "message"));

    // Two parties have no honest majority.
    assert!(group.together(&[0], "presign --committee 0,1").unwrap_err().contains("no honest majority"));
    let pair = Group::with_settings("default-pair", "", 2);
    assert!(pair.together(&[0, 1], "keygen --threshold 2").unwrap_err().contains("--helpers"));
}

#[test]
fn naming_the_default_backend_at_one_party_changes_nothing() {
    let group = Group::with_settings("named-default", "", 3);
    group.write("0/config", [group.read("0/config"), b"backend = rep3".to_vec()].concat());
    group.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    // Like signing, this connects without running an MPC.
    group.write("public", group.read("0/public.key"));
    group.together(&[0, 1, 2], "confirm --public-key public").unwrap();
}

#[test]
fn a_party_with_another_backend_is_not_let_in() {
    let group = Group::with_settings("backends", "", 3);
    let keygen = |party| format!("keygen --threshold 2 --home {party}");
    let config = String::from_utf8(group.read("2/config")).unwrap();
    let waiting = [0, 1].map(|party| group.start(&keygen(party)));
    group.write("2/config", config.clone() + "backend = shamir");
    assert_is_kept_out(group.start(&keygen(2)));
    group.write("2/config", config + "backend = rep3");
    group.run(&keygen(2)).unwrap();
    assert!(waiting.map(finish).iter().all(Result::is_ok));
}

#[test]
fn strangers_that_use_up_the_file_descriptors_do_not_end_a_session() {
    let group = Group::with_settings("descriptors", "", 3);
    let config = String::from_utf8(group.read("0/config")).unwrap();
    let address = config.split_once("addresses = ").unwrap().1.split_once(',').unwrap().0;
    let binary = env!("CARGO_BIN_EXE_tfaest");
    let waiting = group.shell(&format!("ulimit -n 32 && exec '{binary}' keygen --threshold 2 --home 0"));
    let call = |_| {
        std::thread::sleep(Duration::from_millis(2));
        std::net::TcpStream::connect(address).ok()
    };
    let strangers: Vec<_> = (0..5000).filter_map(call).take(60).collect();
    let started = Instant::now();
    group.together(&[1, 2], "keygen --threshold 2").and(finish(waiting)).unwrap();
    assert!(strangers.len() == 60 && started.elapsed() < Duration::from_secs(4));
}

#[test]
fn settings_that_can_lose_the_key_need_a_special_build() {
    let error = Group::with_settings("unsafe", "security = semi-honest", 3).run("list --home 0");
    assert_eq!(error.unwrap_err().contains("security must be one of"), !cfg!(feature = "comparisons"));
}

#[test]
fn a_v3_key_signs_without_presignatures() {
    let (group, everyone) = (Group::with_settings("v3", "", 3), [0, 1, 2]);
    group.together(&everyone, "keygen --variant v3 --threshold 2").unwrap();
    assert!(group.together(&[0], "presign").unwrap_err().contains("variant prime"));
    group.together(&everyone, "sign-v3 --message other,message --signature first,signature").unwrap();
    assert!(verify(&group, "--variant v3", "message"));
    assert!(!verify(&group, "--variant v3", "other") && !verify(&group, SCHEME, "message"));
}

#[test]
fn bad_settings_are_errors() {
    let group = Group::new("settings", "rep3", 3);
    for (arguments, complaint) in [
        ("list --home 0 --colour red", "unknown setting colour"),
        ("list --home 0 --home 1", "given twice"),
        ("presign --home 0 --signers 0,200", "has no address"),
        ("keygen --home 0 --params 256f", "must be one of"),
    ] {
        assert!(group.run(arguments).unwrap_err().contains(complaint), "{arguments}");
    }
}

/// A server that is stopped when dropped.
struct Server(Child);

impl Server {
    /// Waits for the server to fail, and returns its message.
    fn error(mut self) -> String {
        eventually(|| self.0.try_wait().unwrap().is_some());
        std::io::read_to_string(self.0.stderr.take().unwrap()).unwrap()
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.0.kill().and_then(|()| self.0.wait()).unwrap();
    }
}

/// The deadline allows for AddressSanitizer on a busy machine.
fn eventually(mut condition: impl FnMut() -> bool) {
    let started = Instant::now();
    while !condition() {
        assert!(started.elapsed() < Duration::from_secs(600));
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// A 2-of-3 service.
impl Group {
    fn for_service(test: &str, party_settings: &str) -> Self {
        let group = Self::new(test, &format!("rep3\n{party_settings}"), 3);
        group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
        group.write_policy("yes", "#!/bin/sh\necho consent $3");
        fs::create_dir(group.0.join("hub")).unwrap();
        group.write("hub/public.key", group.read("0/public.key"));
        for i in 0..3 {
            group.run(&format!("channel-key --output hub/channel-{i}.key")).unwrap();
            group.write(&format!("{i}/channel-coordinator.key"), group.read(&format!("hub/channel-{i}.key")));
        }
        group
    }

    fn write_policy(&self, name: &str, script: &str) {
        self.write("script", script);
        self.install(name, "cat script");
    }

    fn serve(&self, party: usize, policy: &str) -> Server {
        Server(self.start(&format!("serve --home {party} --policy {policy}")))
    }

    fn coordinate(&self, settings: &str) -> Server {
        let config = String::from_utf8(self.read("0/config")).unwrap();
        let (addresses, settings) = (config.lines().nth(1).unwrap(), with_rule(settings));
        self.write(
            "hub/config",
            format!("{addresses}\nparams = EM-128f\nthreshold = 2\ntimeout-ms = 8000\n{settings}"),
        );
        Server(self.start("coordinate --home hub"))
    }

    /// A connection to `party`, for a test that plays the coordinator.
    fn call(&self, party: u8) -> Box<dyn Link> {
        let config = String::from_utf8(self.read("0/config")).unwrap();
        let address = config.lines().nth(1).unwrap().split(['=', ',']).nth(1 + usize::from(party)).unwrap();
        let key = self.read(&format!("hub/channel-{party}.key")).try_into().unwrap();
        let peer = Peer { address: address.trim().parse().unwrap(), key };
        let (channel, mut link) = (wire::channel(party, [Some(peer), None], Profile::LOOPBACK), None);
        eventually(|| {
            link = Switchboard::new(Profile::LOOPBACK).call(&channel, 0).ok();
            link.is_some()
        });
        link.unwrap()
    }

    fn ask(&self, request: &str) -> std::io::Result<String> {
        // A socket's path has at most 107 bytes, so it is named through a descriptor of its directory.
        let hub = fs::File::open(self.0.join("hub"))?;
        let mut client = UnixStream::connect(format!("/proc/self/fd/{}/socket", hub.as_raw_fd()))?;
        writeln!(client, "{request}")?;
        BufReader::new(client).lines().next().unwrap_or(Ok(String::new()))
    }

    fn await_status(&self, wanted: &str) {
        eventually(|| self.ask("status").is_ok_and(|status| status.replace(['"', ' '], "").contains(wanted)));
    }

    /// Whether the service signs "hello". If so, the signature must be valid.
    fn signs(&self) -> bool {
        let answer = self.ask("sign 68656c6c6f").unwrap();
        let Some(hex) = answer.strip_prefix("ok ") else { return false };
        let byte = |i| u8::from_str_radix(&hex[2 * i..][..2], 16).unwrap();
        self.write("signature", (0..hex.len() / 2).map(byte).collect::<Vec<_>>());
        assert!(verify(self, SCHEME, "message"));
        true
    }

    /// The number of presignatures whose secrets are on a party's disk.
    fn secrets_at(&self, party: usize) -> usize {
        self.read(&format!("{party}/store")).chunks(512).filter(|slot| slot != &[0; 512]).count() - 1
    }
}

#[test]
fn the_service_signs_for_concurrent_clients_refills_and_erases_used_secrets() {
    let group = Group::for_service("refill", "");
    let [_first, _second, third] = [0, 1, 2].map(|party| group.serve(party, "sign-everything"));
    let _coordinator = group.coordinate("stock = 2\nrefills = 2");
    group.await_status("stock:2");
    // Overlapping quorums need all three.
    drop(third);
    group.await_status("up:[0,1]");
    assert!(!group.signs());

    let _third = group.serve(2, "sign-everything");
    group.await_status("up:[0,1,2],stock:2");
    std::thread::scope(|scope| {
        let clients = ["sign 00", "sign 01"].map(|request| scope.spawn(|| group.ask(request).unwrap()));
        assert!(clients.into_iter().all(|client| client.join().unwrap().starts_with("ok ")));
    });
    group.await_status("stock:2,made:4,taken:2");
    eventually(|| (0..3).all(|party| group.secrets_at(party) == 2));
}

#[test]
fn two_consenting_parties_sign_and_one_does_not() {
    for (rule, stock) in [("external", 5), ("allot", 48)] {
        let group = Group::for_service(rule, &format!("reuse-rule = {rule}"));
        let [_first, second, _third] =
            [0, 1, 2].map(|party| group.serve(party, ["/bin/false", "./yes", "./yes"][party]));
        let _coordinator = group.coordinate(&format!("stock = {stock}\nreuse-rule = {rule}"));
        group.await_status(&format!("stock:{stock}"));
        assert!(group.signs() && group.signs());
        drop(second);
        assert!(!group.signs());
    }
}

#[test]
fn a_coordinator_cannot_relax_the_rule_against_reuse() {
    let group = Group::for_service("relax", "");
    let _parties = [0, 1, 2].map(|party| group.serve(party, "sign-everything"));
    let _coordinator = group.coordinate("stock = 1\nreuse-rule = external");
    group.await_status("stock:1");
    assert!(!group.signs());
    group.await_status("taken:1");
}

/// A party's answer, or `None` if it declines.
fn answer(link: &mut dyn Link, call: Call) -> tf_net::Result<Option<Vec<u8>>> {
    wire::send(link, Some(&call.to_bytes()))?;
    wire::receive(link, 1 << 20)
}

#[test]
fn a_corrupt_coordinator_picks_the_pool_but_gets_one_consent_at_most_from_each_party() {
    let group = Group::for_service("corrupt", "");
    let _parties = [0, 1, 2].map(|party| group.serve(party, ["./yes", "/bin/false", "./yes"][party]));
    let quorum = PartySet::all(2);
    let call = Call::Presign { name: [0; 32], request: Request::new(PartySet::all(3), quorum, 1) };
    let mut links = [0, 1, 2].map(|party| group.call(party));
    links.iter_mut().for_each(|link| wire::send(&mut **link, Some(&call.to_bytes())).unwrap());
    let copies = links.each_mut().map(|link| wire::receive(&mut **link, 1 << 20).unwrap().unwrap());
    let sid = *copies[0].first_chunk().unwrap();

    let mut answers = |party: usize, call| answer(&mut *links[party], call).unwrap().is_some();
    let round1 = |message| Call::Round1(Order { sid, quorum, message });
    let ticket = Ticket::from_bytes(&[0; Ticket::BYTES]).unwrap();
    assert!(!answers(1, round1(b"hello")) && !answers(1, Call::Round2 { sid, ticket, message: b"hello" }));
    assert!(answers(0, round1(b"hello")) && !answers(0, round1(b"goodbye")));
    assert!(answers(0, Call::Discard(std::slice::from_ref(&sid))) && !answers(0, round1(b"goodbye")));
}

#[test]
fn only_a_policy_that_finishes_and_names_the_message_gives_consent() {
    let group = Group::for_service("consent", "");
    let name = group.together(&[0, 1, 2], "presign").unwrap();
    let sid = *group.read(&format!("0/presignatures/{name}")).first_chunk().unwrap();
    let (_party, mut link) = (group.serve(0, "./policy"), group.call(0));
    // The message is larger than a pipe's buffer.
    let order = Order { sid, quorum: PartySet::all(3), message: &vec![0; 1 << 18] };
    let mut consents = |script: &str| {
        group.write_policy("policy", script);
        answer(&mut *link, Call::Round1(order)).unwrap().is_some()
    };

    // While a script is replaced in place, any prefix of it can run.
    let refusing = "#!/bin/sh\nallowed=00\n[ \"$3\" = $allowed ] && echo \"consent $3\"\n";
    assert!((0..=refusing.len()).all(|length| !consents(&refusing[..length])));
    for body in ["echo consent", "echo consent $1", "echo consent $3; exit 1", "yes consent $3", "cat"] {
        assert!(!consents(&format!("#!/bin/sh\n{body}")), "{body}");
    }
    assert!(!consents("#!/bin/sh\necho '# changed' >> $0\necho consent $3\n"));
    assert!(consents("#!/bin/sh\necho consent $3"));
    assert!(consents("#!/bin/sh\n[ $(wc -c) = 262144 ] && echo consent $3"));
}

#[test]
fn a_corrupt_coordinator_gets_no_session_for_an_invalid_request_and_only_so_many_connections() {
    let group = Group::for_service("greedy", "");
    let _party = group.serve(0, "/bin/false");
    let call = Call::Presign { name: [0; 32], request: Request::new(PartySet::all(1), PartySet::all(4), 1) };
    assert!(answer(&mut *group.call(0), call).unwrap().is_none());

    let served = |mut link: Box<dyn Link>| answer(&mut *link, Call::List).is_ok().then_some(link);
    let links: Vec<_> = (0..=MAX_CONNECTIONS).filter_map(|_| served(group.call(0))).collect();
    assert!(links.len() <= MAX_CONNECTIONS);
    drop(links);
    eventually(|| served(group.call(0)).is_some());
}

#[test]
fn no_party_holds_the_coordinators_key_for_another() {
    let group = Group::for_service("impostor", "");
    group.write("0/channel-coordinator.key", group.read("0/channel-1.key"));
    group.write("hub/channel-1.key", group.read("hub/channel-2.key"));
    for server in [group.serve(0, "./yes"), group.coordinate("stock = 0")] {
        assert!(server.error().contains("same channel key"));
    }
}

#[test]
fn an_allotted_presignature_works_for_exactly_one_pair() {
    let group = Group::new("allotted", "rep3\nreuse-rule = allot", 3);
    group.together(&[0, 1, 2], &format!("keygen {SCHEME} --threshold 2")).unwrap();
    let name = group.together(&[0, 1, 2], "presign").unwrap();
    let rank = u64::from_str_radix(&name[..16], 16).unwrap().swap_bytes() as usize % 3;
    for offset in [1, 2, 0] {
        let [i, j] = [[0, 1], [0, 2], [1, 2]][(rank + offset) % 3];
        let result = group.together(&[i, j], &format!("{} --signers {i},{j}", sign(&name, "message")));
        assert!(if offset == 0 {
            result.is_ok()
        } else {
            result.unwrap_err().contains("rule against reuse")
        });
    }
}

#[test]
fn parties_erase_what_a_restarted_coordinator_has_lost_and_keep_the_rest() {
    let group = Group::for_service("restart", "");
    let _parties = [0, 1, 2].map(|party| group.serve(party, "sign-everything"));
    let coordinator = group.coordinate("stock = 3\nbatch = 3");
    group.await_status("stock:3");
    // Editors replace a file instead of changing it.
    fs::remove_file(group.0.join("hub/config")).unwrap();
    assert!(group.coordinate("stock = 0").error().contains("already running"));
    drop(coordinator);
    for change in ["signers = 0,1", "reuse-rule = external"] {
        assert!(group.coordinate(&format!("stock = 0\n{change}")).error().contains("settings differ"));
    }
    let lost = fs::read_dir(group.0.join("hub/stock")).unwrap().next().unwrap().unwrap();
    fs::remove_file(lost.path()).unwrap();

    let _coordinator = group.coordinate("stock = 0");
    eventually(|| (0..3).all(|party| group.secrets_at(party) == 2));
    group.await_status("up:[0,1,2]");
    assert!(group.signs() && group.signs() && !group.signs());
}

#[test]
fn a_quorum_of_the_pool_signs_without_a_coordinator() {
    let (group, everyone) = (Group::new("pool", "shamir", 5), [0, 1, 2, 3, 4]);
    group.together(&everyone, &format!("keygen {SCHEME} --threshold 2")).unwrap();
    let name = group.together(&everyone, "presign").unwrap();
    assert!(
        group
            .together(&[0, 2, 4], &(sign(&name, "other") + " --signers 0,2,4"))
            .unwrap_err()
            .contains("rule against reuse")
    );
    group.together(&[0, 1, 2, 4], &(sign(&name, "message") + " --signers 0,1,2,4")).unwrap();
    assert!(verify(&group, SCHEME, "message"));

    // Three of the five are enough for an honest majority, and two are not.
    let name = group.together(&[1, 3, 4], "presign --committee 1,3,4 --signers 3,4").unwrap();
    group.together(&[3, 4], &sign(&name, "other")).unwrap();
    assert!(verify(&group, SCHEME, "other"));
    assert!(group.together(&[3, 4], "presign --committee 3,4").unwrap_err().contains("no honest majority"));
}

#[test]
fn help_prints_the_usage() {
    let group = Group::new("help", "rep3", 1);
    assert!(["help", "--help"].iter().all(|help| group.run(help).unwrap().contains("Local commands:")));
    assert!(group.run("unknown").unwrap_err().contains("expected a command"));
}

#[test]
fn a_party_on_another_network_is_not_let_in() {
    let group = Group::new("networks", "rep3", 3);
    let keygen = |party| format!("keygen --threshold 2 --home {party}");
    let config = String::from_utf8(group.read("2/config")).unwrap();
    let waiting = [0, 1].map(|party| group.start(&keygen(party)));
    group.write("2/config", config.clone() + "network = lan");
    assert_is_kept_out(group.start(&keygen(2)));
    group.write("2/config", config);
    group.run(&keygen(2)).unwrap();
    assert!(waiting.map(finish).iter().all(Result::is_ok));
}

#[test]
fn each_session_reports_its_costs_and_waiting_counts_as_connecting() {
    let group = Group::new("report", "rep3", 3);
    group.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    let early = group.start("presign --sessions 2 --report report --home 0");
    std::thread::sleep(Duration::from_millis(500));
    group.together(&[1, 2], "presign --sessions 2").and(finish(early)).unwrap();

    let report = String::from_utf8(group.read("report")).unwrap();
    let numbers = |line: &str, name: &str| -> Vec<f64> {
        line.split(name).skip(1).map(|rest| rest.split(',').next().unwrap().parse().unwrap()).collect()
    };
    let [first, second] = report.lines().collect::<Vec<_>>()[..] else { panic!("{report}") };
    assert!(first.starts_with(r#"{"party":0,"#) && first.contains(r#""costs":[{"stage":"connect","#));
    assert!(numbers(first, r#""wall":"#)[0] > 0.25);
    // The second session is not charged for the first.
    assert!(numbers(second, r#""cpu":"#)[0] < numbers(first, r#""cpu":"#).iter().sum());
}

#[test]
fn a_share_is_used_only_in_its_own_place() {
    let (group, larger) = (Group::new("place", "rep3", 3), Group::new("place-larger", "shamir", 4));
    group.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    larger.write("0/share.key", group.read("0/share.key"));
    group.write("0/share.key", group.read("1/share.key"));
    for group in [&group, &larger] {
        assert!(group.run("list --home 0").unwrap_err().contains("does not match"));
    }
}

#[test]
fn only_a_directory_with_a_retired_share_alone_is_erased_without_confirmation() {
    let (old, new) = (Group::new("unconfirmed-old", "rep3", 3), Group::new("unconfirmed-new", "rep3", 3));
    new.run("single-keygen --public-key public --secret-key secret").unwrap();
    let confirm = format!("confirm --public-key public --home 0 --old-homes {}", old.home(0));
    assert!(new.run(&confirm).unwrap_err().contains("share.key"));
    assert!(old.0.join("0/channel-1.key").exists());

    old.together(&[0, 1, 2], "keygen --threshold 2").unwrap();
    old.write("0/share.retired", "");
    assert!(new.run(&confirm).unwrap_err().contains("another public key"));
    assert!(old.0.join("0/channel-1.key").exists());
}

/// The answers of all three parties to a call for `count` presignatures.
fn presign(links: &mut [Box<dyn Link>; 3], name: u8, count: usize) -> [Option<Vec<u8>>; 3] {
    let request = Request::new(PartySet::all(3), PartySet::all(3), count);
    let call = Call::Presign { name: [name; 32], request }.to_bytes();
    links.iter_mut().for_each(|link| wire::send(&mut **link, Some(&call)).unwrap());
    links.each_mut().map(|link| wire::receive(&mut **link, 1 << 24).unwrap())
}

#[test]
fn a_server_presigns_with_its_own_options_and_within_its_capacity() {
    let group = Group::for_service("options", "");
    let serve = |options: [&str; 3]| {
        let servers = [0, 1, 2].map(|party| group.serve(party, &format!("./yes {}", options[party])));
        (servers, [0, 1, 2].map(|party| group.call(party)))
    };
    let (servers, mut links) = serve(["--nodes sketch --capacity 2"; 3]);
    assert!(presign(&mut links, 0, 1).iter().all(|answer| answer.as_ref().unwrap().len() < 1 << 16));
    assert!(presign(&mut links, 1, 2).iter().all(Option::is_some));
    assert!(presign(&mut links, 2, 3).iter().all(Option::is_none));
    drop(servers);

    let (_servers, mut links) = serve(["--round-price low", "--round-price low", "--round-price high"]);
    assert!(presign(&mut links, 3, 1).iter().all(Option::is_none));
}

#[test]
fn every_command_refuses_an_unknown_option() {
    let group = Group::for_service("unknown", "");
    group.run("single-keygen --public-key public --secret-key secret").unwrap();
    let (name, files) = ("0".repeat(64), "--message message --signature message");
    for command in [
        "channel-key --output key",
        "keygen --home 0 --threshold 2",
        "import --home 0 --threshold 2 --public-key public --owner 1",
        "split --secret-key secret --threshold 2 --homes 0,1,2",
        "reshare --home 0 --threshold 2 --public-key public",
        "confirm --home 0 --public-key public",
        "presign --home 0",
        "discard --home 0 --presignature all",
        &format!("sign --home 0 --presignature {name} {files}"),
        &format!("sign-v3 --home 0 {files}"),
        "serve --home 0 --policy yes",
        "coordinate --home hub",
        &format!("verify --public-key public {files}"),
        "single-keygen --public-key other --secret-key unused",
        &format!("single-sign --secret-key secret {files}"),
    ] {
        let error = group.run(&format!("{command} --colour red")).unwrap_err();
        assert!(error.contains("unknown setting colour"), "{command}: {error}");
    }
}

#[test]
fn presigning_follows_its_options_and_signing_erases_the_secret() {
    let group = Group::new("presign-options", "shamir", 4);
    group.together(&[0, 1, 2, 3], "keygen --threshold 2").unwrap();
    // These end before any connection is made.
    assert_eq!(group.run("presign --committee 0,1,2 --home 3").unwrap(), "");
    assert!(group.run("presign --count 0 --home 0").unwrap_err().contains("batch size"));
    assert!(
        group.run("sign-v3 --message message --signature out --home 0").unwrap_err().contains("variant v3")
    );
    let error = group.run("sign-v3 --message message,other --signature out --home 0").unwrap_err();
    assert!(error.contains("its own signature file"));

    let command = |party| format!("presign --committee 0,1,2 --round-price {} --home {party}", party / 2);
    assert!([0, 1, 2].map(|party| group.start(&command(party))).map(finish).iter().all(Result::is_err));
    let name =
        group.together(&[0, 1, 2], "presign --committee 0,1,2 --nodes sketch --round-price 0").unwrap();
    assert!(group.read(&format!("0/presignatures/{name}")).len() < 1 << 16);
    group.together(&[0, 1, 2], &sign(&name, "message")).unwrap();
    assert_eq!(group.secrets_at(0), 0);
}

#[test]
fn a_configuration_is_checked_when_it_is_read() {
    let group = Group::new("configuration", "rep3", 3);
    group.run("single-keygen --public-key public --secret-key secret").unwrap();
    let config = String::from_utf8(group.read("0/config")).unwrap();
    let guests = |names: &mut dyn Iterator<Item = String>| {
        let guests = names.map(|name| name + "@127.0.0.1:1").collect::<Vec<_>>().join(",");
        group.run(&format!("confirm --public-key public --home 0 --guests {guests}")).unwrap_err()
    };
    assert!(guests(&mut ["member-1".into()].into_iter()).contains("a name of its own"));
    assert!(guests(&mut (0..30).map(|guest| guest.to_string())).contains("at most 32"));
    for (changed, complaint) in [
        (config.clone() + "colour = red", "unknown setting"),
        (config.replace("y = 0", "y = 3"), "no address"),
    ] {
        group.write("0/config", changed);
        assert!(group.run("list --home 0").unwrap_err().contains(complaint));
    }
}

#[test]
fn a_party_outside_the_committee_of_a_v3_signature_is_told_so() {
    let group = Group::new("outside", "shamir", 4);
    group.together(&[0, 1, 2, 3], "keygen --variant v3 --threshold 2").unwrap();
    let error = group.run("sign-v3 --committee 0,1,2 --message message --signature out --home 3");
    assert!(error.unwrap_err().contains("do not match the configuration"));
}

#[test]
fn a_server_checks_its_key_and_each_request_before_it_connects() {
    let group = Group::for_service("early", "");
    let mut party = group.serve(0, "./yes");
    let call = Call::Presign { name: [0; 32], request: Request::new(PartySet::all(3), PartySet::all(3), 0) };
    assert!(answer(&mut *group.call(0), call).unwrap().is_none());
    party.0.kill().unwrap();
    assert!(party.error().contains("batch size"));

    let v3 = Group::new("early-v3", "rep3", 3);
    v3.together(&[0, 1, 2], "keygen --variant v3 --threshold 2").unwrap();
    assert!(v3.serve(0, "sign-everything").error().contains("variant prime"));
}

#[test]
fn a_server_reports_the_costs_of_presigning() {
    let group = Group::for_service("server-report", "");
    let _servers = [0, 1, 2].map(|party| group.serve(party, &format!("./yes --report report-{party}")));
    assert!(presign(&mut [0, 1, 2].map(|party| group.call(party)), 0, 1).iter().all(Option::is_some));
    assert!(group.read("report-0").starts_with(br#"{"party":0,"#));
}
