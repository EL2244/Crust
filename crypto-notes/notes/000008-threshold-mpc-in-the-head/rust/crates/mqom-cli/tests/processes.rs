//! The commands of `tmqom`, with each party in its own process.

use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;
use tf_core::prg::os_random;

/// A directory with one subdirectory for each of three parties, and a 2-of-3 key.
struct Group(PathBuf);

impl Group {
    fn new(rule: &str) -> Self {
        let group = Self::without_key(rule);
        group.run(&[0, 1, 2], "keygen --threshold 2").into_iter().for_each(|result| drop(result.unwrap()));
        group
    }

    fn without_key(rule: &str) -> Self {
        let [a, b, c] = os_random();
        let group = Self(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("group-{a}-{b}-{c}")));
        // On an address of the group's own, nobody else takes a port. The ports are not probed, since
        // another test's child could inherit the listener.
        let addresses = [0, 1, 2].map(|i| format!("127.{}.{b}.{c}:{}", 1 + a % 250, 21_000 + i)).join(",");
        for i in 0..3 {
            fs::create_dir_all(group.0.join(i.to_string())).unwrap();
            let config = format!(
                "party = {i}\nmembers = a,b,c\naddresses = {addresses}\nreuse-rule = {rule}\ntimeout = 5\n"
            );
            group.write(&format!("{i}/config"), config);
            for j in 0..i {
                let key = os_random::<32>();
                group.write(&format!("{i}/channel-{j}.key"), key);
                group.write(&format!("{j}/channel-{i}.key"), key);
            }
        }
        group.write("message", "hello");
        group.write("other", "goodbye");
        group
    }

    fn write(&self, name: &str, contents: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), contents).unwrap();
    }

    /// Replaces text in the configuration of these parties.
    fn reconfigure(&self, parties: &[usize], old: &str, new: &str) {
        for name in parties.iter().map(|i| format!("{i}/config")) {
            self.write(&name, fs::read_to_string(self.0.join(&name)).unwrap().replace(old, new));
        }
    }

    /// Runs a command in the directory of each of `parties`, and returns its output or its error.
    fn run(&self, parties: &[usize], arguments: &str) -> Vec<Result<String, String>> {
        let start = |i: &usize| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_tmqom"));
            command.args(arguments.split(' ')).args(["--home", "."]).current_dir(self.0.join(i.to_string()));
            command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
        };
        let finish = |child: std::process::Child| {
            let output = child.wait_with_output().unwrap();
            let text = |bytes| String::from_utf8(bytes).unwrap().trim().to_string();
            if output.status.success() { Ok(text(output.stdout)) } else { Err(text(output.stderr)) }
        };
        parties.iter().map(start).collect::<Vec<_>>().into_iter().map(finish).collect()
    }

    fn all_fail(&self, parties: &[usize], arguments: &str, reason: &str) -> bool {
        self.run(parties, arguments)
            .iter()
            .all(|result| matches!(result, Err(error) if error.contains(reason)))
    }

    fn presign(&self) -> String {
        self.run(&[0, 1, 2], "presign").into_iter().reduce(Result::and).unwrap().unwrap()
    }

    fn signed(&self, party: usize, message: &str) -> bool {
        // The benchmark driver names a variant, which is ignored.
        let arguments = format!(
            "verify --public-key {party}/public.key --message {message} --signature {party}/sig --variant x"
        );
        let mut command = Command::new(env!("CARGO_BIN_EXE_tmqom"));
        command.args(arguments.split(' ')).current_dir(&self.0).output().unwrap().status.success()
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn sign(name: &str, message: &str) -> String {
    format!("sign --presignature {name} --message ../{message} --signature sig")
}

const RULE: &str = "the rule for single use";

#[test]
fn only_the_allotted_quorum_signs_and_only_once() {
    let group = Group::new("allot");
    let line = group.presign();
    let (name, quorum) = line.split_once(' ').unwrap();
    let quorum: Vec<usize> = quorum.split(',').map(|member| member.parse().unwrap()).collect();
    let other = [quorum[0], 3 - quorum[0] - quorum[1]];
    let elsewhere = format!("{} --signers {},{}", sign(name, "other"), other[0], other[1]);
    assert!(group.all_fail(&other, &elsewhere, RULE));
    // The rule is the one under which the presignature was made.
    group.reconfigure(&[0, 1, 2], "allot", "external");
    assert!(group.all_fail(&other, &elsewhere, RULE));

    assert!(group.run(&quorum, &sign(name, "message")).iter().all(Result::is_ok));
    assert!(group.signed(quorum[1], "message") && !group.signed(quorum[1], "other"));
    assert!(group.all_fail(&quorum, &sign(name, "other"), name));
    // The signers have erased it, and the third holder still has it.
    assert!(group.all_fail(&quorum, &format!("discard --presignature {name}"), "unknown"));
    assert!(group.run(&other[1..], &format!("discard --presignature {name}"))[0].is_ok());
    assert!(group.all_fail(&other[1..], &format!("discard --presignature {name}"), "unknown"));
}

#[test]
fn a_failed_attempt_binds_the_presignature() {
    let group = Group::new("overlap");
    let name = group.presign();
    assert!(group.all_fail(&[0, 1], &format!("{} --signers 0,1", sign(&name, "message")), RULE));
    // With a damaged public part the tickets are false, so the attempt ends after round 1.
    let paths = [0, 1, 2].map(|i| format!("{i}/presignatures/{name}"));
    let public = fs::read(group.0.join(&paths[0])).unwrap();
    let mut damaged = public.clone();
    damaged[public.len() - 16 * 2 * (13 + 137)] ^= 1;
    paths.iter().for_each(|path| group.write(path, &damaged));
    assert!(group.all_fail(&[0, 1, 2], &sign(&name, "message"), "the MAC of the ticket"));
    paths.iter().for_each(|path| group.write(path, &public));

    assert!(group.all_fail(&[0, 1, 2], &sign(&name, "other"), "another message"));
    assert!(group.run(&[0, 1, 2], &sign(&name, "message")).iter().all(Result::is_ok));
    assert!(group.signed(0, "message"));
}

#[test]
fn all_presignatures_can_be_discarded_bound_or_not() {
    let group = Group::new("external");
    let lines = group.run(&[0, 1, 2], "presign --count 3").remove(0).unwrap();
    let names: Vec<_> = lines.lines().collect();
    // The output exists, so the first is bound and kept. The second has lost its public part.
    let kept = format!("{} --signers 0,1", sign(names[0], "message")).replace("sig ", "config ");
    assert!(group.all_fail(&[0, 1], &kept, "exists"));
    fs::remove_file(group.0.join(format!("0/presignatures/{}", names[1]))).unwrap();
    for _ in 0..2 {
        assert!(group.run(&[0], "discard --presignature all")[0].is_ok());
    }
    for name in names {
        assert!(group.all_fail(&[0], &format!("discard --presignature {name}"), "unknown"));
    }
    assert_eq!(group.0.join("0/presignatures").read_dir().unwrap().count(), 0);
    assert!(fs::read(group.0.join("0/store")).unwrap()[1024..].iter().all(|&byte| byte == 0));
}

#[test]
fn rules_and_members_cannot_differ_or_change() {
    let group = Group::new("overlap");
    assert!(group.all_fail(&[0], "keygen --threshold 2", "already"));
    assert_eq!(group.0.join("0/share.key").metadata().unwrap().mode() & 0o077, 0);
    group.reconfigure(&[2], "overlap", "allot");
    assert!(group.all_fail(&[0, 1, 2], "presign", "agreement on the session"));
    group.reconfigure(&[2], "reuse-rule = allot", "");
    assert!(group.all_fail(&[2], "presign", "reuse-rule"));
    for members in ["b,a,c", "d,b,c"] {
        group.reconfigure(&[0], "a,b,c", members);
        assert!(group.all_fail(&[0], "presign", "does not match"));
        group.reconfigure(&[0], members, "a,b,c");
    }
    group.reconfigure(&[0, 1], "a,b,c", "a,b,d");
    assert!(group.all_fail(&[0, 1], "presign", "does not match"));
    for members in ["a,b,b", "a,,c", "a,b"] {
        group.reconfigure(&[0], "a,b,d", members);
        assert!(group.all_fail(&[0], "presign", "a name of their own"));
        group.reconfigure(&[0], members, "a,b,d");
    }
    group.reconfigure(&[1], "party = 1\nmembers = a,b,d", "party = 0\nmembers = a,b,c");
    assert!(group.all_fail(&[1], "presign", "does not match"));
}

#[test]
fn a_name_has_one_spelling_and_outputs_replace_nothing() {
    let group = Group::new("external");
    let name = group.presign();
    let command = |name: &str| format!("{} --signers 0,1", sign(name, "message"));
    assert!(group.all_fail(&[0], &command(&name.to_uppercase()), "invalid presignature name"));
    assert!(group.all_fail(&[0], &sign(&name, "message"), "signers is missing"));
    // The public part cannot choose another presignature.
    let path = |name: &str| group.0.join(format!("0/presignatures/{name}"));
    let [second, third] = [group.presign(), group.presign()];
    fs::copy(path(&third), path(&second)).unwrap();
    assert!(
        group.run(&[0, 1], &command(&second))[0].as_ref().is_err_and(|e| e.contains("another presignature"))
    );

    let share = fs::read(group.0.join("0/share.key")).unwrap();
    assert!(group.all_fail(&[0, 1], &command(&name).replace("sig ", "share.key "), "exists"));
    assert_eq!(fs::read(group.0.join("0/share.key")).unwrap(), share);
    fs::rename(group.0.join("0/presignatures"), group.0.join("elsewhere")).unwrap();
    std::os::unix::fs::symlink("../elsewhere", group.0.join("0/presignatures")).unwrap();
    assert!(group.run(&[0, 1, 2], "presign")[0].as_ref().is_err_and(|error| error.contains("link")));
}

#[test]
fn parties_with_different_members_or_channel_keys_do_not_connect() {
    let group = Group::without_key("allot");
    group.reconfigure(&[2], "a,b,c", "a,b,d");
    assert!(group.run(&[0, 1, 2], "keygen --threshold 2").iter().all(Result::is_err));
    group.reconfigure(&[2], "a,b,d", "a,b,c");
    group.write("2/channel-0.key", [0; 32]);
    assert!(group.run(&[0, 1, 2], "keygen --threshold 2").iter().all(Result::is_err));
    assert!((0..3).all(|i| !group.0.join(format!("{i}/share.key")).exists()));
}

#[test]
fn products_are_checked_and_a_key_can_be_confirmed_again() {
    let group = Group::new("allot");
    assert!(group.run(&[0, 1, 2], "presign --report costs").iter().all(Result::is_ok));
    assert!(
        fs::read_to_string(group.0.join("0/costs")).unwrap().contains(r#""stage":"open","activity":"check""#)
    );
    let public = fs::read(group.0.join("0/public.key")).unwrap();
    fs::remove_file(group.0.join("0/public.key")).unwrap();
    assert!(group.run(&[0], "confirm")[0].is_err() && !group.0.join("0/public.key").exists());
    assert!(group.run(&[0, 1, 2], "confirm").iter().all(Result::is_ok));
    assert_eq!(fs::read(group.0.join("0/public.key")).unwrap(), public);
}

#[test]
fn no_public_key_is_written_unless_all_have_saved_their_shares() {
    let group = Group::without_key("allot");
    std::os::unix::fs::symlink("nowhere", group.0.join("2/share.key")).unwrap();
    assert!(group.run(&[0, 1, 2], "keygen --threshold 2").iter().all(Result::is_err));
    assert!(group.0.join("0/share.key").exists());
    assert!((0..3).all(|i| !group.0.join(format!("{i}/public.key")).exists()));
}

#[test]
fn unknown_options_and_parties_are_refused() {
    let group = Group::new("external");
    let name = group.presign();
    for command in
        ["keygen --threshold 2", "confirm", "presign", &sign(&name, "message"), "discard --presignature all"]
    {
        assert!(group.all_fail(&[0], &format!("{command} --unknown 1"), "unknown setting"));
    }
    let verify = "verify --public-key public.key --message config --signature config";
    assert!(group.all_fail(&[0], verify, "unknown setting home"));
    let signers = |list: &str| format!("{} --signers {list}", sign(&name, "message"));
    assert!(group.all_fail(&[0], &signers("0,3"), "lists a party that has no address"));
    assert!(group.all_fail(&[0], &signers("1,2"), "does not take part"));
}

#[test]
fn a_configuration_names_3_to_32_members_and_active_security() {
    let group = Group::without_key("allot");
    let error = |party: usize, members: usize, more: &str| {
        let list = |item: &dyn Fn(usize) -> String| (0..members).map(item).collect::<Vec<_>>().join(",");
        let (names, addresses) = (list(&|i| format!("m{i}")), list(&|i| format!("127.0.0.1:{}", 1 + i)));
        group.write(
            "0/config",
            format!("party = {party}\nmembers = {names}\naddresses = {addresses}\n{more}"),
        );
        group.run(&[0], "discard --presignature all").remove(0).unwrap_err()
    };
    // An accepted configuration fails later, for want of a key.
    for (party, members, more, reason) in [
        (0, 2, "", "a name of their own"),
        (2, 3, "security = malicious-128", "share.key"),
        (31, 32, "", "share.key"),
        (0, 33, "", "a name of their own"),
        (3, 3, "", "this party has no address"),
        (0, 3, "security = semi-honest", "security must be"),
    ] {
        assert!(error(party, members, more).contains(reason), "{members} members, {more}");
    }
}

/// The values of `field` in a line of the report.
fn values(line: &str, field: &str) -> Vec<f64> {
    let value = |rest: &str| rest.split([',', '}']).next().unwrap().parse().unwrap();
    line.split(&format!(r#""{field}":"#)).skip(1).map(value).collect()
}

#[test]
fn reports_charge_each_cost_to_its_stage() {
    let group = Group::without_key("allot");
    let report = |command: &str| {
        assert!(group.run(&[0, 1, 2], &format!("{command} --report costs")).iter().all(Result::is_ok));
        let text = fs::read_to_string(group.0.join("2/costs")).unwrap();
        fs::remove_file(group.0.join("2/costs")).unwrap();
        text
    };
    assert!(report("keygen --threshold 2").contains(r#""stage":"store""#));
    let text = report("presign --signers 0,1 --sessions 2");
    let [first, second] = text.lines().collect::<Vec<_>>().try_into().unwrap();
    assert!(second.contains(r#""costs":[{"stage":"connect""#) && second.contains(r#""stage":"store""#));
    assert!(values(second, "cpu")[0] < values(first, "cpu").iter().sum());
    let peak = values(second, "peak_memory")[0];
    assert!(peak > 1e6 && peak % 1024.0 == 0.0);
    // Connecting includes the wait for a party that is a second late, and ends with a round. A round takes 0.2 s here.
    group.reconfigure(&[0, 1, 2], "timeout", "network = 1000mbit-400ms\ntimeout");
    let config = fs::read_to_string(group.0.join("2/config")).unwrap();
    let port: u16 = config.rsplit(':').next().unwrap().lines().next().unwrap().parse().unwrap();
    let listening = format!(":{port:04X} 00000000:0000 0A");
    std::thread::scope(|scope| {
        let early = scope.spawn(|| group.run(&[1, 2], "confirm --report costs"));
        while !early.is_finished() && !fs::read_to_string("/proc/net/tcp").unwrap().contains(&listening) {
            std::thread::sleep(Duration::from_millis(10));
        }
        std::thread::sleep(Duration::from_secs(1));
        group.run(&[0], "confirm")
    });
    let text = fs::read_to_string(group.0.join("2/costs")).unwrap();
    let wall = values(&text, "wall");
    assert!(values(&text, "rounds")[0] == 1.0 && wall[0] > 1.0 && wall.iter().sum::<f64>() > 1.35);
}
