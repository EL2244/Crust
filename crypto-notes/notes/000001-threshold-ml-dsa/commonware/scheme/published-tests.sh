#!/usr/bin/env bash
# Runs the tests that the published commonware-consensus 2026.10.0 holds for each of its certificate schemes, on the
# list scheme. It copies the published crate to FOLDER, lays this crate's source into the copy as a module, and makes
# lists the fixture of the generic tests of Simplex and of the aggregation engine. As a control, one test also runs
# on a backend that accepts each signature, and must fail.
#
# Use: published-tests.sh FOLDER    (a copy that an earlier run left in FOLDER/consensus is deleted first)
set -euo pipefail
ws=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "${1:?a folder for the copy}"
copy=$(cd "$1" && pwd)/consensus
[ ! -e "$copy" ] || [ -e "$copy/.published-tests" ] || { echo "$copy was not written by this script" >&2; exit 2; }

published=$(cd "$ws" && cargo metadata --locked --format-version 1 | python3 -c '
import json, os, sys
packages = json.load(sys.stdin)["packages"]
print(next(os.path.dirname(p["manifest_path"]) for p in packages if p["name"] == "commonware-consensus"))')
rm -rf "$copy"
mkdir "$copy" && touch "$copy/.published-tests"
cp -r "$published/." "$copy"
cp "$ws/Cargo.lock" "$ws/rust-toolchain.toml" "$copy/"

python3 - "$ws" "$copy" <<'E'
import os, sys
ws, copy = sys.argv[1:]
here = "crate::simplex::scheme::lists"
os.mkdir(copy + "/src/simplex/scheme/lists")
for name in os.listdir(ws + "/scheme/src"):
    text = open(ws + "/scheme/src/" + name).read()
    text = text.replace("crate::", here + "::").replace("commonware_consensus::", "crate::")
    text = text.replace('feature = "aws-lc"', "any()")
    open(copy + "/src/simplex/scheme/lists/" + name.replace("lib.rs", "mod.rs"), "w").write(text)

def append(path, text):
    open(copy + "/" + path, "a").write(text)

def fixtures(path, lines):
    text = open(copy + "/" + path).read()
    start = text.index("=> {", text.index("macro_rules! for_each_fixture")) + 4
    calls = "".join("\n$cb!($($args)*, " + line + ");" for line in lines)
    open(copy + "/" + path, "w").write(text[:start] + calls + "\n" + text[text.index("};", start):])

append("src/simplex/scheme/mod.rs", "\n#[cfg(test)]\npub mod lists;\n")
append("src/simplex/scheme/lists/mocks.rs", """
use super::Plain;
use chain_core::{KEY, SIGNATURE};

pub fn items<R: CryptoRng>(rng: &mut R, name: &[u8], n: u32) -> Fixture<aggregation::Scheme<PublicKey, Plain>> {
    aggregation(rng, name, n, aggregation::Purpose::Item)
}

#[derive(Clone, Debug)]
pub struct Blind;

impl Backend for Blind {
    type Secret = <Plain as Backend>::Secret;
    type Public = ();
    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) { Plain::generate(seed) }
    fn expand(_: &[u8; KEY]) {}
    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] { Plain::sign(secret, message) }
    fn verify(_: &(), _: &[u8], _: &[u8]) -> bool { true }
}
""")
simplex = "%s, RoundRobin, " + here + "::mocks::simplex::<" + here + "::%s, _>, RoundRobin::default()"
fixtures("src/simplex/mod.rs", [simplex % ("lists", "Plain"), simplex % ("blind", "mocks::Blind")])
fixtures("src/aggregation/mod.rs", ["lists, " + here + "::mocks::items"])
append("Cargo.toml", """
[dependencies.chain-core]
path = "%s/core"
[dependencies.ct]
path = "%s/../code/common/ct"
[dependencies.mldsa]
path = "%s/../code/common/mldsa"
[dependencies.ml-dsa]
version = "0.1.2"
features = ["zeroize"]
[dependencies.zeroize]
version = "1.9"
[workspace]
[profile.test]
opt-level = 1
debug = false
[profile.test.package."*"]
opt-level = 3
""" % (ws, ws, ws))
E

cd "$copy"
export RUSTFLAGS="--cap-lints warn"
cargo test --features mocks --lib -- _lists 2>&1 | grep -E '^error|^test ' | tee tests.log
grep -q '^test result: ok. [1-9]' tests.log || { echo "no test ran"; exit 1; }
control=$(cargo test --features mocks --lib -- test_invalid_blind 2>&1 || true)
if ! grep -q '^test result: FAILED. 0 passed; 1 failed' <<<"$control"; then
  echo "the control did not fail, so this run shows nothing"
  exit 1
fi
echo "the control failed, as it must"
