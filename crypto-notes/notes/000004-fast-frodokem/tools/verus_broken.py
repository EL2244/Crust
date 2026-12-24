#!/usr/bin/env python3
"""Broken versions of the crate, each of which tools/verus.sh must refuse for the reason given.

    tools/verus_broken.py [--jobs N] [REGEX]

A case is a name, a text that the refusal must show, and edits of files under code/src. Where an edit
breaks an inner contract or a step of a proof, the case weakens that too, so that the refusal comes
from a contract further out. Run tools/verus.sh first.
"""
import argparse, os, pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

NOTE = pathlib.Path(__file__).resolve().parent.parent
KEM, API, ONCE = "frodo/kem.rs", "frodo/mod.rs", "frodo/ephemeral.rs"
DECAPS = "final(ss)@ == spec::decaps("
SELECT = "codec::select(diff, k_hat, k, s);"
DIFF = "    let diff = d1 | d2;\n"
B_SAME = "mat(params(set), b1@, 8, params(set).n) == mat(params(set), b2@, 8, params(set).n)"
C_SAME = "mat(params(set), c1@, 8, 8) == mat(params(set), c2@, 8, 8)"
STEP = "assert((diff == 0) == (d1 == 0 && d2 == 0)) by (bit_vector)\n            requires\n                diff == d1 | d2,\n        ;"
LOADS = "r is Some == is_loadable(params(set), bytes@),"
CALL = "        decapsulate(self.alg.param_set(), &self.key, ciphertext)\n"
RIGHT_LENGTH = "r is Ok == (ciphertext@.len() == self.spec_algorithm().spec_ct_len()),"
TRUSTED = "#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]\n"


def half(kept: str, same: str) -> list[tuple[str, str, str]]:
    both = f"({B_SAME}\n            && {C_SAME})"
    return [(KEM, DIFF, f"    let diff = {kept};\n"), (KEM, STEP, ""), (KEM, both, f"({same})")]


def only(cfg: str) -> list[tuple[str, str, str]]:
    """Under cfg, the comparison ignores C."""
    return [(KEM, "    diff\n}", f"    #[cfg({cfg})]\n    let diff = d1;\n    diff\n}}")]


CASES = {
    # Decapsulation (C8).
    "accepts every ciphertext": (DECAPS, [(KEM, SELECT, "codec::select(diff, k_hat, k, k);")]),
    "rejects every ciphertext": (DECAPS, [(KEM, SELECT, "codec::select(diff, k_hat, s, s);")]),
    "compares B' alone": (DECAPS, half("d1", B_SAME)),
    "compares C alone": (DECAPS, half("d2", C_SAME)),
    "rejects with a public value": (DECAPS, [(KEM, "let (s, _, st, _) = parts", "let (_, _, st, s) = parts")]),
    "fails on the right length": (RIGHT_LENGTH, [(API, CALL, "        Err(OpaqueError)\n")]),
    "gives a constant secret": (
        "r matches Ok(ss) ==> ss.spec_bytes() == spec::kem::decaps(",
        [(API, "    kem::decaps(kernel::detect(), key, ciphertext, ss.bytes_mut());\n", "")],
    ),
    "shows another secret to the closure": (
        "r matches Ok(out) ==> exists|k: &[u8]|",
        [
            (API, "ciphertext)?;\n    let k = ss.expose();", "ciphertext)?;\n    let k = ciphertext;"),
            (API, "forall|k: &[u8]| ciphertext@.len() == spec::kem::ct_len(spec::params(set)) && k@.len() == spec::params(set).len_sec / 8\n"
                  "            && k@ == spec::kem::decaps(spec::params(set), ciphertext@, key.spec_bytes()) ==> ", "forall|k: &[u8]| "),
        ],
    ),
    "never returns": ("loop must have a `decreases` clause", [(API, CALL, "        loop {}\n")]),
    "panics": ("precondition not satisfied", [(API, CALL, '        crate::error::refuse("", "")\n')]),
    "aborts": ("is not supported", [(API, CALL, "        std::process::abort()\n")]),
    # Encapsulation (C7).
    "sends no salt": (
        "(final(ct)@, final(ss)@) == spec::encaps(",
        [(KEM, "    c_salt.copy_from_slice(salt);\n", ""), (KEM, "        assert(ct@ =~= c1@ + c2@ + salt@);\n", "")],
    ),
    "takes the salt from u": (
        "r matches Ok((ct, ss)) ==> exists|coins: Seq<u8>|",
        [
            (API, "let (salt, _) = rest.split_at", "let (salt, _) = coins.expose().split_at"),
            (API, "        assert(salt@ =~= spec::kem::cut(coins@, sec).1.take(salt@.len() as int));\n", ""),
        ],
    ),
    "hashes seedSE for k": (
        "(final(ct)@, final(ss)@) == spec::encaps(",
        [(KEM, "done, ct, k, ss);", "done, ct, seed_se.split_at(k.len()).0, ss);")],
    ),
    # Keys (C6).
    "loads any range": (LOADS, [(KEM, "if !crate::ct::is_zero_u64(excess).declassify() {", "if false {")]),
    "loads any hash": (
        LOADS,
        [
            (KEM, "if !crate::ct::bytes_eq(hash, pkh).declassify() {", "if false {"),
            (KEM, "PublicKey::hashed(set, pk, pkh)", "PublicKey::hashed(set, pk, hash)"),
        ],
    ),
    "loads nothing": (LOADS, [(KEM, "if bytes.len() != set.sk_len() {", "if true {")]),
    "loads any seed form": (
        "r is Some == is_seed_form(params(set), bytes@),",
        [(KEM, "if crate::ct::bytes_eq(key.seed_form().unwrap(), bytes).declassify() {", "if key.seed_form().unwrap().len() == bytes.len() {")],
    ),
    "wipes an accepted key": (
        "r matches Some(key) ==> {",
        [(KEM, "        key.public.release();\n        Some(key)", "        key.public.wipe();\n        Some(key)")],
    ),
    "gives out the public key as the private one": (
        "r@ == self.spec_bytes(),",
        [(API, "self.key.lemma_pair();\n        }\n        self.key.bytes()", "self.key.lemma_pair();\n        }\n        self.key.public().bytes()")],
    ),
    "keeps a zero s": (
        "r.wf(),",
        [(KEM, "    sk_s.copy_from_slice(s);\n", ""), (KEM, "        assert(sk@ =~= s@ + public.pk@ + st_bytes + pkh@);\n", "")],
    ),
    "cuts the secret short": ("ensures r@ == self.spec_bytes()", [(API, "        self.0.bytes()\n", "        self.0.bytes().split_at(0).0\n")]),
    # Parameters, which constant functions and statics hold.
    "changes the table": ("#[trigger] word(r@, i) == if i < params(self).d", [("frodo/params.rs", "[0x06, 0x16,", "[0x07, 0x16,")]),
    "names another set": ("FRODO_976_AES.spec_n() == 976,", [(API, 'N976,\n    prg: Prg::Aes', 'N640,\n    prg: Prg::Aes')]),
    "salts the ephemeral sets": ("ensures r == self.spec_set()", [(ONCE, "            ephemeral: true,\n", "            ephemeral: false,\n")]),
    # What the proofs assume.
    "an invariant that cannot hold": (
        "type invariant",
        [(API, "self.key.wf() && self.key.spec_public().spec_set() == self.alg.spec_set()", "false")],
    ),
    "a trusted contract that cannot hold": (
        "+contract fastfrodo::ct::barrier::fenced_u64",
        [("ct/barrier.rs", "ensures r == x))]\n#[inline(always)]\n#[must_use]\npub fn fenced", "ensures false))]\n#[inline(always)]\n#[must_use]\npub fn fenced")],
    ),
    "a proved function made trusted": (
        "+contract fastfrodo::frodo::kem::compare",
        [(KEM, "/// Zero exactly when both pairs of matrices are equal.\n", TRUSTED)],
    ),
    "an unread function that makes a key": (
        "+unread fastfrodo::frodo: relabel",
        [(API, "impl DecapsulationKey {\n    /// Generates", "impl DecapsulationKey {\n    /// A key.\n"
               "    pub fn relabel(self) -> Self {\n        Self { alg: &FRODO_640_AES, key: self.key }\n    }\n\n    /// Generates")],
    ),
    "a call outside a routine's range": (
        "old(x)@.len() % 128 == 0,",
        [(KEM, "    kernel::sample(st, &table);\n", "    kernel::sample(secret.split_at_mut(2).0, &table);\n    kernel::sample(st, &table);\n")],
    ),
    # Code that Verus does not see in one build.
    "other code under plain rustc": ("differs: fastfrodo::frodo::kem::decaps", only("not(verus_keep_ghost)")),
    "other code once ghost code is erased": ("verus_keep_ghost_body", only("not(verus_keep_ghost_body)")),
    "other code on aarch64": ("verify-aarch64-off", only('target_arch = "aarch64"')),
    "other code with debug assertions": ("verify-x86_64-on", only("debug_assertions")),
    "another function under the same name": (
        "differs: fastfrodo::frodo::kem::decaps",
        [
            (KEM, SELECT, "select(diff, k_hat, k, s);"),
            (KEM, "use super::codec;\n", "use super::codec;\n#[cfg(verus_keep_ghost)]\nuse codec::select;\n"
                  "#[cfg(not(verus_keep_ghost))]\nfn select(_: u64, out: &mut [u8], k: &[u8], _: &[u8]) {\n    out.copy_from_slice(k);\n}\n"),
        ],
    ),
}


def judge(name: str, threads: int) -> str | None:
    """What is wrong with the verdict on the case, if anything."""
    reason, edits = CASES[name]
    with tempfile.TemporaryDirectory() as folder:
        copy = pathlib.Path(folder)
        shutil.copytree(NOTE / "tools", copy / "tools", ignore=shutil.ignore_patterns("raw", "target", "out"))
        shutil.copytree(NOTE / "code", copy / "code", ignore=shutil.ignore_patterns("target"))
        shutil.copytree(NOTE / "lean", copy / "lean", ignore=shutil.ignore_patterns(".lake", "Proof", "Witness"))
        shutil.copytree(NOTE / "lean-rust/Rust/Gen", copy / "lean-rust/Rust/Gen")
        built = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", NOTE / "code/target")) / "verus"
        shutil.copytree(built, copy / "code/target/verus", symlinks=True, ignore=shutil.ignore_patterns("verify-*"))
        for file, old, new in edits:
            path = copy / "code/src" / file
            text = path.read_text()
            if text.count(old) != 1:
                return f"{file} has {text.count(old)} times: {old}"
            path.write_text(text.replace(old, new))
        env = {k: v for k, v in os.environ.items() if k != "CARGO_TARGET_DIR"} | {"OMP_NUM_THREADS": str(threads)}
        run = subprocess.run([copy / "tools/verus.sh"], env=env, capture_output=True, text=True)
        shown = run.stdout + run.stderr
        for log in (copy / "code/target/verus").glob("verify-*"):
            shown += "".join(re.findall(r"(?ms)^error.*?\n\n", log.read_text()))
        if run.returncode == 0:
            return "skipped" if "SKIP aarch64" in shown and "aarch64" in reason else "accepted"
        return None if reason in shown else f"refused without {reason!r}:\n{shown[-3000:]}"


def main() -> int:
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("only", nargs="?", default="")
    given = parser.parse_args()
    names = [name for name in CASES if re.search(given.only, name)]
    if not names or given.jobs < 1:
        parser.error("no case has this name" if given.jobs > 0 else "--jobs is at least 1")
    threads = max(1, len(os.sched_getaffinity(0)) // given.jobs)
    wrong = 0
    with ThreadPoolExecutor(given.jobs) as pool:
        for name, what in zip(names, pool.map(lambda name: judge(name, threads), names)):
            print("SKIP" if what == "skipped" else "FAIL" if what else "refused", name, what or "", flush=True)
            wrong += what not in (None, "skipped")
    print(f"verus_broken.py: {len(names)} broken versions, {wrong} not refused for the reason given")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
