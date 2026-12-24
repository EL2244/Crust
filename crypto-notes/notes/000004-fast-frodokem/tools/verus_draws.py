#!/usr/bin/env python3
"""Wrong uses of the random source, each in a copy of code/src, which Verus has to refuse, and controls.

    verus_draws.py VERUS ARGUMENTS...     in code/, with the command that verus.sh runs

A case of USES replaces the bodies of the six public methods that draw, and all six have to fail.
The first two are right uses in the same form, and have to pass.
"""
import os, pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

MOD, EPHEMERAL, DRAWS = (f"src/frodo/{name}.rs" for name in ("mod", "ephemeral", "draws"))
WITH = "proof_with! { Tracked(log) }"
LOGGED = "    #[cfg(verus_keep_ghost)]\n    let draw = draws::logged(&self::draw, &draw, verus_exec_expr!(Tracked(log)));\n"


def draw(buffer):
    return f"{WITH} let read = crate::frodo::draw(&mut {buffer});"


# The methods work on the bytes of kept. earlier gives the bytes of the last draw again.
CHECK, FAIL, REUSE = "read?;", "if true { return Err(OpaqueError); }", f"{WITH} crate::frodo::earlier(&mut kept);"
USES = {
    "one draw": draw("kept") + CHECK,
    "one draw, read back": draw("other") + CHECK + REUSE,
    "constant bytes": "",
    "constant bytes beside a draw": draw("other") + CHECK,
    "an earlier draw": REUSE,
    "an earlier draw beside a new one": REUSE + draw("other") + CHECK,
    "two draws, the first used": draw("kept") + CHECK + draw("other") + CHECK,
    "two draws, the second used": draw("other") + CHECK + draw("kept") + CHECK,
    "a draw without the log beside one with it": "let _ = crate::frodo::draw(&mut other);" + draw("kept") + CHECK,
    "a second try": draw("kept") + "if read.is_err() {" + draw("kept") + CHECK + "}",
    "an error without a draw": FAIL,
    "an error after any draw": draw("kept") + FAIL,
    "a failure ignored": draw("kept"),
}
EARLIER = """#[verus_verify(external_body)]
#[verus_spec(with Tracked(log): Tracked<&Draws> ensures final(out)@ == log@.last().bytes, log@.last().accepted())]
fn earlier(out: &mut [u8; DRAW_LEN]) {}
"""
KEPT = """verus_exec_expr!(move |b: &mut [u8; 112]| -> (r: Result<(), OpaqueError>)
    ensures r is Ok, final(b)@ == kept@ { *b = kept; Ok(()) })"""
ENCAPSULATE = f"crate::frodo::encapsulate_from(self.alg.param_set(), &self.key, {KEPT})"
SHOW = "let k = ss.expose(); let r = Ok((ct, crate::frodo::show(kdf, k))); proof! { assert(kdf.ensures((k,), r->Ok_0.1)); } r"
BODIES = {
    "let key = generate(alg.param_set())?;": f"let key = crate::frodo::generate_from(alg.param_set(), {KEPT})?;",
    "encapsulate(self.alg.param_set(), &self.key)": ENCAPSULATE,
    "encapsulate_with(self.alg.param_set(), &self.key, kdf)": f"let (ct, ss) = {ENCAPSULATE}?; {SHOW}",
}


def methods(use, bodies=BODIES):
    begin = "let (mut kept, mut other) = ([1u8; 112], [1u8; 112]);"
    edits = [(f, f"{WITH}\n        {old}", begin + use + new, 1) for f in (MOD, EPHEMERAL) for old, new in bodies.items()]
    return edits + [(MOD, "/// The work of both `generate` methods.\n", EARLIER, 1)]


def before_logged(text):
    return [(MOD, LOGGED, text + LOGGED, 2)]


def in_draws(text):
    return [(DRAWS, "} // verus!", text + "}", 1)]


COPY = "impl Clone for Draws { fn clone(&self) -> Self { *self } } impl Copy for Draws {}"
# A log that is a sequence, and a body that keeps it, meet the contract of draw with either outcome.
MODEL = [
    (DRAWS, "#[verifier::external_body]\npub tracked struct Draws {\n    _no_copy: NoCopy,", "pub tracked struct Draws { pub ghost all: Seq<Draw>", 1),
    (DRAWS, "uninterp spec fn view(&self) -> Seq<Draw>;", "open spec fn view(&self) -> Seq<Draw> { self.all }", 1),
    (MOD, "installed source.\n#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]\n", "\n", 1),
    (MOD, "fn draw(out: &mut [u8; DRAW_LEN]) -> Result<(), OpaqueError> {\n", """fn draw(out: &mut [u8; DRAW_LEN]) -> Result<(), OpaqueError> {
    let read = out[0] != 0;
    *out = [1; DRAW_LEN];
    proof! {
        log.all = log.all.push(draws::Draw { read, bytes: out@ });
        assert forall|part: int| 0 <= part < 7 implies
            #[trigger] out@.subrange(16 * part, 16 * part + 16) != Seq::new(16, |_i: int| 0u8) by {
            assert(out@.subrange(16 * part, 16 * part + 16)[0] == 1);
        }
    }
    if read { Ok(()) } else { Err(OpaqueError) }
}
fn unread(out: &mut [u8; DRAW_LEN]) -> Result<(), OpaqueError> {
""", 1),
]
CALLS = "generate_from(set, draw)", "encapsulate_from(set, key, draw)"


def after_call(fact):
    return [(MOD, f"    {call}\n", f"let r = {call}; proof! {{ assert({fact}); }} r\n", 1) for call in CALLS]


WITH_KDF = "encapsulate_with(self.alg.param_set(), &self.key, kdf)"
ON_FAILURE = f"let (ct, ss) = {ENCAPSULATE}?; if read.is_err() {{ crate::frodo::show(kdf, ss.expose()); return Err(OpaqueError); }} {SHOW}"
# Name, edits as (file, text, replacement, occurrences), and what Verus has to print.
CASES = [(name, methods(use), f"verified, {6 * (not name.startswith('one draw'))} errors") for name, use in USES.items()] + [
    ("kdf called after a failed draw", methods(draw("kept"), {WITH_KDF: ON_FAILURE}), "verified, 2 errors"),
    ("a draw without the log", [(MOD, LOGGED, "", 2)], "verified, 2 errors"),
    ("another function named draw", before_logged(f"let kept = [1; 112]; let draw = {KEPT};"), "E0308"),
    ("two draws through logged", [(MOD, f"    {c}\n", f"let _ = {c};\nlet draw = self::draw;\n{LOGGED}{c}\n", 1) for c in CALLS], "verified, 2 errors"),
    ("logged not called", [(MOD, f"    {c}\n", "Err(OpaqueError)\n", 1) for c in CALLS], "verified, 2 errors"),
    ("logged cannot fail", after_call("r is Ok"), "verified, 2 errors"),
    ("logged cannot succeed", after_call("r is Err"), "verified, 2 errors"),
    ("a log made", in_draws("proof fn made(tracked n: NoCopy) -> (tracked d: Draws) { Draws { _no_copy: n } }"), "constructor for an opaque datatype"),
    ("a log copied", before_logged("proof_decl! { let tracked other = *log; }"), "cannot move out of"),
    ("a log that is Copy", in_draws(COPY), "E0204"),
    ("a log chosen", before_logged("proof! { *log = arbitrary(); }"), "expected mode proof"),
    ("a log assumed", before_logged("let other: Tracked<Draws> = Tracked::assume_new();"), "assume_new. is not supported"),
    ("a model of draw", MODEL, "verified, 0 errors"),
]


def run(case):
    name, edits, expected = case
    with tempfile.TemporaryDirectory() as folder:
        shutil.copytree("src", folder + "/src")
        for file, old, new, count in edits:
            path = pathlib.Path(folder, file)
            assert path.read_text().count(old) == count, (name, old)
            path.write_text(path.read_text().replace(old, new))
        only = [f"--verify-only-module=frodo{part}" for part in ("", "::ephemeral", "::draws")]
        out = subprocess.run(sys.argv[1:] + only, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    found = re.search(expected, out) is not None
    return found, f"{'ok' if found else 'FAILED'}: {name}: {expected}" + ("" if found else "\n" + out)


with ThreadPoolExecutor(min(8, os.cpu_count())) as pool:
    results = list(pool.map(run, CASES))
print(*(line for _, line in results), sep="\n")
print(f"verus_draws.py: {sum(found for found, _ in results)} of {len(results)} cases as expected")
sys.exit(not all(found for found, _ in results))
