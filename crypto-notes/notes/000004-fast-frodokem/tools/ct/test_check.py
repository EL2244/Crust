"""Tests of the parts of check.py that decide what passes."""

import fnmatch
import importlib.util
import re
import sys
import tomllib
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from typing import Any


def load() -> Any:
    """check.py, which is a script beside this file."""
    spec = importlib.util.spec_from_file_location("check", Path(__file__).with_name("check.py"))
    assert spec and spec.loader
    module = sys.modules["check"] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


check = load()
Failure, Frame, Site = check.Failure, check.Frame, check.Site

SRC = "/w/code/src/"
SOURCE = check.HERE.parents[1] / "code/src"
# Public functions of a key that read no secret.
NO_SECRET = {"algorithm"}
BRANCH = check.BRANCH
XML = """<valgrindoutput><status><state>RUNNING</state></status>
<error><unique>0x1</unique><kind>UninitCondition</kind><stack>
<frame><fn>declassify</fn><dir>/w/code/src/ct</dir><file>mod.rs</file><line>2</line></frame>
<frame><fn>decaps</fn><dir>/w/code/src/frodo</dir><file>kem.rs</file><line>7</line></frame>
</stack></error>
<error><unique>0x2</unique><kind>UninitValue</kind><stack><frame><fn>fastfrodo_k</fn></frame></stack></error>
<errorcounts><pair><count>3</count><unique>0x1</unique></pair>
<pair><count>1</count><unique>0x2</unique></pair></errorcounts>
<status><state>FINISHED</state></status></valgrindoutput>"""


def source(file: str, line: int) -> str:
    return f"line {line}"


class Sites(unittest.TestCase):
    def test_a_report_in_a_door_is_placed_at_the_caller(self) -> None:
        frames = [
            Frame("ne", "/rustc/library/core/src/cmp.rs", 1),
            Frame("declassify", SRC + "ct/mod.rs", 2),
            Frame("sample", SRC + "frodo/kernel.rs", 3),
            Frame("decaps", SRC + "frodo/kem.rs", 4),
        ]
        assert check.site_of(frames, source) == Site("frodo/kem.rs", "line 4", "decaps")

    def test_a_generic_method_is_named_inlined_or_not(self) -> None:
        for symbol in ("with<(), h::{closure#0}>", "<a::Key<8>>::with::<(), B<C>>"):
            frames = [Frame(symbol, SRC + "a.rs", 4)]
            assert check.site_of(frames, source).function == "with"

    def test_a_report_in_assembly_is_not_placed_at_the_caller(self) -> None:
        frames = [Frame("fastfrodo_k", "", 0), Frame("decaps", SRC + "frodo/kem.rs", 4)]
        assert check.site_of(frames, source) == Site("(no source)", "fastfrodo_k")

    def test_a_report_in_a_closure_of_the_harness_is_not_placed_in_the_library(
        self,
    ) -> None:
        frames = [
            Frame("keep", "/w/tools/ct/harness.rs", 1),
            Frame("encaps", SRC + "a.rs", 4),
        ]
        assert check.site_of(frames, source).file == "(no library line)"


class Memcheck(unittest.TestCase):
    expected = {
        "branch": [{"file": "a.rs", "line": "if v {", "cases": {"decaps": 2}}],
        "address": [{"file": "a.rs", "line": "if r() {", "cases": {"encaps": 1}}],
    }

    def problems(self, case: str, kind: str, file: str, line: str, count: int) -> list[str]:
        seen = Counter({(kind, Site(file, line)): count})
        return check.unexpected_reports(case, seen, self.expected)

    def test_an_address_is_held_to_its_place_and_count(self) -> None:
        assert self.problems("encaps", check.ADDRESS, "a.rs", "if r() {", 1) == []
        for other in [
            ("encaps", check.ADDRESS, "a.rs", "if r() {", 2),
            ("encaps", check.ADDRESS, "a.rs", "if r() {", 0),
            ("encaps", check.ADDRESS, "a.rs", "if v {", 1),
            ("encaps", BRANCH, "a.rs", "if r() {", 1),
            ("decaps", check.ADDRESS, "a.rs", "if r() {", 1),
            ("decaps", check.ADDRESS, "a.rs", "if v {", 1),
        ]:
            with self.subTest(other):
                assert self.problems(*other)

    def test_reports_are_read_with_their_counts(self) -> None:
        reports = check.parse_memcheck(XML)
        assert [(k, n) for k, n, _ in reports] == [(BRANCH, 3), ("UninitValue", 1)]
        assert reports[0][2][1] == Frame("decaps", SRC + "frodo/kem.rs", 7)

    def test_a_run_that_did_not_finish_fails(self) -> None:
        with self.assertRaises(Failure):
            check.parse_memcheck(XML.replace("<status><state>FINISHED</state></status>", ""))

    def test_a_listed_branch_passes(self) -> None:
        assert self.problems("decaps", BRANCH, "a.rs", "if v {", 2) == []

    def test_anything_else_fails(self) -> None:
        for other in [
            ("decaps", BRANCH, "a.rs", "if v {", 3),
            ("decaps", BRANCH, "a.rs", "if v {", 1),
            ("generate", BRANCH, "a.rs", "if v {", 1),
            ("decaps", "UninitValue", "a.rs", "if v {", 1),
            ("decaps", BRANCH, "b.rs", "if v {", 1),
            ("decaps", BRANCH, "a.rs", "if w {", 1),
        ]:
            with self.subTest(other):
                assert self.problems(*other)


class Instructions(unittest.TestCase):
    def test_moves(self) -> None:
        for arch, moves, others in [
            (
                "x86_64",
                "mov movzbl vmovdqu vmovups push",
                "movbe bswap xor lea cmove test vpxor",
            ),
            ("aarch64", "mov ldr ldrb ldp stur st1 ext", "rev eor csel movk ldadd cmp"),
        ]:
            for name in moves.split():
                assert check.MOVES[arch].match(name), name
            for name in others.split():
                assert not check.MOVES[arch].match(name), name

    def test_refused(self) -> None:
        for name in "div idivq udiv sdiv vdivsd fsqrt prefetcht0 prfm".split():
            assert check.REFUSED.match(name), name
        for name in "mul mulx umulh ldr".split():
            assert not check.REFUSED.match(name), name

    def test_sources(self) -> None:
        low, wide, full = (1 << 32) - 1, (1 << 64) - 1, (1 << 128) - 1
        for arch, text, registers in [
            ("x86_64", "xor    %eax,%eax", []),
            ("x86_64", "xor    %eax,%r9d", [("rax", low), ("r9", low)]),
            ("x86_64", "test   %al,%ah", [("rax", 0xFF), ("rax", 0xFF00)]),
            ("x86_64", "lea    0x1(%rax,%rcx,2),%rdx", [("rax", wide), ("rcx", wide)]),
            ("x86_64", "rorx   $0x3,%rsi,%rdi", [("rsi", wide)]),
            ("x86_64", "shld   $0x3,%rsi,%rdi", [("rsi", wide), ("rdi", wide)]),
            ("x86_64", "cmove  %rsi,%rdi", [("rsi", wide), ("rdi", wide)]),
            ("x86_64", "imul   %rdx", [("rdx", wide), ("rax", wide)]),
            ("x86_64", "mulq   0x8", [("rax", wide)]),
            ("x86_64", "mulx   %rax,%r8,%r9", [("rax", wide), ("rdx", wide)]),
            ("x86_64", "bzhi   %rax,%r8,%r9", [("rax", 0xFF), ("r8", wide)]),
            ("x86_64", "cqto", [("rax", wide)]),
            ("x86_64", "vpmovzxwd %xmm0,%ymm1", [("xmm0", full)]),
            ("aarch64", "extr\tx1, x2, x1, #6", [("x2", wide), ("x1", wide)]),
            ("x86_64", "data16 cs nopw 0x0(%rax,%rax,1)", []),
            ("x86_64", "lock cmpxchg %ecx,0x8", [("rcx", low), ("rax", wide)]),
            ("x86_64", "palignr $0x8,%xmm1,%xmm0", [("xmm1", full), ("xmm0", full)]),
            ("x86_64", "vpxor  %xmm1,%xmm2,%xmm0", [("xmm1", full), ("xmm2", full)]),
            ("x86_64", "vfmadd231pd 0x8,0x8,%ymm3", [("xmm3", (1 << 256) - 1)]),
            ("aarch64", "bic\tv31.8h, #0xff, lsl #8", [("v31", full)]),
            ("aarch64", "movi\tv31.16b, #0xff", []),
            (
                "aarch64",
                "dup\tv0.2d, {v1.16b-v3.16b}",
                [("v1", full), ("v3", full), ("v2", full)],
            ),
            ("aarch64", "cmp\tw16, #0x0", [("x16", low)]),
            ("aarch64", "eor\tx1, x2, x3, lsl #2", [("x2", wide), ("x3", wide)]),
            ("aarch64", "movk\tx1, #0x1, lsl #16", [("x1", wide)]),
            ("aarch64", "cbz\tx8, 1f00 <f+0x4>", [("x8", wide)]),
        ]:
            with self.subTest(text):
                assert check.sources(arch, text) == registers

    def test_shift_counts(self) -> None:
        wide, full = (1 << 64) - 1, (1 << 128) - 1
        for arch, text, register in [
            ("x86_64", "shl    %cl,%rax", ("rcx", 0xFF)),
            ("x86_64", "shrx   %r8,%rsi,%rdi", ("r8", 0x3F)),
            ("x86_64", "shld   %cl,%rsi,%rdi", ("rcx", 0xFF)),
            ("x86_64", "bzhi   %edx,%esi,%edi", ("rdx", 0xFF)),
            ("x86_64", "bt     %rdx,%rsi", ("rdx", wide)),
            ("x86_64", "vpsllvq %ymm1,%ymm2,%ymm3", ("xmm1", (1 << 256) - 1)),
            ("x86_64", "vpsrlq %xmm1,%ymm2,%ymm3", ("xmm1", full)),
            ("x86_64", "shl    $0x3,%rax", None),
            ("x86_64", "shr    %rax", None),
            ("x86_64", "xor    %rcx,%rax", None),
            ("aarch64", "lsl\tx1, x2, x3", ("x3", wide)),
            ("aarch64", "ushl\tv0.2d, v1.2d, v2.2d", ("v2", full)),
            ("aarch64", "lsr\tx1, x2, #3", None),
            ("aarch64", "eor\tx1, x2, x3", None),
        ]:
            with self.subTest(text):
                assert check.shift_count(arch, text) == register

    def test_flow(self) -> None:
        for arch, text, read, written in [
            ("x86_64", "mov    %rax,%r11", "rax", "r11"),
            ("x86_64", "mov    0x8(%rax),%r11d", "", "r11"),
            ("x86_64", "mov    %rcx,(%rax)", "rcx", ""),
            ("x86_64", "neg    %rax", "rax", "rax"),
            ("x86_64", "xor    %eax,%eax", "", "rax"),
            ("x86_64", "test   %rax,%rcx", "rax rcx", ""),
            ("x86_64", "vinserti128 $0x1,%xmm1,%ymm2,%ymm3", "xmm1 xmm2", "xmm3"),
            ("aarch64", "mov\tx1, x2", "x2", "x1"),
            ("aarch64", "mov\tv1.d[1], x2", "v1 x2", "v1"),
            ("aarch64", "mov\tx2, v1.d[1]", "v1", "x2"),
            ("aarch64", "ldp\tx1, x2, [x3, #16]", "", "x1 x2"),
            ("aarch64", "ld1\t{v1.16b-v3.16b}, [x3]", "", "v1 v2 v3"),
            ("aarch64", "cmp\tx1, #0x0", "x1", ""),
        ]:
            with self.subTest(text):
                wanted = set(read.split()), set(written.split())
                assert check.flow(arch, text) == wanted

    def test_a_result_is_followed_through_registers(self) -> None:
        code = [
            "shr    $0x3f,%rax",
            "mov    %rax,%rbx",
            "call   9 <f>",
            "je     6 <g>",
            "mov    $0x0,%ebx",
            "jmp    7 <g>",
            "ret",
            "nop",
        ]
        binary = check.Binary(None, "x86_64", Path(), Path())
        binary.instructions = {i: (1, text) for i, text in enumerate(code)}
        binary.routines = []
        held = binary.derived({0}, set(binary.instructions))
        wanted = ["", "rax", "rax rbx", "rbx", "rbx", "", "rbx", ""]
        assert [held.get(i, set()) for i in range(8)] == [set(names.split()) for names in wanted]

    def test_leaks_found_by_an_instruction_have_a_sign(self) -> None:
        values = {k for k, w in check.LEAKS.items() if "values" in w}
        assert set(check.SIGNS) == values | {"prefetch", "division"}

    def test_a_trace_is_read(self) -> None:
        text = "registers a\nrun 2 same 9\nrun 3 differs 1f\nexecuted 10\nvalue 10\n"
        text += "before 10 a=1\nbefore 10 a=2 a.1=1\nplain 11\ncalled 12\nfollowed 3 4 5\n"
        trace = check.Trace(["a"], 1, ["1f"], {16}, {16}, {16: {"a": 3 | 1 << 64}}, {17}, {18}, (3, 4, 5))
        assert check.parse_trace(text + "end\n") == trace
        for broken in (text, text + "other\nend\n"):
            with self.assertRaises(Failure):
                check.parse_trace(broken)


class Expected(unittest.TestCase):
    expected = tomllib.loads((check.HERE / "expected.toml").read_text())
    entries = expected["branch"] + expected["address"] + expected["computes"][1:]

    def test_every_entry_names_known_cases_and_a_reason(self) -> None:
        for expected in (self.expected,):
            check.validate(expected)
            for table in ("branch", "address", "computes"):
                for entry in expected.get(table, []):
                    assert entry["why"], entry
                    for pattern in [] if entry["cases"] == "all" else entry["cases"]:
                        assert fnmatch.filter(expected["cases"], pattern), entry

    def test_a_misspelt_key_or_configuration_fails(self) -> None:
        for old, new in [
            ("file =", "fiel ="),
            ("v1 = [", "v2 = ["),
            ("aesni = [", "easni = ["),
            ("{ aesni =", "{ easni ="),
            ("multiplying-routines", "multiplying"),
            ("under-valgrind.gnr", "under-valgrind.emr"),
            ("under-valgrind.v1", "under-valgrind.v2"),
        ]:
            text = (check.HERE / "expected.toml").read_text().replace(old, new)
            with self.subTest(new), self.assertRaises(Failure):
                check.validate(tomllib.loads(text))

    def test_frodo_runs_on_its_configurations_with_a_leak_in_each_routine(self) -> None:
        routines = self.expected["routines"]
        planted = {r for p in self.expected["plant"] for r in p["routine"].values()}
        for configuration in ("aesni", "vaes", "n1", "v1"):
            assert set(routines[configuration]) <= planted, configuration

    def test_a_listed_routine_that_no_case_runs_fails(self) -> None:
        binary = SimpleNamespace(path=Path("/none/harness"))
        first, *others = self.expected["routines"]["icx"]
        check.REACHED.update((binary.path.parent, "icx", r) for r in others)
        assert check.check_reached(binary, "icx", self.expected, []) == [f"no case runs {first}"]

    def test_a_replaced_routine_is_listed(self) -> None:
        for configuration, instead in self.expected["under-valgrind"].items():
            listed = set(self.expected["routines"][configuration])
            assert set(instead) <= listed, configuration

    def test_every_listed_place_is_in_the_source(self) -> None:
        for entry in self.entries:
            for place in entry.get("places", [entry]):
                assert "line" in place or "function" in place, place
                if place["file"] == "(no library line)":
                    continue
                text = (SOURCE / place["file"]).read_text()
                lines = [line.strip() for line in text.splitlines()]
                assert "function" not in place or re.search(rf"\bfn {place['function']}\b", text), place
                if "line" in place:
                    once = lines.count(place["line"]) == 1
                    assert once or "function" in place and place["line"] in lines, place

    def test_the_harness_calls_every_public_function_of_a_key(self) -> None:
        harness = (check.HERE / "harness.rs").read_text()
        harness += (check.HERE / "frodo.rs").read_text()
        for file, name in [
            ("frodo/mod.rs", "DecapsulationKey"),
            ("frodo/mod.rs", "EncapsulationKey"),
            ("frodo/ephemeral.rs", "DecapsulationKey"),
            ("frodo/ephemeral.rs", "EncapsulationKey"),
        ]:
            text = (SOURCE / file).read_text()
            blocks = text.split(f"\nimpl {name} {{\n")[1:]
            body = "\n".join(block.split("\n}\n")[0] for block in blocks)
            functions = set(re.findall(r"^    pub fn (\w+)", body, re.M)) - NO_SECRET
            assert functions
            for function in functions:
                assert re.search(rf"[.:]{function}\(", harness), f"{name}::{function}"

    def test_every_operation_of_frodo_runs(self) -> None:
        parts = (check.HERE / "frodo.rs").read_text().split("\nfn ephemeral(")
        cases = set()
        for kind, part in zip(("frodo", "efrodo"), parts, strict=True):
            arms = re.findall(r'^        (".*) => \{$', part, re.M)
            names = {n for arm in arms for n in arm.split('"')[1::2]}
            sets = [n + p for n in ("640", "976", "1344") for p in ("aes", "shake")]
            cases |= {f"{kind}{s}-{n}" for s in sets for n in names}
        assert cases == set(self.expected["cases"])


class Record(unittest.TestCase):
    expected = Expected.expected
    text = (check.HERE / "../../results/taint-compiled.txt").read_text().partition("\n\n")[2]

    def test_the_record_is_of_a_full_run_of_this_file(self) -> None:
        kinds = [
            kind
            for arch in check.CONFIGURATIONS
            for name in check.BUILDS
            for kind, *_ in check.plan(arch, name, self.expected, None, None)
        ]
        assert self.text.splitlines()[:2] == [check.verdict(kinds, 0), check.scope(self.expected)]

    def test_every_allowed_instruction_was_seen(self) -> None:
        parts = re.findall(r"computes on a differing value.*?(?=\n\S|\Z)", self.text, re.S)
        seen = set(re.findall(r"\w+", " ".join(parts)))
        allowed = {name for entry in self.expected["computes"] for name in entry["instructions"]}
        assert len(parts) == 2 and allowed <= seen, allowed - seen


if __name__ == "__main__":
    unittest.main()
