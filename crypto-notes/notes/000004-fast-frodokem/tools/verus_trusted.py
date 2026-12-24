"""Fails on what a proved crate assumes: `assume`, `admit`, `assume_specification`,
`external_fn_specification`, `assume_termination`, and an axiom.

`verus.sh` gives it the exit status, the diagnostics and the VIR log of a run of Verus over a
crate with `--no-cheating --no-verify`. Verus then reports each `assume` and `admit` after macros
and imports are resolved, and each function whose contract it takes without a proof. The log says
what kind of function each of those is. The script fails unless the two agree on which functions
they are, and on a record of either that it does not read.

The script counts as an axiom an unread method that has the name of a trait's proof function, and
one of a trait of vstd. A log leaves out the imported declarations that its crate does not call;
they are read from EARLIER_LOG, the logs of imported crates, of which `verus.sh` passes none.

With `--list` it prints what the crate is allowed to trust, one item a line, which
`verus.sh` compares with `verus-trusted.txt`:

    contract       an `external_body` function, whose contract Verus takes without its body,
                   but for the stub with `requires false` that `verus_spec(with ...)` writes
                   at the place of the function that Verus proves; a trusted function with
                   `with` has a second line, under its name after `_VERUS_VERIFIED_`; the line
                   ends with a digest of the parameters and the contract as Verus reads them
    uninterpreted  a specification function that Verus does not unfold, as is the declaration
                   of one in a `verus!` block inside a trait
    trait          a method of a trait that an `external_trait_specification` specifies
    type           an `external_body` type, or one of an `external_type_specification`
    invariant      a type with a `type_invariant`, which code that Verus does not read can break
    unbounded      a function whose loops need not end (`exec_allows_no_decreases_clause`)
    claim          an implementation of a trait of `vstd::std_specs` or `verus_builtin`, or of
                   one whose name ends in `Spec`, as an `external_trait_extension` does, which
                   says what another trait does for a type
    unread         a method of a trait's implementation that Verus does not read, marked
                   `external` or not, but for those of `UNLISTED` and a derived `eq`; a `drop`;
                   and any other function or constant that Verus does not read, in a module
                   where it proves a function
    module         a module with unread functions, where Verus proves none
    library        a function of another crate that the crate names, whose contract vstd assumes

The list has what the build that Verus reads compiles. It lacks an `external_trait_specification`
without a method, and a specification function of an `external_trait_extension`.
A line names an item and does not hold its body. A `claim` or `unread` line names the module, so it
stays when the implementation moves to another type there. The log does not give the trait of an
implementation where Verus reads only one of the trait and the type, so the line then has the
name of the method alone. The log also lacks the provided body of a `trait` method.
An `eq` counts as derived when the block before it implements `StructuralPartialEq`, and a method
takes the name of the nearest `impl` line above it.

Usage: verus_trusted.py [--list] CRATE STATUS DIAGNOSTICS LOG [EARLIER_LOG...]
       verus_trusted.py --canary STATUS DIAGNOSTICS LOG     for the run over verus-canary.rs
"""

import hashlib
import json
import re
import sys
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path
from typing import NamedTuple

# Each takes `&self`, and vstd does not say what it returns or writes.
UNLISTED = (
    "core::cmp::Eq::assert_fields_are_eq",
    "core::fmt::Debug::fmt",
    "core::fmt::Display::fmt",
    "core::hash::Hash::hash",
)
UNPROVED = "`external_body`/`assume_specification` not allowed with `--no-cheating`"
ABORT = re.compile(r"aborting due to (?:1 previous error|\d+ previous errors)(?:;.*)?")
KINDS = """Function Datatype AssocTypeImpl trait trait_impl group_id module_id external_fn
external_type arch_word_bits""".split()
# A record of the log that has a place in the source: the place on a line, then the record.
SPAN = re.compile(r";; (.+):(\d+):(\d+): \d+:\d+ \(#\d+\)")
# The log escapes each backslash, quote and line break of a string with a backslash.
STRING = re.compile(r'"(?:[^"\\\n]|\\.)*"')
# The string of the canary, a quote and a backslash, as the log must have it.
ESCAPED = r'"\u{22}\\"'
KIND = r":kind \(FunctionKind (\w+)"
# The log numbers the `impl` blocks of a module, and a new one moves the numbers after it.
IMPL = re.compile(r"impl&%(\d+)")
HEADER = re.compile(r"(\s*)(?:#\[.*\] *)?((?:unsafe )?impl\b.*?)(?: where .*| ?\{.*)?")
ASSUMED = re.compile(r":(?:exec_)?assume_(\w+) true")
# A log with types wraps the constant.
REQUIRES_FALSE = re.compile(
    r":require \((?:\(@@ )?\(> Const \(Constant Bool false\)\)(?: \(Typ Bool\)\))?\) :ensure "
)


class Unread(Exception):
    """Output of Verus that the script does not read."""


class Place(NamedTuple):
    file: str
    line: int
    column: int


class Finding(NamedTuple):
    place: Place | None
    what: str


class Function(NamedTuple):
    place: Place
    name: str
    module: str
    mode: str
    is_declaration: bool  # of a method, in a trait
    is_proxy: bool  # it specifies another function, which Verus does not read
    is_external_body: bool
    assumes: list[str]
    is_uncallable: bool  # by code that Verus proves
    may_not_end: bool
    contract: str  # a digest


class Method(NamedTuple):
    block: str
    name: str
    trait: str | None  # of the block, if Verus knows the block


def field(record: str, pattern: str) -> str:
    """The group of `pattern`, which `record` must match once."""
    if len(found := re.findall(pattern, record)) != 1:
        raise Unread(f"{len(found)} matches of {pattern} in {record[:120]}")
    return found[0]


def shown(path: str) -> str:
    """`path` without the log's mark of a module or a type, or number of an unnamed constant."""
    return re.sub(r"vdis%\d+%", "", path).replace("t%", "")


def digest(text: str) -> str:
    """A digest of `text` without the numbers that count through the crate or a module."""
    return hashlib.sha256(re.sub(r":id \d+|&%\d+", "", text).encode()).hexdigest()[:8]


def records(log: str, kind: str) -> Iterator[tuple[str, str]]:
    """The line of the place, or `""`, and the text on one line of each record of `kind`."""
    for text in filter(None, (text.strip("\n") for text in log.split("\n\n"))):
        head, _, rest = text.partition("\n") if text[:2] == ";;" else ("", "", text)
        found = field(rest[:20], r"^\((\w+)\s")
        if found not in KINDS:
            raise Unread(f"a record of another kind: {text[:120]}")
        if found == kind:
            line = " ".join(STRING.sub('""', rest).split())
            yield head, line.replace("( ", "(").replace(" )", ")")


def functions(log: str) -> Iterator[Function]:
    """The functions that Verus reads, and those of the imported ones that the crate uses."""
    for head, record in records(log, "Function"):
        if (span := SPAN.fullmatch(head)) is None:
            raise Unread(f"not a place: {head} {record[:120]}")
        yield Function(
            place=Place(span[1], int(span[2]), int(span[3])),
            name=shown(field(record, r"^\(Function :name \(Fun :path ([^\s)]+)")),
            module=field(record, r":owning_module (\w+::\S*) :mode "),
            mode=field(record, r":owning_module \S+ :mode (Exec|Proof|Spec) "),
            is_declaration=field(record, KIND) == "TraitMethodDecl",
            is_proxy=field(record, r":proxy (\S+) :kind ") != "None",
            is_external_body=field(record, r":is_external_body (true|false) ")
            == "true",
            assumes=ASSUMED.findall(record),
            is_uncallable=REQUIRES_FALSE.search(record) is not None,
            may_not_end=field(record, r":exec_allows_no_decreases_clause (true|false) ")
            == "true",
            contract=digest(field(record, r" :typ_params (.*) :item_kind ")),
        )


def implementations(log: str) -> dict[str, str]:
    """The trait of each `impl` block that Verus knows."""
    traits: dict[str, str] = {}
    for _, record in records(log, "trait_impl"):
        pair = field(record, r"^\(trait_impl (\S+ \S+)\)$")
        block, _, traits[block] = pair.partition(" ")
    return traits


def unread_methods(log: str) -> list[Method]:
    """The methods that Verus does not read."""
    traits = implementations(log)
    paths = (
        field(record, r"^\(external_fn \(Fun :path (\S+)\)\)$").rpartition("::")
        for _, record in records(log, "external_fn")
    )
    return [
        Method(block, name, traits.get(block))
        for block, _, name in paths
        if re.search(r"impl&%\d+$", block)
    ]


def named(function: Function, source: Callable[[str], str]) -> str:
    """The name of `function`, with the first line of its `impl` block for the number, from
    the text that `source` gives for a file."""
    number = IMPL.search(function.name)
    if number is None:
        return function.name
    lines = source(function.place.file).split("\n")[: function.place.line]
    indent = len(lines[-1]) - len(lines[-1].lstrip())
    for line in reversed(lines):
        header = HEADER.fullmatch(line)
        if header and len(header[1]) <= indent:
            return function.name.replace(number[0], f"{{{header[2]}}}", 1)
    raise Unread(f"no `impl` above {function.place}")


def trusted(
    crate: str, log: str, earlier: Sequence[str], source: Callable[[str], str]
) -> list[str]:
    """What the crate `crate` is allowed to trust, in the lines that the head of this file lists."""
    own = f"{crate}::"
    lines: list[str] = []
    declared = [each for each in functions(log) if each.module.startswith(own)]
    read = {each.place for each in declared if not each.is_external_body}
    for function in declared:
        is_stub = function.is_uncallable and function.place in read
        if function.is_proxy and function.is_declaration:
            lines.append(f"trait {function.name}")
        elif function.is_external_body and function.mode != "Proof" and not is_stub:
            name = named(function, source)
            is_contract = function.mode == "Exec"
            lines.append(f"contract {name} {function.contract}" if is_contract else f"uninterpreted {name}")
        if function.may_not_end:
            lines.append(f"unbounded {named(function, source)}")
    for _, record in records(log, "Datatype"):
        if f":owning_module {own}" in record:
            is_proxy = field(record, r":proxy (\S+) :owning_module ") != "None"
            form = field(record, r":transparency \(DatatypeTransparency (\w+)")
            name = shown(field(record, r"^\(Datatype :name \(Dt Path ([^ )]+)"))
            if is_proxy or form != "WhenVisible":
                lines.append(f"type {name}")
            if field(record, r":user_defined_invariant_fn (\S+)") != "None":
                lines.append(f"invariant {name}")
    # An `impl` that the log of an imported crate has is not listed again.
    traits = implementations(log)
    listed = {block for text in earlier for block in implementations(text)}

    def module(block: str) -> str:
        return IMPL.sub("impl", shown(block).rpartition("::")[0])

    for block, trait in traits.items():
        is_standard = trait.startswith(("vstd::t%std_specs::", "verus_"))
        if block.startswith(own) and (is_standard or trait.endswith("Spec")):
            lines.append(f"claim {module(block)}: {shown(trait)}")
    for block, name, trait in unread_methods(log):
        if trait is None or block in listed:
            continue
        method = f"{shown(trait)}::{name}"
        # `derive(PartialEq)` writes this marker in the block before its own.
        stem, _, number = block.rpartition("%")
        marker = shown(traits.get(f"{stem}%{int(number) - 1}", ""))
        is_derived = marker == "core::marker::StructuralPartialEq" and name == "eq"
        if method not in UNLISTED and not is_derived:
            lines.append(f"unread {module(block)}: {method}")
    known = {each.name for each in declared}
    proved = {shown(each.module).rstrip(":") for each in declared if each.mode == "Exec" and not each.is_external_body}
    silent = set[str]()
    for _, record in records(log, "external_fn"):
        path = field(record, r"^\(external_fn \(Fun :path (\S+)\)\)$")
        block, _, name = path.rpartition("::")
        if not path.startswith(own) or shown(path) in known or block in traits or name.endswith("_"):
            continue
        home = shown(field(path, r"^(\w+(?:::t%\w+)*)"))
        # Verus does not have `Drop` as a trait, and runs no `drop`.
        if name == "drop" or home in proved:
            lines.append(f"unread {module(block) if IMPL.search(block) else shown(block)}: {name}")
        if home not in proved:
            silent.add(f"module {home}")
    read_here = (record for _, record in records(log, "Function") if f":owning_module {own}" in record)
    used = {shown(path) for record in read_here for path in re.findall(r"\(Fun :path ([^\s)]+)", record)}
    for each in functions(log):
        is_assumed = each.mode != "Spec" and (each.is_proxy or each.is_external_body)
        if is_assumed and each.name in used and not each.module.startswith(own):
            silent.add(f"library {IMPL.sub('impl', each.name)}")
    return sorted(lines + list(silent))


def errors(diagnostics: str) -> Iterator[Finding]:
    """Each error of `diagnostics`, rustc's JSON, one a line."""
    for line in filter(None, diagnostics.split("\n")):
        try:
            diagnostic = json.loads(line)
            level, message = diagnostic["level"], diagnostic["message"]
            places = [
                Place(span["file_name"], span["line_start"], span["column_start"])
                for span in diagnostic["spans"]
                if span["is_primary"]
            ]
        except (ValueError, KeyError, TypeError) as error:
            raise Unread(f"not a diagnostic: {line[:200]}") from error
        is_abort = not places and ABORT.fullmatch(message)
        if level not in ("note", "warning", "help") and not is_abort:
            yield Finding(places[0] if places else None, message)


def findings(
    crate: str, status: int, diagnostics: str, log: str, earlier: Sequence[str] = ()
) -> list[Finding]:
    """What the crate `crate` assumes and must not, where `earlier` has the logs of imported
    crates and an empty `log` is that of a run that stopped before it wrote one."""
    reported = list(errors(diagnostics))
    found = [error for error in reported if error.what != UNPROVED]
    if status != (1 if reported else 0):
        raise Unread(f"Verus exited with {status} after the errors {found}")
    known = list(functions(log))
    declared = [each for each in known if each.module.startswith(f"{crate}::")]
    if not declared:
        raise Unread(f"the log has no function of {crate}, after the errors {found}")
    unproved = [each for each in declared if each.is_proxy or each.is_external_body]
    places = {place for place, what in reported if what == UNPROVED}
    if differ := places ^ {function.place for function in unproved}:
        raise Unread(f"the log and the errors differ on what is unproved: {differ}")
    for function in unproved:
        if function.mode == "Proof":
            found.append(Finding(function.place, f"axiom {function.name}"))
        elif function.is_proxy and not function.is_declaration:
            found.append(Finding(function.place, f"assumed spec of {function.name}"))
    found += [
        Finding(function.place, f"assumed {what} in {function.name}")
        for function in declared
        for what in function.assumes
    ]
    known += [function for text in earlier for function in functions(text)]
    proofs = (each for each in known if each.is_declaration and each.mode == "Proof")
    laws = {function.name.rpartition("::")[2] for function in proofs}
    return found + [
        Finding(None, f"axiom {shown(block)}::{name}, which Verus does not read")
        for block, name, trait in unread_methods(log)
        if name in laws or (trait or "").startswith(("vstd::", "verus_builtin::"))
    ]


def read(path: str) -> str:
    """The text of `path`, whose lines end at a line feed alone, as rustc counts them."""
    return Path(path).read_bytes().decode("utf-8").replace("\r\n", "\n")


def show(crate: str, found: list[Finding]) -> int:
    """Prints `found` and gives the exit status for it."""
    for place, what in found:
        where = f"{place.file}:{place.line}" if place else crate
        print(f"verus_trusted.py: {where}: {what}", file=sys.stderr)
    return 1 if found else 0


def main(arguments: list[str]) -> int:
    lists = arguments[:1] == ["--list"]
    arguments = arguments[lists:]
    if len(arguments) < 4 or not arguments[1].isdecimal():
        print(__doc__, file=sys.stderr)
        return 64
    crate, status, report, log, *earlier = arguments
    found, trusts = list[Finding](), list[str]()
    try:
        report, *logs = (Path(each).read_text("utf-8") for each in (report, *earlier))
        text = Path(log).read_text("utf-8") if Path(log).exists() else ""
        found = findings(crate.removeprefix("--"), int(status), report, text, logs)
        if lists or crate == "--canary":
            trusts = trusted(crate.removeprefix("--"), text, logs, read)
    except (Unread, OSError, UnicodeDecodeError) as error:
        return show(crate, [*found, Finding(None, str(error))])
    if crate == "--canary":
        # A release of Verus that words or logs one of these otherwise fails here.
        canary = Path(__file__).with_name("verus-canary.rs").read_text("utf-8")
        marked = " ".join(re.findall(r"// refused: (.*)", canary)).split()
        if ESCAPED not in text:
            found.append(Finding(None, f"the log lacks {ESCAPED}"))
        if sorted(marked) != sorted(what.split()[0] for _, what in found):
            found.append(Finding(None, f"the first words above are not {marked}"))
        elif sorted(re.findall(r"// listed: (.*)", canary)) != trusts:
            found = [Finding(None, f"the `listed` lines are not {trusts}")]
        else:
            return 0
    print(*trusts, sep="\n", end="\n" if trusts else "")
    return show(crate, found)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
