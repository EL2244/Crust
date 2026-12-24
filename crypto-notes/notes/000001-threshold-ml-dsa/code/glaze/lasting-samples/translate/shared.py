"""Edits the copy of the workspace that Charon reads, for this crate and for each crate on it.

The crate takes files of glaze-lasting, glaze-joined and moulin-core by path. Those of the first two name nothing of their crate but one another,
form and a few items that are the same in both crates up to comments and aliases, and this script tests both (also for strings, which glaze-lasting-levers takes). So the copy reads them as modules of those
crates, with their translations. Two files of the set-up name more, such as the type Shape, so they are copied to this crate untested. The file member
differs from that of glaze-lasting in Member::of alone, which the script tests. This call becomes a free function here, and no file of this crate may call it. Of the scan, the type Scan with its calls stays here, since it
reads the streams of this crate. The script also tests what scan.rs and ext.rs name, and how lib.rs binds form, tables and secret.
"""
import re
import runpy
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
CODE, LASTING, SRC = HERE.parent.parent, HERE.parent / "lasting" / "src", HERE / "src"
runpy.run_path(str(HERE.parent / "lasting" / "translate" / "shared.py"))


def edit(file, old, new):
    text = file.read_text()
    assert text.count(old) == 1, (file, old)
    file.write_text(text.replace(old, new))


def item(file, head):
    """The item that starts with this head, with its attributes and inner comments, and without the comment above it."""
    found = re.findall(rf"(?ms)^(?:#\[[^\n]*\]\n)*{re.escape(head)}[^\n]*?(?:;$|\{{$.*?^\}}$)", file.read_text())
    assert len(found) == 1, (file, head)
    return found[0]


def bare(text):
    return re.sub(r"(?m)^\s*//[^\n]*\n", "", text)


def opened(folder):
    for file in folder.rglob("*.rs"):
        text = re.sub(r"pub\((?:crate|super)\) ", "pub ", file.read_text())
        file.write_text(re.sub(r"(?m)^mod (\w+);", r"pub mod \1;", text))


# The items that shared files read.
SHARED = ["draws", "error", "lanes", "member", "pairs", "ring", "strings", "trees", "zq"]
READ = {"params": {"DEGREE", "MOST_PARTIES", "BASE", "Chain"}, "relation": {"Pre", "Short"}}
for name in SHARED + ["setup/links", "setup/transfers"]:
    for file in [LASTING / f"{name}.rs", *(LASTING / name).rglob("*.rs")]:
        text = file.read_text().split("#[cfg(test)]")[0]
        assert "crate::{" not in text and (not name.startswith("setup/") or set(re.findall(r"super::(\W|\w+)", text)) <= {"links"}), file
        for module, items in re.findall(r"crate::(\w+)(?:::(\{[^}]*\}|\w+))?", text):
            assert module in SHARED or set(re.findall(r"\w+", items)) <= READ[module] and items, (file, module, items)
GLAZE, SCAN = HERE.parent, CODE / "moulin" / "core" / "src" / "gauss" / "scan.rs"
named = lambda file: set(re.findall(r"\b(?:crate|super|self)(?:::[\w{*]+)+|\b(?:crate|super|self) as\b", bare(file.read_text().split("#[cfg(test)]")[0])))
assert named(SCAN) == {"super::tables", "crate::hash::Four", "crate::secret::Secret"} and not named(LASTING / "ext.rs")
for name, line in [("form", "use glaze_joined::form;"), ("tables", "    use moulin_core::gauss::tables;"), ("secret", "use moulin_core::secret;")]:
    assert re.findall(rf"(?m)^.*(?<![$])\b{name}\b.*$", bare((SRC / "lib.rs").read_text())) == [line], name
assert item(SRC / "relation.rs", "pub type Short") == "pub type Short = [u8; 64];" and "pub use crate::argument::Short;" in (LASTING / "relation.rs").read_text()
assert item(GLAZE / "joined" / "src" / "argument.rs", "pub type Short") == "pub type Short = Digest;"
assert item(GLAZE / "proof" / "src" / "hash.rs", "pub type Digest") == "pub type Digest = [u8; 64];"
for head in ["pub const DEGREE", "pub const MOST_PARTIES", "pub const BASE"]:
    assert item(SRC / "params.rs", head) == item(LASTING / "params.rs", head), head
for file, heads in [("params", ["pub struct Chain"]), ("relation", ["pub struct Pre", "impl Drop for Pre"])]:
    for head in heads:
        own = item(SRC / f"{file}.rs", head)
        assert bare(own).replace("Gp", "Fp") == bare(item(LASTING / f"{file}.rs", head)), head
        edit(SRC / f"{file}.rs", own, f"pub use glaze_lasting::{file}::{head.split()[-1]};" if head.startswith("pub") else "")

# The member.
OF = r"(?s)    pub fn of\(group: &Group, key: &Key\) -> Result<Member, Abort> \{\n.*?\n    \}\n"
USE, TESTED = "use glaze_joined::form::Form;\n", r"(?m)^    (?:pub )?fn tested\("
own, other = [(x / "member.rs").read_text() for x in (SRC, LASTING)]
assert "/*" not in own + other and all(f"    {x}(" in own for x in ("fn tested", "pub(crate) fn pair", "pub(crate) fn digest"))
own, other = [re.sub(TESTED, "    fn tested(", bare(x)).replace("pub(crate) ", "pub ") for x in (own, other)]
assert re.sub(OF, "", own).replace(USE, "") == re.sub(OF, "", other) and own.count(USE) == 1
(SRC / "member.rs").write_text("use crate::error::{Abort, check};\n" + USE + "use glaze_joined::keys::{Group, Key};\npub use glaze_lasting::member::Member;\n"
    + re.search(OF, own)[0])
(LASTING / "member.rs").write_text(re.sub(TESTED, "    pub fn tested(", (LASTING / "member.rs").read_text()))
called = [*SRC.rglob("*.rs"), *(LASTING / "setup").rglob("*.rs"), *(x for name in SHARED for x in [LASTING / f"{name}.rs", *(LASTING / name).rglob("*.rs")])]
assert not [file for file in called if re.search(r"Member\W*::\s*of\b|Self\W*::\s*of\b|Member as|= *[\w:]*Member;", file.read_text())]

# The modules.
root = (SRC / "lib.rs").read_text()
for name in ("joined", "lasting"):
    root, count = re.subn(rf'(?:///[^\n]*\n)?#\[allow\(dead_code\)\]\n#\[path = "../../{name}/src"\]\nmod {name} \{{\n(?:    pub mod \w+;\n)+\}}\n', "", root)
    assert count == 1
    root = re.sub(rf"(?m)^(?:pub )?use {name}::", f"pub use glaze_{name}::", root)
root, count = re.subn(r'#\[path = "../../../moulin/core/src/gauss"\]\nmod gauss', "pub mod gauss", root)
assert count == 1
(SRC / "lib.rs").write_text(root.replace("\nuse ", "\npub use "))
setup = (SRC / "setup.rs").read_text()
for name in ("program", "share"):
    shutil.copy(LASTING / "setup" / f"{name}.rs", SRC / "setup" / f"{name}.rs")
    setup = setup.replace(f'#[path = "../../lasting/src/setup/{name}.rs"]\n', "")
for name in ("links", "transfers"):
    setup = re.sub(rf'#\[path = "../../lasting/src/setup/{name}.rs"\]\n(?:pub )?mod {name};', f"pub use glaze_lasting::setup::{name};", setup)
assert "#[path" not in setup
(SRC / "setup.rs").write_text(setup)

edit(SRC / "store.rs", '#[path = "../../lasting/src/ext.rs"]\nmod ext;\npub(crate) use ext::Load;', "pub use glaze_lasting::ext::Load;")

# The scan.
own = item(SCAN, "pub struct Scan ") + "\n" + item(SCAN, "impl Scan ")
text = re.sub(r"(?m)^(fn|const|struct|type) ", r"pub \1 ", SCAN.read_text())
SCAN.write_text(re.sub(r"(?m)^    (bits|below): Secret", r"    pub \1: Secret", text))
(SRC / "gauss").mkdir()
(SRC / "gauss" / "scan.rs").write_text("use crate::hash::Four;\nuse crate::secret::Secret;\npub use moulin_core::gauss::scan::BIAS;\n"
    "use moulin_core::gauss::scan::{BELOW, BITS, PLACES, Room, Row, digits, sizes, values, wide};\n" + own + "\n")

opened(LASTING)
opened(SRC)
edit(HERE / "Cargo.toml", "glaze-proof.workspace = true\n", 'glaze-lasting = { path = "../lasting" }\nglaze-proof.workspace = true\n')
edit(CODE / "Cargo.lock", ' "glaze-joined",\n "glaze-lasting-samples",\n', ' "glaze-joined",\n "glaze-lasting",\n "glaze-lasting-samples",\n')
