"""Edits the copy of the workspace that Charon reads.

The crate takes files of glaze-lasting-samples, glaze-lasting, glaze-joined and moulin-core by path. They name nothing of their crate but one
another, ring::forward, the macro table, which lib.rs defines, and form, secret and tables, which it takes from glaze-joined and moulin-core. The script
tests that ring::forward has the text of glaze-lasting, and that lib.rs binds these four names as glaze-lasting-samples does. The copy reads the files as
modules of those crates, with their translations. The type Claim has the same text as in glaze-lasting, and the copy takes it from there.
"""
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
CODE, SRC = HERE.parent.parent, HERE / "src"
LASTING = ["draws", "error", "ext", "lanes", "matrix/sizes", "pairs", "strings", "trees", "zq", "setup/links", "setup/program", "setup/share", "setup/transfers"]
SHARED = ["beside", "field", "hash", "inner", "member", "params", "relation", "samples", "setup", "store", "wide"]


def edit(file, old, new):
    text = file.read_text()
    assert text.count(old) == 1, (file, old)
    file.write_text(text.replace(old, new))


def upto(file, end):
    text = file.read_text()
    return re.sub(r"(?m)^(?:use crate::class|//|const OVER_P:|const RUN:)[^\n]*\n", "", text[: text.index(end)])


own = {file.stem for file in SRC.glob("*.rs")}
for crate, name in [("lasting-samples", name) for name in SHARED] + [("lasting", name) for name in LASTING] + [("joined", "nonce"), ("joined", "short"), ("../moulin/core", "gauss/scan")]:
    folder = HERE.parent / crate / "src"
    for file in [folder / f"{name}.rs", *(folder / name).rglob("*.rs")]:
        text = file.read_text().split("#[cfg(test)]\nmod tests {")[0]
        if file.stem != "lab":
            assert not re.search(r"crate::\*|\bring(?:::[{*]| as\b)|super::super::\*|\b(?:crate|super) as\b", text), file
            assert file.parent != folder or "super::*" not in text.split("mod lab {")[0], file
            grouped = " ".join(re.findall(r"(?:crate|super)::\{([^;]*)\};", text))
            read = set(re.findall(r"(?:crate|super)::(?=(\w+))", text) + re.findall(r"\w+", grouped)) & own
            assert read <= {"ring"} and (not read or set(re.findall(r"(?:(?<!:)|(?<=crate::)|(?<=super::))ring::(\w+)", text)) == {"forward"}), file
END = "/// The inverse: the cyclic transform"
assert upto(SRC / "ring.rs", END) == upto(HERE.parent / "lasting" / "src" / "ring.rs", END)
GAUSS, NAMED = r'(?s)#\[path = "../../../moulin/core/src/gauss"\]\nmod gauss \{.*?\n\}\n', r"(?m)^(?!\s*//).*\b(?:form|secret|tables?)\b.*$"
both = [(folder / "lib.rs").read_text() for folder in (SRC, HERE.parent / "lasting-samples" / "src")]
assert len({(re.search(GAUSS, text)[0], *re.findall(NAMED, text)) for text in both}) == 1
runpy.run_path(str(HERE.parent / "lasting-samples" / "translate" / "shared.py"))
edit(SRC / "pool.rs", "Member::of(group, key)", "crate::member::of(group, key)")
assert not [file for file in SRC.rglob("*.rs") if re.search(r"Member\W*::\s*of\b|Member as|= *[\w:]*Member;", file.read_text())]

CLAIM = r"(?ms)^#\[derive\(Clone\)\]\npub struct Claim \{$.*?^\}$"
claim = re.findall(CLAIM, (SRC / "check.rs").read_text())
assert len(claim) == 1 and claim == re.findall(CLAIM, (HERE.parent / "lasting" / "src" / "check.rs").read_text())
edit(SRC / "check.rs", claim[0], "pub use glaze_lasting::check::Claim;")

root = (SRC / "lib.rs").read_text()
top = [name for name in LASTING if "/" not in name and name != "ext"]
for name, folder, names in (("joined", "joined", ["nonce", "short"]), ("lasting", "lasting", top), ("sampled", "lasting-samples", sorted(SHARED + ["deal"]))):
    lines = "".join('    #[cfg(feature = "lab")]\n' * (x == "deal") + f"    pub mod {x};\n" for x in names)
    block, crate = f'#[allow(dead_code)]\n#[path = "../../{folder}/src"]\nmod {name} {{\n{lines}}}\n', "glaze_" + folder.replace("-", "_")
    assert root.count(block) == 1, name
    root = root.replace(block, "")
    root = re.sub(rf"(?m)^(?:pub )?use {name}::", f"pub use {crate}::", root)
root, count = re.subn(r'(?s)///[^\n]*\n#\[allow\(dead_code\)\]\n#\[path = "../../../moulin/core/src/gauss"\]\nmod gauss \{.*?\n\}\n', "", root)
assert count == 1
(SRC / "lib.rs").write_text(root)
edit(SRC / "matrix.rs", '#[path = "../../lasting/src/matrix/sizes.rs"]\nmod sizes;\npub use sizes::SIZES;', "pub use glaze_lasting::matrix::sizes::SIZES;")
both = 'glaze-lasting = { path = "../lasting" }\nglaze-lasting-samples = { path = "../lasting-samples" }\n'
edit(HERE / "Cargo.toml", "glaze-proof.workspace = true\n", both + "glaze-proof.workspace = true\n")
edit(CODE / "Cargo.lock", ' "glaze-keygen",\n "glaze-lasting-levers",\n "glaze-proof",\n', ' "glaze-keygen",\n "glaze-lasting",\n "glaze-lasting-levers",\n "glaze-lasting-samples",\n "glaze-proof",\n')
