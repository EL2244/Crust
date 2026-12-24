"""Edits the copy of the workspace that Charon reads.

The crate takes five files of glaze-joined by path. They name nothing of their crate but one another and the module form, which
this crate takes from glaze-joined. So the copy reads them as modules of glaze-joined, and their translation is that of this crate.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
JOINED = HERE.parent / "joined" / "src"
SHARED = ["argument", "nonce", "range", "short", "tree"]


root = (JOINED / "lib.rs").read_text()
for name in SHARED:
    text = (JOINED / f"{name}.rs").read_text().split("#[cfg(test)]")[0]
    assert set(re.findall(r"crate::(\w+)", text)) <= {"form", *SHARED} and "super::" not in text, name
    assert root.count(f"\nmod {name};") == 1, name
    root = root.replace(f"\nmod {name};", f"\npub mod {name};")
    (JOINED / f"{name}.rs").write_text(text.replace("pub(crate) ", "pub "))
(JOINED / "lib.rs").write_text(root)

root = (HERE / "src" / "lib.rs").read_text()
root, count = re.subn(r'#\[allow\(dead_code\)\]\n#\[path = "../../joined/src"\]\nmod joined \{\n((?:    pub mod \w+;\n)+)\}\n', "", root)
old = "\nuse joined::{" + ", ".join(SHARED) + "};"
assert count == 1 and root.count(old) == 1
root = root.replace("/// The files of glaze-joined that serve here unchanged. Some of their items have no caller here.\n", "")
(HERE / "src" / "lib.rs").write_text(root.replace(old, old.replace("joined", "glaze_joined")))
