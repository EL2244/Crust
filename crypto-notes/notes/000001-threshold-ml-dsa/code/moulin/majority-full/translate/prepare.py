#!/usr/bin/env python3
"""prepare.py FOLDER: edits the copy of this crate that Charon reads, in two ways and no other.

1. Each file under translate/stubs takes the place of the file of the same path under src. A stub keeps the names and
   signatures of items that translate.toml lists as opaque, and has no body that the translation reads. The stub of
   macros.rs makes each macro its argument.
2. In every other file "async fn" becomes "fn", ".await" goes, and "impl Future<Output = T> + Send" becomes T. A run is
   so read as the steps that it takes between its messages, in a row.

It stops if a stub stands for no file, or if async code is left that these rules do not reach."""
import re
import shutil
import sys
from pathlib import Path

crate = Path(sys.argv[1])
stubs = {p.relative_to(crate / "translate/stubs") for p in (crate / "translate/stubs").rglob("*.rs")}
for path in sorted((crate / "src").rglob("*.rs")):
    name = path.relative_to(crate / "src")
    if name in stubs:
        shutil.copyfile(crate / "translate/stubs" / name, path)
        stubs.remove(name)
        continue
    text = re.sub(r"\basync fn\b", "fn", path.read_text()).replace(".await", "")
    text = re.sub(r"impl Future<Output = (.+?)> \+ Send;", r"\1;", text, flags=re.S)
    if re.search(r"\basync\b|\bFuture\b", re.sub(r'"(\\.|[^"\\])*"|//[^\n]*', "", text)):
        sys.exit(f"{name} holds async code outside a stub")
    path.write_text(text)
if stubs:
    sys.exit(f"no file of src has the path {sorted(map(str, stubs))}")
