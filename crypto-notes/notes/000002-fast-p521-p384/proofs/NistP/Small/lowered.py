#!/usr/bin/env python3
"""lowered.py [--write]: lowered.txt has the digests of the code, of what reads it and of the texts, dumps and IR, as check.sh read left them.  Fails if one has changed since."""
import glob, hashlib, os, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)))
files = sorted(f for g in ("../../../code/small/Cargo.toml", "../../../code/small/asm/*", "../../../code/small/c/*", "../../../code/small/rust/src/**", "../../Fastp/*.lean", "Extra/Layouts/*.txt", "Extra/Layouts/dump.sh", "*/*.ll", "*/*.rs", "*/lower.*", "Rust/refuse.py", "Rust/pins.txt", "Rust/asm.txt", "Rust/modes.sh", "*/faults.*", "Rust/returns.*", "Rust/tuned[-_]faults.*", "*/machine.S", "*/text.py", "A64/returns.py", "A64/inline.S", "Dump/*.txt", "Dump/*.img", "Dump/*.pub", "Dump/dump.*", "*/head-*.txt", "Rust/tuned-[a-z]*[0-9].txt", "Methods/*[0-9]-[0-9]*.txt", "Methods/dump.sh", "*/sets.txt", "../Routines/**/*.S", "Layouts/*-*.txt", "Layouts/More/*-*.txt", "Layouts/Any/*.txt", "Layouts/Base/*.txt", "Layouts/Both/*-*.txt", "Layouts/both.sh", "Layouts/Across/*/head.txt", "Layouts/*.img", "Layouts/Watch/*.txt", "Layouts/dump.sh", "Layouts/cut.py", "Text/image*") for f in glob.glob(g, recursive=True) if os.path.isfile(f))
text = "".join(f"{hashlib.sha256(open(f, 'rb').read()).hexdigest()[:32]} {f}\n" for f in dict.fromkeys(files))
if x := [f for f in glob.glob("*/*.ll") if "\nattributes #" not in open(f).read()]: sys.exit(f"stripped: {x}")
if sys.argv[1:] == ["--write"]: open("lowered.txt", "w").write(text)
elif text != open("lowered.txt").read(): sys.exit("the texts, dumps or IR are not those of the code: run check.sh read")
