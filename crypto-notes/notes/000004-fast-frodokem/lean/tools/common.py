"""What the scripts of this folder share."""

import json
import pathlib
import re
import subprocess
import sys
import tempfile
import textwrap

LEAN = pathlib.Path(__file__).resolve().parent.parent
NOTE = LEAN.parent
WIDTH = 100


def shared() -> list[pathlib.Path]:
    """The folders of compiled files of the packages that lakefile.toml requires."""
    packages = json.loads((LEAN / "lake-manifest.json").read_text())["packages"]
    return [(LEAN / p["dir"]).resolve() / ".lake/build/lib/lean" for p in packages]


def anchor(copy: pathlib.Path) -> None:
    """Makes a copy of this folder find those packages."""
    for file in (copy / "lakefile.toml", copy / "lake-manifest.json"):
        file.write_text(file.read_text().replace('"../../', f'"{NOTE.parent}/'))


class Failure(Exception):
    """An input that a script does not read."""


def paragraph(text: str) -> str:
    """The text on lines of at most WIDTH characters."""
    return textwrap.fill(text, WIDTH, break_long_words=False, break_on_hyphens=False)


def assemble(source: pathlib.Path, arch: str) -> tuple[bytes, list[int]]:
    """The bytes of the .text section of source, and for x86-64 where each instruction starts."""
    with tempfile.TemporaryDirectory() as directory:
        built, raw = pathlib.Path(directory, "o.o"), pathlib.Path(directory, "o.bin")
        if arch == "x86_64":
            subprocess.run(["as", "--64", "-o", built, source], check=True)
        else:
            features = "-mattr=+v8.2a,+aes,+sha3,+dotprod"
            run = ["llvm-mc", "-triple=aarch64-linux-gnu", features, "-filetype=obj", "-o", built, source]
            subprocess.run(run, check=True)
        dump = ["llvm-objdump", "-r", built]
        if "R_" in subprocess.run(dump, check=True, capture_output=True, text=True).stdout.replace(".eh_frame", "\0").split("\0")[0]:
            raise Failure(f"{source} has a relocation")
        tool = "objcopy" if arch == "x86_64" else "llvm-objcopy"
        subprocess.run([tool, "-O", "binary", "-j", ".text", built, raw], check=True)
        starts = []
        if arch == "x86_64":
            run = ["objdump", "-d", "-z", "-w", "--no-show-raw-insn", "-j", ".text", built]
            dump = subprocess.run(run, check=True, capture_output=True, text=True).stdout
            starts = [int(m, 16) for m in re.findall(r"^ +([0-9a-f]+):\t", dump, re.M)]
        return raw.read_bytes(), starts


def write(files: dict[pathlib.Path, str]) -> int:
    """Writes the files, or with --check compares them."""
    status = 0
    for path, text in files.items():
        if "--check" not in sys.argv:
            path.write_text(text, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != text:
            print(f"{path.relative_to(NOTE)} is not what the script writes", file=sys.stderr)
            status = 1
    return status
