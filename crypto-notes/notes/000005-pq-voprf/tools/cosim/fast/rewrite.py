"""What makes Aeneas's output build over the fast library (Aeneas.lean beside this file)."""
import re
from pathlib import Path


def library(usize):
    t = Path(__file__).with_name("Aeneas.lean").read_text()
    return t.replace("| .U32 => 32", "| .U32 | .Usize => 32").replace("| .I32 => 32", "| .I32 | .Isize => 32") \
        .replace("| .U32 => 0x", "| .U32 | .Usize => 0x") if usize == 32 else t


def rewrite(t):
    t = re.sub(r"@\[step\] theorem.*\n(  .*\n)+|@\[global_simps, irreducible\]|@\[rust_loop\]|@\[reducible\]|attribute \[-instance\] optionCoe", "", t)
    t = t.replace("@[rust_loop_body]", "@[inline]").replace("2 ^ 63 ≤ t.val", "0x8000000000000000 ≤ t.v")
    t = re.sub(r"UScalar\.cast_fromBool\s+\.U128", "(fun b : Bool => toU128 (UScalar.cast_fromBool .U8 b))", t)
    t = re.sub(r"[UI]Scalar\.h?cast\s+\.([UI])128", r"to\g<1>128", t)
    t = re.sub(r"[UI]Scalar\.h?cast\s+\.([UI])", r"to\1 .\1", t)
    t = re.sub(r'toStr ("[^"]*")( \(by [^)]*\))?', r"\1", t)
    t = re.sub(r"@\[discriminant \w+\]\n(?=inductive \S+ \()", "", t)
    return re.sub(r"@\[discriminant \w+\]\n(inductive (\S+) where.*?)(\n\n|\Z)", r"\1\ndef \2.read_discriminant (x : \2) := x.ctorIdx\n\n", t, flags=re.S)
