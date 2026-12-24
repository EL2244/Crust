"""mark.py TREE [FAULT]: in a copy of the note, the marks of code/ct call ct_public where they would ask Valgrind. The call changes no register.
FAULT removes one kind of clearing or, on x86-64, the mode for secrets, or leaves a copy in the frame of a call; taint.sh has to notice each.
With memcheck in its place, on aarch64, the marks reach ct_public through a function that saves the registers, since Memcheck's is plain C."""
import re, sys

def change(path, old, new, count=1):
    text, n = re.subn(old, lambda m: new(m) if callable(new) else new, open(f"{sys.argv[1]}/{path}").read(), flags=re.S)
    assert n == count, (path, old, n)
    open(f"{sys.argv[1]}/{path}", "w").write(text)

X86 = "lea rsp,[rsp-192]; {} push rax; push rdi; push rsi; {} call ct_public@PLT; pop rsi; pop rdi; pop rax; {} lea rsp,[rsp+192]"
A64 = "sub sp,sp,#80; {} stp x0,x1,[sp]; stp x16,x17,[sp,#16]; str x30,[sp,#32]; {} bl ct_public; ldp x0,x1,[sp]; ldp x16,x17,[sp,#16]; ldr x30,[sp,#32]; {} add sp,sp,#80"
calls = iter([
    X86.format("mov [rsp],{x};", "lea rdi,[rsp+24]; mov esi,8;", "mov {x},[rsp];"),
    A64.format("str {x},[sp,#48];", "add x0,sp,#48; mov x1,#8;", "ldr {x},[sp,#48];"),
    ".if {how} & 2; " + X86.format("", "push {at}; push {len}; pop rsi; pop rdi;", "") + "; .endif",
    ".if {how} & 2; " + A64.format("stp {at},{len},[sp,#48];", "ldp x0,x1,[sp,#48];", "") + "; .endif",
])
change("code/ct/src/check.rs", r'checked!\("[^)]*?(\([^)]*\)[^)]*?)*"\)', lambda m: "checked!(" + ", ".join(f'"{x}"' for x in next(calls).split("; ") if x) + ")", 4)
# A verdict is one byte, which keeps the record of public bytes short.
change("code/ct/src/check.rs", r"#\[inline\(always\)\]\npub\(crate\) fn public\(.*?\n}\n",
       lambda m: m[0] + m[0].replace("fn public", "fn verdict").replace("esi,8", "esi,1").replace("x1,#8", "x1,#1")
       .replace("mov {x},[rsp]", "movzx {x},byte ptr [rsp]").replace("ldr {x},", "ldrb {x:w},"))
change("code/ct/src/lib.rs", r"public64\(x as u64\) != 0", "check::verdict(x as u64) != 0")
# Runs are compared, so the clock stands still and no file of the system is read.
change("code/sylvanite/src/passwords/limit.rs", r"std::thread::available_parallelism\(\)\.map_or\(1, \|n\| n\.get\(\)\)", "1")
change("code/sylvanite/src/passwords/limit.rs", r"SystemTime::now\(\)(?=\S+map_or)", "(SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1 << 30))")

FAULTS = {
    "general": [("ct/src/guard.rs", r'"xor %\\\\r,%\\\\r"', '"nop"'), ("ct/src/guard.rs", r'"mov x\\\\r, xzr"', '"nop"')],
    "vectors": [("ct/src/guard.rs", r'"vzeroall"', '"nop"'), ("ct/src/guard.rs", r'"movi [^"]*"', '"nop"')],
    "wide": [("ct/src/guard.rs", r'"vpxord %xmm[^"]*"', '"nop"')],
    "masks": [("ct/src/guard.rs", r'"kxorw [^"]*"', '"nop"')],
    "stack": [("ct/src/guard.rs", r"\n        stack\(\);", "")],
    "heap": [("ct/src/wiping.rs", r"p\.write_bytes\(0, layout\.size\(\)\);", "")],
    "frame": [("sylvanite/src/api.rs", r"guarded\(\|\| base::same_bytes\(&\*self\.0, other\)\)",
               "let mine = *self.0; core::hint::black_box(&mine); guarded(|| base::same_bytes(&mine, other))")],
    "mode": [("ct/src/guard.rs", r'"ldmxcsr \[\{0\} \+ 4\]"', '"nop"')],
}
if sys.argv[2:] == ["memcheck"]:
    pairs = [f"x{i},x{i + 1},[sp,#{8 * i}]" for i in range(2, 16, 2)] + [f"q{i},q{i + 1},[sp,#{160 + 16 * i}]" for i in range(0, 32, 2)] + ["x18,x30,[sp]"]
    lines = [".text", ".p2align 2", ".globl keeping", ".hidden keeping", "keeping:", "sub sp,sp,#672", *(f"stp {p}" for p in pairs), "mrs x2,nzcv", "str x2,[sp,#128]",
             "bl ct_public", "ldr x2,[sp,#128]", "msr nzcv,x2", *(f"ldp {p}" for p in pairs), "add sp,sp,#672", "ret"]
    change("code/ct/src/check.rs", "bl ct_public", "bl keeping", 3)
    change("bench/ct/src/marks.rs", r"\Z", "global_asm!(" + ", ".join(f'"{x}"' for x in lines) + ");\n")
else:
    for file, old, new in FAULTS[sys.argv[2]] if sys.argv[2:] else []:
        change("code/" + file, old, new)
