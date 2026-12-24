"""jobs.py TEXT: the job file.  The signature of the routine comes from its entry; all else is checked."""
import re, sys
t = open(sys.argv[1]).read()
size = int(re.search(r"leaq (\d+)\(%r12\), %r12", t)[1])
at = {l.split()[1]: int(l.split()[0]) for l in open(sys.path[0] + "/places.txt") if len(l.split()) == 2}
inline = [at[n] for n in "S T D E H0 H1 W ν C Z".split()]      # operands of the products in line
slots = sorted(x for x in map(int, re.findall(r"vmovq %xmm0, (\d+)\(%rdi\)", t[t.index("chain521clear:"):])) if x % 128 == 0 and x in inline)
probe = lambda rbp: ["probe Lu_avx2chain521%s %s" % (u, " ".join("[rdi+%d]x32" % (s - 128) for s in slots)) for u in ("head", "half", "finish")]
def seg(n, l, *x): print("\n ".join(["seg %s %s" % (n, l)] + list(x)) + "\nend")
def reach(a, b=None, seen=()):
    s = t[t.index(a + ":" * (a[0] != "#")):]; s = s[:s.index(b)] if b else s[:re.search(r"\n  (ret|jmp Lu_avx2chain\w+)\n", s).end()]
    return s + "".join(reach(u, None, seen) for u in set(re.findall(r"(?:call|jmp) (Lu_avx2chain521(?:head|half|finish))", s)))
def behind(a, b=None, more=""):      # the words behind first factors, of which loads take four bytes
    l = {int(x) for x in re.findall(r"leaq (\d+)\(%rdi\), %rsi\n  leaq .*\n  call Lu_avx2chain521mul", reach(a, b))} | {at[n] for n in more.split()}
    return "in " + " ".join("[rdi+%d]" % x for x in sorted(l))
cols = "out v0x4 v1x4 v3x4 v4x4 v5x4 rax rcx"
seg("lmul", "Lu_avx2chain521mul", "region B0 0 256 r", "region B1 0 256 r", "ptr rsi B0 128", "ptr rbx B1 128", "in [rsi]", cols)
seg("lsqr", "Lu_avx2chain521sqr", cols)
C = ["const r15 536870911", "gap 64", "use lmul lsqr", "out auto"]
whole = ["ptr rdi B0 0"]
seg("start", "Lu_avx2chain521start", "const r14 57", behind("Lu_avx2chain521start"), *C, *whole, *probe(0))
seg("resume", "Lu_avx2chain521resume", "const r14 -199", behind("Lu_avx2chain521resume"), *C, *whole, *probe(0))
for i, c in enumerate((1081, 825, 569, 313)): seg("turn" + str(i + 1) * (i > 0), "Lfastp521avx2_times_twice", "stop Lfastp521avx2_times_twice", "const r14 %d" % c, behind("Lfastp521avx2_times_twice", "times_tenth:", "S C H0 H1"), *C, *whole, *probe(0))
seg("last", "Lfastp521avx2_times_twice", "stop Lfastp521avx2_times_doubled", "const r14 57", behind("Lfastp521avx2_times_twice", "times_doubled:", "S C H1"), *C, *whole, *probe(0))
seg("add", "Lu_avx2chain521add", "const r14 -199", behind("Lu_avx2chain521add"), *C, *whole)
seg("tail", "Lfastp521avx2_times_ends", "stop Lfastp521avx2_times_result", "const r14 -199", behind("Lu_avx2chain521add") + " [rdi+%d]" % at["C"], *C, *whole)
seg("qmul", "Lu_avx2lanes521mul", "out [rdi]x36")
seg("qsqr", "Lu_avx2lanes521sqr", "out [rdi]x36")
for k in "01": seg("words" + k, "Lu_avx2lanes521words" + k, "out " + " ".join("[rdi+%d]x9" % (160 * l) for l in range(4)))
USE = "use lmul start resume turn turn2 turn3 turn4 last add tail qmul qsqr words0 words1"
saved = re.search(r"movq %rdi, (\d+)\(%rsp\)", t[t.index("Lfastp521avx2_times:"):])[1]
seg("core", "Lfastp521avx2_times_body", "stop Lfastp521avx2_times_leave", "align B0 64 0", "region B0 0 %d w" % (int(saved) + 72), "ptr rsp B0 64", "region B1 0 216 w", "ptr [rsp+%s] B1 0" % saved,
    "in [rsi]x9 [rdx]x27", "out [B1+0]x27", USE, "strict")
print("entry A Lfastp521avx2_times out:216 in:72 in:216\n apart\n keeps\n void\n const mxcsr 0x1fbf\n use core\nend")
seg("hd", "Lu_avx2chain521head", "use lsqr", "const r14 57", behind("Lu_avx2chain521head", None, "S"), "const r15 536870911", *whole, *probe(0))
seg("fin", "Lu_avx2chain521finish", "const r14 57", "const r15 536870911", "ptr rbp B0 256", *whole, *probe(0))
