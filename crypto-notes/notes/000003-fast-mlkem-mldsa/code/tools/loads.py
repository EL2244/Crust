#!/usr/bin/env python3
"""loads.py OBJECT..: fails if an instruction reads memory into a general register or the flags, unless an lfence follows it and it is
neither a plain load nor a jump (GNU objdump). The functions of ML-DSA verification are left out."""
import re, subprocess, sys

ALWAYS = r'pop|leave|enter|lods|scas|cmps[bwlq]? |xlat|rep\w* (?!ret|movs|stos|nop)'
NEVER = r'lea |(data16 |cs )*nop|set|prefetch|rep |movs[bwlq] |stos|j[^m]|(call|jmp) +[^* ]|mov[bwlq]? +[$%][^(:]*,|movabs +%|or[ql] +.0x0,(0x\w+)?\(%rsp\)$'
FLAGS = r'v?(ptest|testp|u?comis|pcmp[ei]str|cvtt?s[sd]2u?si)'
PLAIN = r'pop +%|leave|mov +.*,%(r\d+d?|[re][a-z]+)$|movz.[lq]|(notrack )?(call|jmp)'
memory = lambda t: any(not re.match(r'\*?[$%{]', o) or re.match(r'\*?%[fg]s:', o) for o in re.sub(r'\(.*?\)', '()', t).split(' ')[-1].split(',')) and ' ' in t
bad = len(sys.argv) < 2
for path in sys.argv[1:]:
    text = subprocess.check_output(['objdump', '-d', '--no-show-raw-insn', path], text=True)
    functions = {name: [line.split('\t')[1].split('#')[0].strip() for line in body.splitlines() if ':\t' in line] for name, body in re.findall(r'<(.*)>:\n((?:.+\n)*)', text)}
    bad |= not any(functions.values())
    for name, code in functions.items():
        if re.match(r'((read|row_of_w1|verify|verify_kept)(44|65|87)|unpack_hints|fastpq_mldsa.._(verify|prepare_pk)\w*)(\.|$)', name):
            continue
        for t, after in zip(code, code[1:] + ['']):
            reads = re.match(ALWAYS, t) and not t.startswith('popcnt') or memory(t) and not re.match(NEVER, t) and (re.match(FLAGS, t) or not re.search(r'%([xyz]mm|k\d|st)', t))
            if reads and (after != 'lfence' or re.match(PLAIN, t)):
                print(path, name, t)
                bad = 1
sys.exit(bad)
