#!/usr/bin/env python3
"""kernel.py ROWS ifma|avx2|neon|sx1|sa1 PARTS [spoil]: Lean files Rows/P<k>.lean in which the kernel (decide +kernel) evaluates Isa.Core.step on what a processor did (all rows, or MOST of them drawn at random).
sx1, sa1: the lines of that map, which each file reads from a text of its own.  spoil: each row with one bit changed has to be refused."""
import sys, os, random, re
rows, prog, parts = open(sys.argv[1]).read().splitlines(), sys.argv[2], int(sys.argv[3]); spoil = len(sys.argv) > 4
lines = prog[0] == 's' and [l.rstrip('\n').split('\t')[-1] for l in open(prog + '.map') if l[0] == 'l']
H = lambda s: '[' + ', '.join('0x' + x for x in s.split()) + ']'
get = lambda k: next(l[5:] for l in rows if l.startswith(k))
seen = [i for i, x in enumerate(get('SEEN').split()) if x != '0']
os.makedirs('Rows', exist_ok=True)
head = lambda program, code, data, constants: '''import Isa.Run
%s
set_option maxRecDepth 100000
def codeAt : List W := %s
def dataAt : List W := %s
def seen : List Nat := %s
def constant (a : W) : Option Byte := (dataAt.zip %s).findSome? fun (b, d) => if (a - b).toNat < d.size then some (byteOf d.words (a - b).toNat) else none
/-- One step of the model from the state before gives the registers, the window of memory and the address after. -/
def agrees (i : Nat) (here next low rip : W) (pre post m0 m1 : List W) : Bool :=
  let env : Env := { code := fun a => if a = here then prog.code[i]?.map (·, next) else none
                     sym := fun | .code k => codeAt.getD k 0 | .data j => dataAt.getD j 0 }
  match step env (post.getD · 0) ⟨(pre.getD · 0), fun a => if (a - low).toNat < 176 then byteOf m0 (a - low).toNat else (constant a).getD 0, here⟩ with
  | none => false
  | some (s, e) => s.rip == rip && seen.all (fun l => s.reg l == post.getD l 0) && (List.range 22).all (fun j => s.mem.word low 176 j == m1.getD j 0) &&
      (e.size == 0 || (e.addr - low).toNat + e.size ≤ 176 || !e.isStore && (constant e.addr).isSome)
''' % (program, code, data, seen, constants)
R = [l.split(' | ') for l in rows if l.startswith('ROW')]; random.seed(1); R = random.sample(R, min(len(R), int(os.environ.get('MOST', len(R)))))
for p in range(parts):
    mine, opened = R[p::parts], 'open Isa Isa.Core Isa.X86\n'
    with open('Rows/P%d.lean' % p, 'w') as f:
        if lines:      # T stands at the first line and D in the page; calls come last, since the parser joins the nops behind a call
            a64, some = prog == 'sa1', sorted({int(r[0].split()[1]) for r in mine})
            open('Rows/P%d.S' % p, 'w').write('#include "fastp_asm%s.h"\n%sFASTP_TEXT lines_text\nLr_t:\n' % ('_a64' * a64, '#@ vl any\n' * a64) +
                ''.join('  %s\n' % re.sub(r'\b[TD]\b', lambda m: 'Lr_' + m[0].lower(), lines[i]) for i in some) + '  ret\nFASTP_RODATA lines_data\nLr_d:\n  .quad 0\n')
            f.write(head('import Isa.Include\n%s%s_program prog "P%d.S"\n#guard prog.code.length == %d' % (opened, 'a64' if a64 else 'x86', p, len(some) + 1), H(get('CODE').split()[0]), '[0x20001800]', '([] : List Data)'))
        else: f.write(head('import %s\n%sabbrev prog := NistP.GoSmall.Asm.%s' % ('NistP.GoSmall.Asm.NeonCode' if prog == 'neon' else 'Ifma', opened, prog), H(get('CODE')), H(get('DATA')), 'prog.data'))
        for h, pre, post, m0, m1 in mine:
            _, i, a, n, low, rip = h.split()
            if spoil:
                w = post.split(); c = [l for l in seen if w[l] != pre.split()[l] and not 16 <= l < 20] or [l for l in seen if not 16 <= l < 20]; l = random.choice(c); w[l] = '%x' % (int(w[l], 16) ^ 1 << random.randrange(64)); post = ' '.join(w)
            f.write('example : agrees %s 0x%s 0x%s 0x%s 0x%s %s %s %s %s = %s := by decide +kernel\n' % (some.index(int(i)) if lines else i, a, n, low, rip, H(pre), H(post), H(m0), H(m1), 'false' if spoil else 'true'))
print(len(R), 'rows of', len({r[0].split()[1] for r in R}), 'instructions')
