#!/usr/bin/env python3
"""faults.py: seeds faults into copies of code.S and shows that the executor or the checks of Main.lean refuse each, and pass without one (after a build of Words; symx64 and lake on PATH).
The copies are evaluated by compiled code."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
import gen
gen.recipes()
found, text = gen.pieces(gen.ORDER), open(gen.HERE + '/code.S').read()
gen.called(found); used = set(gen.carve.read(gen.HERE + '/code.fn'))
FAULTS = [(None, None, None), ('first', r'384_sub', '384_plus'), ('triple', r'384_square', '384_minus'), ('triple_end', r'mov x27, #4', 'mov x27, #3'), ('centre1', r'add x1, ', 'add x2, '), ('centre3', r'#48\n', '#0\n'),
          ('both2', r'sub x1, x1, #96', 'add x1, x1, #96'), ('pair10', r'x4, x4, #48', 'x4, x4, #96'), ('planes', r'zip2 ', 'zip1 '), ('digits', r'#102', '#104'), ('digits', r'#204', '#200'),
          ('digits', r'csinv x7, x7, x7, ne', 'csinv x7, x7, x7, eq'), ('bytes', r'#6, #6', '#7, #6'), ('bytes', r'movi v22.16b, #31', 'movi v22.16b, #15'), ('bytes', r'ins v20.b\[15\], v20.b\[14\]', 'nop'),
          ('rows_end', r'mov x9, #1', 'mov x9, #2'), ('start', r'384_unh', '384_half'), ('start', r'str q2, ', 'str q1, '), ('plus', r'csel (x\d+), (x\d+), (x\d+)', r'csel \1, \3, \2'), ('window', r'mov x1, #6', 'mov x1, #5'), ('window', r'b Lm_times384_twice', 'b Lm_times384_tangent'), ('tangent', r'umulh ', 'mul '), ('tangent', r'#0x5{16}', '#0x3333333333333333'), ('twice', r'lsl #32', 'lsl #31'),
          ('twice', r'adc ', 'add '), ('add', r'umulh ', 'mul '), ('add', r'stp (x\d+), (x\d+)', r'stp \2, \1'), ('add_end', r'#3520', '#3616'), ('last', r'x0, #96', 'x0, #48'),
          ('keep', r'mov x28, x30', 'nop'), ('rescale_calls', r'384_mul', '384_sub'), ('powers', r'sp, #1168', 'sp, #1216'), ('both', r'384_sub', '384_plus'), ('both_calls', r'\[sp, #584\]', '[sp, #592]'), ('raise', r'adds ', 'subs '),
          ('piece', r'\{v24.16b, v25.16b\}', '{v26.16b, v27.16b}'), ('end', r'ldp x21, x22', 'ldp x22, x21'), ('end', r'ldp d8, d9', 'ldp d9, d8'), ('end', r'add sp, sp, #160', 'add sp, sp, #144'),
          ('digits', r'#0x2973', '#0x2975'), ('digits', r'(ands xzr, x8, )#1', r'\1#2'), ('mul', r'umulh ', 'mul '), ('sub', r'sbcs ', 'adcs '), ('pair_calls', r'ldr x2, \[sp, #592\]', 'ldr x2, [sp, #584]'), ('square', r'adcs ', 'adds '), ('minus', r'sbcs ', 'adcs '), ('half', r'adcs ', 'adds '), ('unh', r'(adc|sbc)s ', 'eor '), ('scale', r'sp, #1264', 'sp, #1216'),
          ('centre2', r'sp, #1360', 'sp, #1376'), ('centre4', r'384_(half|mul|sub|plus)', '384_minus'), ('look', r'mov x3, #3', 'mov x3, #2'), ('last', r'384_half', '384_minus'),
          ('twice', r'#0x5555555555555555', '#0x3333333333333333'), ('add', r'eor (x\d+), (x\d+), #0x5{16}', r'mov \1, \2'), ('rows_end', r'eor x9, x9, #0x5{16}', 'nop'),
          # the result stays: a branch and a load on secrets, stores to k, behind R and above the frame, a larger frame
          ('last_end', r'b Lm_times384_end', 'ldr x1, [x0]\n  cbz x1, Lm_times384_end\n  b Lm_times384_end'), ('last_end', r'b Lm_times384_end', 'ldr x1, [x0]\n  and x1, x1, #8\n  ldr x1, [x0, x1]\n  b Lm_times384_end'),
          ('last_end', r'b Lm_times384_end', 'ldr x1, [sp, #648]\n  str xzr, [x1]\n  b Lm_times384_end'), ('last_end', r'b Lm_times384_end', 'str xzr, [x0, #144]\n  b Lm_times384_end'),
          ('end', r'add sp, sp, #160', 'add sp, sp, #160\n  str xzr, [sp]'), ('last_end', r'b Lm_times384_end', 'str xzr, [sp, #-16]\n  b Lm_times384_end')]


def run(fault):
    after, old, new = fault
    tmp, t = tempfile.mkdtemp(), text
    if after:
        m = re.compile(old).search(t, t.index('Lm_times384_%s:' % after))
        t = t[:m.start()] + m.expand(new) + t[m.end():]
    open(tmp + '/code.S', 'w').write(t)
    shutil.copy(gen.HERE + '/flat.fn', tmp); open(tmp + '/Control.lean', 'w').write(open(gen.HERE + '/whole.txt').read().replace('cert_decide', 'native_decide').replace('/-!', 'macro_rules | `(tactic| cert_decide) => `(tactic| native_decide)\n/-!', 1))
    try:
        gen.jobs(found, tmp, used)
        r = subprocess.run(['timeout', '900', 'lake', 'lean', tmp + '/Control.lean'], cwd=gen.PROOFS, capture_output=True, text=True)
        why = re.findall(r'Control.lean:(\d+):\d+: error: (.*)|error: \S*Control.lean:(\d+):\d+: (.*)', r.stdout + r.stderr)
        how = 'accepted' if r.returncode == 0 else 'refused by Lean: ' + ' '.join(why[0])[:90] if r.returncode == 1 and why else r.stdout[-300:] + r.stderr[-300:]
    except SystemExit as e:
        how = ('refused by the executor: ' if 'line ' not in str(e) else '') + (re.findall(r'.*(?:check false|exception).*', str(e)) or [str(e)])[0][:120]
    print(after or 'no fault', old or '', how, flush=True)
    shutil.rmtree(tmp)
    return not how.startswith('refused') if after else how != 'accepted'


with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 6))) as pool:
    sys.exit(any(list(pool.map(run, FAULTS))))
