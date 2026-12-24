#!/usr/bin/env python3
"""faults.py: seeds faults into copies of routine.S and shows that the executor or the check of Top.lean refuses each, and passes without one (after a build; symx64 and lake on PATH).
The copies are evaluated by compiled code."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
import gen, jobs
text, whole = open(gen.HERE + '/routine.S').read(), open(gen.HERE + '/whole.txt').read()
END = r'add sp, sp, #4, lsl #12'
FAULTS = [(None, None, None), ('recode', '#102', '#104'), ('recode', '#204', '#200'), ('recode', 'csinv x16, xzr, xzr, ne', 'csinv x16, xzr, xzr, eq'), ('recode', 'sbcs ', 'adcs '), ('cut', '#48', '#47'),
          ('digits', r'movi (v\d+.16b), #31', r'movi \1, #15'), ('digits', r'movi (v\d+.8h), #255', r'movi \1, #0'), ('digits', 'uzp1 ', 'uzp2 '), ('list0', '0x419447e16c1', '0x519447e16c1'), ('list0', '0xca00b6023f024b0,', '0xca00b6023b024b0,'),
          ('list0', r'(quad 0x\w+)3\n', '\\g<1>1\n'), ('table', 'list0', 'list1'), ('run', 'mov x5, #1', 'mov x5, #2'), ('run', '#3360', '#3296'), ('row', 'sbfx', 'ubfx'), ('row', 'asr x9', 'lsr x9'),
          ('row', 'mla z2', 'mls z2'), ('row', 'x4, #1, ', 'x4, #2, '), ('row', r'shl (v\d+.2d, v\d+.2d), #32', r'shl \1, #31'), ('places', '#24', '#16'), ('places', r'stp x8, x9, \[x7, #16\]', 'stp x9, x8, [x7, #0]'),
          ('places', r'prfm pldl2keep, \[x27, #256\]', 'ldr x8, [x28]\n  prfm pldl2keep, [x8]'), ('done', 'mov x30, x29', 'nop'), ('sixteen', '#3552', '#3488'), ('sixteen', 'add x27, x27, #16', 'add x27, x27, #32'), ('sixteen', '#2048\n', '#1024\n'),
          ('tabled', 'mov x3, #8', 'mov x3, #7'), ('limb', 'lsl #3', 'lsl #2'), ('limb', 'zip2 ', 'zip1 '), ('limb', 'orr ', 'and '), ('limb', r'eor (v\d+.16b), (v\d+.16b), v\d+.16b', r'mov \1, \2'),
          ('limb_end', 'add x0, x0, #16', 'add x0, x0, #32'), ('list1', 'quad 0x1e6', 'quad 0x1e5'), ('started', '#63', '#62'), ('digit', 'mov x3, #5', 'mov x3, #4'), ('digit', '#128', '#256'),
          ('double', 'sqrdmlah ', 'mla_'), ('double', 'smulh ', 'umulh '), ('double', 'lsl #3', 'lsl #2'), ('double', r'asr #16', 'asr #17'), ('double', r'sub (v\d+.2d)', r'add \1'), ('seam', 'madd ', 'msub '), ('seam', r'sqrdmulh ', 'mul '),
          ('seam', r'ld1r (\{.*?\}), \[x27\]', r'ld1r \1, [x1]'), ('seam', 'trn1 ', 'trn2 '), ('seam_end', 'add x27, x27, #1', 'add x27, x27, #2'), ('end', '#108', '#106'), ('list2', 'quad 0xc19', 'quad 0xb19'), ('ended', '#256', '#320'),
          ('join', '#-4', '#-3'), ('join', r'adcs x7, x7, x11', 'adcs x7, x7, xzr'), ('join', 'lsl #32', 'lsl #31'), ('three', 'smulh ', 'umulh '), ('three', r'#2584\]', '#2576]'), ('three', r'mla (z\d+.d, p0/m), (z\d+.d), z\d+.d', r'mla \1, \2, \2'), ('three', r'adr (z\d+.d), \[(z\d+.d), (z\d+.d)', r'adr \1, [\3, \2'), ('pool', r'\.byte (\d+)', '.byte 3'), ('pool', r'2973', '2975'),
          ('join_end', r'ldp x21, x22', 'ldp x22, x21'), ('join_end', r'ldp d8, d9', 'ldp d9, d8'),
          # the result stays: a branch and a load on secrets, a prefetch on secrets, stores behind R and below the frame, x18
          ('join_end', END, 'cbz x5, Lover_it\nLover_it:\n  nop\n  cbz x5, Lover_all\n  nop\nLover_all:\n  ' + END), ('join_end', END, 'and x5, x5, #8\n  ldr x5, [sp, x5]\n  ' + END), ('join_end', END, 'prfm pldl2keep, [x5]\n  ' + END),
          ('join_end', END, 'str xzr, [x0]\n  ' + END), ('join_end', END, 'str xzr, [sp, #-16]\n  ' + END), ('join_end', END, 'mov x18, #0\n  ' + END)]


def run(fault):
    after, old, new = fault
    tmp, t = tempfile.mkdtemp(), text
    if after:
        m = re.compile(old).search(t, t.index('Lm_times384s_%s:' % after))
        t = t[:m.start()] + m.expand(new.replace('mla_', 'sqrdmulh ')) + t[m.end():]
    open(tmp + '/routine.S', 'w').write(t)
    open(tmp + '/code.jobs', 'w').write('first %s\n' % re.search(r'after (\d+)', whole)[1] + jobs.text())
    r = subprocess.run(['symx64', tmp + '/code.jobs', tmp + '/code', tmp + '/routine.S'], capture_output=True, text=True)
    if r.returncode or 'check false' in r.stdout:
        how = 'refused by the executor: ' + (r.stdout + r.stderr).strip().split('\n')[-1][:110]
    else:
        for x in ('fn', 'cert', 'spec'):
            shutil.copy(gen.HERE + '/parts.' + x, tmp)
        open(tmp + '/Control.lean', 'w').write(whole)
        r = subprocess.run(['timeout', '900', 'lake', 'lean', tmp + '/Control.lean'], cwd=gen.HERE + '/../../../..', capture_output=True, text=True)
        why = re.findall(r'error: (.*)', r.stdout + r.stderr)
        how = 'accepted' if r.returncode == 0 else 'refused by Lean: ' + why[0][-70:] if r.returncode == 1 and why and 'decide' in why[0] else 'unclear: ' + r.stdout[-300:] + r.stderr[-300:]
    print(after or 'no fault', old or '', how, flush=True)
    shutil.rmtree(tmp)
    return not how.startswith('refused') if after else how != 'accepted'


with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 6))) as pool:
    sys.exit(any(list(pool.map(run, FAULTS))))
