# scan.py: what a stateless wallet reads and computes. Bytes come from the byte model; the time of one part from scan.c.
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, HERE + '/../../../shared/logged-design')
import block_bytes as model

MEMO, STUBS, BUNDLE = 1702, 600, model.form(2)       # memo: ../../approval-count-bounds/lengths.py
DAY, YEAR = 86400, 365.25
cover = {'first stage': model.direct(910, model.S['Q']) / 910, 'second stage, one merger': model.merged(910, model.S['N'], 'all') / 910,
         'second stage, mergers of four': model.merged(910, model.S['N'], 4) / 910}
columns = BUNDLE - STUBS + MEMO
for rate in (10, 910 / 75):
    print('payments a second %.2f: GB a day, columns that a scan reads %.2f;' % (rate, rate * DAY * columns / 1e9),
          'whole blocks', {k: round(float(rate * DAY * (BUNDLE + MEMO + c) / 1e9), 2) for k, c in cover.items()})
rate = 910 / 75
whole = BUNDLE + MEMO + cover['first stage']
print('full blocks: TB a year %.2f; TB a decade, columns %.1f, whole blocks %.1f; nullifiers of the epoch trees, GB a year %.1f' % (
    rate * DAY * YEAR * whole / 1e12, 10 * rate * DAY * YEAR * columns / 1e12, 10 * rate * DAY * YEAR * whole / 1e12, 2 * rate * DAY * YEAR * 32 / 1e9))

inc, lib = os.environ.get('SSL'), os.environ.get('SSLLIB')      # as in ../chain/build.sh
flags = (['-I' + inc] if inc else []) + (['-L' + lib, '-Wl,-rpath,' + lib] if lib else [])
exe = HERE + '/../chain/build/scan'
os.makedirs(os.path.dirname(exe), exist_ok=True)
subprocess.check_call(['gcc', '-O3', '-march=native', '-w', HERE + '/scan.c', '-o', exe] + flags + ['-lcrypto'])
part, kem = map(float, subprocess.check_output([exe]).split())
print('one part under eight keys: %.0f us, of which decapsulation %.0f' % (part, kem))
print('at ten payments a second, for each account: %.1f core-minutes a day, %.0f core-hours for ten years' % (
    10 * DAY * part / 6e7, 10 * DAY * YEAR * 10 * part / 3.6e9))
