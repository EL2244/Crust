# salted.sh DIR SALT : a copy of the chain's code in DIR/code in which G carries the salt (32 hex digits), as GSALT gives it to the Lean programs
set -e; cd "$(dirname "$0")/../.."; mkdir -p $1/code/systems $1/code/shared; cp -r shared/{group-proof,tower-kernels,logged-design} $1/code/shared
for d in systems/logged-design systems/lean-validator-trust signing/logged-device-reply wallets/pool-relay-flooding; do mkdir -p $1/code/$d; tar -C $d --exclude=build -cf - . | tar -C $1/code/$d -xf -; done
python3 - $1/code $2 <<'E'
import os, sys
s = bytes.fromhex(sys.argv[2]); n = 0
for d, _, fs in os.walk(sys.argv[1]):
    for f in fs:
        if f.endswith(('.h', '.c', '.cpp')):
            t = u = open(d + '/' + f, encoding='utf8').read()
            for i, w in enumerate((0x1f83d9abfb41bd6b, 0x5be0cd19137e2179)): u = u.replace('%#x' % w, '0x%016x' % (w ^ int.from_bytes(s[8 * i:8 * i + 8], 'little')))
            if u != t: open(d + '/' + f, 'w', encoding='utf8').write(u); n += 1
assert n, 'no file took the salt'
print('salted in', n, 'files')
E
