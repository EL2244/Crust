"""Stock verifiers of ML-DSA-65 on M' = 0 || len(ctx) || ctx || M (FIPS 204, Algorithm 2): cryptography and Bouncy Castle."""
import glob, os, subprocess, tempfile
from cryptography.hazmat.primitives.asymmetric import mldsa
HERE = os.path.dirname(os.path.abspath(__file__))
def split(Mp):
    assert len(Mp) >= 2 and Mp[0] == 0 and len(Mp) >= 2 + Mp[1], 'not a formatted message of pure ML-DSA'
    return Mp[2:2+Mp[1]], Mp[2+Mp[1]:]
def pyca(pk, Mp, sig):
    ctx, M = split(Mp)
    try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, M, ctx or None); return True
    except Exception: return False
def bouncy(items, out=os.environ.get('BC_OUT', os.path.join(tempfile.gettempdir(), 'mldsa-bc65-%d' % os.getuid()))):
    """items: (pk, M', sig). One Java process for all. BC_JAR names bcprov.jar, BC_OUT the folder of the compiled class."""
    jar = os.environ.get('BC_JAR') or glob.glob('/usr/share/java/bcprov*.jar')[0]
    if not os.path.exists(out + '/Verify.class'):
        os.makedirs(out, exist_ok=True); subprocess.run(['javac', '-cp', jar, '-d', out, HERE + '/Verify.java'], check=True, capture_output=True)
    h = lambda b: b.hex() or '-'
    text = ''.join(' '.join(map(h, (pk, *split(Mp), sig))) + '\n' for pk, Mp, sig in items)
    r = subprocess.run(['java', '-Xmx200m', '-XX:+UseSerialGC', '-cp', jar + ':' + out, 'Verify'], input=text, text=True, capture_output=True, check=True)
    return [x == '1' for x in r.stdout.split()]
if __name__ == '__main__':
    k = mldsa.MLDSA65PrivateKey.generate(); pk = k.public_key().public_bytes_raw()
    it = []
    for ctx in (b'', b'abc'):
        s = k.sign(b'hello', ctx or None); Mp = bytes([0, len(ctx)]) + ctx + b'hello'
        it += [(pk, Mp, s), (pk, Mp + b'!', s), (pk, Mp, s[:-60] + bytes([s[-60] ^ 1]) + s[-59:]), (pk, Mp, s[:-1])]
    print([pyca(*x) for x in it]); print(bouncy(it))
