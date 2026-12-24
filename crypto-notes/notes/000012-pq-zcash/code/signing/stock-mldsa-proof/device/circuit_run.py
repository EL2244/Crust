# Replies of the emulated wallet firmware are handed to the circuit ml (../cycle, program reply), which has its own code
# for the key digest.
from host import *
import subprocess as sp

os.chdir(HERE)
sys.path.insert(0, HERE + '/../../../shared/device-shell')
import shell, wallet as w

env = dict(os.environ, RUSTFLAGS='-C target-cpu=native')
seed = bytes(range(32))


def circuit(form, b):
    open('build/reply', 'wb').write(b)
    # fmt: off
    return sp.check_output([
        'cargo', 'run', '-q', '--release', '--manifest-path', '../cycle/Cargo.toml', '--bin', 'reply', form,
        'build/reply',
    ], env=env, text=True).split()
    # fmt: on


for form in 'XY':
    e = wallet(form, 1, 0)
    d = shell.Device(e, seed)
    n = 0
    for i in range(5):
        q, m = d.payment(i)
        r = shell.run(e, q, seed)['reply']
        n += circuit(form, m + r) == [w.CHAINID.hex(), d.tk.hex(), 'true']
    print(
        'form %s: %d of 5 replies open the enrolled leaf word and satisfy the circuit; on another message: %s'
        % (form, n, circuit(form, bytes(32) + r)[2])
    )
