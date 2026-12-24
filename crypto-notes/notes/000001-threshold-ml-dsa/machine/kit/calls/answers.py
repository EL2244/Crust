"""answers.py keep DRIVER < LIST > KEPT: the calls of procedures on which the driver (../drv, Rust with checks) does not fault, each with a hash of its answer.
answers.py DRIVER KEPT: the same calls on another driver; procedures that it lacks are passed over. It stops at the first answer that differs."""
import hashlib, subprocess, sys, threading
keep = sys.argv[1] == 'keep'; lines = list(sys.stdin if keep else open(sys.argv[2])); n = 0
p = subprocess.Popen(sys.argv[1 + keep], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
threading.Thread(target=lambda: (p.stdin.writelines(l if keep else l[17:] for l in lines), p.stdin.close()), daemon=True).start()
for l in lines:
    said = p.stdout.readline(); h = hashlib.sha256(said.encode()).hexdigest()[:16]; p.stdout.readline()
    if keep: sys.stdout.write(f'{h} {l}' * said.startswith('out'))
    elif said != 'bad\n' and h != l[:16]: sys.exit('FAIL ' + l[17:97])
    n += said.startswith('out')
print(n, 'calls of procedures, equal', file=sys.stderr if keep else sys.stdout); sys.exit(not n)
