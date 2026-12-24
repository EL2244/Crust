"""Talks to the drivers of drv/."""
import os, subprocess
hx = lambda b: b.hex() or '-'
un = lambda s: b'' if s == '-' else bytes.fromhex(s)

class Driver:
    """A process that speaks the lines of drv/procs.c. A death of the process is the event ('crash', exit code)."""
    def __init__(s, cmd, name=None, env=None): s.cmd, s.name, s.env, s.p = cmd, name or os.path.basename(cmd[0]), env, None
    def start(s):
        s.err = open(os.devnull if not os.environ.get('DRV_ERR') else os.environ['DRV_ERR'], 'ab')
        s.p = subprocess.Popen(s.cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=s.err, env=s.env)
    def ask(s, line):
        if s.p is None or s.p.poll() is not None: s.start()
        out = []
        try:
            s.p.stdin.write(line.encode() + b'\n'); s.p.stdin.flush()
            while True:
                l = s.p.stdout.readline().decode().split()
                if not l: raise BrokenPipeError
                if l[0] == 'end': return out
                out.append(l)
        except BrokenPipeError:
            s.p.wait(); out.append(['crash', hx(str(s.p.returncode).encode())]); s.p = None; return out
    def call(s, entry, store, inp, coins):
        val = lambda l: tuple(map(un, l[1:3])) if l[0] in ('commit', 'reply') else un(l[1]) if l[0] in ('reveal', 'crash') else ' '.join(l[1:])
        return [(l[0], val(l)) for l in s.ask(' '.join(['call', entry, *map(hx, (*store, *inp, coins))]))]
    def close(s):
        if s.p: s.p.stdin.close(); s.p.wait(); s.p = None
