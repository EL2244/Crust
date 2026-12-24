#!/usr/bin/env python3
"""Stands in for the program lean while check.py builds. It lets three of the modules that need 6 to 12 GB compile at a time, and waits while memory is short. With --sandbox it runs Lean under Landlock and a filter of system calls (Linux 6.12 or later,
x86-64), which bar plain writes outside one new folder (a run with no output gets none), new processes, connections and changes to the modes, owners and times of files. The outputs
move to their places once Lean has ended. This narrows what code that runs in the build can do. It does not stop a hostile author: such code can
forge its module's own object file, the list of barred calls is a list of known ones, and the sandbox is weaker for the user root."""
import ctypes, fcntl, itertools, os, platform, re, shutil, struct, subprocess, sys, tempfile, time
libc = ctypes.CDLL(None, use_errno=True)
def call(n, *a):
    r = libc.syscall(n, *a)
    if r < 0: raise OSError(ctypes.get_errno(), 'Landlock is not available')
    return r
WRITES = sum(1 << k for k in (1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15))  # every right on files but to run, read and list
PLAIN = sum(1 << k for k in (1, 4, 5, 7, 8, 14))  # to write, remove, make and truncate plain files and folders
# socket, connect, fork, vfork, chmod, chown, utime, mknod, xattr, modules, kexec, handles, bpf and io_uring
BARRED = (41, 42, 57, 58, 90, 91, 92, 93, 94, 132, 133, 175, 188, 189, 190, 197, 198, 199, 235, 246, 259, 260, 261, 268, 280, 304, 313, 320, 321, 425, 452, 463, 466)
def bar_calls():
    if platform.machine() != 'x86_64': raise OSError('no filter of system calls for this processor')
    load = lambda k: [(0x20, 0, 0, k)]; give = lambda v: [(0x06, 0, 0, v)]; allow, deny = give(0x7fff0000), give(0x50001)
    code = load(4) + [(0x15, 1, 0, 0xc000003e)] + deny + load(0) + [(0x35, 0, 1, 0x40000000)] + deny  # this processor's own calls alone
    for n in BARRED: code += [(0x15, 0, 1, n)] + deny
    code += [(0x15, 0, 1, 435)] + give(0x50026)  # clone3 is said not to exist, so that threads are made by clone
    code += [(0x15, 0, 4, 56)] + load(16) + [(0x45, 0, 1, 0x10000)] + allow + deny  # clone makes threads alone
    code += [(0x15, 0, 4, 302)] + load(16) + [(0x15, 0, 1, 0)] + allow + deny + allow  # prlimit for the process itself alone
    text = ctypes.create_string_buffer(b''.join(struct.pack('HBBI', *x) for x in code))
    if libc.prctl(22, 2, struct.pack('HP', len(code), ctypes.addressof(text)), 0, 0): raise OSError('the filter of system calls was refused')
def confine(folder):
    if call(444, None, 0, 1) < 6: raise OSError('Landlock is too old')
    attr = struct.pack('QQQ', WRITES, 3, 3); rules = call(444, attr, len(attr), 0)  # files; TCP bind and connect; sockets and signals
    for path, rights in ([(folder, PLAIN)] if folder else []) + [('/dev/null', 2 | 1 << 14)]:
        fd = os.open(path, os.O_PATH); call(445, rules, 1, struct.pack('=Qi', rights, fd), 0); os.close(fd)
    if libc.prctl(38, 1, 0, 0, 0): raise OSError('no_new_privs')
    call(446, rules, 0); os.close(rules); bar_calls()
HEAVY = r'/(Fixed/(Under|Further)\w*|SCertR\d+)\.lean'
def wait(folder):
    """Takes one of three places, which Lean keeps until it ends."""
    for k in itertools.cycle(range(3)):
        fd = os.open('%s/place%d' % (folder, k), os.O_RDONLY | os.O_CREAT); os.set_inheritable(fd, True)
        try: return fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError: os.close(fd); time.sleep(1)
def short():
    """Whether less than a fifth of the memory is free."""
    m = dict(l.split()[:2] for l in open('/proc/meminfo')) if os.path.exists('/proc/meminfo') else {}
    return 5 * int(m.get('MemAvailable:', 1)) < int(m.get('MemTotal:', 0))
if __name__ == '__main__':
    args = sys.argv[1:]; moves = []; root = os.environ['SANDBOX_SYSROOT']; env = dict(os.environ, LEAN_SYSROOT=root)
    outs = [k + 1 for k, a in enumerate(args[:-1]) if a in ('-o', '-i', '-c', '-b')]
    if outs and any(re.search(HEAVY + '$', a) for a in args): wait(os.environ['LEAN_SYSROOT'])
    for _ in range(300 if outs else 0):  # up to five minutes
        if not short(): break
        time.sleep(1)
    if args[:1] == ['--open']: os.execve(root + '/bin/lean', [root + '/bin/lean'] + args[1:], env)  # a build without --sandbox
    if not outs: confine(None); os.execve(root + '/bin/lean', [root + '/bin/lean'] + args, env)  # a run that writes nothing
    folder = env['TMPDIR'] = tempfile.mkdtemp(prefix='sandbox-', dir=os.path.dirname(args[outs[0]]))
    for k in outs: moves.append(os.path.dirname(args[k])); args[k] = os.path.join(folder, str(k), os.path.basename(args[k])); os.mkdir(os.path.dirname(args[k]))
    with open(os.environ['SANDBOX_LOG'], 'a') as log: log.write(''.join(os.path.abspath(a) + '\n' for a in args if a.endswith('.lean')))
    code = subprocess.run([root + '/bin/lean'] + args, preexec_fn=lambda: confine(folder), env=env, stdin=subprocess.DEVNULL).returncode
    for k, home in zip(outs, moves):  # a file of the new folder is copied, so that no process keeps a handle on an output
        name = os.path.basename(args[k])
        for f in (name, name + '.server', name + '.private', name[:-6] + '.ir', name[:-6] + '.ir.sig') if name.endswith('.olean') else (name,):
            p = os.path.join(folder, str(k), f)
            if code == 0 and os.path.isfile(p) and not os.path.islink(p): shutil.copyfile(p, os.path.join(home, f + '.new')); os.replace(os.path.join(home, f + '.new'), os.path.join(home, f))
    shutil.rmtree(folder); sys.exit(code if code >= 0 else 128 - code)  # a folder that cannot be removed fails the build
