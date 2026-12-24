"""The circuit files of a branch's block proofs. files(branch) gives their folder and the two digests (f0, n0) that the branch record holds.
They depend on pid, stage and capacities only, are made once in a process of their own, and are kept under build/files."""
import ctypes as C, glob, hashlib, os, shutil, subprocess, sys
from primitives import LD, P0, E, LAG, LA, Z32

def files(b):
    libs = sorted(f for k in b['K'] for f in glob.glob('%s/lib*_%s_%d.so' % (LD, b['stage'], k))) + [LD + '/libap.so', LD + '/libseal.so']
    key = hashlib.sha256(repr((P0, b['stage'], b['K'], [(f, os.path.getmtime(f)) for f in libs])).encode()).hexdigest()[:16]
    folder = '%s/../files/%s-%s-%s' % (LD, b['stage'], '-'.join(map(str, b['K'])), key)
    if not os.path.exists(folder + '/digests'):
        work = '%s.%d' % (folder, os.getpid()); os.makedirs(work)
        digests = ''.join(subprocess.check_output([sys.executable, __file__, part, work, b['stage'], *map(str, b['K'])], text=True) for part in ('f0', 'n0'))
        open(work + '/digests', 'w').write(digests)
        try: os.rename(work, folder)
        except OSError: shutil.rmtree(work)      # another process was first
    return folder, open(folder + '/digests').read().split()

if __name__ == '__main__':
    part, folder, stage, *K = sys.argv[1:]; K = tuple(map(int, K))
    if part == 'f0':
        out = C.create_string_buffer(32)
        e = C.CDLL(LD + '/libseal.so').seal_files(folder.encode(), LD.encode(), P0, ' QM'.index(stage), (C.c_uint * len(K))(*K), len(K), (C.c_uint * 3)(E, LAG, LA), out)
        assert not e, e
        print(out.raw.hex())
    elif stage == 'Q': print(Z32.hex())
    else:      # the merge types' digest reads no branch name
        import types, config, proofs
        proofs.REAL = 'lan'
        print(proofs.Lib(0, stage, K[0], K, Z32, 0, types.SimpleNamespace(**config.R)).n0.hex())
