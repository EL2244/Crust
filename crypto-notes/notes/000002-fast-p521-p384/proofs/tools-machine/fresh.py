#!/usr/bin/env python3
"""fresh.py: run before a build.  Lake does not see the files that a module reads while it is elaborated (assembly, C,
contracts, certificates).  Their hash is kept beside the compiled module, which is removed when the hash has changed.
--mark: only writes the hashes, for a build that is known to be new."""
import glob, hashlib, os, re, sys
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
build = os.environ.get('BUILD', root)
NOTES = dict(Isa='000015-processor-model/lean', Standards='000014-standards/lean', Forms='000014-standards/lean', Theorems='000014-standards/theorems')      # modules of other notes count as ours where they are imported
home = lambda m: '../../%s/' % NOTES[m.split('.')[0]] if m.split('.')[0] in NOTES else ''


def reads(f):
    """the files that a string of the module names, or begins the name of"""
    text = re.sub(r'/-.*?-/|--[^\n]*', '', open(f).read(), flags=re.S)
    names = {n for n in re.findall(r'"([\w./-]+)"', text) if re.search(r'\w', n) and not n.startswith(('target/', '/'))}
    space = re.findall(r'^namespace (?:\S*\.)?(\w+)', text, re.M)[:1]      # arith_cert reads certs/NAMESPACE.NAME.json
    names |= {'certs/%s.%s.json' % (s, n) for s in space for n in re.findall(r'^arith_cert (\w+)', text, re.M)}
    return sorted({os.path.realpath(x) for n in names for x in [os.path.join(os.path.dirname(f), n)] + glob.glob(os.path.join(os.path.dirname(f), n) + '.*')
                   if os.path.isfile(x) and not x.endswith(('.lean', '.sh', '.py'))})


def digest(files):
    return hashlib.sha256(b''.join(hashlib.sha256(open(x, 'rb').read()).digest() for x in files)).hexdigest()


def compiled(f): return os.path.join(build, '.lake/build/lib/lean', os.path.relpath(f, root)[:-5])


def current(f):
    r = reads(f)
    return not r or os.path.exists(compiled(f) + '.reads') and open(compiled(f) + '.reads').read() == digest(r)


if __name__ == '__main__':
    for f in glob.glob(root + '/NistP/' + os.environ.get('ONLY', '') + '**/*.lean', recursive=True):
        if not current(f):
            for x in glob.glob(compiled(f) + '.*') * ('--mark' not in sys.argv): os.remove(x)
            os.makedirs(os.path.dirname(compiled(f)), exist_ok=True)
            open(compiled(f) + '.reads', 'w').write(digest(reads(f)))
