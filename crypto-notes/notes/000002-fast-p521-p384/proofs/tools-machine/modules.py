#!/usr/bin/env python3
"""modules.py pack [--drop] | unpack | check | list: most modules under NistP/Small, GoSmall and Routines are written by generators, one for each case.
  pack    moves them into generated/FAMILY.tar.xz, but those that plain.txt names, and writes NistP/.gitignore
  unpack  takes them out again (needed before lake build); an archive of which a module is in place is passed over
  check   fails unless the modules in place are those of the archives
  list    names the files that pack takes"""
import collections, glob, io, os, re, sys, tarfile
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NAME, MARK = re.compile(r'NistP/(Small/\w+|GoSmall|Routines)(/\w+)+\.lean'), re.compile(rb'-- (Generated|Split|Written) by ')
plain = set(open(root + '/tools-machine/plain.txt').read().split())
packed = lambda f: bool(NAME.fullmatch(f) and f not in plain and '/test/' not in f and MARK.match(open(os.path.join(root, f), 'rb').read(16)))


def members(a):
    with tarfile.open(a) as t: l = [(x.name, t.extractfile(x).read() if x.isreg() else b'') for x in t]
    for f, data in l:
        if not (NAME.fullmatch(f) and f not in plain and '/test/' not in f and MARK.match(data)): sys.exit('modules.py: %s in %s is not a generated module' % (f, a))
    return dict(l)


if __name__ == '__main__':
    os.chdir(root); op = (sys.argv[1:] or [''])[0]
    every, archives = sorted(glob.glob('NistP/**/*.lean', recursive=True)), {a: members(a) for a in sorted(glob.glob('generated/*.tar.xz'))}
    kept, here = {f: d for l in archives.values() for f, d in l.items()}, list(filter(packed, every))
    folders = collections.defaultdict(list)
    for f in every: folders[os.path.dirname(f)].append(f)
    ignored = '# Written by tools-machine/modules.py\n' + ''.join('/%s/*.lean\n' % d[6:] + ''.join('!/%s\n' % f[6:] for f in l if not packed(f)) for d, l in folders.items() if any(map(packed, l)))
    if op == 'list': print(*here, sep='\n')
    elif op == 'check':
        if archives and (kept != {f: open(f, 'rb').read() for f in here} or ignored != open('NistP/.gitignore').read()): sys.exit('modules.py: the modules in place are not those of generated/: pack them, or remove them and unpack')
    elif op == 'pack':
        if (lost := sorted(set(kept) - set(here))) and '--drop' not in sys.argv: sys.exit('modules.py: %d modules are not in place (%s ..): unpack first, or --drop them' % (len(lost), lost[0]))
        families = collections.defaultdict(list)
        for f in here: families[NAME.fullmatch(f)[1].replace('/', '-')].append(f)
        for a in archives: os.remove(a)
        os.makedirs('generated', exist_ok=True)
        for name, files in families.items():
            with tarfile.open('generated/%s.tar.xz' % name, 'w:xz', format=tarfile.GNU_FORMAT) as t:
                for f in files:
                    data = open(f, 'rb').read(); x = tarfile.TarInfo(f); x.size = len(data); t.addfile(x, io.BytesIO(data))
        open('NistP/.gitignore', 'w').write(ignored)
        for f in here: os.remove(f)
        for d, _, _ in os.walk('NistP', topdown=False):
            if not os.listdir(d): os.rmdir(d)
    elif op == 'unpack':
        for l in archives.values():
            if any(map(os.path.lexists, l)): continue
            for f, data in l.items(): os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'wb').write(data)
    else: sys.exit(__doc__)
