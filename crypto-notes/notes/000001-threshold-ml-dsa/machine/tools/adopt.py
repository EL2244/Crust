#!/usr/bin/env python3
"""adopt.py WORKS: after a change to the compiler, and build.py FOLDER WORKS --compile for each program, puts the new binaries into this
tree, with the modules that check them, the place of Keccak in them, and their sizes and hashes in the calling programs. build.py then checks the result."""
import collections, glob, hashlib, os, re, shutil, subprocess, sys, tempfile
H, works = os.path.dirname(os.path.dirname(os.path.realpath(__file__))), sys.argv[1]
read = lambda p: open(p, 'rb').read()
mark = lambda b: '0x' + hashlib.sha3_512(b).digest()[7::-1].hex()
first = lambda d: [int(x.split()[2]) for x in open(d + '/image.spec') if x[:5] == 'entry'][:2]
keccak = lambda d: sum(x.count(',') + 1 for x in open(d + '/image.s').read().split('m_keccak_f:')[0].split('\n') if x[:6] == '\t.byte')
modules, shared = collections.defaultdict(dict), {}
for orders in sorted(glob.glob(H + '/*/orders.txt')):
    F = os.path.dirname(orders); lines = [x.split() for x in open(orders)]
    shared[F] = re.findall(r'shared/(\w+)/lean', re.search(r'(?m)^part %s .*' % os.path.basename(F), open(H + '/claims.txt').read())[0])
    for _, _, _, there, _, data in [x for x in lines if x[:1] == ['compile']]:
        for t in 'x64', 'a64':
            new, old, name = f'{works}/{os.path.basename(F)}/compiled/{there}/{t}', f'{F}/{there}/{t}', data.split('.')[-1] + t.upper()
            if read(new + '/image.bin') == read(old + '/image.bin'): continue
            for c in glob.glob(F + '/moulin/caller/*.[ch]'):
                text = open(c).read().replace(mark(read(old + '/image.bin')), mark(read(new + '/image.bin')))
                text = text.replace('image, %d)' % os.path.getsize(old + '/image.bin'), 'image, %d)' % os.path.getsize(new + '/image.bin'))
                (a, b), (x, y) = first(old), first(new)
                open(c, 'w').write(text.replace(f'a = {a}; b = {b - a};', f'a = {x}; b = {y - x};').replace(f'AT = {a}, CHECKS_STEP = {b - a} ', f'AT = {x}, CHECKS_STEP = {y - x} '))
            for c in glob.glob(F + '/lean/SpongeEnd/Place.lean') * (name[:6] == 'Moulin'):
                text = open(c).read(); open(c, 'w').write(text.replace(f'=> {keccak(old)}', f'=> {keccak(new)}'))
            for f in os.listdir(old): shutil.copy(f'{new}/{f}', old)
            bin = os.path.dirname(data.replace('.', '/'))
            with tempfile.TemporaryDirectory() as T:
                os.makedirs(f'{T}/{bin}'); shutil.copy(next(p for d in [F] + [f'{H}/shared/{s}' for s in shared[F]] if os.path.exists(p := f'{d}/lean/{bin[:-4]}/Src.lean')), f'{T}/{bin}/..')
                for f in glob.glob(f'{new}/{name}*'): shutil.copy(f, f'{T}/{bin}')
                subprocess.run([sys.executable, '-B', F + '/moulin/binary/cut.py', T, name], check=True)
                for f in os.listdir(f'{T}/{bin}'): modules[f'{bin}/{f}'][F] = read(f'{T}/{bin}/{f}')
            for f in glob.glob(f'{F}/lean/{bin}/{name}*') + glob.glob(f'{H}/shared/*/lean/{bin}/{name}*'): os.remove(f)
for f, texts in modules.items():  # a module goes to the first shared folder whose programs all have it with one text
    for F, text in texts.items():
        fits = lambda s: f[-5:] == '.lean' and all(texts.get(G) == text for G in shared if s in shared[G])
        open(next((f'{H}/shared/{s}' for s in shared[F] if fits(s)), F) + '/lean/' + f, 'wb').write(text)
