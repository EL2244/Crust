"""Changes a copy of the package.  A change is a list of steps: "= A" replaces the line that holds A by the lines with +, "< A" puts them before it, "> A" behind it,
"$ FILE" at the end of a file, and "~ A" replaces the pattern A by the next line in all files.  A has to name one line; "FILE: A" looks in one file, "A #2" takes the second."""
import glob, os, re, subprocess
PACKAGES = dict(bytes='bytes', rand='crypto/rand', runtime='runtime', sync='sync', encoding='encoding', crypto='crypto', ecdh='crypto/ecdh', subtle='crypto/subtle', errors='errors', slices='slices', unsafe='unsafe')

def rows(path): return re.findall(r'^### (\S+) (.*)\n((?:(?!### ).*\n)*)', open(path).read(), re.M)

def change(pkg, steps):
    for op, what, new in re.findall(r'^([=<>$~]) (.*)\n((?:\+.*\n)*)', steps, re.M):
        new = [l[1:] for l in new.splitlines()]
        files = sorted(f for f in glob.glob(pkg + '/*.go') if not f.endswith('_test.go'))
        if op == '$': open(f'{pkg}/{what}', 'a').write('\n'.join(new) + '\n'); continue
        if op == '~':
            found = [(f, re.subn(what, new[0], open(f).read())) for f in files]
            if not any(n for _, (_, n) in found): raise ValueError(f'nothing matches {what}')
            for f, (t, _) in found: open(f, 'w').write(t)
            continue
        file, what, nth = re.fullmatch(r'(?:(\w+\.go): )?(.*?)(?: #(\d))?', what).groups()
        found = [(f, i) for f in files if file in (None, os.path.basename(f)) for i, l in enumerate(open(f).read().split('\n')) if what in l]
        if len(found) != 1 and not (nth and int(nth) <= len(found)): raise ValueError(f'{len(found)} lines hold {what}')
        f, i = found[int(nth or 1) - 1]
        lines = open(f).read().split('\n')
        lines[i + (op == '>'):i + (op != '<')] = new
        open(f, 'w').write('\n'.join(lines))

def builds(pkg, arch):      # after the imports are put right; gives what the compiler says
    for _ in range(5):
        said = subprocess.run(['go', 'build', '.'], cwd=pkg, env=dict(os.environ, GOARCH=arch), capture_output=True, text=True).stderr
        said = re.sub(r'(?m)^go: downloading.*\n', '', said)
        mend = re.findall(r'^\./(\w+\.go):\d+:\d+: (?:"(\S+)" imported and not used|undefined: (%s)$)' % '|'.join(PACKAGES), said, re.M)
        if not mend: return said
        for f, unused, wanted in set(mend):
            t = open(f'{pkg}/{f}').read()
            open(f'{pkg}/{f}', 'w').write(re.sub(rf'(?m)^(import )?\s*"{unused}"\n', '', t) if unused else re.sub(r'(?m)^package fastp$', f'package fastp\nimport "{PACKAGES[wanted]}"', t))
    return said
