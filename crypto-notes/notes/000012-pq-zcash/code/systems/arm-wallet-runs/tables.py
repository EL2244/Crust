#!/usr/bin/env python3
"""The tables of the page, from the runs in measured/ on one core of an Arm server. Times are in seconds unless marked."""
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))
text = lambda name: open(os.path.join(HERE, name)).read()
run = lambda name: {k: float(v) for k, v in re.findall(r'^([a-z ]+)[ \t]([0-9.]+)$', text(f'measured/{name}.txt'), re.M)}
two = lambda x: f'{x:.2f}' if x < .995 else f'{x:.1f}' if x < 9.95 else f'{x:.0f}'
row = lambda *cells: print('|', ' | '.join(cells), '|')

saved = [('', line.split()) for line in text('payment-x86.out').splitlines()]
saved += [(f + '-', line.split()) for f in ('tower', 'leaf', 'flat') for line in text(f + '-x86.out').splitlines()]
digests = lambda words: [w for w in words if re.fullmatch(r'(\d+:)?[0-9a-f]{16,32}', w)]
same = [digests(words) == digests(text(f'measured/{f}{words[0]}.txt').split()) for f, words in saved]
print(f'Measured runs whose digests equal those of x86-64: {sum(same)} of {len(same)}')


def parts(name):
    """The start, the steps before and after approval with the mean number of tries in their searches, the peak in MB and the steps."""
    r = run(name)
    tries, mean, steps, after = map(int, re.search(r'tries (\d+) mean (\d+) steps (\d+) after (\d+)', text(f'measured/{name}.txt')).groups())
    search = r['search'] * mean / tries / steps
    return r['start'], r['before approval'] + search * (steps - after), r['after approval'] + search * after, r['peak'] / 1e3, steps


history = lambda name: run('history-' + name)['history proof']
tower = lambda kind, age: run(f'tower-{kind}-{age}')
sign = run('sign')['sign'] / 16
start, before, after, peak, _ = parts('new')
print('\n| Payment | Lookups | Time, s |\n| --- | --- | --- |')
for label, name, n in (('new', 'new', 0), ('1 year old', 'year', 206), ('5 years old', 'five', 1028), ('10 years old', 'ten', 2054),
                       ('20 years old', 'twenty', 4108), ('39.9 years old', 'most', 8190)):
    row('Two inputs, ' + label, f'{n:,}', two(start + before + history(name) + after + sign))
s, b, a, p, steps = parts('eight')
row('Eight inputs, new notes', '–', two(s + b + a + 3 * history('new') + sign))
year = tower('graded', 206)['history proof']  # 412 lookups, for a group of four year-old inputs
row('Eight inputs, a year old', '824', two(s + b + a + 2 * year + history('new') + sign))
n, groups = map(int, re.search(r'steps (\d+) history proofs (\d+)', text('payment.out')).groups())
row('Forty inputs, a year old', '4,120', two(s + n / steps * (b + a) + (groups - 1) * year + history('new') + sign))
s, b, a, p, _ = parts('two-signers')
row('Two signers, new notes', '–', two(s + b + a + history('new') + 2 * sign))
print(f'\nstart {start:.3f}, after approval {two(after + sign)}, a year of age {two((history("ten") - history("new")) / 10)}')
print(f'peak of memory, MB: new notes {peak:.0f}, two signers {p:.0f}, the history proof alone at 20 and 39.9 years', *(f"{run('history-' + k)['peak'] / 1e3:.0f}" for k in ('twenty', 'most')))
print('ten years, run whole:', two(sum(parts('ten')[:3]) + run('ten')['history proof'] + sign), f"in {parts('ten')[3]:.0f} MB")
for v in ('104', '128'):
    s, b, a, p, _ = parts('new-' + v)
    print(f'{v} kB variant, new and ten years:', *(two(s + b + a + sign + history(k + ('-128' if v == '128' else ''))) for k in ('new', 'ten')), f'in {p:.0f} MB')
s, b, a, p, _ = parts('new-all')
print('eight threads, new and ten years:', *(two(s + b + a + sign + history(k + '-all')) for k in ('new', 'ten')), f'in {p:.0f} MB')
alike = lambda pairs: [tower('graded', age)['history proof'] / history(k) for age, k in pairs]
big = alike(((514, 'five'), (1027, 'ten'), (2054, 'twenty'), (4095, 'most')))
print(f"the graded tower's history proofs over these: {alike(((103, 'year'),))[0]:.2f} at 206 lookups, {min(big):.2f} to {max(big):.2f} from 1,028")

print('\nThe programs below count the tries that their searches made.')
for kind in ('graded', 'short'):
    new, signature = tower(kind, 0), run(f'tower-{kind}-sign')['sign']
    rest = new['start'] + new['before approval'] + new['after approval'] + signature
    print(f'{kind} tower, new notes, after approval, ten years:', two(rest + new['history proof']), two(new['after approval'] + signature),
          two(rest + tower(kind, 1027)['history proof']))
print('flat design, 128, 256 and 512 epochs:', *(two(run(f'flat-{k}')['start'] + run(f'flat-{k}')['proof']) for k in (128, 256, 512)))
print('leaf proof, main shape:', two(run('leaf-main')['proof']))

c = run('check')
print(f"\nverifier, ms: start {1e3 * c['start']:.0f}, mergeable proof {1e3 * c['mergeable proof']:.0f}, block proof {1e3 * c['block proof']:.0f}; "
      f"{c['peak'] / 1e3:.0f} MB; 1,152 block proofs {two(1152 * c['block proof'])} s")
for name in ('block-75', 'block-1024', 'light-75', 'light-1024', 'seal-75', 'seal-910', 'terminal-512', 'terminal-12288'):
    t = text(f'measured/verifiers-{name}.txt')
    m = re.search(r'check\t([0-9.]+)', t)
    print(f'{name}, ms:', two(1e3 * float(m[1]) if m else float(re.search(r'(?:fastest|min) ([0-9.]+)', t)[1])))
