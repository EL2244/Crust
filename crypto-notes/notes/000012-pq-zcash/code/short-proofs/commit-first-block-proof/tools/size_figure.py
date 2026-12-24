# size_figure.py out.svg : draws size against closing time on one core, from block/times.out and the terminals' outputs
import os, re, sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

here = os.path.dirname(os.path.abspath(__file__))
times = open(here + '/../block/times.out').read().split('a list of')[0]
fresh, table = map(int, re.search(r'seal: .* rerandomize (\d+) ms, table (\d+)', times).groups())  # the start of a close
seal = [((fresh + int(t)) / 1e3, int(b) / 1e3) for b, t in re.findall(r'^(?:plain|ms\d+): (\d+) B; .* seal (\d+)', times, re.M)]
ours = {n: ((fresh + table + int(t)) / 1e3, int(b) / 1e3)
        for n, b, t in re.findall(r'^([\w-]+): slots.*\n  closed \d+ times: (\d+) B, median (\d+)', times, re.M)}
folder = here + '/../../recursive-backend-block-proof/recursive-design/'
sizes = dict(re.findall(r'^([\w-]+): .*mean (\d+) bytes', open(folder + 'run.out').read(), re.M))
for name, median in re.findall(r'^([\w-]+), 1 core: .*? median ([\d.]+)', open(folder + 'times.out').read(), re.M):
    ours[name] = ((fresh + table) / 1e3 + float(median), int(sizes[name]) / 1e3)

series = [('seal, retuned', seal, '#777777'),
          ('commit-first, one tree', [ours['one-tree']], '#D55E00'),
          ('commit-first', [ours[n] for n in ('fast', 'middle', 'short')], '#D55E00'),
          ('four-layer', [ours['four-layer-' + n] for n in ('fast', 'short')], '#0072B2'),
          ('terminal, two layers', [ours['two-layers-' + n] for n in ('faster', 'shorter')], '#009E73'),
          ('terminal, three layers', [ours['three-layers-' + n] for n in ('faster', 'shorter')], '#CC79A7')]
plt.rcParams.update({'svg.fonttype': 'none', 'svg.hashsalt': '', 'font.family': 'sans-serif', 'font.size': 10})
f, a = plt.subplots(figsize=(8.6, 4.4))
for label, points, color in series:
    a.plot(*zip(*points), 'o-', color=color, label=label, markerfacecolor='w' if label.endswith('tree') else color)
a.axhline(17.7, ls='--', color='#333333', lw=1, label="Tachyon's block proof")
a.set(xscale='log', yscale='log', xlabel='closing time on one core, s (logarithmic)', ylabel='proof size, kB (logarithmic)')
a.set_xticks([0.5, 1, 2, 3, 5, 8], ['0.5', '1', '2', '3', '5', '8'])
a.set_yticks([10, 15, 20, 30, 45, 60], ['10', '15', '20', '30', '45', '60'])
a.set_xlim(0.45, 1.3 * max(t for _, points, _ in series for t, _ in points))
a.set_ylim(12, 68)
a.minorticks_off()
a.grid(color='#e3e6ea')
a.set_title('Shorter block proofs cost time and assumptions', loc='left', fontweight='bold', fontsize=11)
a.legend(loc='center left', bbox_to_anchor=(1, 0.5), frameon=False)
for s in ('top', 'right'):
    a.spines[s].set_visible(False)
f.tight_layout()
f.savefig(sys.argv[1], metadata={'Date': None, 'Creator': None})
