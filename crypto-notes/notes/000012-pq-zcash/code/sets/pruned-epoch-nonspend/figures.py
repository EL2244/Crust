#!/usr/bin/env python3
# Draws the page's two figures into notes/sets/figures: sizes from designs.out and value/proofs.out, times from child/times.out.
import os, sys
sys.dont_write_bytecode = True
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from designs import INPUTS, YEAR, built
plt.rcParams.update({'svg.fonttype': 'none', 'svg.hashsalt': '0', 'font.family': 'sans-serif', 'font.size': 10})
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', '..', '..', 'notes', 'sets', 'figures', 'pruned-epoch-nonspend-%d.svg')
BLUE, RED, GREY = '#0072B2', '#D55E00', '#555555'

def finish(fig, ax, n, title, x, y, xt, yt):
    ax.set_xscale('log'); ax.set_yscale('log'); ax.minorticks_off()
    ax.set_xticks(xt); ax.set_xticklabels(['%g' % v for v in xt]); ax.set_yticks(yt); ax.set_yticklabels(['%g' % v for v in yt])
    ax.set_title(title, loc='left', fontweight='bold', fontsize=11); ax.set_xlabel(x); ax.set_ylabel(y)
    ax.grid(color='#e3e6ea'); ax.spines[['top', 'right']].set_visible(False); ax.legend(frameon=False, loc='upper left')
    fig.tight_layout(); fig.savefig(out % n, metadata={'Date': None, 'Creator': None})

fig, ax = plt.subplots(figsize=(8.6, 3.6))
table = [[float(x) for x in l.split()] for l in open(os.path.join(here, 'designs.out')) if l[0].isdigit()]
ax.plot([r[0] for r in table], [r[2] for r in table], '--', color=RED, label='reads as ordinary constraints (computed)')
reads = [int(n[6:]) for n in built if n.startswith('inline')]
ax.plot([n / INPUTS / YEAR for n in reads], [built['inline%d' % n] for n in reads], 'o', color=RED, ms=5, label='the same, built')
ax.plot([r[0] for r in table], [r[3] for r in table], '--', color=GREY, label='uncommitted layers in the value proof (estimated)')
ax.plot([.1, 9.96], [built['V']] * 2, color=BLUE, lw=2, label='child of 4,096 rows')
ax.plot([.1, 39.9], [built['V16384']] * 2, ':', color=BLUE, lw=2, label='child of 16,384 rows')
finish(fig, ax, 1, 'Size of the value proof against the age that it can hide', 'age of four inputs, years', 'kB', [.1, .2, .5, 1, 2, 5, 10, 20, 40], [50, 70, 100, 150, 200, 300, 450, 650])

fig, ax = plt.subplots(figsize=(8.6, 3.6))
rows = [l.split() for l in open(os.path.join(here, 'child', 'times.out'))]
for prover, style in (('reference', '-o'), ('fast', '--o')):
    for isa, colour in (('avx2', RED), ('gfni', BLUE)):
        p = [(int(r[3]) / 102.7, float(r[6]) / 1e3) for r in rows if r[:3] == [prover, isa, '4096'] and int(r[3])]
        ax.plot(*zip(*p), style, color=colour, ms=4, label='%s prover, %s' % (prover, isa.upper()))
finish(fig, ax, 2, 'Time to make the child against the summed age of its notes (one core)', 'note-years', 'seconds', [1, 2, 5, 10, 20, 40], [.02, .05, .1, .2, .5, 1, 2, 5])
