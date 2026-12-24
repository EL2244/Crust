"""Draws table.png and table-dark.png: one correlated tree, a hidden path and the sums in the compact table.

    python3 table.py [DIRECTORY]    writes the two files beside this script, or into DIRECTORY
"""
import sys
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
matplotlib.rcdefaults()  # local settings must not change the picture
import matplotlib.pyplot as plt

DEPTH, HIDDEN_LEAF = 4, 5
BLUE, ORANGE = '#0072B2', '#E69F00'


def draw(path, ink, paper, faint):
    fig, ax = plt.subplots(figsize=(7.2, 3.1), dpi=200, facecolor=paper)
    place = lambda j, i: ((i + 0.5) * 2 ** (DEPTH - j), -j)
    for j in range(1, DEPTH + 1):
        hidden = HIDDEN_LEAF >> (DEPTH - j)
        for i in range(2 ** j):
            x, y = place(j, i)
            px, py = place(j - 1, i // 2)
            ax.plot([x, px], [y, py], color=faint, lw=0.9, ls='-' if j > 1 else ':', zorder=1)
            fill = ORANGE if i == hidden else BLUE if i == hidden ^ 1 else paper
            ax.scatter(x, y, s=95, marker='s' if i % 2 == 0 else 'o', facecolor=fill, edgecolor=ink, lw=0.9, zorder=2)
        first = (hidden ^ 1) % 2 == 0
        ax.text(17, -j, rf'$x_{{e,{j}}}$' + ('' if first else r'$\,+\,\bar w$'), color=ink, va='center', fontsize=12)
    ax.text(*place(0, 0), r'$\bar w$', color=ink, ha='center', va='bottom', fontsize=12)
    ax.text(17, 0, 'output at this depth', color=ink, va='bottom', fontsize=9)
    marks = [('s', paper, 'first child, summed in $x_{e,j}$'), ('o', paper, 'second child'),
             ('o', ORANGE, 'hidden'), ('o', BLUE, 'opened')]
    handles = [plt.Line2D([], [], ls='', marker=m, mfc=c, mec=ink, ms=8, label=t) for m, c, t in marks]
    ax.legend(handles=handles, loc='upper center', bbox_to_anchor=(0.5, 0.02), ncol=4, frameon=False,
              fontsize=9, labelcolor=ink, handletextpad=0.2, columnspacing=1.2)
    ax.set_xlim(0, 21)
    ax.set_ylim(-DEPTH - 0.4, 0.5)
    ax.axis('off')
    fig.savefig(path, bbox_inches='tight', facecolor=paper, metadata={'Software': None})


directory = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent)
draw(directory / 'table.png', '#1f2328', '#ffffff', '#9aa0a6')
draw(directory / 'table-dark.png', '#e6edf3', '#0d1117', '#6e7681')
