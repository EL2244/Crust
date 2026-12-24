#!/usr/bin/env python3
"""Draws the page's two figures from costs.py: python3 figures.py 1 > FILE.svg, and the same with 2."""
import sys
from math import log10

sys.dont_write_bytecode = True
import costs

BLUE, GRAY, GRID, INK = '#0072B2', '#5b6573', '#dde1e7', '#1c2530'


def text(x, y, s, anchor='start', fill=INK, size=13, weight=400, more=''):
    return '<text x="%.1f" y="%.1f" text-anchor="%s" fill="%s" font-size="%d" font-weight="%d"%s>%s</text>' % (x, y, anchor, fill, size, weight, more, s)


def line(x1, y1, x2, y2, stroke=GRID, more=''):
    return '<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s"%s/>' % (x1, y1, x2, y2, stroke, more)


def rect(x, y, w, h, fill, more=''):
    return '<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"%s/>' % (x, y, w, h, fill, more)


def save(index, height, title, parts):
    if sys.argv[1:] == [str(index)]:
        f = sys.stdout
        f.write('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 %d" font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif">\n' % height)
        f.write('\n'.join([rect(0, 0, 860, height, '#fff'), text(8, 20, title, size=15, weight=700)] + parts) + '\n</svg>\n')


DASH = ' stroke-dasharray="6 4" stroke-width="2"'
X = lambda kb: 74 + 220 * log10(kb)
Y = lambda b: 380 - 231 * log10(b / 100)
p = []
for kb in 1, 10, 100, 1000:
    p += [line(X(kb), 60, X(kb), 460), text(X(kb), 478, format(kb, ','), 'middle', GRAY)]
for b in 50, 100, 200, 500, 1000, 2000:
    p += [line(74, Y(b), 842, Y(b)), text(66, Y(b) + 4, format(b, ','), 'end', GRAY)]
p += [text(458, 498, 'address size, kB (logarithmic)', 'middle', GRAY),
      text(0, 0, 'bytes that a reader downloads per cell (logarithmic)', 'middle', GRAY, more=' transform="translate(18 265) rotate(-90)"'),
      rect(74, 33, 10, 14, BLUE), text(90, 44, 'this page: delivery data, and with the argument for 4,096 slots'),
      rect(520, 33, 10, 14, GRAY), text(536, 44, 'other pages')]
p += [rect(X(1.5), Y(1736), X(1.7) - X(1.5), Y(1488) - Y(1736), GRAY),
      text(X(1.7) + 8, Y(1736) + 6, 'Sealed cell: one ciphertext', weight=600), text(X(1.7) + 8, Y(1736) + 22, '1,488–1,736 bytes', fill=GRAY, size=12)]
for flow, name, dx, anchor in ('fts', 'Finish-then-sign', -11, 'end'), ('stf', 'Sign-then-finish', 2, 'start'):
    low, high = sum(costs.FLOWS[flow][:2]), costs.read(flow, 4096, 4096)
    x = X(23.7) + dx
    at = x - 8 if anchor == 'end' else x + 17
    p += [rect(x, Y(high), 9, Y(low) - Y(high), BLUE), text(at, Y(high) + 12, name, anchor, weight=600),
          text(at, Y(high) + 28, '%.0f → %.0f bytes' % (low, high), anchor, GRAY, 12)]
p += [rect(X(520), Y(167), X(2070) - X(520), Y(137) - Y(167), GRAY),
      text(X(2070), Y(137) + 18, 'Ticket KEM, checked in the wallet proof', 'end', weight=600),
      text(X(2070), Y(137) + 34, '137–167 bytes', 'end', GRAY, 12)]
save(1, 510, 'Delivery bytes against address size', p)

M = lambda mb: 190 + 6.2 * mb
p = []
for x, fill, name in (8, BLUE, 'clue stream and slot map'), (204, '#E69F00', 'private row fetches'), (364, GRAY, 'headers and cells that carry records'):
    p += [rect(x, 35, 13, 13, fill), text(x + 19, 46, name)]
for mb in 0, 25, 50, 75, 100:
    p += [line(M(mb), 78, M(mb), 348), text(M(mb), 366, str(mb), 'middle', GRAY)]
p.append(text(M(50), 390, 'MB per day', 'middle', GRAY))
for y, syncs, name in (92, 1, 'One sync per day'), (224, 3, 'Three syncs per day'):
    p.append(text(8, y, name, weight=700))
    for i, (colors, label) in enumerate(((1, '1 color, 31 kB address'), (2, '2 colors, 94 kB'), (4, '4 colors, 221 kB'))):
        c, x, at = costs.clue(colors, syncs), 0, y + 12 + 32 * i
        p.append(text(180, at + 16, label, 'end'))
        for key, fill in ('stream', BLUE), ('fetches', '#E69F00'), ('headers', GRAY):
            p.append(rect(M(x), at, M(x + c[key]) - M(x), 22, fill, ' stroke="#fff" stroke-width=".8"'))
            x += c[key]
        p.append(text(M(max(x, 50.5)) + 6, at + 16, '%.0f' % x, weight=600))
p += [line(M(50), 78, M(50), 348, '#111', DASH), text(M(50) + 6, 76, '50 MB', weight=600)]
save(2, 400, 'Daily download with the clue at 100 payments per second', p)
