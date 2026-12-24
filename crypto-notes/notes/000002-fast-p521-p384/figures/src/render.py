#!/usr/bin/env python3
"""render.py FIG.svg [--look [x0 y0 x1 y1]]: writes FIG.png (2x) with headless Chromium (playwright) and checks the layout:
text outside the margins, too small, overlapping other text, or lying on strokes or dark fills; number of words.
--look prints a coarse picture of the figure, or of a part of it, in characters."""
import sys, os, re, io, shutil
from playwright.sync_api import sync_playwright
from PIL import Image
import numpy as np
path = sys.argv[1]; svg = open(path).read()
W, H = map(float, re.search(r'viewBox="0 0 ([\d.]+) ([\d.]+)"', svg).groups())
exe = os.environ.get('CHROME') or shutil.which('chrome-headless-shell')      # None: playwright's own
JS = '''()=>[...document.querySelectorAll('text')].flatMap(t=>{const L={};const sp=[...t.querySelectorAll('tspan')].filter(x=>!x.querySelector('tspan'));
 const fs=Math.max(...(sp.length?sp:[t]).map(x=>parseFloat(getComputedStyle(x).fontSize)));const R=[];
 for(const x of (sp.length?sp:[t])){const r=document.createRange();r.selectNodeContents(x);for(const b of r.getClientRects())if(b.width>0.5&&x.textContent.trim())R.push({x:b.left,y:b.top+b.height*.2,r:b.right,b:b.bottom-b.height*.2})}
 return [{s:t.textContent,fs,halo:t.hasAttribute('paint-order'),R}]})'''
with sync_playwright() as p:
    b = p.chromium.launch(executable_path=exe, args=['--no-sandbox'])
    pg = b.new_context(viewport={'width': int(W), 'height': int(H)}, device_scale_factor=2).new_page()
    pg.set_content('<body style="margin:0;background:#fff">' + svg + '</body>'); pg.wait_for_timeout(150)
    full = Image.open(io.BytesIO(pg.screenshot())).convert('RGB'); T = pg.evaluate(JS)
    pg.add_style_tag(content='text{visibility:hidden}'); bare = np.array(Image.open(io.BytesIO(pg.screenshot())).convert('L')).astype(int); b.close()
full.quantize(256, dither=Image.Dither.NONE).save(path[:-4] + '.png', optimize=True)
out = []
for i, a in enumerate(T):
    s = a['s'][:40]
    if a['fs'] < 13.4: out.append(f"SMALL {a['fs']:.1f} {s}")
    for r in a['R']:
        if r['x'] < 16 or r['r'] > W - 16 or r['y'] < 4 or r['b'] > H - 4: out.append('OUTSIDE ' + s); break
    for r in a['R']:
        q = bare[int(2*max(r['y'],0)):int(2*r['b'])+1, int(2*max(r['x'],0)):int(2*r['r'])+1]
        if q.size and q.max() - q.min() > 40 and not a['halo']: out.append(f"ON A STROKE OR EDGE at {r['x']:.0f},{r['y']:.0f} {s}"); break
    for c in T[i+1:]:
        if any(min(r['r'],u['r'])-max(r['x'],u['x']) > .5 and min(r['b'],u['b'])-max(r['y'],u['y']) > .5 for r in a['R'] for u in c['R']): out.append(f"OVERLAP {s} | {c['s'][:40]}")
g = np.array(full.convert('L')); ys, xs = np.where(g < 245)
words = sum(len(re.findall(r'[A-Za-z]{3,}', a['s'])) for a in T)
rows = (g < 245).any(axis=1); gap = max((len(m) for m in ''.join('x' if r else ' ' for r in rows).split('x')), default=0) / 2
print(f"{os.path.basename(path)}: {W:.0f}x{H:.0f}, ink x {xs.min()/2:.0f}..{xs.max()/2:.0f} y {ys.min()/2:.0f}..{ys.max()/2:.0f}, tallest empty band {gap:.0f}, {len(T)} labels, {words} words, {len(out)} issues")
for o in out: print('  ', o)
if '--look' in sys.argv:
    a = list(map(float, sys.argv[sys.argv.index('--look')+1:])) or [0, 0, W, H]
    q = bare[int(2*a[1]):int(2*a[3]), int(2*a[0]):int(2*a[2])]; cw = q.shape[1]/110; ch = 2*cw
    grid = [[' .:+#'[min(4, int((255 - (lambda z: 0.6*z.min()+0.4*z.mean())(q[int(y*ch):int((y+1)*ch)+1, int(x*cw):int((x+1)*cw)+1]))/36))] for x in range(110)] for y in range(int(q.shape[0]/ch))]
    for t in T:
        if not t['R']: continue
        r = t['R'][0]; y = int((r['y']+r['b']-2*a[1])/ch); x = int((2*r['x']-2*a[0])/cw); n = max(1, int(2*(max(u['r'] for u in t['R'] if abs(u['y']-r['y']) < 12)-r['x'])/cw))
        if 0 <= y < len(grid):
            for k, c in enumerate(t['s'][:n]):
                if 0 <= x+k < 110: grid[y][x+k] = c
    print('\n'.join(''.join(r).rstrip() for r in grid))
