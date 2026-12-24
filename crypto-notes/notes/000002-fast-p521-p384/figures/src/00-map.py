# The concept map at the level of chapters: which chapter needs which, and which rhyme. Data: ../../map/concepts.json.
import json, os, collections
from kit import *
here = os.path.dirname(os.path.abspath(__file__))
cs = json.load(open(here + '/../../map/concepts.json', encoding='utf-8'))
NAMES = ['problem', 'doubling', 'addition', 'variable base', 'fixed base', 'exceptions', 'inversion', 'verification', 'field, scalar', 'field, vector',
         'microarch.', 'search', 'constant time', 'proofs, tests', 'comparison']
ch = {c['id']: int(c['told'][:2]) for c in cs if c.get('told', '')[:2].isdigit()}
needs, rhymes = collections.Counter(), collections.Counter()
for c in cs:
    for k, M in (('needs', needs), ('rhymes_with', rhymes)):
        for e in c['edges'].get(k, []):
            a, b = ch.get(c['id']), ch.get(e['to'])
            if a and b and a != b and (k == 'needs' or c['id'] < e['to']): M[max(a, b), min(a, b), k == 'needs' and a < b] += 1
ahead = sum(v for (a, b, f), v in needs.items() if f)      # needs that point to a later chapter
n, u, x0, y0 = len(NAMES), 25, 146, 176
s = SVG(540, y0 + n*u + 78, "A matrix of the fifteen chapters. Below the diagonal, squares count the ideas of the row's chapter that depend on an idea of an earlier chapter; above it, discs count pairs of ideas that use the same technique.")
s.title("Dependencies and shared techniques\nbetween chapters", "Rows and columns: chapters in reading order.\nArea of a mark: number of links between ideas.")
X = lambda j: x0 + (j - .5)*u; Y = lambda i: y0 + (i - .5)*u
for i, name in enumerate(NAMES, 1):
    s.line(x0, Y(i), x0 + n*u, Y(i), color=P['grid']); s.line(X(i), y0, X(i), y0 + n*u, color=P['grid'])
    s.text(x0 - 28, Y(i) + 5.5, name, size=15.5, anchor='end'); s.text(x0 - 6, Y(i) + 5.5, str(i), size=15.5, color=P['faint'], anchor='end')
    s.text(X(i), y0 - 8, str(i), size=15.5, color=P['faint'], anchor='middle')
s.line(x0, y0, x0 + n*u, y0 + n*u, color=P['line'])
k = (u - 2)**2 / max(max(needs.values()), 4/math.pi*max(rhymes.values()))    # area of one link
def sq(x, y, v): a = math.sqrt(k*v); s.rect(x - a/2, y - a/2, a, a, fill=P['blue'])
def disc(x, y, v): s.circle(x, y, round(math.sqrt(k*v/math.pi), 2), fill=P['orange'])
tot = collections.Counter()
for (a, b, f), v in needs.items(): tot[a, b] += 0 if f else v
close = sum(v for (a, b), v in tot.items() if b == 1 or a - b <= 2) / sum(tot.values()); far = sum(v for (a, b, f), v in rhymes.items() if a - b > 2) / sum(rhymes.values())
assert close > .7 and far > .45      # the title
for (a, b), v in tot.items(): v and sq(X(b), Y(a), v)
for (a, b, f), v in rhymes.items(): disc(X(a), Y(b), v)
s.text(x0 + n*u, y0 - 34, "same technique in both chapters", size=16, color=P['orange'], bold=True, anchor='end')
s.text(x0, y0 + n*u + 26, "row depends on column", size=16, color=P['blue'], bold=True)
y = y0 + n*u + 52; x = x0 + 6
for v in (1, 5, 20):
    sq(x, y, v); disc(x + 19, y, v); s.text(x + 34, y + 5.5, str(v), size=15.5, color=P['sub']); x += 76
s.text(x - 18, y + 5.5, "links", size=15.5, color=P['sub'])
print(sum(tot.values()), 'needs,', ahead, 'more point ahead,', sum(rhymes.values()), 'rhymes; close needs %.2f, far rhymes %.2f' % (close, far))
s.save("00-map")
