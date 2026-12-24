"""tables.py C RUST PARTY: the tables of constants in printed C equal those of the same name in printed Rust, and its procedures those of the same name in the printed C of the party."""
import re, sys
c, rust, party = (open(f).read() for f in sys.argv[1:4])
numbers = lambda s: [int(x, 0) for x in re.findall(r'\b(0x[0-9a-f]+|\d+)u?\b', s)]
tables = lambda form, text: {n.lower(): (int(k), numbers(v)) for n, k, v in re.findall(form, text)}
procedures = lambda text: {m[1]: m[0] for m in re.finditer(r'(?ms)^static [^\n]* p_(\w+)\(.*?^}', text)}
a, b = tables(r'(?s)static const \w+ p_(\w+)\[(\d+)\] = \{(.*?)\};', c), tables(r'(?s)static (\w+): \[\w+; (\d+)\] = \[(.*?)\];', rust); p, q = procedures(c), procedures(party)
bad = [n for n in a if a[n] != b.get(n)] + [n for n in p if p[n] != q.get(n, p[n])]
print(len(a), 'tables,', len(p.keys() & q.keys()), 'shared procedures, differ:', *bad); sys.exit(bool(bad) or not a)
