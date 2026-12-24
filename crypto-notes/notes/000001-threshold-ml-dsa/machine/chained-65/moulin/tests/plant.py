"""plant.py OUT [mutants]: OUT/c/prog.c gets the holes of planted_c.py and, with mutants, the sites of mutants of tests and guards, each behind a switch (on),
with marks (inf) for the sites whose value would change. The list goes to OUT/list.json."""
import sys, re, os, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); from planted_c import C
O = sys.argv[1]; txt = open(O + '/c/prog.c').read(); fn, out, lst, at = None, [], [dict(kind='none')], {}
G = r'j_(step|first|close|handed|keygen|batch|leave|join)e|j_(begin|phase|free|oopen|seed|form1|name|six|shifted|formv|cellsum|nu|keys|chalIx|encResp|encResps|burn|spent|form3|mine|return|ready|unload|say|pass|formw|longq|hold|trim|addw|fresh|tests|receive|checks|verdict|run|set|eks|read|ok[a-z]|k7|p7|coin|off|keytie|agree|resh7|out10|pbits|keyPick|keyHold|post|spread|loaded|k2[235]|fits?|judge|own\w*|picks|filter|erase|advance|seal|view|tag|vtag|otags|ids|drawn|pairkey|partySlot|took|send|passes|comok|same\w*|bad\w*|pre\w*)$|j_(rekey|dealt|begun)$' if len(sys.argv) > 2 else '$'
for n, p, old, nw in C:
    m = re.search(r'(?ms)^static [^\n]* (?:p_|prog_)' + p + r'(?:_body)?\([^\n]*\{$.*?^\}$', txt); pre, mid, post = old if isinstance(old, tuple) else ('', old, '')
    q = m.group(0).find(pre + mid + post); assert q >= 0, n
    lst.append(dict(kind='hole', name=n, fn=p)); at.setdefault((m.start() + q + len(pre), len(mid)), []).append((len(lst) - 1, nw))
for (a, l), hs in sorted(at.items(), reverse=True):
    e = txt[a:a + l]
    for k, nw in hs: e = f'HS({k}, {e}, {nw})'
    txt = txt[:a] + e + txt[a + l:]
src = txt.split('\n')
def new(i, how): lst.append(dict(kind='site', fn=fn, line=i + 1, text=src[i].strip()[:130], how=how)); return len(lst) - 1
for i, l in enumerate(src):
    m = re.match(r'static (?:PROG_APART |inline )?(\w+) ((?:p_|prog_)(\w+?)(_body)?)\((.*)\) \{$', l)
    if m: fn = m.group(3); out.append(l); continue
    if not fn or not re.match(G, fn) or l.lstrip().startswith('for'): out.append(l); continue
    m = re.match(r'(\s+(?:return|(?:uint64_t )?\w+ [&|]?=) )(\w+(?:\[\d+\])?(?: & \w+(?:\[\d+\])?)+);$', l); w = re.match(r'(\s+)(\w+(?:\[.*\])?) ([&|]?=) (.*);$', l); c = re.match(r'(\s+(?:\} else )?if )\((.*)\) \{$', l)
    if m:
        p = m.group(2).split(' & '); e = m.group(2)
        for j in range(len(p)): e = f'SEL({new(i, "without " + p[j])}, {e}, {" & ".join(p[:j] + p[j + 1:])}, {m.group(2)})'
        out.append(m.group(1) + e + ';')
    elif c: out.append(f'{c.group(1)}(CND({new(i, "false")}, {new(i, "true")}, {c.group(2)})) {{')
    elif w and (w.group(3) != '=' or '[' in w.group(2)): k = new(i, 'dropped'); x = w.group(2); out.append(f'{{ uint64_t o_ = {x}; {l.strip()} if (o_ != {x}) inf[{k}] = 1; if (on[{k}]) {x} = o_; }}')
    elif re.match(r'\s+return ', l) and 'return 0' not in l and 'return 1;' not in l: e = l.strip()[7:-1]; out.append(f'  return SEL({new(i, "1")}, {e}, 1, {e});')
    elif re.match(r'\s+p_\w+\(.*\);$', l): k = new(i, 'dropped'); out.append(f'  inf[{k}] = 1; if (!on[{k}]) {l.strip()}')
    else: out.append(l)
a = next(i for i, l in enumerate(out) if re.match(r'static (?:PROG_APART |inline )?\w+ p_', l))
out[a:a] = ['#define HS(k, o, n) (inf[k] = 1, on[k] ? (n) : (o))', f'uint8_t on[{len(lst)}], inf[{len(lst)}];', '#define SEL(k, e, m, o) ({ uint64_t m_ = (m); if (m_ != (uint64_t)(o)) inf[k] = 1; on[k] ? m_ : (uint64_t)(e); })',
            '#define CND(a, b, c) ({ int c_ = !!(c); inf[c_ ? a : b] = 1; on[a] ? 0 : on[b] ? 1 : c_; })']
open(O + '/c/prog.c', 'w').write('\n'.join(out)); json.dump(lst, open(O + '/list.json', 'w')); print(sum(x['kind'] == 'hole' for x in lst), 'holes,', sum(x['kind'] == 'site' for x in lst), 'sites')
