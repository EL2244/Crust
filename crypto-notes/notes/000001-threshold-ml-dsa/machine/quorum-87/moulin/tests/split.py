"""split.py DIR judge.py|versus.py ARGS: the script on a coordinator with planted lines. Where a planted line is reached, a clone of the process goes on with it up to the end of the case (at most TRIES cases a plant); prints the plants that were seen. It fails if a case fails without a plant. DIR/hung lists clones that ran out of time."""
import sys, os, ctypes, collections
D = os.environ['SPLIT'] = os.path.abspath(sys.argv[1]); os.makedirs(D); open(D + '/tries', 'w'); f = os.path.dirname(os.path.abspath(__file__)) + '/' + sys.argv[2]; sys.argv = sys.argv[2:]; sys.path.insert(0, os.path.dirname(f))
fails = []
def case(l, bad):
    if ctypes.c_int.in_dll(l, 'plant_on').value > 0: os._exit(bool(bad))
    fails.append(bool(bad))
    ctypes.c_int.in_dll(l, 'plant_case').value += 1
    for k, n in collections.Counter(open(D + '/tries').read().split()).items():
        if n >= int(os.environ.get('TRIES', 9)): open(D + '/' + k, 'a')
t = open(f).read().replace("note=''): res", "note=''): case(W.r.l, not ok); res").replace("        if os.environ.get('V')", "        case(Rs[0].l, fail or res[0] != res[1])\n        if os.environ.get('V')")
assert t != open(f).read(), 'no place for the hook'
try: exec(compile(t, f, 'exec'), dict(__file__=f, __name__='split', case=case))
except SystemExit as e: fails.append(bool(e.code)); print('reached', sorted(set(map(int, open(D + '/tries').read().split()))), 'seen', sorted(int(k) for k in os.listdir(D) if k.isdigit() and os.path.getsize(D + '/' + k)))
sys.exit(any(fails))
