# Totals over rule_attacks.out, aimed_attacks.out, memo_search_mutants.out and quorum_cases.out: which switches let an attack win.
import collections, os, re
from rule_attacks import switches
here=os.path.dirname(os.path.abspath(__file__)); rd=lambda f:open(os.path.join(here,f)).read().splitlines()
SOFT={'banner','enrol','view','memo.dust','memo.reading','memo.readers','share.screen','order'}   # alarms on a display, a view, the order of a block or policy: no value moves or is stranded
alarms=collections.defaultdict(set); sets=collections.defaultdict(list); att=fail=0; sw=switches()
for l in rd('rule_attacks.out')+rd('aimed_attacks.out'):
    if l.endswith('| ok'):
        f=[x.strip() for x in l.split('|')]; off=f[1].split(' + ')
        if off[1:]: [sets[x].append(f[1]) for x in off if f[1] not in sets[x]]
        else: alarms[f[1]]|=set(f[5].split())
    elif l.startswith('attacks'): a,b=map(int,re.match(r'attacks (\d+) runs \d+ failures (\d+)',l).groups()); att+=a; fail+=b
alone=[x for x in sw if x in alarms]
found=sorted(l.split()[0] for l in rd('memo_search_mutants.out') if l.split()[0] in set(sw)-set(alone) and int(l.split()[-1])>0)   # a false line in a scan, which Accept need not credit
soft=sorted(k for k in alone if alarms[k]<=SOFT or 'auth.whole' in alarms[k])   # auth.whole: willing co-payers where shares should be off
small=sorted(k for l in rd('quorum_cases.out') for k,n in re.findall(r"'(\w+)': (\d+)",l) if k in set(sw)-set(alone) and int(n))   # a case that departs from Lemma 11
rest=[x for x in sw if x not in alone+found+small]
print('attacks',att,'failures',fail,'switches',len(sw))
print('fall alone',len(alone+found+small),'=',len(alone),'to a scripted attack +',len(found),'to the search on memos',found,'+',len(small),'to small cases of quorums',small)
print('of these, only against displays, views or policy',len(soft+found),soft+found)
print('fall only jointly',sum(x in sets for x in rest),'| no attack',sum(x not in sets for x in rest))
for x in rest: print('stands',x,'|',', '.join(sets[x]) or 'no attack')
print('small cases of quorums',sum(int(x) for l in rd('quorum_cases.out') for x in re.findall(r'(?:cases|places) (\d+) (?:differ|pass)',l)))
