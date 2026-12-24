#!/usr/bin/env python3
"""Runs the search on every parameter set and on every change of a protocol.  The output is verdicts.txt.
Usage: verdicts.py [-k WORD] [-t].  -k runs only the changes with WORD in their name, and -t prints their attacks."""
import multiprocessing, sys
import field, tickets
from search import Model, explore, fuzz, replay

WALKS = 2000    # random walks for each parameter set

def protocol(cls, n, size):
    m = cls(**size); r = explore(m, m.cost); z = fuzz(m, WALKS); bad = r['bad'] or z['bad']
    return '%2d %-50s cost %d, %d states, guesses tested: %d; %d steps of walks; honest run %s; %s' % (n, ','.join('%s=%s' % kv for kv in size.items() if kv[0] != 'cost'), m.cost, r['states'], r['tested'], z['steps'],
        'ends' if r['done'] else 'NOT REACHED', 'VIOLATION: ' + bad if bad else 'no violation')

def change(cls, sizes, name, trace=False):
    """The cheapest attack: all sets at cost 0, then all sets at cost 1, and so on.  A name ending in @n runs on set n only."""
    sw, _, only = name.partition('@'); sw = sw.split('+'); used = set()
    states = {}
    for cost in range(Model.cost + 1):
        for n, size in enumerate(sizes, 1):
            m = cls(sw, **size)
            if cost > m.cost or only and n != int(only): continue
            r = explore(m, cost); states[n] = r['states']; used |= m.used
            if r['bad']:
                if trace: print(name, size); replay(m, r['trace'])
                return '%-54s cost %d, set %d: %s' % (name, cost, n, r['bad'])
    return '%-54s none up to the cost of each set, %d states%s' % (name, sum(states.values()), '' if set(sw) <= used else ' (SWITCH NEVER READ)')

def run(job): return job if type(job) is str else job[0](*job[1:])

if __name__ == '__main__':
    a = sys.argv[1:]; word = a[a.index('-k') + 1] if '-k' in a else ''; trace = '-t' in a; jobs = []
    for title, cls, sizes, changes in tickets.SUITES + field.SUITES:
        jobs.append('# ' + title)
        if not word: jobs += [(protocol, cls, n, s) for n, s in enumerate(sizes, 1)]
        jobs += [(change, cls, sizes, c, trace) for c in changes if word in c]
    caught = 0
    with multiprocessing.Pool(1 if trace else None, maxtasksperchild=1) as pool:      # a fresh process for each job
        for job, line in zip(jobs, pool.imap(run, jobs)): print(line, flush=True); caught += job[0] is change and ' none up to ' not in line
    print('%d parameter sets; %d of %d changes give a violation' % (sum(j[0] is protocol for j in jobs), caught, sum(j[0] is change for j in jobs)))
