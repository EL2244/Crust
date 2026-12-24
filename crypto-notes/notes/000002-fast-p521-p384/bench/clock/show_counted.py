#!/usr/bin/env python3
"""show_counted.py FILE...: one line per action from the files of counted.c (line, pause, together), plain or .xz."""
import collections, csv, lzma, os, sys

for path in sys.argv[1:]:
    text = (lzma.open(path, 'rt') if path.endswith('.xz') else open(path)).read().splitlines()
    rows = list(csv.DictReader(l for l in text if not l.startswith('#')))
    sums = list(csv.DictReader(l[1:] for l in text if l.startswith('#sum')))
    print('==', os.path.basename(path), *(l for l in text if l.startswith('# trials')))
    if rows and 'phase' in rows[0]:
        events = list(rows[0])[10:]
        zero = next(float(s['lost_median']) for s in sums if s['action'] == 'nothing')
        by = collections.defaultdict(list)
        for r in rows:
            by[r['action']].append(r)
        print('action | n | first clock, rate | last clock, rate, lowest clock | shares of', *events, 'while on | back to 0.99 at, us | own time | lost behind: median, q3, mean +- error')
        for s in sums:
            on = [r for r in by[s['action']] if r['phase'] == 'on']
            after = [r for r in by[s['action']] if r['phase'] == 'after']
            mean = lambda rs, k: sum(float(r[k]) * float(r['us']) for r in rs) / sum(float(r['us']) for r in rs)
            late = on[-max(1, len(on) // 8):]
            low = [float(r['t_us']) + float(r['us']) for r in after if float(r['clock']) + 2 * float(r['error']) < 0.99]
            print(f"{s['action']} | {s['n']} | {on[0]['clock']} {on[0]['per_cycle']} | {mean(late, 'clock'):.4f} {mean(late, 'per_cycle'):.4g} {min(float(r['clock']) for r in on):.3f} |",
                  *(f'{mean(on, e):.2f}' for e in events), f"| {max(low, default=0):.0f} | {s['own_median']} |",
                  f"{float(s['lost_median']) - zero:.0f} {float(s['lost_q3']) - zero:.0f} {s['lost_mean']} +- {s['lost_error']}")
    elif rows and 'cycles_q1' in rows[0]:
        by = collections.defaultdict(list)
        for r in rows:
            by[r['action']].append(r)
        print('action | least n | cycles after 10 us | after each pause, cycles and time over that, in percent')
        for a, rs in by.items():
            base = next(float(r['cycles']) for r in rs if r['us'] == '10')
            print(a, '|', min(int(r['n']) for r in rs), f'| {base:.0f} |', ' '.join(f"{r['us']}:{100 * float(r['cycles']) / base - 100:.1f}/{100 * float(r['time']) / base - 100:.1f}" for r in rs if base))
    else:
        print(*(l for l in text if l.startswith(('# core', '#sum', '# window'))), sep='\n')
        if rows and 'alone_ns' in rows[0]:
            for r in rows:
                a = float(r['alone_ns'])
                print(f"{r['action']} | {r['n']} | {a:.0f} ns | beside additions {float(r['beside_additions_ns']) / a:.2f} | beside itself {float(r['beside_itself_ns']) / a:.2f} | throughput of the core {2 * a / float(r['beside_itself_ns']):.2f} | GHz {r['alone_ghz']} {r['beside_itself_ghz']}")
