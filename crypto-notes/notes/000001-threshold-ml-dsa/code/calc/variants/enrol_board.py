#!/usr/bin/env python3
# An exhaustive search of a small model of the board of resharing by enrolled pads (proofs/enrolled-pads-board.md).
# Run: python3 enrol_board.py   (standard library only; about 17 core-minutes on up to eight cores, under 2 GB)
#
# Cryptography is abstract here: an item has a flag for an authentic copy (signed) and a tag for its proof.
# A junk item stands for a body under a false signature, for a true header before a false rest, and for a mark from anyone.
# Parts 1 and 2 run the reader alone, with every place free to post anything. Parts 3 to 5 run it with the parties,
# the application, the scheduler, crashes and the board's closing mark, and visit every state that the model can reach.
# Parts 6 and 7 do the same for two resharings in a row, with lasting keys and with places that are read.
import itertools
import os
import sys
from multiprocessing import Pool

INF = 10**9


class Setting:
    """Old places 1..n at threshold t. Candidates are (name, honest, order numbers, final at the start).
    Namings are (name, order number, posts, T', passes its check, honest places that must refuse to deal on it).
    A place that is read runs the honest code, and its reader can sign any post under its key."""

    def __init__(self, name, n, t, corrupt, lazy, cands, namings, complaint=(), crash=False, second=False, false=True, chains=True,
                 form=False, pointers=False, read=(), who='123456'):
        self.name, self.n, self.t, self.corrupt, self.lazy = name, n, t, set(corrupt), set(lazy)
        self.cands, self.complaint, self.crash, self.form = cands, set(complaint), crash, form
        self.read, self.who = set(read), ' ' + who
        index = {c[0]: i for i, c in enumerate(cands)}
        self.label = [x[0] for x in namings]
        self.order = [x[1] for x in namings]
        self.posts = [sum(1 << index[c] for c in x[2]) for x in namings]
        self.tprime = [x[3] for x in namings]
        self.passes = [x[4] for x in namings]
        self.refuse = [set(x[5]) for x in namings]
        self.honest = [j for j in range(1, n + 1) if j not in self.corrupt]
        self.fair = [j for j in self.honest if j not in self.lazy]
        # A deal is (dealer, naming, last deal or -1, tag): tag 0 is valid, 1 is a second valid body, 2 fails Verify,
        # 3 is a signed header that is out of form or states another source, and 4 has a pointer to a deal of another
        # dealer or to an own deal under no lower order number.
        self.deals, self.deal_id = [], {}
        for m in sorted(range(len(namings)), key=lambda m: self.order[m]):
            for j in range(1, n + 1):
                lasts = [-1] + [d for d, x in enumerate(self.deals) if x[0] == j and x[3] == 0 and self.order[x[1]] < self.order[m]
                                and (chains or j not in self.corrupt)]
                for last in lasts:
                    tags = [0] + ([1] if second and j in self.corrupt and last < 0 else [])
                    tags += [2] if (false or j in self.read) and last < 0 else []
                    tags += [3] if form and j in self.corrupt and last < 0 else []
                    for tag in tags:
                        self.deal_id[(j, m, last, tag)] = len(self.deals)
                        self.deals.append((j, m, last, tag))
        firsts = [(d, x) for d, x in enumerate(self.deals) if x[2:] == (-1, 0)]
        for j in sorted(self.corrupt) if pointers else ():
            for m in range(len(namings)):
                self.deals += [(j, m, d, 4) for d, x in firsts if x[0] != j or self.order[x[1]] >= self.order[m]]
        # Items are ('E', candidate), ('C', place), ('A', place, naming, signed), ('D', deal, signed) and ('M', written by the board).
        # need[i] is the honest post that must have left its maker before item i can reach the board, or 0.
        self.items, self.need, self.item_id = [], [], {}

        def add(item, need):
            self.item_id[item] = len(self.items)
            self.items.append(item)
            self.need.append(1 << (len(self.items) - 1) if need is None else need)

        for k in range(len(cands)):
            add(('E', k), 0)  # an honest enrolment has left at the start, and a corrupt one may come at any time
        for j in sorted(self.complaint):
            add(('C', j), 0)
        for j in range(1, n + 1):
            for m in range(len(namings)):
                add(('A', j, m, True), 0 if j in self.corrupt or j in self.read else None)
                if j not in self.corrupt:
                    add(('A', j, m, False), 0)  # anyone can post the body of an approval under a junk signature
        for d, (j, m, last, tag) in enumerate(self.deals):
            if j in self.corrupt or j in self.read:
                add(('D', d, True), 0)
            elif tag == 0:
                add(('D', d, True), None)
                add(('D', d, False), 1 << self.item_id[('D', d, True)])  # a seen body under a junk signature
            else:
                add(('D', d, False), 0)  # a false body under an honest place's point
        add(('M', False), 0)  # anyone can post the bytes of a mark; the board's own mark is a step of System
        self.honest_deals = sum(1 << d for d, x in enumerate(self.deals) if x[0] not in self.corrupt)
        self.start_posts = sum(1 << k for k, c in enumerate(cands) if c[3])

    def deal_name(self, d):
        j, m, last, tag = self.deals[d]
        return f"{self.who[j]}{self.label[m]}" + ["", "'", "!", "?", "#"][tag] + (f"<{self.deal_name(last)}" if last >= 0 else "")

    def item_name(self, i):
        x = self.items[i]
        if x[0] == 'E':
            return f"post {self.cands[x[1]][0]}"
        if x[0] == 'C':
            return f"complaint {self.who[x[1]]}"
        if x[0] == 'M':
            return "mark (junk)"
        if x[0] == 'A':
            return f"approval {self.who[x[1]]}{self.label[x[2]]}" + ("" if x[3] else " (junk)")
        return f"deal {self.deal_name(x[1])}" + ("" if x[2] else " (junk)")

    def out_name(self, out):
        return "none" if out is None else self.label[out[0]] + "(" + ",".join(self.deal_name(d) for d in out[1]) + ")"


# The rules. Each switch is one rule of the machine, and a control turns one of them.
MACHINE = dict(
    reader='machine', sig_deal=True, sig_approval=True, verify=True, live_only=True, stop=True, rising=True, slot=True,
    read_on='approved', pointer='first', approve_on='final', deal_on='live', posts='final', last='stands', repeat=True, store_first=True,
    note='whole', hold=False, erase='output', claim='final', write='one', dismiss='rule', keep='next', mark='board')
ONE_POST = dict(MACHINE, reader='one post', deal_on='own')
BEFORE = dict(MACHINE, reader='settle', approve_on='read', deal_on='own', posts='read', last='final', dismiss='named')
REPAIRED = dict(MACHINE, reader='settle', approve_on='read', deal_on='own', dismiss='output')
AGAIN = ('goes on', 'part', 'none')  # controls on the mark under which items that are posted again can be read after the drop


class View:
    """What parties and checks read off a state of the reader."""
    __slots__ = ('posts', 'complaints', 'approved', 'live', 'stand', 'listed', 'mark', 'out', 'keep', 'full', 'settled')


class Reader:
    """The reader of a prefix, item by item. States are numbered as they are met."""

    def __init__(self, s, rules):
        self.s, self.r = s, rules
        self.number, self.state, self.view, self.moves_of = {}, [], [], []
        none = (0,) * len(s.order)
        if rules['reader'] == 'settle':
            self.step = self.step_settle
            self.first = self.intern((s.start_posts, 0, (), none, (), 0, 0, ((),) * len(s.order), None))
        else:
            self.step = self.step_machine
            self.first = self.intern((s.start_posts, 0, none, (), 0, 0, False, None))

    def step_machine(self, x, item):
        """One item. Gives the next state (the same if the item is skipped) and the checks that this step breaks."""
        s, r = self.s, self.r
        posts, complaints, votes, approved, slots, stand, mark, out = x
        if mark and r['mark'] != 'goes on':
            return x, ()
        if item[0] == 'M':
            if mark or not (item[1] or r['mark'] == 'anyone'):
                return x, ()
            # The reader forgets all. The state keeps only what older views and the checks still read.
            return (0, 0, (0,) * len(votes), approved, 0, stand & s.honest_deals, True, out), ()
        if out is not None and r['stop']:
            return x, ()
        if item[0] == 'E':
            return (posts | 1 << item[1], complaints, votes, approved, slots, stand, mark, out), ()
        if item[0] == 'C':
            return (posts, complaints | 1 << item[1], votes, approved, slots, stand, mark, out), ()

        def vote(j, m, votes, approved):
            top = s.order[approved[-1]] if approved else 0
            if m in approved or s.order[m] < top or (s.order[m] == top and r['rising']):
                return votes, approved
            votes = votes[:m] + (votes[m] | 1 << j,) + votes[m + 1:]
            if votes[m].bit_count() == s.t:
                approved += (m,)
                top = s.order[m]
                votes = tuple(0 if i == m or s.order[i] < top or (s.order[i] == top and r['rising']) else v
                              for i, v in enumerate(votes))
            return votes, approved

        if item[0] == 'A':
            _, j, m, signed = item
            if r['reader'] == 'one post':  # Table C skips approvals as posts
                return x, ()
            if (not signed and r['sig_approval']) or not s.passes[m] or s.posts[m] & ~posts:
                return x, ()
            votes, approved = vote(j, m, votes, approved)
            return (posts, complaints, votes, approved, slots, stand, mark, out), ()
        _, d, signed = item
        j, m, last, tag = s.deals[d]
        slot = 1 << (j * 8 + s.order[m]) if r['slot'] else 1 << (64 + d)
        if (not signed and r['sig_deal']) or tag == 3 or slots & slot:
            return x, ()
        if (last >= 0 and not stand >> last & 1) or (j in s.complaint and not complaints >> j & 1):
            return x, ()
        if last >= 0 and s.deals[last][0] != j and r['pointer'] != 'dealer':
            return x, ()
        if last >= 0 and s.deals[last][0] == j and s.order[s.deals[last][1]] >= s.order[m] and r['pointer'] != 'order':
            return x, ()
        broken = ()
        if r['reader'] == 'one post':
            if not s.passes[m] or s.posts[m] & ~posts:
                return x, ()
            votes, approved = vote(j, m, votes, approved)
        elif m not in approved and r['read_on'] == 'approved':
            return x, ()
        # Verify runs here. The check on work keeps one bit for each dealer and naming, above the slots, and no switch turns it.
        read = 1 << (64 + len(s.deals) + j * len(s.order) + m)
        if slots & read or (m not in approved and j in s.corrupt):
            broken += ('work',)
        slots |= slot | read
        if signed and (tag < 2 or not r['verify']):
            stand |= 1 << d
            mine = {}
            for e, y in enumerate(s.deals):
                if stand >> e & 1 and y[1] == m:
                    mine.setdefault(y[0], e)
            if len(mine) == s.t and m in approved and (m == approved[-1] or not r['live_only']) and (out is None or out[0] != m):
                out = (m, tuple(mine[i] for i in sorted(mine)))
                if r['stop']:  # reading is over, so the state keeps only what parties with older views still read
                    votes, slots, stand = (0,) * len(votes), 0, stand & s.honest_deals
        return (posts, complaints, votes, approved, slots, stand, mark, out), broken

    def step_settle(self, x, item):
        """The parallel rules, step by step: deals wait for their approval, posts and chain, and ties have rules."""
        s = self.s
        posts, complaints, named, votes, waiting, dead, stand, ranks, out = x
        if out is not None or item[0] == 'M':
            return x, ()
        before = [m for m in named if votes[m].bit_count() >= s.t]
        if item[0] == 'E':
            posts |= 1 << item[1]
        elif item[0] == 'C':
            complaints |= 1 << item[1]
        elif item[0] == 'A':
            _, j, m, signed = item
            if not signed:
                return x, ()
            if m not in named:
                named = tuple(sorted(named + (m,), key=lambda i: s.order[i]))
            votes = votes[:m] + (votes[m] | 1 << j,) + votes[m + 1:]
        else:
            _, d, signed = item
            if not signed or d in waiting or (dead | stand) >> d & 1:
                return x, ()
            waiting = tuple(sorted(waiting + (d,), key=lambda e: s.deals[e][1]))
        broken, moved, fresh = (), True, 0
        while moved:
            moved = False
            for d in waiting:
                if (dead | stand) >> d & 1:
                    continue
                j, m, last, tag = s.deals[d]
                if not votes[m] >> j & 1 or s.posts[m] & ~posts:
                    continue
                if not s.passes[m] or (last >= 0 and dead >> last & 1):
                    dead |= 1 << d
                    continue
                if (last >= 0 and not stand >> last & 1) or (j in s.complaint and not complaints >> j & 1):
                    continue
                if votes[m].bit_count() < s.t and j in s.corrupt:
                    broken = ('work',)
                if tag >= 2:
                    dead |= 1 << d
                else:
                    stand |= 1 << d
                    fresh |= 1 << d
                    moved = True
        ranks = list(ranks)
        for d in waiting:
            j, m = s.deals[d][:2]
            if fresh >> d & 1 and len(ranks[m]) < s.t and all(s.deals[e][0] != j for e in ranks[m]):
                ranks[m] += (d,)
        waiting = tuple(d for d in waiting if not (dead | stand) >> d & 1)
        for m in named:
            if votes[m].bit_count() >= s.t and len(ranks[m]) == s.t and all(s.order[i] <= s.order[m] for i in before):
                out = (m, ranks[m])
                break
        top = max((s.order[m] for m in named if votes[m].bit_count() >= s.t), default=0)
        ranks = tuple(ranks[m] if s.order[m] >= top and not out else () for m in range(len(ranks)))
        if out:
            named = tuple(m for m in named if votes[m].bit_count() >= s.t)
            votes = tuple(-2 % (2 << s.n) if m in named else 0 for m in range(len(votes)))
            waiting = tuple(sorted(d for d in waiting if s.honest_deals >> d & 1))
            dead, stand = 0, stand & s.honest_deals
        return (posts, complaints, named, votes, waiting, dead, stand, ranks, out), broken

    def intern(self, x):
        i = self.number.get(x)
        if i is not None:
            return i
        s, r, v = self.s, self.r, View()
        v.posts, v.complaints, v.out = x[0], x[1], x[-1]
        if r['reader'] == 'settle':
            votes, v.stand, v.mark = x[3], x[6], False
            v.approved = tuple(m for m in x[2] if votes[m].bit_count() >= s.t)
            v.listed = x[5] | x[6] | sum(1 << d for d in x[4])
            over = lambda j, m: votes[m] >> j & 1 or v.out is not None
        else:
            votes, v.approved, v.stand, v.mark = x[2], x[3], x[5], x[6]
            v.listed = v.stand
            top = s.order[v.approved[-1]] if v.approved else 0
            over = lambda j, m: (votes[m] >> j & 1 or m in v.approved or s.order[m] < top or
                                 (s.order[m] == top and r['rising']) or (v.out is not None and r['stop']))
        v.live = v.approved[-1] if v.approved else -1
        # An approval that no later state can take is dropped from the pool, which merges equal futures.
        v.keep = sum(1 << i for i, y in enumerate(s.items) if y[0] != 'A' or r['mark'] in AGAIN or not over(y[1], y[2]))
        v.full = []  # namings with T standing deals, whether or not they count; only controls read this
        for m in range(len(s.order)):
            mine = {y[0]: e for e, y in enumerate(s.deals) if v.stand >> e & 1 and y[1] == m}
            if len(mine) >= s.t:
                v.full.append((m, tuple(mine[j] for j in sorted(mine)[:s.t])))
        v.settled = sum(1 << i for i, y in enumerate(s.items) if y[0] == 'D' and v.stand >> y[1] & 1)
        i = self.number[x] = len(self.state)
        self.state.append(x)
        self.view.append(v)
        self.moves_of.append(None)
        return i

    def moves(self, i):
        """Each item that the reader takes in state i, with the next state and the checks that the step breaks."""
        found = self.moves_of[i]
        if found is None:
            s, x, v, found = self.s, self.state[i], self.view[i], []
            for n, item in enumerate(s.items):
                y, broken = self.step(x, item)
                if y == x:
                    continue
                out = y[-1]
                if item[0] == 'D' and s.need[n] == 1 << n and out is None and not self.view[self.intern(y)].stand >> item[1] & 1:
                    broken += ('stands at once',)
                if out != v.out:
                    if v.out is not None:
                        broken += ('one output',)
                    tied = self.r['reader'] != 'settle'  # the parallel rules let two namings be approved under one order number
                    if any(m != out[0] and s.order[m] + tied > s.order[out[0]] for m in v.approved):
                        broken += ('no revival',)
                    if any(s.deals[d][3] >= 2 for d in out[1]):
                        broken += ('valid deals',)
                found.append((n, s.need[n], self.intern(y), broken))
            self.moves_of[i] = found
        return found


def places(s, items, skip=True):
    """The machine's output in closed form: each event gets its place on the board by minima and maxima.
    Without skip, a header out of form is read and uses the slot."""
    at = {}
    for p, i in enumerate(items):
        at.setdefault(s.items[i], []).append(p)
    after = lambda item, p: next((q for q in at.get(item, ()) if q > p), INF)
    namings = range(len(s.order))
    count = []
    for m in namings:
        ready = max((-1 if s.start_posts >> k & 1 else after(('E', k), -1) for k in range(len(s.cands)) if s.posts[m] >> k & 1), default=-1)
        count.append(sorted(after(('A', j, m, True), ready) for j in range(1, s.n + 1))[s.t - 1] if s.passes[m] else INF)
    approved = [INF if any(i != m and s.order[i] >= s.order[m] and count[i] < count[m] for i in namings) else count[m] for m in namings]
    lower = lambda j, m, last, tag: last < 0 or (s.deals[last][0] == j and s.order[s.deals[last][1]] < s.order[m])
    held = [x[1] for x in at if x[0] == 'D' and x[2] and not (skip and s.deals[x[1]][3] == 3) and lower(*s.deals[x[1]])]
    read, stands = {}, {-1: -1}
    for o in sorted(set(s.order)):
        group = [d for d in held if s.order[s.deals[d][1]] == o]
        for d in group:
            j, m, last, tag = s.deals[d]
            read[d] = after(('D', d, True), max(approved[m], stands.get(last, INF), after(('C', j), -1) if j in s.complaint else -1))
        for d in group:
            first = min(read[e] for e in group if s.deals[e][0] == s.deals[d][0])
            stands[d] = read[d] if s.deals[d][3] < 2 and read[d] == first else INF
    best, out = INF, None
    for m in namings:
        mine = sorted((stands[d], d) for d in held if s.deals[d][1] == m)[:s.t]
        end = mine[-1][0] if len(mine) == s.t else INF
        if end < best and not any(s.order[i] > s.order[m] and approved[i] < end for i in namings):
            best, out = end, (m, tuple(sorted((d for _, d in mine), key=lambda d: s.deals[d][0])))
    return out


def places_before(s, items, tie=1, own=1, complaint=True, last_copy=False):
    """The parallel rules in closed form. The switches are other readings of them."""
    at = {}
    for p, i in enumerate(items):
        at[s.items[i]] = p if last_copy else at.get(s.items[i], p)
    namings = range(len(s.order))
    vote = lambda j, m: at.get(('A', j, m, True), INF)
    approved = [sorted(vote(j, m) for j in range(1, s.n + 1))[s.t - 1] for m in namings]
    stands, held = {-1: -1}, sorted(x[1] for x in at if x[0] == 'D' and x[2])
    for d in held:
        j, m, last, tag = s.deals[d]
        ready = max((-1 if s.start_posts >> k & 1 else at.get(('E', k), INF) for k in range(len(s.cands)) if s.posts[m] >> k & 1), default=-1)
        late = at.get(('C', j), INF) if j in s.complaint else -1
        late = late if complaint or late == INF else -1
        stands[d] = max(at[('D', d, True)], vote(j, m), ready, stands.get(last, INF), late) if tag < 2 and s.passes[m] else INF
    ends = []
    for m in namings:
        chosen = {}
        for p, _, d in sorted((stands[d], own * at[('D', d, True)], d) for d in held if s.deals[d][1] == m and stands[d] < INF):
            if len(chosen) < s.t:
                chosen.setdefault(s.deals[d][0], (p, d))
        if len(chosen) == s.t and approved[m] < INF:
            end = max(approved[m], max(p for p, _ in chosen.values()))
            if not any(s.order[i] > s.order[m] and approved[i] < end for i in namings):
                first = min(vote(j, m) for j in range(1, s.n + 1))
                ends.append((end, s.order[m], tie * first, m, tuple(sorted(d for _, d in chosen.values()))))
    return min(ends)[3:] if ends else None


# Phases of an honest candidate.
CANDIDATE, MADE, HOLDER, GREETED, RETIRED, DISMISSED = range(6)
HOLDS = (HOLDER, GREETED)


class System:
    """The reader with the parties. A state is (reader, pool of honest posts that have left, old places, the rest)."""

    def __init__(self, s, rules):
        self.s, self.r, self.reader = s, rules, Reader(s, rules)
        self.numbers, self.values = ({}, {}, {}), ([], [], [])
        self.honest_cands = [k for k, c in enumerate(s.cands) if c[1]]
        self.deal_bit = [1 << s.item_id[('D', d, True)] if ('D', d, True) in s.item_id else 0 for d in range(len(s.deals))]
        self.vote_bit = {(j, m): 1 << s.item_id[('A', j, m, True)] for j in s.honest for m in range(len(s.order))}
        self.deal_mask = sum(b for d, b in enumerate(self.deal_bit) if s.deals[d][0] not in s.corrupt)
        self.dealt_of, self.tails = {}, {}
        # A second run of the reader takes the list that is left when the board drops the items for the old committee.
        self.later = Reader(s, MACHINE) if rules['reader'] == 'settle' else self.reader
        empty = (0, 0, (0,) * len(s.order), (), 0, 0, False, None)
        self.empty, self.marked = self.later.intern(empty), self.later.intern(self.later.step(empty, ('M', True))[0])

    def intern(self, kind, x):
        i = self.numbers[kind].get(x)
        if i is None:
            i = self.numbers[kind][x] = len(self.values[kind])
            self.values[kind].append(x)
        return i

    def start(self):
        olds = tuple((-1, -1, -1, False) for _ in self.s.honest)  # naming approved, last deal, step made and not stored, erased
        cands = tuple((CANDIDATE, 0, -1, 0, False) for _ in self.honest_cands)  # phase, copy, output read, claims, greeted
        rest = (cands, False, False, -1, -1)  # moved, dropped, output acted on, state of the second run
        return (self.reader.first, 0, self.intern(0, olds), self.intern(1, rest))

    def dealt(self, pool):
        """The honest deals that have left their dealers, and the checks on them."""
        key = pool & self.deal_mask
        found = self.dealt_of.get(key)
        if found is None:
            s = self.s
            ds = [s.deals[d] for d, b in enumerate(self.deal_bit) if key & b]
            broken = ()
            for a, b in itertools.combinations(ds, 2):
                if a[0] == b[0] and (s.order[a[1]] == s.order[b[1]] or a[2] == b[2]):
                    broken += ('one statement',)
                if a[1] != b[1] and s.order[a[1]] == s.order[b[1]]:
                    broken += ('one naming',)
            found = self.dealt_of[key] = (sorted({a[1] for a in ds}), broken)
        return found

    def tail(self, i, pool):
        """The outputs that posts beyond the final prefix can show. Only controls read them."""
        found = self.tails.get((i, pool))
        if found is None:
            found, seen, todo = set(), {i}, [i]
            while todo:
                for _, need, y, _ in self.reader.moves(todo.pop()):
                    if (not need or pool & need) and y not in seen:
                        seen.add(y)
                        if self.reader.view[y].out is None:
                            todo.append(y)
                        else:
                            found.add(self.reader.view[y].out)
            found = self.tails[(i, pool)] = sorted(found)
        return found

    def expand(self, state, test_out=True):
        """Gives the checks that this state breaks and its steps as (label, next state, checks broken by the step)."""
        s, r, reader = self.s, self.r, self.reader
        i, pool, oid, cid = state
        v, olds, rest = reader.view[i], self.values[0][oid], self.values[1][cid]
        cands, moved, pruned, acted, after = rest
        out, order, live_rule = v.out, s.order, r['deal_on'] == 'live'
        now = self.later.view[after] if pruned else v  # what the list shows at present; v also stands for older views
        marked = now.mark or (pruned and r['mark'] == 'part')
        steps, fair, due = [], False, 0
        outid = -1 if out is None else self.intern(2, out)
        with_old = lambda p, x: self.intern(0, olds[:p] + (x,) + olds[p + 1:])
        with_cand = lambda p, x, a=acted: self.intern(1, (cands[:p] + (x,) + cands[p + 1:], moved, pruned, a, after))
        act = lambda o: ('agreement',) if acted >= 0 and acted != o else ()

        def second(y):
            """The checks that break if the list after the drop shows the state y."""
            o = self.later.view[y].out
            if o is None or o == out:
                return ()
            return ('one output',) + (('no revival',) if any(m != o[0] and order[m] >= order[o[0]] for m in v.approved) else ())

        # What the honest places repeat, from their stored state.
        for j, (want, last, made, erased) in zip(s.honest, olds):
            if erased or j in s.lazy or not r['repeat']:
                continue
            if r['reader'] == 'settle':
                if last >= 0 and not (v.listed if r['last'] == 'final' else v.stand) >> last & 1:
                    due |= self.deal_bit[last] | self.vote_bit[j, s.deals[last][1]]
            else:
                due |= (self.vote_bit[j, want] if want >= 0 and r['reader'] == 'machine' else 0) | (self.deal_bit[last] if last >= 0 else 0)
            if j in s.complaint:
                due |= 1 << s.item_id[('C', j)]

        # The board makes one item final.
        waits = pool & self.deal_mask & ~v.settled if out is None else 0
        for n, need, y, broken in reader.moves(i):
            if need and not pool & need:
                continue
            waits &= ~(1 << n)
            fair = fair or bool(due >> n & 1)
            w, o2 = reader.view[y], oid
            if w.out is not None and out is None and live_rule and r['stop'] and r['mark'] not in AGAIN:
                o2 = self.intern(0, tuple((-1, b, c if c < 1000 else -1, e) for _, b, c, e in olds))  # approvals no longer matter
            steps.append((('final', n), (y, pool & w.keep, o2, cid), broken))

        # Anyone posts an item again: after the drop, or between the output and a mark that leaves such items in place.
        if out is not None and pruned != (r['mark'] == 'part'):
            for n, need, y, _ in self.later.moves(after if after >= 0 else self.empty):
                if not need or pool & need:
                    fair = fair or (not marked and pruned and bool(due >> n & 1))
                    steps.append((('again', n), (i, pool, oid, self.intern(1, (cands, moved, pruned, acted, y))), second(y) if pruned else ()))

        # The old places.
        for p, (j, (want, last, made, erased)) in enumerate(zip(s.honest, olds)):
            if erased:
                continue
            mine = j not in s.lazy
            if made >= 0:
                fair = fair or mine
                if made >= 1000:
                    steps.append((('store', j), (i, (pool | self.vote_bit[j, made - 1000]) & v.keep, with_old(p, (made - 1000, last, -1, False)), cid), ()))
                else:
                    steps.append((('store', j), (i, pool | self.deal_bit[made], with_old(p, (want, made, -1, False)), cid), ()))
                steps.append((('crash', j), (i, pool, with_old(p, (want, last, -1, False)), cid), ()))
                continue
            if out is None or not (live_rule and r['stop']):
                for m in range(len(order)):
                    if (want < 0 or order[m] > order[want]) and s.passes[m] and (r['approve_on'] == 'read' or not s.posts[m] & ~v.posts):
                        if s.crash:
                            steps.append((('approve', j, m), (i, pool, with_old(p, (want, last, 1000 + m, False)), cid), ()))
                        else:
                            steps.append((('approve', j, m), (i, (pool | self.vote_bit[j, m]) & v.keep, with_old(p, (m, last, -1, False)), cid), ()))
            note = order[s.deals[last][1]] if last >= 0 else 0
            for w in (v, now) if pruned and live_rule else (v,):
                chain = last < 0 or r['last'] == 'none' or (w.listed if r['last'] == 'final' else w.stand) >> last & 1
                if not chain or (j in s.complaint and not w.complaints >> j & 1):
                    continue
                # A place may read an older final prefix, so it may deal on any naming that was approved.
                for m in w.approved if live_rule else [want] if want >= 0 else []:
                    if r['hold'] and want >= 0 and order[want] > order[m]:
                        continue
                    if order[m] > note and j not in s.refuse[m] and (r['posts'] == 'read' or not s.posts[m] & ~w.posts):
                        fair = fair or (mine and w.out is None and not marked and (m == w.live or not live_rule))
                        d = s.deal_id[(j, m, last, 0)]
                        if s.crash:
                            left = pool if r['store_first'] else pool | self.deal_bit[d]
                            steps.append((('deal', d), (i, left, with_old(p, (want, last, d, False)), cid), ()))
                        else:
                            steps.append((('deal', d), (i, pool | self.deal_bit[d], with_old(p, (want, d, -1, False)), cid), ()))
            if r['note'] == 'naming' and last >= 0 and s.deals[last][2] >= 0:  # a repeat that has lost the pointer
                d = s.deal_id[(j, s.deals[last][1], -1, 0)]
                steps.append((('deal', d), (i, pool | self.deal_bit[d], oid, cid), ()))
            seen = [out] if out is not None else self.tail(i, pool) if r['erase'] == 'tail' else []
            if out is None and (marked or (r['erase'] == 'deals' and v.full)):
                seen = [None]
            for o in seen:
                fair = fair or (mine and (marked or now.out is not None))
                a = acted if o is None else self.intern(2, o)
                gone = with_old(p, (-1, -1, -1, True))
                steps.append((('erase', j), (i, pool, gone, self.intern(1, (cands, moved, pruned, a, after))), act(a) if o else ()))

        # The candidates.
        for p, (k, (phase, copy, read, claims, greeted)) in enumerate(zip(self.honest_cands, cands)):
            bit = 1 << k
            if phase == CANDIDATE or (copy == 1 and r['write'] == 'two'):
                shown = [out] if out is not None else self.tail(i, pool) if r['claim'] == 'tail' else v.full if r['claim'] == 'deals' else []
                if pruned:
                    shown = [] if now.out is None else [now.out]
                for o in shown:
                    if s.posts[o[0]] & bit and claims < 2:
                        fair = fair or (phase == CANDIDATE and out is not None and not marked)
                        a = self.intern(2, o)
                        if s.crash and phase == CANDIDATE:
                            steps.append((('claim', k, o), (i, pool, oid, with_cand(p, (MADE, 0, a, claims, greeted))), ()))
                        else:
                            x = (HOLDER, 1 if r['write'] == 'copy' else 0, a, claims + 1, greeted)
                            steps.append((('claim', k, o), (i, pool, oid, with_cand(p, x, a)), act(a)))
            if phase == CANDIDATE:
                named = out is not None and s.posts[out[0]] & bit
                closed = (marked and named) or ((marked or out is not None) and not named and r['dismiss'] != 'named')
                early = now.out is None and now.live >= 0 and not s.posts[now.live] & bit and max(s.cands[k][2]) <= order[now.live]
                early = early and r['dismiss'] == 'rule'
                if closed or early or r['dismiss'] == 'refusal':
                    fair = fair or (closed and (marked or not pruned)) or early
                    on_out = closed and out is not None
                    a = outid if on_out else acted
                    steps.append((('dismiss', k), (i, pool, oid, with_cand(p, (DISMISSED, 0, -1, claims, greeted), a)), act(a) if on_out else ()))
            elif phase == MADE:
                fair = True
                x = (HOLDER, {'one': 0, 'copy': 1, 'two': 2}[r['write']], read, claims + 1, greeted)
                steps.append((('store claim', k), (i, pool, oid, with_cand(p, x, read)), act(read)))
                steps.append((('crash claim', k), (i, pool, oid, with_cand(p, (CANDIDATE, 0, -1, claims, greeted))), ()))
            elif copy == 2:  # a second write is still to remove the candidate's state
                fair = True
                steps.append((('remove candidate', k), (i, pool, oid, with_cand(p, (phase, 0, read, claims, greeted))), ()))
                steps.append((('crash claim', k), (i, pool, oid, with_cand(p, (phase, 1, read, claims, greeted))), ()))
            elif phase == HOLDER and not moved:
                fair = True
                steps.append((('greet', k), (i, pool, oid, with_cand(p, (GREETED, copy, read, claims, True))), ()))
            elif phase in HOLDS and moved:
                fair = True
                steps.append((('retire', k), (i, pool, oid, with_cand(p, (RETIRED, copy, -1, claims, greeted))), ()))

        # The next resharing ends, and the board drops the items for its mark.
        broken = list(self.dealt(pool)[1]) + (['stands at once'] if waits else [])
        if out is not None:
            named = s.posts[out[0]]
            corrupt = sum(1 for k, c in enumerate(s.cands) if named >> k & 1 and not c[1])
            mine = [c for k, c in zip(self.honest_cands, cands) if named >> k & 1]
            if not moved and corrupt + sum(c[0] in HOLDS and c[2] == outid for c in mine) >= s.tprime[out[0]]:
                steps.append((('next output',), (i, pool, oid, self.intern(1, (cands, True, pruned, acted, after))), ()))
            greeted = r['keep'] == 'some' and corrupt + sum(c[4] for c in mine) > named.bit_count() - s.tprime[out[0]]
            if not pruned and (moved or greeted):
                y = self.marked if r['mark'] not in ('part', 'none') else after if after >= 0 else self.empty
                steps.append((('drop',), (i, pool, oid, self.intern(1, (cands, moved, True, acted, y))), second(y)))
            if acted >= 0 and acted != outid:
                broken.append('agreement')
            if not moved and not all((c[0] == CANDIDATE and not pruned) or (c[0] == MADE and c[2] == outid and not pruned) or
                                     (c[0] in HOLDS and c[2] == outid) for c in mine):
                broken.append('no erasure')
        elif any(o[3] for o in olds):
            broken.append('no erasure')
        namings = self.dealt(pool)[0]
        for k, c in zip(self.honest_cands, cands):
            if c[3] > 1:
                broken.append('one claim')
            if c[0] in HOLDS:
                joined = self.values[2][c[2]][0]
                if any(m != joined and order[m] == order[joined] and s.posts[m] >> k & 1 for m in namings):
                    broken.append('no pads left')
        if not fair:
            places = [(j, o) for j, o in zip(s.honest, olds) if j not in s.lazy]
            fit = lambda m: s.passes[m] and not any(j in s.refuse[m] for j, _ in places)
            if out is None:
                z = places[0][1][0]
                if (z >= 0 and fit(z) and all(o[0] == z for _, o in places) and
                        all(o[0] in (-1, z) or order[o[0]] < order[z] for o in olds) and
                        (r['approve_on'] == 'final' or r['posts'] == 'read' or live_rule or not s.posts[z] & ~v.posts)):
                    broken.append('progress')
                if v.live >= 0 and fit(v.live) and not s.posts[v.live] & ~v.posts:
                    broken.append('live ends')
                if test_out and any(o[1] >= 0 and not v.stand >> o[1] & 1 and not self.recovers(state, o[1]) for _, o in places):
                    broken.append('not out')
            else:
                for k, c in zip(self.honest_cands, cands):
                    all_pads = c[0] == CANDIDATE or c[1] == 1
                    if all_pads and any((moved or m != out[0]) and s.posts[m] >> k & 1 for m in namings):
                        broken.append('no pads left')
                    if not moved and s.posts[out[0]] >> k & 1 and c[0] not in HOLDS:
                        broken.append('not out')
        return broken, steps, not fair, due

    def recovers(self, state, d):
        """Whether the application and the honest places alone can still make deal d stand, or an output end."""
        seen, todo = {state}, [state]
        while todo:
            x = todo.pop()
            v = self.reader.view[x[0]]
            if v.out is not None or v.stand >> d & 1:
                return True
            _, steps, _, due = self.expand(x, False)
            for label, y, _ in steps:
                if y not in seen and (label[0] in ('approve', 'store', 'deal') or (label[0] == 'final' and due >> label[1] & 1)):
                    seen.add(y)
                    todo.append(y)
        return False

    def name(self, label):
        s = self.s
        if label[0] in ('final', 'again'):
            return label[0] + ' ' + s.item_name(label[1])
        if label[0] == 'approve':
            return f"{label[1]} approves {s.label[label[2]]}"
        if label[0] == 'deal':
            return 'makes deal ' + s.deal_name(label[1])
        if label[0] == 'claim':
            return f"{s.cands[label[1]][0]} claims from {s.out_name(label[2])}"
        if label[0] in ('store', 'crash', 'erase'):
            return f"{label[1]} {dict(store='stores', crash='crashes', erase='erases')[label[0]]}"
        if len(label) == 2:
            return f"{s.cands[label[1]][0]}: {label[0]}"
        return label[0]

    pack = staticmethod(lambda x: ((x[1] << 22 | x[0]) << 20 | x[2]) << 20 | x[3])
    unpack = staticmethod(lambda k: (k >> 40 & (1 << 22) - 1, k >> 62, k >> 20 & (1 << 20) - 1, k & (1 << 20) - 1))

    def exact(self):
        return len(self.reader.state) < 1 << 22 and max(map(len, self.values)) < 1 << 20

    def ended(self, x):
        return self.reader.view[x[0]].out is not None

    def search(self, target=None):
        """Breadth first over all states, or until the check named target breaks. Gives counts and a shortest run for each broken check."""
        first, pack, unpack = self.start(), self.pack, self.unpack
        parent, level, found = {pack(first): None}, [first], {}
        states = steps_count = resting = depth = ended = 0
        while level and target not in found:
            following = []
            for x in level:
                broken, steps, rests, _ = self.expand(x, 'not out' not in found)
                states += 1
                steps_count += len(steps)
                resting += rests
                ended += rests and self.ended(x)
                key = pack(x)
                for b in broken:
                    found.setdefault(b, (key, None))
                for label, y, bad in steps:
                    for b in bad:
                        found.setdefault(b, (key, label))
                    k = pack(y)
                    if k not in parent:
                        parent[k] = key
                        following.append(y)
                if target in found:
                    break
            level = following
            depth += 1
        assert self.exact()  # the packing of states loses nothing
        runs = {}
        for b, (key, label) in found.items():
            path = [] if label is None else [self.name(label)]
            while parent[key] is not None:
                up = parent[key]
                path.append(next(self.name(l) for l, y, _ in self.expand(unpack(up), False)[1] if pack(y) == key))
                key = up
            runs[b] = path[::-1]
        return dict(states=states, steps=steps_count, depth=depth - 1, resting=resting, ended=ended, runs=runs)


# The rules that matter across resharings. Each switch is one rule of the machine, and a control turns one of them.
TERMS = dict(hash='naming', lists='entry', claims='list', complain=True, mark='next', belongs='states', early='kept')


class Terms(System):
    """Two resharings in a row, from K0 to K1 and from K1 to K2, and a third as one event.
    In a committee or naming a digit is a first place, a small letter a post and a capital letter a lasting key.
    The corrupt parties y and z keep one key for all their places. There are no crashes, and honest posts of candidates are
    final at once. An old place or holder that may erase counts as erased for its share and for what it repeats,
    and may still deal on an older view. A state is (first resharing, second resharing, the rest)."""

    def __init__(self, rules, first, posts, namings, read='', cheat=False, early=False):
        self.r, self.first, self.posts, self.namings = rules, first, posts, namings
        self.read, self.cheat, self.early = read, cheat, early
        self.numbers, self.values = ({}, {}, {}), ([], [], [])
        self.cands = [sorted(x) for x in posts]
        self.zero, self.made, self.ones = self.term(0, first, 2), {}, []

    pack = staticmethod(lambda x: (x[0] << 24 | x[1]) << 24 | x[2])
    unpack = staticmethod(lambda k: (k >> 48, k >> 24 & (1 << 24) - 1, k & (1 << 24) - 1))

    def exact(self):
        return max(map(len, self.values)) < 1 << 24

    def ended(self, x):
        return self.values[2][x[2]][1] is not None

    def term(self, t, places, threshold, complaint=()):
        """The setting and the reader of one resharing from the committee with these places."""
        cands = [(k, True, self.posts[t][k], True) for k in self.cands[t]]
        cands += [(k, False, (), not (self.early and t == 1 and k == 'y')) for k in 'yz']
        namings = [(x[0], x[1], [e for e in x[2] if e.islower()], x[3], True, ()) for x in self.namings[t]]
        assert all(x[1] in self.posts[t].get(e, [x[1]]) for x in namings for e in x[2])
        at = lambda who: [j for j, e in enumerate(places, 1) if e.lower() in who]
        s = Setting('', len(places), threshold, at('yz'), [], cands, namings, complaint, read=at(self.read), who=places.lower())
        s.reader = Reader(s, MACHINE)
        s.deal_bit = [1 << s.item_id[('D', d, True)] if ('D', d, True) in s.item_id else 0 for d in range(len(s.deals))]
        s.deal_mask = sum(b for d, b in enumerate(s.deal_bit) if s.honest_deals >> d & 1)
        s.taken = {}
        return s

    def keys(self, t, places):
        return tuple(e.lower() if e.isupper() or e in 'yz' else (t, e) for e in places)

    def ident(self, t, *path):
        """The hash of committee t, which the namings in path have made."""
        places, threshold = self.namings[t - 1][path[-1]][2:] if t else (self.first, 2)
        return (threshold, self.keys(t, places)) + (path if self.r['hash'] == 'naming' else ())

    def second(self, n, cheated):
        """The second resharing, from the output on naming n, and the items of it that go when the board drops those of K0."""
        if (n, cheated) not in self.made:
            _, _, places, threshold = self.namings[0][n]
            s = self.term(1, places, threshold, [j for j, e in enumerate(places, 1) if cheated and e.isupper()])
            same, old, keys = self.ident(0) == self.ident(1, n), self.keys(0, self.first), self.keys(1, places)
            signer = lambda x: 0 if x[0] in 'EM' else s.deals[x[1]][0] if x[0] == 'D' else x[1]
            if self.r['belongs'] == 'states':  # approvals and deals state their source, which is not that of K0, and other items the hash of K1
                s.gone = sum(1 << i for i, x in enumerate(s.items) if same and x[0] not in 'AD')
            else:
                s.gone = sum(1 << i for i, x in enumerate(s.items) if (keys[signer(x) - 1] in old if signer(x) else same))
            self.made[n, cheated] = len(self.ones)
            self.ones.append(s)
        return self.made[n, cheated]

    def start(self):
        # Before its output the first resharing is (reader, pool, old places, candidates, namings with an early post of y), and then
        # (-1, namings with an honest deal, namings on which each old place may still deal, candidates, naming of the output).
        a = (self.zero.reader.first, 0, tuple((-1, -1) for _ in self.zero.honest), (1 << len(self.cands[0])) - 1, 0)
        # The second is (setting, reader of the whole list, reader of the kept list, pool, holders, candidates).
        # A holder is (claims, naming approved, last deal, extra). Extra is 0 until the place is claimed twice. It is then 1 beside the
        # first holder and 3 after its erasure, and one more once the second holder has dealt.
        # The rest is (lists of claims, claims of each place of K2, marks written, third resharing done).
        return (self.intern(0, a), self.intern(1, None), self.intern(2, ((), None, 0, False)))

    def taken(self, s, i):
        if i not in s.taken:
            s.taken[i] = {n: (need, y, broken) for n, need, y, broken in s.reader.moves(i)}
        return s.taken[i]

    def late(self, dealt, may, cands, n):
        """The first resharing after its output. Late deals matter only for candidates that still hold pads."""
        held = sum(1 << m for m, posts in enumerate(self.zero.posts) if posts & cands)
        return (-1, dealt & held, tuple(x & held & ~dealt for x in may), cands, n)

    def acts(self, s, views, j, want, last, closed):
        """The approvals and deals that are open to an old place, as (label, naming approved, last deal, post, due)."""
        now = views[-1]
        for m in range(len(s.order)):
            if views[0].out is None and not closed and (want < 0 or s.order[m] > s.order[want]) and any(not s.posts[m] & ~w.posts for w in views):
                yield f"{s.who[j]} approves {s.label[m]}", m, last, 1 << s.item_id[('A', j, m, True)], False
        note, seen = s.order[s.deals[last][1]] if last >= 0 else 0, set()
        for w in views[::-1]:
            if (last < 0 or w.stand >> last & 1) and (j not in s.complaint or w.complaints >> j & 1):
                for m in w.approved:
                    if s.order[m] > note and m not in seen:
                        seen.add(m)
                        d = s.deal_id[(j, m, last, 0)]
                        due = w is now and m == now.live and views[0].out is None and now.out is None and not closed
                        yield 'makes deal ' + s.deal_name(d), want, d, s.deal_bit[d], due

    def rows(self, t, n, cands, listed):
        """The claims that Table 3 allows from an output on naming n, as (place among the honest ones, party, row)."""
        for p, e in enumerate(x for x in self.namings[t][n][2] if x not in 'yz'):
            k = e.lower()
            if k in self.cands[t] and cands >> self.cands[t].index(k) & 1 and (e == k or self.r['lists'] == 'party'):
                yield p, k, 'post'
            if e != k and k not in listed:
                yield p, k, 'key'

    def leaving(self, t, cands, out, live, closed):
        """The candidates that may leave."""
        lists = lambda n, k: k in self.namings[t][n][2] or (self.r['lists'] != 'entry' and k.upper() in self.namings[t][n][2])
        for i, k in enumerate(self.cands[t]):
            if cands >> i & 1 and (closed or (not lists(out, k) if out >= 0 else
                                              live >= 0 and not lists(live, k) and max(self.posts[t][k]) <= self.namings[t][live][1])):
                yield i, k

    def expand(self, state, test_out=True):
        r, zero = self.r, self.zero
        a, b, c = (self.values[i][state[i]] for i in range(3))
        steps, broken, fair = [], [], False
        put = lambda a2=None, b2=None, c2=None: tuple(state[i] if x is None else self.intern(i, x) for i, x in enumerate((a2, b2, c2)))
        swap = lambda xs, p, x: xs[:p] + (x,) + xs[p + 1:]

        if a[0] >= 0:  # the first resharing has no output yet
            i, pool, olds, cands, early = a
            v, due = zero.reader.view[i], 0
            for j, (want, last) in zip(zero.honest, olds):
                due |= (1 << zero.item_id[('A', j, want, True)] if want >= 0 else 0) | (zero.deal_bit[last] if last >= 0 else 0)
            waits = pool & zero.deal_mask & ~v.settled
            for n, (need, y, bad) in self.taken(zero, i).items():
                if need and not pool & need:
                    continue
                waits &= ~(1 << n)
                fair = fair or bool(due >> n & 1)
                w, label = zero.reader.view[y], 'final ' + zero.item_name(n)
                if w.out is None:
                    steps.append((label, put((y, pool & w.keep, olds, cands, early)), bad))
                    continue
                m = w.out[0]
                dealt = sum({1 << x[1] for d, x in enumerate(zero.deals) if pool & zero.deal_mask & zero.deal_bit[d]})
                may = [sum(1 << k for k in w.approved if last < 0 or (w.stand >> last & 1 and zero.order[k] > zero.order[zero.deals[last][1]]))
                       for _, last in olds]
                cheats = self.cheat and self.namings[0][m][2] != self.namings[0][m][2].lower() and any(zero.deals[d][0] in zero.corrupt for d in w.out[1])
                for cheated in (False, True) if cheats else (False,):
                    k = self.second(m, cheated)
                    s = self.ones[k]
                    whole = kept = s.reader.first
                    if early >> m & 1:
                        whole = self.taken(s, whole)[s.item_id[('E', len(self.cands[1]))]][1]
                        kept = whole if r['early'] == 'kept' else kept
                    one = (k, whole, kept, 0, tuple((0, -1, -1, 0) for _ in s.honest), (1 << len(self.cands[1])) - 1)
                    steps.append((label + (', false seals' if cheated else ''), put(self.late(dealt, may, cands, m), one), bad))
            for p, (j, (want, last)) in enumerate(zip(zero.honest, olds)):
                for label, want2, last2, post, must in self.acts(zero, [v], j, want, last, False):
                    fair = fair or must
                    steps.append((label, put((i, (pool | post) & v.keep, swap(olds, p, (want2, last2)), cands, early)), ()))
            for n, k in self.leaving(0, cands, -1, v.live, False):
                fair = True
                steps.append((f"{k} leaves", put((i, pool, olds, cands & ~(1 << n), early)), ()))
            for m in range(len(zero.order)):
                if self.early and not early >> m & 1:
                    steps.append((f"final post y for {zero.label[m]}", put((i, pool, olds, cands, early | 1 << m)), ()))
            broken += ['stands at once'] * bool(waits) + ['live ends'] * (not fair and v.live >= 0)
            return broken, steps, not fair, due

        _, dealt, may, cands, n0 = a
        k1, whole, kept, pool, holders, cands1 = b
        lists, held, marks, moved = c
        s = self.ones[k1]
        v, dropped = s.reader.view[whole], marks & 1
        now = s.reader.view[kept] if dropped or r['early'] != 'kept' else v
        views, n1 = [v] if now is v else [v, now], v.out[0] if v.out else -1
        ids = [self.ident(0), self.ident(1, n0), self.ident(2, n0, n1) if v.out else None]
        closed = [any(marks >> t & 1 and ids[t] == x for t in (0, 1)) for x in ids]
        over = v.out is not None or closed[1]  # the holders of K1 may erase
        listed = lambda t: [k for k, x in lists if x == ids[t]]
        enter = lambda k, t: tuple(sorted(lists + ((k, ids[t]),), key=repr)) if r['claims'] == 'list' else lists

        # Late deals of the first committee, and the claims and leavings of its candidates.
        for p, j in enumerate(zero.honest):
            for m in range(len(zero.order)):
                if may[p] >> m & 1:
                    steps.append((f"{zero.who[j]} deals late on {zero.label[m]}", put(self.late(dealt | 1 << m, swap(may, p, 0), cands, n0)), ()))
        can = set()
        for p, k, row in self.rows(0, n0, cands, listed(0)):
            claims, want, last, extra = holders[p]
            if claims > 1 or (claims and r['claims'] != 'list' and row == 'key' and not over):
                continue
            again = claims and r['claims'] != 'list' and row == 'key'  # it has erased its place, and nothing shows its first claim
            if not claims and not closed[0]:
                can.add(p)
                fair = True
            left = cands & ~(1 << self.cands[0].index(k)) if row == 'post' else cands
            x = (claims + 1, want, last, 3 if again else claims)
            steps.append((f"{k} " + "erases and " * bool(again) + f"claims from {zero.label[n0]} by its {row}",
                          put(self.late(dealt, may, left, n0), (k1, whole, kept, pool, swap(holders, p, x), cands1),
                              (enter(k, 0) if row == 'key' else lists, held, marks, moved)), ()))
        for n, k in self.leaving(0, cands, n0, -1, closed[0]):
            fair = True
            steps.append((f"{k} leaves", put(self.late(dealt, may, cands & ~(1 << n), n0)), ()))

        # The board makes an item of the second resharing final. The kept list lacks the items that go with K0 until the drop.
        due = unsent = 0
        for j, (claims, want, last, _) in zip(s.honest, holders):
            if claims and not over:
                due |= (1 << s.item_id[('A', j, want, True)] if want >= 0 else 0) | (s.deal_bit[last] if last >= 0 else 0)
            if j in s.complaint:
                due |= 1 << s.item_id[('C', j)] if claims and not over and r['complain'] else 0
                unsent |= 0 if claims else 1 << s.item_id[('C', j)]
        waits = pool & s.deal_mask & ~v.settled if not over else 0
        one, other = ({}, {}) if closed[1] else (self.taken(s, whole), self.taken(s, kept))
        for n in one if kept == whole else sorted(set(one) | set(other)):
            need = s.need[n]
            if (need and not pool & need) or unsent >> n & 1:
                continue
            y, bad = one[n][1:] if n in one else (whole, ())
            z = other[n][1] if n in other and (dropped or not s.gone >> n & 1) else kept
            if n in one:
                waits &= ~(1 << n)
            if (y, z) == (whole, kept):
                continue
            fair = fair or (bool(due >> n & 1) and (y, z)[now is not v] != (whole, kept)[now is not v])
            w, h2, c2 = s.reader.view[y], holders, None
            if w.out is not None and v.out is None:
                h2 = tuple((x[0], -1) + x[2:] for x in holders)
                c2 = (lists, (0,) * sum(e not in 'yz' for e in self.namings[1][w.out[0]][2]), marks, moved)
            keep = w.keep if y == z and not s.gone else -1
            steps.append((('final ' if n in one else 'again ') + s.item_name(n), put(None, (k1, y, z, pool & keep, h2, cands1), c2), bad))

        # The holders of K1.
        for p, (j, (claims, want, last, extra)) in enumerate(zip(s.honest, holders)):
            if claims and extra < 3:
                for label, want2, last2, post, must in self.acts(s, views, j, want, last, closed[1]):
                    fair = fair or must
                    keep = v.keep if whole == kept and not s.gone else -1
                    steps.append((label, put(None, (k1, whole, kept, (pool | post) & keep, swap(holders, p, (claims, want2, last2, extra)), cands1)), ()))
            if extra in (1, 3) and v.approved:
                steps.append((f"{s.who[j]} makes a first deal from its second claim",
                              put(None, (k1, whole, kept, pool, swap(holders, p, (claims, want, last, extra + 1)), cands1)), ()))
            broken += ['one claim'] * (claims > 1) + ['one statement'] * (extra in (2, 4) and last >= 0)

        # The candidates for K1, the third resharing and the marks.
        can2 = set()
        for p, k, row in self.rows(1, n1, cands1, listed(1)) if v.out else ():
            if held[p] > 1 or (held[p] and r['claims'] != 'list'):
                continue
            if not held[p] and not closed[1] and now.out == v.out:
                can2.add(p)
                fair = True
            left = cands1 & ~(1 << self.cands[1].index(k)) if row == 'post' else cands1
            steps.append((f"{k} claims from {s.label[n1]} by its {row}",
                          put(None, b[:5] + (left,), (enter(k, 1) if row == 'key' else lists, swap(held, p, held[p] + 1), marks, moved)), ()))
        seen = set()
        for w in views[::-1]:
            for n, k in self.leaving(1, cands1, w.out[0] if w.out else -1, w.live, closed[1]):
                fair = fair or w is now
                if n not in seen:
                    seen.add(n)
                    steps.append((f"{k} leaves", put(None, b[:5] + (cands1 & ~(1 << n),)), ()))
        signed = lambda t, n, claims: all(x or e.lower() in self.read for x, e in zip(claims, (e for e in self.namings[t][n][2] if e not in 'yz')))
        greeted = r['mark'] == 'greetings'  # a greeting follows a claim, and the reader of a place can sign it at any time
        if r['mark'] != 'never' and not closed[0] and (v.out or (greeted and signed(0, n0, [x[0] for x in holders]))):
            steps.append(("drop and mark for K0", put(None, None, (lists, held, marks | 1, moved)), ()))
        if r['mark'] != 'never' and not closed[1] and v.out and (moved or (greeted and signed(1, n1, held))):
            steps.append(("drop and mark for K1", put(None, None, (lists, held, marks | 2, moved)), ()))
        if v.out and not moved:
            entries, threshold = self.namings[1][n1][2:]
            honest = [e.lower() for e in entries if e not in 'yz']
            if len(entries) - len(honest) + sum(x > 0 or k in self.read for x, k in zip(held, honest)) >= threshold:
                steps.append(("third output", put(None, None, (lists, held, marks, True)), ()))
            safe = sum((x > 0 and not closed[2]) or p in can2 for p, x in enumerate(held))
            broken += ['no erasure'] * (safe < len(held)) + ['key kept'] * (safe < threshold) + ['one claim'] * (max(held) > 1)
        elif not v.out:
            safe = sum((x[0] > 0 and not closed[1]) or p in can for p, x in enumerate(holders))
            broken += ['no erasure'] * (safe < len(holders)) + ['key kept'] * (safe < s.t)
        broken += ['stands at once'] * bool(waits) + ['one output'] * (v.out is not None and now.out not in (None, v.out))
        if not fair:
            broken += ['live ends'] * (not over and now.live >= 0)
            pads = [m for m, posts in enumerate(zero.posts) if dealt >> m & 1 and posts & cands and (m != n0 or v.out)]
            pads += [x[1] for d, x in enumerate(s.deals) if v.out and pool & s.deal_mask & s.deal_bit[d] and s.posts[x[1]] & cands1 and (x[1] != n1 or moved)]
            broken += ['no pads left'] * bool(pads)
        return broken, steps, not fair, due

    def name(self, label):
        return label


def two_readers(s, turn):
    """A shortest list on which the machine's reader and a reader with one rule turned take different outputs."""
    one, other = Reader(s, MACHINE), Reader(s, dict(MACHINE, **turn))
    level = [(one.first, other.first, [])]
    seen = {level[0][:2]}
    while level:
        following = []
        for i, c, items in level:
            x, y = one.view[i].out, other.view[c].out
            if x and y and x != y:
                return f"{s.out_name(x)} against {s.out_name(y)} on " + "; ".join(s.item_name(n) for n in items)
            a, b = {m[0]: m[2] for m in one.moves(i)}, {m[0]: m[2] for m in other.moves(c)}
            for n in sorted(set(a) | set(b)):
                pair = (a.get(n, i), b.get(n, c))
                if pair not in seen:
                    seen.add(pair)
                    following.append(pair + (items + [n],))
        level = following
    return None


def reader_alone(s, mark='board'):
    """Every state and step of the machine's reader, with any place free to post anything."""
    reader, every = Reader(s, dict(MACHINE, mark=mark)), list(range(len(s.items)))
    skipped = lambda i: sorted(set(every) - {m[0] for m in reader.moves(i)})
    seen, level = {reader.first}, [(reader.first, [], skipped(reader.first))]
    bad, steps, ends = set(), 0, 0
    while level:
        following = []
        for i, clean, noisy in level:  # noisy holds, after each item taken, every item that the reader skips there
            v = reader.view[i]
            if places(s, noisy) != v.out:
                bad.add('skipped items change the closed form')
            if v.out is not None:
                ends += 1
                if reader.moves(i) or places(s, noisy + every) != v.out or places(s, noisy + every[::-1]) != v.out:
                    bad.add('a longer prefix changes the output')
                closed = reader.step(reader.state[i], ('M', True))[0][:-1] + (None,)  # the output is forgotten too
                if not closed[6] or any(reader.step(closed, item)[0] != closed for item in s.items):
                    bad.add('an item is taken after the mark')
            for n, _, y, broken in reader.moves(i):
                steps += 1
                w = reader.view[y]
                bad.update(broken)
                if places(s, clean + [n]) != w.out:
                    bad.add('the closed form differs')
                if w.out is None and (w.stand ^ v.stand).bit_count() + len(w.approved) - len(v.approved) > 1:
                    bad.add('two events at one item')
                if w.out is not None and s.items[n][0] != 'D':
                    bad.add('an output ends at an item that is no deal')
                if w.mark:
                    bad.add('a junk mark is taken')
                if y not in seen:
                    seen.add(y)
                    following.append((y, clean + [n], noisy + [n] + skipped(y)))
        level = following
    return len(seen), steps, ends, sorted(bad)


def all_orders(s, names, readings, first):
    """Every order of a fixed set of items that starts with one given item, and every prefix of it."""
    number = {s.item_name(n): n for n in range(len(s.items))}
    left = {}
    for x in names:
        left[number[x]] = left.get(number[x], 0) + 1
    machine, crate = Reader(s, MACHINE), Reader(s, REPAIRED)
    plain = lambda out: None if out is None else (out[0], tuple(sorted(out[1])))
    rank = lambda n: (0, 0) if s.items[n][0] in 'ECM' else (s.order[s.items[n][2]], 0) if s.items[n][0] == 'A' else (s.order[s.deals[s.items[n][1]][1]], 1)
    count, found = [0, 0], {}

    def note(what, board, one, other):
        hits, best = found.get(what, (0, None))
        found[what] = (hits + 1, best if best and len(best[0]) <= len(board) else (list(board), one, other))

    def step(reader, i, n):
        return next((y for m, _, y, _ in reader.moves(i) if m == n), i)

    def visit(board, taken, i, c, earlier):
        out = machine.view[i].out
        count[0] += 1
        if places(s, board) != out:
            note('machine: the closed form differs', board, out, places(s, board))
        if s.form and out is not None and places(s, board, skip=False) not in (None, out):
            note('second reader, a header out of form uses the slot', board, out, places(s, board, skip=False))
        text = places_before(s, board)
        if text != plain(crate.view[c].out):
            note('parallel rules: the model of the code differs from the text', board, crate.view[c].out, text)
        now = {}
        for what, switch in readings:
            now[what] = places_before(s, board, **switch)
            if now[what] != text or earlier.get(what) not in (None, now[what]):
                note('another reading of the parallel rules, ' + what, board, earlier.get(what) or text, now[what])
        if out is not None and taken[-1] == board[-1] and machine.view[earlier['state']].out is None:
            count[1] += 1
            dealt = {s.deals[s.items[n][1]][:2] for n in board if s.items[n][0] == 'D'}
            for what, kept in (('machine: the items taken give another output', taken),
                               ('kept without the approvals that carry no deal', [n for n in board if s.items[n][0] != 'A' or s.items[n][1:3] in dealt]),
                               ('kept in the order of the order numbers', sorted(board, key=rank))):
                if (kept is taken or not (readings or s.form)) and places(s, kept) != out:
                    note(what, board, out, places(s, kept))
        now['state'] = i
        for n in sorted(left):
            if left[n]:
                left[n] -= 1
                y = step(machine, i, n)
                visit(board + [n], taken + [n] if y != i else taken, y, step(crate, c, n), now)
                left[n] += 1

    n = number[first]
    left[n] -= 1
    y = step(machine, machine.first, n)
    visit([n], [n] if y != machine.first else [], y, step(crate, crate.first, n), {'state': machine.first})
    return count, found


A, B, Z = ('a', True, (1, 2, 3)), ('b', True, (1,)), ('z', False, (1, 2, 3))
X, W, Y = ('X', 1, 'abz', 2, True, ()), ('W', 1, 'ab', 2, True, ()), ('Y', 2, 'az', 2, True, ())
U, V, F = ('U', 2, 'az', 1, True, (1,)), ('V', 3, 'a', 1, True, ()), ('F', 3, 'az', 2, False, ())
USUAL = [A + (True,), B + (True,), Z + (False,)]
SETTINGS = {
    'A': ('2 of 3, place 3 corrupt; X, W, Y; crashes', (3, 2, [3], [], USUAL, [X, W, Y]), dict(crash=True)),
    'B': ('2 of 3, place 3 corrupt; X, W, Y, F; all posts late, complaints, second deals, headers out of form, false pointers; crashes',
          (3, 2, [3], [], [A + (False,), B + (False,), Z + (False,)], [X, W, Y, F]),
          dict(crash=True, second=True, complaint=[1, 3], form=True, pointers=True)),
    'C': ('2 of 3, place 3 corrupt; X, W, U, V; crashes', (3, 2, [3], [], USUAL, [X, W, U, V]), dict(crash=True)),
    'D': ('3 of 4, place 4 corrupt; X, W, Y; crashes', (4, 3, [4], [], USUAL, [X, W, Y]), dict(crash=True)),
    'E': ('3 of 4, place 4 corrupt; X, U, V', (4, 3, [4], [], USUAL, [X, U, V]), {}),
    'F': ('2 of 4, place 4 corrupt, place 3 honest and never due to act; X, W, Y', (4, 2, [4], [3], USUAL, [X, W, Y]), {}),
    'G': ('3 of 5, places 4 and 5 corrupt; X, W, Y; no false deals', (5, 3, [4, 5], [], USUAL, [X, W, Y]), dict(false=False)),
    'H': ('2 of 3, place 3 corrupt; X, Y; no false deals; crashes', (3, 2, [3], [], USUAL, [X, Y]), dict(false=False, crash=True)),
    'I': ('2 of 3, place 3 corrupt; X, W; no false deals', (3, 2, [3], [], USUAL, [X, W]), dict(false=False)),
    'J': ('2 of 3, place 3 corrupt; X, Y, V; no false deals', (3, 2, [3], [], USUAL, [X, Y, V]), dict(false=False)),
    'K': ('2 of 3, place 3 corrupt; X, Y; no false deals', (3, 2, [3], [], USUAL, [X, Y]), dict(false=False)),
    'L': ('3 of 4, place 4 corrupt, place 2 read; X, Y', (4, 3, [4], [], USUAL, [X, Y]), dict(false=False, read=[2])),
    'R': ('2 of 3; X, W, Y, F; complaint of place 3, second and false deals, headers out of form, false pointers, junk',
          (3, 2, [2, 3], [], [A + (False,), B + (True,), Z + (False,)], [X, W, Y, F]), dict(second=True, complaint=[3], form=True, pointers=True)),
    'S': ('3 of 4; X, W, Y; second and false deals, headers out of form, false pointers, junk',
          (4, 3, [3, 4], [], [A + (False,), B + (True,), Z + (True,)], [X, W, Y]), dict(second=True, chains=False, form=True, pointers=True)),
    'T': ('2 of 3; X, Y, V; false pointers, junk', (3, 2, [3], [], [A + (True,), B + (True,), Z + (True,)], [X, Y, V]), dict(false=False, pointers=True)),
    'P': ('', (3, 2, [3], [], [A + (False,), B + (True,), Z + (True,)], [X, W, Y]), dict(second=True)),
    'Q': ('', (3, 2, [3], [], [A + (True,), B + (True,), Z + (True,)], [X, W, Y]), dict(second=True)),
    'O': ('', (3, 2, [3], [], [A + (True,), B + (True,), Z + (True,)], [X, W, Y]), dict(complaint=[3])),
    'N': ('', (3, 2, [3], [], [A + (True,), B + (True,), Z + (True,)], [X, W, Y]), dict(form=True)),
}
ORDERS = [
    ('a dropped naming and chains', 'Q', 'approval 1X,approval 2X,approval 1Y,approval 2Y,approval 3Y,deal 1X,deal 2X,deal 1Y<1X,deal 2Y<2X', []),
    ('two namings under one order number', 'P', 'post a,approval 1X,approval 3X,approval 2W,approval 3W,deal 1X,deal 3X,deal 2W,deal 3W',
     [('a tie broken by the later first approval', dict(tie=-1))]),
    ('deals that wait for one post', 'P', "post a,approval 1X,approval 2X,approval 3X,deal 1X,deal 2X,deal 3X,deal 3X'",
     [('deals at one item taken in the other order', dict(own=-1))]),
    ('copies and a complaint', 'O', 'complaint 3,approval 1X,approval 2X,approval 3X,deal 1X,deal 1X,deal 2X,deal 3X',
     [('no wait for a complaint', dict(complaint=False)), ('the last copy of a post counts', dict(last_copy=True))]),
    ('a header out of form and a junk mark', 'N', 'approval 1X,approval 2X,approval 3X,deal 1X,deal 2X,deal 3X,deal 3X?,mark (junk)', []),
]
MARKS = [('anyone', 'a junk mark is taken'), ('goes on', 'an item is taken after the mark')]  # controls for the reader alone
POINTERS = [('a pointer to a deal of another dealer uses the slot', 'dealer'), ('a pointer to no lower order number uses the slot', 'order')]
CHECKS = ['agreement', 'one output', 'progress', 'live ends', 'no revival', 'one claim', 'not out', 'no erasure', 'no pads left',
          'one naming', 'one statement', 'stands at once', 'valid deals', 'work']
CONTROLS = [
    ('the reader goes on after the output', 'A', MACHINE, dict(stop=False), 'one output'),
    ('a claim reads posts that are not final', 'A', MACHINE, dict(claim='tail'), 'agreement'),
    ('a claim takes any T valid deals', 'A', MACHINE, dict(claim='deals'), 'no erasure'),
    ('any approved naming may end', 'A', MACHINE, dict(live_only=False), 'no revival'),
    ('any approved naming may end', 'A', MACHINE, dict(live_only=False), 'no erasure'),
    ('a second naming may be approved under one order number', 'A', MACHINE, dict(rising=False), 'one naming'),
    ('a second naming may be approved under one order number', 'A', MACHINE, dict(rising=False), 'no pads left'),
    ('a deal under a junk signature takes the slot', 'A', MACHINE, dict(sig_deal=False), 'not out'),
    ('an approval under a junk signature counts', 'C', MACHINE, dict(sig_approval=False), 'progress'),
    ('a deal stands without Verify', 'A', MACHINE, dict(verify=False), 'valid deals'),
    ('a dealer has no single slot', 'A', MACHINE, dict(slot=False), 'work'),
    ('a deal is read on a naming that is not approved', 'A', MACHINE, dict(read_on='any'), 'work'),
    ('a place approves on posts that are not final', 'A', MACHINE, dict(approve_on='read'), 'progress'),
    ('a place deals on its own approval', 'J', MACHINE, dict(deal_on='own'), 'not out'),
    ('a place deals on its own approval', 'J', MACHINE, dict(deal_on='own'), 'stands at once'),
    ('a place deals again before its last deal stands', 'A', MACHINE, dict(last='none'), 'not out'),
    ('no post is repeated', 'A', MACHINE, dict(repeat=False), 'progress'),
    ('a deal leaves before the note is stored', 'A', MACHINE, dict(store_first=False), 'one statement'),
    ('the note does not hold the pointer to the last deal', 'A', MACHINE, dict(note='naming'), 'one statement'),
    ('a place erases on T valid deals', 'A', MACHINE, dict(erase='deals'), 'no erasure'),
    ('a place erases on an output that is not final', 'A', MACHINE, dict(erase='tail'), 'no erasure'),
    ('a claim keeps a copy of the candidate', 'A', MACHINE, dict(write='copy'), 'no pads left'),
    ('a claim takes two writes', 'A', MACHINE, dict(write='two'), 'one claim'),
    ('a candidate that is not named keeps its state', 'A', MACHINE, dict(dismiss='named'), 'no pads left'),
    ('a candidate erases at any refusal', 'A', MACHINE, dict(dismiss='refusal'), 'no erasure'),
    ("the board drops the prefix after f' + 1 greetings", 'I', MACHINE, dict(keep='some'), 'no erasure'),
    ('anyone may write a mark', 'A', MACHINE, dict(mark='anyone'), 'no erasure'),
    ('the reader goes on after the mark', 'K', MACHINE, dict(mark='goes on'), 'agreement'),
    ('the reader goes on after the mark', 'K', MACHINE, dict(mark='goes on'), 'no revival'),
    ('the reader goes on after the mark', 'I', MACHINE, dict(mark='goes on'), 'one naming'),
    ('items that came after the output stay before the mark', 'K', MACHINE, dict(mark='part'), 'agreement'),
    ('the board drops the items and writes no mark', 'K', MACHINE, dict(mark='none'), 'no pads left'),
    ('the board drops the items and writes no mark', 'K', MACHINE, dict(mark='none'), 'no revival'),
    ('a place that is read counts as honest', 'L', MACHINE, {}, 'not out'),
    ('a place that is read counts as honest', 'L', MACHINE, {}, 'progress'),
    ('parallel rules with the repairs, but deals on posts that are not final', 'H', REPAIRED, dict(posts='read'), 'progress'),
    ('parallel rules with the repairs, but a final deal is taken to stand', 'H', REPAIRED, dict(last='final'), 'not out'),
]
OTHERS = [('the parallel rules without the repairs', BEFORE, 'HI'), ('the same with the listed repairs', REPAIRED, 'HI'), ('one post', ONE_POST, 'AJ'),
          ('the machine, but a place holds back its deal while its own approval is higher', dict(MACHINE, hold=True), 'AJ')]

# Two resharings: the places of K0, the order numbers of the honest posts and the namings (order number, entries, T') of each resharing.
TWO = {
    'a': ('posts only; z sits in K0 and K1, and y may post for K1 before K1 holds the key',
          ('12z', [dict(a=(1, 2), b=(1, 2), w=(1,)), dict(c=(3, 4), d=(3, 4), v=(3,))],
           [[('X', 1, 'awz', 2), ('W', 1, 'ab', 2), ('Y', 2, 'abz', 2)], [('P', 3, 'cvy', 2), ('O', 3, 'cd', 2), ('Q', 4, 'cdy', 2)]]),
          dict(early=True)),
    'b': ('the same lasting keys in K0, K1 and K2; false seals',
          ('ABz', [{}, {}], [[('X', 1, 'ABz', 2), ('Y', 2, 'ABz', 2)], [('P', 3, 'ABz', 2), ('Q', 4, 'ABz', 2), ('R', 5, 'ABz', 2)]]),
          dict(cheat=True)),
    'c': ('the same lasting keys in K0 and K1, and posts in K2; false seals',
          ('ABz', [{}, dict(c=(3, 4), d=(3, 4), v=(3,))], [[('X', 1, 'ABz', 2), ('Y', 2, 'ABz', 2)], [('P', 3, 'cvy', 2), ('Q', 4, 'cdy', 2)]]),
          dict(cheat=True)),
    'd': ('b holds a post and a lasting key in both resharings; false seals',
          ('12z', [dict(a=(1, 2), b=(1, 3)), dict(c=(4, 5), b=(4,))],
           [[('X', 1, 'abz', 2), ('Y', 2, 'aBz', 2), ('V', 3, 'bBz', 2)], [('P', 4, 'cby', 2), ('Q', 5, 'cBy', 2)]]), dict(cheat=True)),
    'e': ('K1 is at 3 of 4, and its place b is read',
          ('12z', [dict(a=(1,), b=(1,), e=(1,)), dict(c=(2, 3), d=(2, 3), v=(2,))],
           [[('X', 1, 'abez', 3)], [('P', 2, 'cvy', 2), ('Q', 3, 'cdy', 2)]]), dict(read='b')),
    'f': ('the same lasting keys in K0 and K2, and posts in K1',
          ('ABz', [dict(c=(1, 2), d=(1, 2), v=(1,)), {}], [[('X', 1, 'cvy', 2), ('Y', 2, 'cdy', 2)], [('P', 3, 'ABz', 2), ('Q', 4, 'ABz', 2)]]), {}),
    'g': ('K1 is at 3 of 4, and the lasting key of b is read',
          ('12z', [dict(a=(1,), e=(1,)), dict(c=(2, 3), d=(2,))], [[('X', 1, 'aBez', 3)], [('P', 2, 'cdy', 2), ('Q', 3, 'cBy', 2)]]), dict(read='b')),
}
TWICE = [(k, {}) for k in 'abcdefg'] + [('b', dict(mark='never')), ('d', dict(mark='never'))]
READS = ['live ends', 'stands at once']  # progress counts a place that is read as faulty
TURNED = [
    ('the hash of a committee covers only its threshold and keys', 'c', dict(hash='keys'), 'key kept'),
    ('the hash of a committee covers only its threshold and keys', 'f', dict(hash='keys'), 'key kept'),
    ('the same, on a board that drops nothing', 'b', dict(hash='keys', mark='never'), 'key kept'),
    ('a naming lists a party by its post or by its lasting key', 'd', dict(lists='party'), 'one claim'),
    ('a naming lists a party by its post or by its lasting key', 'd', dict(lists='party'), 'one statement'),
    ('the same in the step leave only, on a board that drops nothing', 'd', dict(lists='leave', mark='never'), 'no pads left'),
    ('no list of claims', 'b', dict(claims='none'), 'one statement'),
    ('a holder does not post its complaint', 'd', dict(complain=False), 'live ends'),
    ('the mark may follow the greetings of all new places', 'e', dict(mark='greetings'), 'key kept'),
    ('an item belongs to each committee that lists the key of its signer', 'a', dict(belongs='signer'), 'key kept'),
    ('an item belongs to each committee that lists the key of its signer', 'c', dict(belongs='signer'), 'key kept'),
    ('an item belongs to each committee that lists the key of its signer', 'c', dict(belongs='signer'), 'one output'),
    ('the board leaves out a post for K1 that came before the first output', 'a', dict(early='left out'), 'key kept'),
]


def setting(key):
    text, args, options = SETTINGS[key]
    return Setting(key, *args, **options)


def job(x):
    if x[0] == 'reader':
        return reader_alone(setting(x[1]), *x[2:])
    if x[0] == 'orders':
        _, key, names, readings = ORDERS[x[1]]
        return all_orders(setting(key), names.split(','), readings, x[2])
    if x[0] == 'pointer':
        return two_readers(setting('T'), dict(pointer=x[1]))
    if x[0] == 'terms':
        return Terms(x[2], *TWO[x[1]][1], **TWO[x[1]][2]).search(x[3])
    return System(setting(x[1]), x[2]).search(x[3])


def main():
    jobs = [('system', k, MACHINE, None) for k in 'EGDCFBA'] + [('system', k, rules, None) for _, rules, keys in OTHERS for k in keys]
    jobs += [('terms', k, dict(TERMS, **turn), None) for k, turn in TWICE]
    jobs += [('terms', k, dict(TERMS, **turn), check) for _, k, turn, check in TURNED]
    jobs += [('reader', k) for k in 'RST'] + [('reader', 'R', mark) for mark, _ in MARKS] + [('pointer', x) for _, x in POINTERS]
    jobs += [('orders', i, first) for i, o in enumerate(ORDERS) for first in sorted(set(o[2].split(',')))]
    jobs += [('system', k, dict(rules, **turn), check) for _, k, rules, turn, check in CONTROLS]
    with Pool(min(8, os.cpu_count() or 1), maxtasksperchild=1) as pool:
        done = pool.map(job, jobs, chunksize=1)
    result = lambda x: done[jobs.index(x)]
    good = True
    print("Candidates a (order numbers 1 to 3) and b (1) are honest, and z is corrupt. Namings (order number; posts; T'):")
    print("X (1; a, b, z; 2), W (1; a, b; 2), Y (2; a, z; 2), U (2; a, z; 1; place 1 must refuse to deal), V (3; a; 1), F (fails its check).")
    print("A deal is written dealer and naming; < names its last deal, ' marks a second valid body, ! a false one, ? a header out of form")
    print("and # a pointer to a deal of another dealer or to no lower order number.")
    print("At drop the board removes the items for the old committee and writes its mark; again marks an item that is posted once more.\n")
    print("1. The reader alone, any place corrupt: states, steps, outputs, faults")
    for k in 'RST':
        states, steps, ends, bad = result(('reader', k))
        good &= not bad and ends > 0
        print(f"   {SETTINGS[k][0]}: {states}, {steps}, {ends}, {bad or 'none'}")
    for mark, fault in MARKS:
        seen = fault in result(('reader', 'R', mark))[3]
        good &= seen
        print(f"   control, mark = {mark}: {fault if seen else 'not found, so the control failed'}")
    for text, turn in POINTERS:
        found = result(('pointer', turn))
        good &= found is not None
        print(f"   control, second reader, {text}: {found or 'not found, so the control failed'}")
    print("\n2. All orders of eight or nine items: prefixes, prefixes at which the machine's output ends, and lists on which two readings differ")
    for i, (text, key, names, readings) in enumerate(ORDERS):
        s, total, found = setting(key), [0, 0], {}
        for first in sorted(set(names.split(','))):
            count, part = result(('orders', i, first))
            total = [total[0] + count[0], total[1] + count[1]]
            for what, (hits, best) in part.items():
                old = found.get(what, (0, best))
                found[what] = (old[0] + hits, best if len(best[0]) < len(old[1][0]) else old[1])
        print(f"   {text}: {total[0]}, {total[1]}")
        good &= total[1] > 0 and not any(w.startswith(('machine', 'parallel rules:')) for w in found)
        good &= all('another reading of the parallel rules, ' + w in found for w, _ in readings) and (i > 0 or sum(w.startswith('kept') for w in found) == 2)
        good &= not s.form or any(w.startswith('second reader') for w in found)
        for what, (hits, (board, one, other)) in sorted(found.items()):
            print(f"      {what}: {hits}, as {s.out_name(one)} against {s.out_name(other)} on {'; '.join(s.item_name(n) for n in board)}")
    show = lambda k, x: f"   {k}. {SETTINGS[k][0]}: {x['states']}, {x['steps']}, {x['depth']}, {x['resting']}, {x['ended']}"
    print("\n3. The machine: states, steps, depth, states at rest, of these with an output, broken checks")
    print("   Checks: " + ", ".join(CHECKS))
    for k in 'ABCDEFG':
        x = result(('system', k, MACHINE, None))
        good &= not x['runs'] and 0 < x['ended'] < x['resting']
        print(show(k, x) + f", {sorted(x['runs']) or 'none'}")
    print("\n4. Controls: one rule turned, the check that breaks, and a shortest run")
    print(f"   Settings H to J are those of part 5. K is: {SETTINGS['K'][0]}. L is: {SETTINGS['L'][0]}")
    for text, k, rules, turn, check in CONTROLS:
        run = result(('system', k, dict(rules, **turn), check))['runs'].get(check)
        good &= run is not None
        print(f"   {text} ({k}): {check}" + (f" breaks in {len(run)} steps\n      " + "; ".join(run) if run else " HOLDS, so the control failed"))
    print("\n5. Other sets of rules, searched in full")
    for text, rules, keys in OTHERS:
        print(f"   {text}")
        for k in keys:
            x = result(('system', k, rules, None))
            print("   " + show(k, x))
            for check in CHECKS:
                if check in x['runs']:
                    print(f"         {check}: " + "; ".join(x['runs'][check]))
    print("\n6. Two resharings in a row: states, steps, depth, states at rest, of these with two outputs, broken checks")
    print("   A digit is a first place, a small letter a post and a capital letter a lasting key. K0 is at 2 of 3, and y and z are corrupt.")
    print("   Checks: one output, live ends, no revival, one claim, no erasure, key kept, no pads left, one statement, stands at once, valid deals")
    for k, (text, (first, posts, namings), _) in TWO.items():
        listed = "; ".join(", ".join(f"{x[0]} ({x[1]}; {x[2]}; {x[3]})" for x in term) for term in namings)
        orders = "; ".join(", ".join(f"{c} {list(o)}" for c, o in term.items()) or "none" for term in posts)
        print(f"   {k}. {text}. K0 is {first}. Namings: {listed}. Posts: {orders}")
    for k, turn in TWICE:
        x = result(('terms', k, dict(TERMS, **turn), None))
        good &= sorted(x['runs']) == (READS if k in 'eg' else []) and 0 < x['ended'] < x['resting']
        text = k + (", on a board that drops nothing" if turn else "")
        print(f"   {text}: {x['states']}, {x['steps']}, {x['depth']}, {x['resting']}, {x['ended']}, {sorted(x['runs']) or 'none'}")
        for check in sorted(x['runs']):
            print(f"      {check}: " + "; ".join(x['runs'][check]))
    print("\n7. Controls on two resharings: one rule turned, the check that breaks, and a shortest run")
    for text, k, turn, check in TURNED:
        run = result(('terms', k, dict(TERMS, **turn), check))['runs'].get(check)
        good &= run is not None
        print(f"   {text} ({k}): {check}" + (f" breaks in {len(run)} steps\n      " + "; ".join(run) if run else " HOLDS, so the control failed"))
    print("\nall checks on the machine hold and each control breaks its check" if good else "\nFAILED")
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
