"""Tarn at its seams: two builds, a rule that erases, late keys, and the proof system.

Run: python3 attacks-tarn-seams.py

_tarn.py tells the steps and what is ideal. All plays are on one chain. A message that is posted is public, whether or not a block takes it.
 1. Two builds that differ in one constant of the steering derive the same weights and two challenges. A holder that is restarted on
    the other build before its message is final answers again. With 2f - x + 1 answers under one build everyone knows all shares of
    that response, and each answer under the other build then gives a share of s1.
 2. A rule lets an operator give the key up alone and erase its seed. After f + 1 have done so, 2f shares of degree 2f are left.
 3. The degree falls by one for each newcomer whose key is not in a block in time. If the network delays f honest keys, f + 1 holders read
    the key. If the degree did not fall, f faults beside the f missing keys would lose it. On a timely network f + 1 corrupt voters keep f keys
    out, since they vote for no block that holds one. A rule stops this: nothing is dealt unless the window's final blocks have 2f + 1 leaders.
 4. One false proof that is accepted shifts the shared key, by an amount that its dealer knows. A later break of the encryption, or of zero knowledge, opens old blocks.
A key counts as read if the guess equals s1 and signs for the stock verifier. It counts as lost if the next epoch, with all
parties that still hold a seed on time, gives no signature and no sharing of s1.
"""
import numpy as np

from _moving_key import at, centred, first, report
from _tarn import N1, Adversary, Party, View, World, epoch, faults, open_pads


def read(world, guess): return guess is not None and bool((guess == world.s1).all()) and world.pub.forges(guess, world.rng)


def holds(world, parties, sharing):
    """The judge of a sharing: the shares that the seeds open give s1."""
    shares = {j: x[0] for j in sharing.keys if (x := parties[j].read(j, sharing))}
    return len(shares) > sharing.degree and bool((centred(at(first(shares, sharing.degree + 1), 0)) == world.s1).all())


def lost(world, parties, sharing, n, silent=()):
    signed, new, after = epoch(world, parties, sharing, b"the next checkpoint", n, silent=silent)
    return not signed and not (after and holds(world, new, after))


print("0. Honest epochs, each to a new committee")
for sizes in ((4, 7, 4, 10, 7, 4, 4, 7, 7, 4, 4), (25, 25, 25)):
    world = World(len(sizes))
    parties, sharing = world.start(sizes[0])
    signed = 0
    for e, n in enumerate(sizes[1:]):
        ok, parties, sharing = epoch(world, parties, sharing, b"checkpoint %d" % e, n)
        signed += ok
    print(f"committees of {sizes}: {signed} of {len(sizes) - 1} checkpoints verify under one key; the last sharing holds s1: {holds(world, parties, sharing)}")


def builds(seed, n, plan, corrupt=(), missing=(), waiting=()):
    """plan lists who posts under which build, in order. A message is final at once, unless its sender is among those that wait."""
    world = World(seed)
    parties, sharing = world.start(n, missing, corrupt)
    adversary, keys = Adversary(world, sharing, parties), {i: Party(world).key() for i in range(1, n + 1)}
    opened = open_pads(sharing, {j: parties[j].opening(j, sharing) for j in sharing.keys})
    for k in range(100):  # The epoch is one in which the two builds part.
        posted, name = [], b"checkpoint %d" % k
        a, b = (View(world, sharing, name, opened, x) for x in "AB")
        if a.ct != b.ct:
            break
    for j, build in plan:
        parties[j].build = build
        m = parties[j].post(j, sharing, name, opened, n, keys, final=[x for x in posted if x["from"] not in waiting])
        posted += [m] if m else []
    under = [[m for m in posted if world.valid(sharing, v, m, n, keys)] for v in (a, b)]
    if not under[1]:  # One build only. The adversary sets first answers against second answers.
        b, under = a, [posted[: len(posted) // 2], posted[len(posted) // 2:]]
    guess, shares = adversary.two_answers(a, under[0], b, under[1], [0])
    return read(world, guess), f"{shares} of {sharing.degree + 1} shares answer twice, {'two challenges' if a.ct != b.ct else 'one challenge'}"


print("1. Two builds")
world = World(1)
parties, sharing = world.start(4)
opened = open_pads(sharing, {j: parties[j].opening(j, sharing) for j in parties})
part = sum(View(world, sharing, b"%d" % k, opened, "A").ct != View(world, sharing, b"%d" % k, opened, "B").ct for k in range(400))
print(f"the two builds derive different challenges for {part} of 400 checkpoints")
for n in (4, 7, 25):
    f = faults(n)
    old, new = range(1, 2 * f + 2), range(f + 1, n + 1)
    got, text = builds(n, n, [(j, "A") for j in old] + [(j, "B") for j in new], waiting=new)
    report("event", f"N = {n}, nobody corrupt, {f + 1} holders restart on the other build before their messages are final: {text}", got)
    got, text = builds(n, n, [(j, "A") for j in old] + [(j, "B") for j in new])
    report("control", f"N = {n}, they restart after their messages are final: {text}", got)
    got, text = builds(n, n, [(j, "A") for j in old] + [(j, "A") for j in new], waiting=new)
    report("control", f"N = {n}, they restart on the same build: {text}", got)
    for kind, missing in (("event", [n]), ("control", [])):
        cut = 2 * f - len(missing) + 2
        got, text = builds(n, n, [(j, "A" if j < cut else "B") for j in range(f + 1, n + 1) if j not in missing], range(1, f + 1), missing)
        report(kind, f"N = {n}, {f} corrupt, each holder answers once, {len(missing)} key late: {text}", got)
    got, text = builds(n, n, [(j, "A") for j in range(f + 1, 2 * f + 2)] + [(j, "B") for j in range(2 * f + 1, n + 1)], range(1, f + 1), waiting=[2 * f + 1])
    report("event", f"N = {n}, {f} corrupt, one holder restarts on the other build, 0 key late: {text}", got)

print("2. Operators give the key up")
for n in (4, 7, 25):
    f = faults(n)
    for kind, count, erase in (("event", f + 1, True), ("control", f, True), ("control", f + 1, False)):
        world = World(100 + n)
        parties, sharing = world.start(n)
        for j in range(1, count + 1):
            parties[j].seed = None if erase else parties[j].seed
        report(kind, f"N = {n}, {count} give up and come back, seeds {'erased' if erase else 'kept'}", lost(world, parties, sharing, n), ("lost", "not lost"))

print("3. Keys of newcomers that come late")
for n in (4, 7, 25):
    f = faults(n)
    for kind, late, seeds in (("event", f, f + 1), ("control", f, f), ("control", 0, 2 * f), ("event", 0, 2 * f + 1)):
        world = World(200 + n)
        parties, sharing = world.start(n)
        _, parties, sharing = epoch(world, parties, sharing, b"checkpoint", n, missing=range(n - late + 1, n + 1))
        guess = centred(at({j: parties[j].read(j, sharing)[0] for j in range(1, seeds + 1)}, 0))
        report(kind, f"N = {n}, {late} keys late, degree {sharing.degree}, {seeds} holders pool their shares", read(world, guess))
    for kind, drop in (("event", ["degree follows keys"]), ("control", [])):
        world = World(300 + n, drop)
        parties, sharing = world.start(n, range(n - f + 1, n + 1))
        report(kind, f"N = {n}, {f} keys late, degree {sharing.degree}, then {f} holders fail", lost(world, parties, sharing, n, range(1, f + 1)), ("lost", "not lost"))



def window(n, corrupt, rule):
    """Two turns of leaders. Gives the places whose keys are in no final block, or None if nothing is dealt."""
    targets, final, leaders = set(range(n - faults(n) + 1, n + 1)), set(), set()
    for leader in 2 * list(range(1, n + 1)):
        block = set(range(1, n + 1)) - final - (targets if leader in corrupt else set())
        if n - len(corrupt) + (0 if block & targets else len(corrupt)) > 2 * faults(n):
            final, leaders = final | block, leaders | {leader}
    return None if rule and len(leaders) <= 2 * faults(n) else set(range(1, n + 1)) - final


for n in (4, 7, 25):
    f = faults(n)
    for kind, count, rule in (("event", f + 1, False), ("control", f + 1, True), ("control", f, False)):
        world, corrupt = World(350 + n), range(1, count + 1)
        parties, sharing = world.start(n)
        late = window(n, corrupt, rule)
        if late is not None:
            _, parties, sharing = epoch(world, parties, sharing, b"checkpoint", n, missing=late)
        guess = centred(at({j: parties[j].read(j, sharing)[0] for j in range(1, f + 2)}, 0))
        report(kind, f"N = {n}, {count} censor, {'with' if rule else 'without'} the rule on leaders: {'nothing is dealt and the old sharing stays' if late is None else f'{len(late)} keys kept out'}, "
                     f"degree {sharing.degree}, {f + 1} holders pool their shares", read(world, guess))

print("4. The proof system and the encryption")
for n in (4, 7):
    for kind, drop in (("event", ["proof checked"]), ("control", [])):
        world = World(400 + n, drop)
        parties, sharing = world.start(n, corrupt=[1])
        new = {i: Party(world) for i in range(1, n + 1)}
        keys, shift = {i: p.key() for i, p in new.items()}, np.eye(1, N1, dtype=np.int64)[0]
        opened = open_pads(sharing, {j: parties[j].opening(j, sharing) for j in parties})
        posted = [parties[j].post(j, sharing, b"checkpoint", opened, n, keys, shift=shift if j == 1 else None) for j in parties]
        _, after = world.close(sharing, View(world, sharing, b"checkpoint", opened, "A"), posted, n, keys)
        report(kind, f"N = {n}, one dealer adds 1 to a coefficient of its share, its proof {'passes' if drop else 'is tested'}",
               not holds(world, new, after) and lost(world, new, after, n), ("the sharing is shifted and the next epoch fails", "the sharing holds s1"))
    for kind, broken in (("event", "encryption"), ("event", "zero knowledge"), ("control", "nothing")):
        world = World(500 + n)
        parties, sharing = world.start(n)
        _, parties, old = epoch(world, parties, sharing, b"checkpoint 1", n)
        epoch(world, parties, old, b"checkpoint 2", n)
        world.box.broken, outsider = broken == "encryption", Party(world)
        shares = {j: x[0] for j in old.keys if (x := outsider.read(j, old))}
        if broken == "zero knowledge":  # Each proof in an old block shows its witness.
            shares = {m["from"]: world.proved[m["proof"]][1] for m in old.messages}
        report(kind, f"N = {n}, an outsider reads old blocks, {broken} broken: {len(shares)} shares open", bool(shares) and read(world, centred(at(shares, 0))))
