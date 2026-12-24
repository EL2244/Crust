"""Repair of a lost share in the suites whose keys follow from seeds, in one round. A share is a set of piece seeds that other parties hold too."""
import fips
from core import HK, common, held, le, num, require, split, xor
from keygen import check, confirmed, load, make_box, open_box, seed_id, seed_ids


def derive(seed, gid, i, p, ek): return HK(b"repair", [seed, gid, le(i, 2), le(p, 2), ek])
def device_keys(seed, gid, p): return fips.kem_keygen(*split(derive(seed, gid, 0, p, b""), 32))
def wrap(key, gid, i, p, ct, x): return xor(x, HK(b"pad", [HK(b"wrap", [key, gid, le(i, 2), le(p, 2), ct])], len(x)))


def device_key(seed, pid, record, p, published):
    """The new device of party p shows the group and an encapsulation key from its own new seed."""
    g = confirmed(pid, record)
    require(g.P.seed_keys and p in g.ids, "no such party")
    require(published == g.gid, "another key than the published one")
    return g.gid, device_keys(seed, g.gid, p)[0]


def assist(seed, a, p, ek, admits):
    """A helper sends the seeds that it holds in common with p. A wrong yes of admits can give the key away."""
    g = a.g
    require(g.P.seed_keys and p in g.ids and p != a.i and fips.kem_key_valid(ek), "no such party, or a bad key")
    require(admits(g.gid, p, ek), "not admitted")  # (V19)
    first, second = parcel(seed, a, p, ek), parcel(seed, a, p, ek)
    secret = b"".join(a.seeds[U] for U in held(g.P, a.i))
    require(first == second and HK(b"mac", [seed, g.gid, le(a.i, 2), secret]) == a.mac, "a fault")  # (V27)
    return first


def parcel(seed, a, p, ek):
    g = a.g
    key, ct = fips.kem_encaps(ek, derive(seed, g.gid, a.i, p, ek)[:32])
    return le(a.i, 2) + ct + wrap(key, g.gid, a.i, p, ct, b"".join(a.seeds[U] for U in common(g.P, a.i, p)))


def rebuild(seed, gid, data, p, parcels):
    """The device keeps each seed that meets its public identifier, and boxes them under its own seed for recover."""
    g, found = check(data), {}
    require(g.gid == gid, "another key than the one asked for")
    require(g.P.seed_keys and p in g.ids and len(parcels) <= g.P.N, "no such party, or too many parcels")
    P, ids, dk = g.P, seed_ids(g), device_keys(seed, g.gid, p)[1]
    for b in parcels:
        j, ct = num(b[:2]), b[2:1570]
        if j in g.ids and j != p and len(b) == 1570 + 32 * len(common(P, j, p)):
            x = wrap(fips.kem_decaps(dk, ct), g.gid, j, p, ct, b[1570:])
            found.update((U, y) for U, y in zip(common(P, j, p), split(x, 32)) if seed_id(P, y, g.sid, U) == ids[U])
    require(len(found) == len(held(P, p)), "seeds are missing")
    box = make_box(seed, g.gid, p, b"".join(found[U] for U in held(P, p)))
    load(g, p, open_box(seed, g.gid, p, box))
    return box
