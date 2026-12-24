"""Counts of bytes for the dealt check of proofs/pingo-wider-check.md: the engine for coins, a proof and the link."""
from math import ceil, comb, log2

from _dealt_present import EARLY, ENTRIES, ROWS, TESTS
from _pingo import adder
from _wider_check import listed

WIDER, BASE = dict(late=147, fold=21, link=24), dict(late=ENTRIES - EARLY, fold=19, link=26)  # the wider scales; the base's programs


def blind(T, f, a):
    """Bytes that a keeper lists for its 51 sharings in GF(32), in whole runs."""
    return ceil(listed(51, T - 2 - f, a) * 5 / 8)


def proof(T, f, a, K, c, keeper):
    """(listed values, bytes that all read, bytes in all) of one proof at T = 2f + 1, with the listings of its block."""
    values = listed(EARLY + c["late"] + 3 * c["fold"] + 3 * keeper, T - 2 - f, a)
    common = 10 * (EARLY + c["late"]) + ROWS * 30 // 8 + 30 * c["fold"] + 32 + 64 * ceil(log2(K)) + 2 + 64
    return values, common, 10 * values + common + keeper * blind(T, f, a)


def link(T, f, a, blocks, c, apart=False):
    """Bytes of the deal of a pool in F_p and of the link, for one signer that is active in this many whole blocks."""
    m = 13 * blocks
    h = ceil(log2(m / 2 + 1))
    fold = 2 * (m + TESTS * (1 + h)).bit_length() + 1
    early, late = 128 + m + TESTS, TESTS * h + ROWS
    read, lists = 10 * (early + late) + 30 * fold + ceil(ROWS * c["link"] / 8) + TESTS // 8 + 2 * 64 + 64 + 32, 10 * (listed(early, T - 2 - f, a) + listed(late + 3 * fold, T - 2 - f, a))
    return (read, lists) if apart else read + lists


def bit(T, a, lanes=1, off=4):
    """Bits that a dealer lists for one owned value, that a receiver takes for it, and that a party sends and takes for one drawn value. off counts the bits off the domain."""
    d = (T - 1) // 2
    s, t = (T - d - 1 - a) / a, T - d - 1 - a
    return (5 * s + off) / lanes, (5 * t + off * (T - 1 - t)) / (T - 1) / lanes, (5 * s + off) / lanes / (T - d), (5 * (t + 1) + off * (T - 1 - t)) / T / lanes


def counts(active, chain):
    """Fair bits, masked places and products of one attempt."""
    return 94 + chain, 122 + chain - 1 + adder(active), 206 + chain - 1 + adder(active) + 12


def levels(entries):
    n = next(l for l in range(1, 20) if 8**l >= entries)
    return [-(-entries // 8**(n - 1))] + [8] * (n - 1)


def engine(T, active, chain, a, attempts, lanes=1):
    """Bytes (sent, received) of an active signer for an attempt, for the twins of a block and once for a pool, and the rounds of the engine."""
    (fair, masks, products), (own, read, _, _), (_, _, up, down) = counts(active, chain), bit(T, a), bit(T, a, lanes, 4 if lanes == 1 else 2)
    plan, (_, _, wide, broad) = levels(-(-attempts // lanes) * products + 3), bit(T, a, 1, 0)
    kept, whole = sum(2 * b - 2 for b in plan), 51 * (sum(2 * b - 2 for b in plan) + 11)  # masks of levels, the two last masks and the blind, as elements of GF(32)
    attempt = (masks + 13 + (fair + masks) * up + 13 * own) / 8, (masks + 13 + (fair + masks) * down + 13 * (active - 1) * read) / 8
    pool = (32 + 160 * (T - 1) + 32 * (1 + kept + 11) + (whole * wide + 160 * own) / 8,
            32 * (T - 1) + 160 + 32 * ((T - 1) * 12 + kept) + (whole * broad + 160 * (active - 1) * read) / 8)
    return attempt, (13 * own / 8, 13 * (active - 1) * read / 8), pool, 28 + len(plan)
