"""Hash calls of the value proof and the receipt, and the token's size (B.1, B.2).

A call is one BLAKE3 compression: 64 bytes of input, or 64 bytes of output.
The clauses of the value proof are those of A.2 and A.3 of the sealed-cell design.
"""


def calls(length):
    return -(-length // 64)


COM = calls(128)  # a commitment hashes its message and a 96-byte mask
OWNER = calls(64) + COM        # ow
ADDRESS_KEY = calls(64) + COM  # pk
NOTE = calls(112) + COM        # cm
STATEMENT, TRAPDOOR = 2, 1     # St, and the branch that every hiding circuit has


def value_proof(depth, prints=0, one_owner=False, tag=False):
    spend = (OWNER + ADDRESS_KEY + NOTE + calls(64)  # leaf
             + 3 * calls(33) + calls(96) + COM)      # kn, the mask and nf
    action = spend + depth + 12 + 21 + NOTE
    links = 2 * COM + calls(64) + COM                # two gates, their hash, the next link
    fact = 272
    total = 2 * action + calls(64) + COM + links     # with rk
    if one_owner:
        total -= OWNER
    if prints:
        total += prints * (calls(49) + calls(33))    # the print and the hook
        fact += 16 + 4 * prints                      # w and the prints
    if tag:
        total += ADDRESS_KEY + calls(72) + COM       # from, H(from, to, class) and T
        fact += 32
    return total + calls(fact) + STATEMENT + TRAPDOOR


print("value proof, at depths 15, 17 and 19 (room for 167)")
for name, options in (
        ("the base", {}),
        ("one print", dict(prints=1, one_owner=True)),
        ("two prints", dict(prints=2)),
        ("one print and a channel tag", dict(prints=1, one_owner=True, tag=True)),
        ("a channel tag, one owner", dict(one_owner=True, tag=True)),
        ("a channel tag, two owners", dict(tag=True))):
    print(f"  {name}:", *(value_proof(d, **options) for d in (15, 17, 19)))

# The receipt: the leaf, 2 + 9 levels, H(R, hc, us), cK, and four keyed outputs.
relation = calls(32) + 11 + calls(96) + COM + 4
public = 4 * 32 + 16 + 12 + 4 + 4 + 4 + 2  # cK, hc, a, g; nu, km, tau, branch, h, y
print(f"receipt: {relation} + {calls(public)} + {STATEMENT} + {TRAPDOOR} = "
      f"{relation + calls(public) + STATEMENT + TRAPDOOR} calls")


def siblings(nodes, levels):
    """Digests needed to hash a set of nodes of one level up to the root."""
    count = 0
    for _ in range(levels):
        count += sum(1 for n in nodes if n ^ 1 not in nodes)
        nodes = {n // 2 for n in nodes}
    return count


# The token: three adjacent nodes that each give eight months of keys.
most = max(siblings({n, n + 1, n + 2}, 2 + 6) for n in range(62))
token = 32 * (3 + most + 1) + 1 + 1 + 32  # nodes, siblings, seed; position, key id, tag
print(f"token: 3 nodes, at most {most} siblings, {token} bytes; "
      f"the address grows by {token + 3 * 32} bytes")
print(f"prefix test: {2 * 33} hashes")
