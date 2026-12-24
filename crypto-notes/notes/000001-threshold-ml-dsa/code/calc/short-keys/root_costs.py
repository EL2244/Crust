"""Bytes that a party sends for one message under a root key, from the price of a new short-lived key.

A message costs one session of Nilas plus a new key divided by the messages that the key serves. A new key costs
Nilas's key generation plus one signature of the root, from a batch in stock or from a fresh batch.

Run: python3 root_costs.py
"""
from math import exp

SESSION = {3: 4733, 17: 5144}  # bytes a signer sends for one message under a certified key, failed sessions included (measured)
KEYGEN = 4480 + 48 + 3309  # offer, opening and vouch
# The prices of Rime and Gyre are measured, the second scaled to its pass rate. The others are the counts of graupel/costs.py,
# moulin/majority-costs.py and moulin/costs.py. Runs of unaided Moulin, scaled in the same way, give 3.43 MB from stock beside the count's 3.44.
ROOTS = [  # name, T, a signature from a batch in stock, a signature with a fresh batch; the root's own key is not counted
    ("Rime, 3 of 5", 3, 267_000, 267_000),
    ("Graupel", 17, 20_500, 49_700),
    ("Packed Moulin", 17, 363_000, 1_048_000),
    ("Gyre", 17, 3_410_000, 3_410_000),  # both from stock, since a batch of Gyre outlives a loss; a first signature takes 19.9 MB
    ("Unaided Moulin", 17, 3_440_000, 11_800_000),
]
DAY = 1440  # messages under a key of one day, at one a minute
DOWN = 0.01  # outages of one minute for each party and minute, so that a party is down 1 percent of the time

for name, t, stock, fresh in ROOTS:
    served = 1 / (1 - exp(-DOWN * t))  # mean number of messages until one of the T signers is lost
    calm = SESSION[t] + (KEYGEN + stock) / DAY
    outages = SESSION[t] + (KEYGEN + fresh) / served
    print(f"{name}: new key {(KEYGEN + stock) / 1e3:.0f} kB or {(KEYGEN + fresh) / 1e3:.0f} kB; "
          f"a message {calm / 1e3:.1f} kB in calm, {outages / 1e3:.0f} kB under outages ({served:.1f} messages a key)")
