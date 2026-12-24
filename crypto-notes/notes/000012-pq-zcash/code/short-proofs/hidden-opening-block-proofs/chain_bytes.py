#!/usr/bin/env python3
"""The chain: the size of a body, and the bytes kept and relayed per block."""

import shape

OWN, MEMO = 673, 1168  # a payment's own bytes on set W, and its memo
for n, key in shape.KEYS:
    k = shape.Shape(shape.line('search.out', key)).size
    print('## %d payments: protocol K %.1f kB, %.0f B per payment' % (n, k / 1e3, OWN + k / n))
    for s in shape.chain(key):
        kept, relay = s.size, s.size + s.body_bytes
        print(
            '  listing %d: kept %.1f kB, %.0f B per payment; relayed %.1f kB, %.0f B per payment; saved with memos %.1f%%; relayed per byte saved %.1f;'
            % (
                s.listed,
                kept / 1e3,
                OWN + kept / n,
                relay / 1e3,
                OWN + relay / n,
                100 * (k - kept) / n / (OWN + MEMO + k / n),
                (relay - k) / (k - kept),
            ),
            'least bits %.2f;' % min(r.g - r.err for r in s.rounds),
            'kept with late nonces %.1f kB' % (s.longest / 1e3),
        )
print('body: %d bytes, %d elements, %d calls' % (s.body_bytes, s.body_words, s.body_calls))
