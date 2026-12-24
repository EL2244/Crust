# The price of the optional own tag: eight more bytes on the entry list for each long payment, and 512 bytes of filler text in a bundle with no payee.
from curves import *
row('payments per second', lambda r: r, 0)
row('padded, MB per day', lambda r: MB(fee_note(r, padded=True))); row('  with the own tag', lambda r: MB(fee_note(r, padded=True, item=24)))
row('bytes of the lists a payment, more', lambda r: 1e6 * (MB(fee_note(r, item=24), 'lists') - MB(fee_note(r), 'lists')) / r / 86400)
for m in (0, .02, .05, .1): print('bundles with no payee, share %.2f: %.1f payments per second, %.1f with the tag' % (m, *(2 ** 21 / 75 / (.8 * 508 + .2 * 2172 + m * z) for z in (412, 412 + 512))))
