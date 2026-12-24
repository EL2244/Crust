# The age up to which a note can be spent, and the size of a spend with 128 reads.
EPOCH = 4096 * 75 / 86400
print(f'an epoch is {EPOCH:.2f} days; a note with K reads lasts K + 1 to K + 2 epochs:'
      f' {2 * EPOCH:.1f} to {3 * EPOCH:.1f} days for K = 1')
for inputs in (2, 3):
    K = 128 // inputs
    print(f'128 reads, {inputs} inputs: {K} each, which cover {int(K * EPOCH)} days, or {int(2 * K * EPOCH)} at two epochs per read')
calls = 304 + (128 - 2) * (2 + 50)   # Assumption P: a read is a path of 50 steps and two more calls
column = 42 + (4034 - 42) * calls / 304      # bytes of an opened column, from Part 8 of merging-cutting-proofs-instance.md
print(f'a spend with 128 reads has {calls} calls; with rows of the same length its 16 columns alone'
      f' take {16 * column / 136:.0f} calls to check')
# Rows s times as long shorten the columns by s and lengthen the three messages (131 calls in Part 8) by s.
print(f'with the best row length, columns and messages take about {2 * (16 * column / 136 * 131)**.5:.0f} calls')
