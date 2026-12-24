# Prices built from the times of single steps in node/bench_times.out (Section 5 of the page).
import re

text = open('../node/bench_times.out').read()
two, rest = text.split('four children')
four = rest.split('portable')[0]


def times(part):
    return {k: float(v) for k, v in re.findall(r'^(\w+) +([\d.]+) s', part, re.M)}


a, b = times(two), times(four)
block = 910
print('two signers out of three: %.1f s' % (a['pay2of3_sign'] + a['pay2of3_values']))
print('two notes from past epochs: %.1f s' % (a['payold_reads'] + a['payold_values'] + a['payold_sign']))
epochs = 365 * 86400 / (4096 * 75)
per_step = int(re.search(r'(\d+) epochs a step', two)[1])
print('history: %.0f epochs a year, %.0f s for each note and year' % (epochs, epochs / per_step * a['history']))
# two children: four final proofs, each over its own tree of merges, with the final step as the last merge
print('block of %d, two children: %.0f s' % (block, (block - 8) * a['merge'] + 4 * a['terminal']))
steps = (block - 1) // 3
print('block of %d, four children: %d steps, %.0f s' % (block, steps, (steps - 1) * b['merge4'] + b['terminal']))
signature = int(re.search(r'signature: mean of \d+ runs (\d+)', open('queries.out').read())[1])
cycles = int(re.search(r'12 rounds: .* to 32: (\d+) cycles', open('../../../shared/device-kit/calls.out').read())[1])
print('device: %d queries, twice, at %d cycles and 64 MHz: %.0f s' % (signature, cycles, 2 * signature * cycles / 64e6))
