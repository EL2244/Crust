# Reads the measured sizes and times of the flat design's proofs, which several scripts take as inputs.
import json, os
_here = os.path.dirname(os.path.abspath(__file__))
BLOCK = json.load(open(os.path.join(_here, 'block_proof_sizes.json')))
WALLET = json.load(open(os.path.join(_here, 'wallet_figures.json')))

def block(name, payments, K=256, oracles='keyed', variant=None):
    return BLOCK['/'.join([name, oracles, str(K), str(payments)] + [variant] * bool(variant))]

def blocks(name, K=256, oracles='keyed'):
    "The entries of one set, without variants, by their number of payments."
    head = '%s/%s/%d/' % (name, oracles, K)
    return {int(k[len(head):]): v for k, v in BLOCK.items() if k.startswith(head) and k[len(head):].isdigit()}

def wallet(name, K=256, oracles='keyed'):
    return WALLET['%s/%s/%d' % (name, oracles, K)]

def on_chain(name, payments, **where):
    "Bytes that one payment leaves on chain, without its memo."
    return WALLET['on_chain'][name] + block(name, payments, **where)['bytes'] / payments
