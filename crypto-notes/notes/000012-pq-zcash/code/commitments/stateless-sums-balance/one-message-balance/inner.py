"""The inner edges of each set: the long-payload rows of ../edge/params.py, and their block sizes."""
import os, re, sys

EDGE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'edge')
sys.path.insert(0, EDGE)
import params as edge

INNER = {'smaller': [edge.Set('smaller-256-long'), edge.Set('smaller-2048-long')],
         'larger': [edge.Set('larger-256-long'), edge.Set('larger-4096-long')]}


def blocks(inner):
    """Block sizes of the key instance and the session instance, from ../edge/blocks.out."""
    line = next(x for x in open(os.path.join(EDGE, 'blocks.out')) if x.startswith(inner.row + ':'))
    return tuple(map(int, re.search(r'key (\d+) session (\d+)', line).groups()))
