"""Puts the logged design's chain on the path, in its first stage at capacity 64 unless BR says otherwise."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); CHAIN = HERE + '/../logged-design/chain'
os.environ.setdefault('BR', '0:Q:64'); sys.path.insert(0, CHAIN)
