"""BKZ block sizes of the two Module-LWE instances of each set, by the core-SVP estimate, and the loss times the
running time of the reduction, against the quantum cost at the block size of the session instance.
The key instance has n samples. The session instance has more than the estimate can use, so it is given 2n.
The running time is Q' passes with a second oracle, and at least E^2 steps with a 2E-wise independent function."""
import os, sys
from math import sqrt
from params import HALVES, ROWS, Set

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block

for row in ROWS:
    s = Set(row)
    key, session = lwe_block(s.n, s.n, s.q, s.sT), lwe_block(s.n, 2 * s.n, s.q, sqrt(2) * s.eta)
    print('%s: block size key %d session %d; log2 cost %.1f, loss times time %.1f with a second oracle, %.1f without'
          % (row, key, session, core_svp(session, quantum=True), s.loss() + s.budget(),
             s.loss() + max(s.budget(), 2 * HALVES)), flush=True)
