"""Memory of a session of Rime with earned responses that waits for its message: the state and the stored replies of a signer, at the rates of the crate."""
import json
from pathlib import Path

RATE = {65: (.030, .0271), 87: (.042, .0365)}      # MB for a session and for each attempt, fitted to store-pool over stock-mean in the crate's rows, which have K = 9 and 68 on ML-DSA-65 and K = 5 to 129 on ML-DSA-87
held = lambda fm, K, rate=RATE: rate[fm][0]*(K > 0) + rate[fm][1]*K      # MB for a session of K attempts
def gaps(rate=RATE):
    """The relative gaps to the runs that keep spare sessions, one for each setting."""
    S = {}
    for r in map(json.loads, (Path(__file__).resolve().parent/"../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines()): S.setdefault((json.dumps(r["setting"], sort_keys=True), r["setting"]["format"]), {})[r["what"]] = r["value"]
    return [abs(held(k[1], v["attempts"]/v["sessions"], rate)*1e6*v["stock-mean"]/v["store-pool"] - 1) for k, v in S.items() if "store-pool" in v]
