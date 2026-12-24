"""The column all pass of Table 6 in specs/rime-capped-any.md: a lower estimate of the chance that all rests of all parties pass the key check.

Run: python3 rime_capped_any_pass.py [--write]
The method, and what is ideal or rough in it, stand in _rime_capped_split.py. --write runs the splitting on 920 vectors for each group of rows (about six hours of one core) and stores it in
_rime_capped_any_pass.txt. The default run reads this file and repeats a slice. The rows come from _rime_capped_any_integers.json.
"""
from _rime_capped_split import main, read

rows, models = read("_rime_capped_any_integers.json")
main("rime_capped_any_pass", rows, [m["passing"] for m in models], "all pass")
