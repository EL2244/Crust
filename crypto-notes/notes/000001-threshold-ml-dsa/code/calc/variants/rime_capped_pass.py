"""The share p_pass of draws that pass the key check, for Table 5 of specs/rime-capped.md.

Run: python3 rime_capped_pass.py [--write]
The method, and what is ideal or rough in it, stand in _rime_capped_split.py. --write runs the splitting on 300 vectors per row (about two hours of one core) and stores it in
_rime_capped_pass.txt. The default run reads this file and repeats a slice. The rows come from _rime_capped_integers.json.
"""
from _rime_capped_split import main, read

rows, models = read("_rime_capped_integers.json")
main("rime_capped_pass", rows, [m["ppass"] for m in models], "p_pass")
