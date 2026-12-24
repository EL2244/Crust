"""The column pass of Table 6 in specs/rime-capped-levers.md: the share of draws that pass the key check for a fixed set, and a lower estimate of the chance that all rests pass for any set.

Run: python3 rime_levers_pass.py [--write]
The method, and what is ideal or rough in it, stand in _rime_capped_split.py. --write runs the splitting on 300 vectors per row for a fixed set and 920 for any set (about five hours of one core)
and stores it in _rime_levers_pass.txt. The default run reads this file and repeats a slice. The rows come from _rime_levers_integers.json.
"""
from _rime_capped_split import main, read

rows, models = read("_rime_levers_integers.json")
main("rime_levers_pass", rows, [m["passing"] for m in models], "pass")
