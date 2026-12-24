"""The rates of honest attempts on which the prices in Table 6 of specs/rime-capped-any.md rest.

Run: python3 rime_capped_any_rates.py
The method, and what is ideal or rough in it, stand in _rime_capped_row_rates.py. The rows come from _rime_capped_any_integers.json, and rime_capped_any_integers.py turns the rates into prices.
Rows with equal widths, grids and scores share a run.
"""
from _rime_capped_row_rates import main, read

rows, models = read("_rime_capped_any_integers.json")
FIVE = (range(100, 105), 150)
main(rows, models, {1: ([4], 400), 4: ([7], 400), 6: ([9], 400), 7: ([10], 400), 8: ([11], 400), 10: FIVE, 13: FIVE, 15: ([13], 400)}, True)
