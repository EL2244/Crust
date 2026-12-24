"""The rates of honest attempts on which the prices of capped Rime rest.

Run: python3 rime_capped_row_rates.py
The method, and what is ideal or rough in it, stand in _rime_capped_row_rates.py. The rows come from _rime_capped_integers.json, and rime_capped_integers.py turns the rates into prices.
"""
from _rime_capped_row_rates import main, read

rows, models = read("_rime_capped_integers.json")
main(rows, models, {o["number"]: ([o["number"]], 400) for o in rows}, False)
