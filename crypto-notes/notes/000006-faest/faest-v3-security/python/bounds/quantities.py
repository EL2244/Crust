"""The paper's table of the quantities in the bounds."""

import paper
from parameters import SETS, TWO, lg


def main():
    print("set      log L  D   B   B*  nu log W log theta*")
    table = {}
    for p in SETS:
        theta = p.lam * TWO**64 * p.B_star / TWO**128
        row = (
            f"{p.name:8} {lg(p.L):5.2f} {p.D:2} {p.B:3} {p.B_star:4} {p.nu:3} "
            f"{lg(p.W):5.1f} {lg(theta):10.1f}"
        )
        print(row)
        table[p.name] = row.split()[1:]
    paper.compare("tab:icm", table, paper.by_set("assumptions.tex", "tab:icm"))


if __name__ == "__main__":
    main()
