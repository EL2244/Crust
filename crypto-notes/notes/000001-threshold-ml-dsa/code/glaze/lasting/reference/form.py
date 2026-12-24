"""The roles of the parties in a set-up (section 5)."""


class Plan:
    """A form, the threshold and the numbers of the parties of the run. All calls take and give places."""

    def __init__(p, form, t, members):
        p.form, p.t, p.members, p.n = form, t, list(members), len(members)

    def partners(p, j): return [h for h in range(p.n) if h != j]
    def grows(p, j, h): return ((h - j) % 2 == 1) == (j > h)
    def growers(p, j): return [h for h in p.partners(j) if p.grows(h, j)]
    def holders(p, j): return [h for h in p.partners(j) if p.grows(j, h)]
    def after(p, d, j): return 0 < (j - d) % p.n < p.t
    def checkers(p, d): return [j for j in range(p.n) if p.after(d, j)]
