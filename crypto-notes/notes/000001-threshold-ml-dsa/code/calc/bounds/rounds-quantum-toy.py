"""Figures for proofs/lower-bounds/rounds-quantum.md (toy).

Run: python3 rounds-quantum-toy.py
The one-class forger on four listers. Grover runs are drawn from their exact distribution (chance sin^2, uniform marked index).
Prints calls, chance to win, the bound of the theorem, and two controls: one always takes a uniform class, the other always takes a listed class and has no coin.
"""
import numpy as np
from math import sqrt, asin, sin, ceil, pi
from scipy.stats import binom
rng = np.random.default_rng(7)
B, G = 2.0**46, 2**11
def lister(kind, K, n):
    cls = rng.integers(1, G, (n, K)); good = np.ones(n, bool)
    if kind == 'one class': cls[:] = 0
    if kind == 'junk': j = rng.random(n) < 0.9; cls[j] = 0; good = ~j
    if kind == 'clumped': cls[:] = cls[:, :1]
    return cls, good, rng.integers(0, K, n)
def dens(kind, K, c):
    u = 1 - (1 - 1/(G-1))**K
    return {'even': u*(c > 0), 'one class': float(c == 0), 'junk': 0.9 if c == 0 else 0.1*u, 'clumped': (c > 0)/(G-1)}[kind]
def draw(kind, K, c, rho, m):
    """m marked rows, drawn given the mark: the number of places of class c in them, and of rows whose session ends there."""
    has = int(rng.binomial(m, min(1.0, dens(kind, K, c)/rho)))  # the other rows are marked by the coin alone
    if kind in ('one class', 'clumped'): return K*has, has
    if kind == 'junk' and c == 0: return K*has, 0
    mass = binom.pmf(np.arange(1, K+1), K, 1/(G-1)); count = rng.choice(np.arange(1, K+1), has, p=mass/mass.sum())
    return int(count.sum()), int((rng.random(has) < count/K).sum())
def run(kind, K, rule, runs=6000, beta=0.2, dl=0.15):
    L = K; kap = K/G; rho0 = 0.99*beta*kap; J = ceil(2.7/(4*asin(sqrt(rho0))))
    ent = (1+dl)**2*(J+1)*L/0.42; m = ceil(0.76*(B/ent**2)**(1/3)); n = ceil((1+dl)*m/0.42)
    j = int(1.324/(2*sqrt(m/B))); calls = L + (1+dl)*n*(J+1)*L + 2*j + 1
    s = sin((2*j+1)*asin(sqrt(m/B)))**2; wins = []
    for _ in range(runs):
        sized = rng.random() < 1/(1+beta) if rule == 'mixed' else rule == 'sized'
        c = lister(kind, K, 1)[0][0, rng.integers(K)] if sized else rng.integers(G)
        coin = 0 if rule == 'sized' else beta*kap
        rho = 1 - (1-dens(kind, K, c))*(1-coin); th = asin(sqrt(rho))
        js = rng.integers(0, J, n); ok = (rng.random(n) < np.sin((2*js+1)*th)**2) | (rng.random(n) < rho)
        if ok.sum() < m or (2*js+2).sum()*L > (1+dl)*n*(J+1)*L: wins.append(0); continue
        X, Y = draw(kind, K, c, rho, m)
        wins.append(s*Y*min(1, m/max(X, 1))/m)
    p = 0.1 if kind == 'junk' else 1.0
    eta = 0 if K == 1 else K/m + sqrt(K/m); fill = binom.sf(m-1, n, 0.42) - np.exp(-dl*dl*n/2)
    bound = s*fill*p/((1+beta)*(1+eta)*K)
    w = np.mean(wins); se = np.std(wins)/sqrt(runs)
    form = (L*B)**(1/3)*G**(1/6)*K**(5/6)/p
    print(f'{kind:10s} K={K} {rule:8s} m={m} calls={calls:.0f} win={w:.4f}+-{se:.4f} bound={bound:.4f} {"ok" if w+2*se >= bound else "BELOW"} cost/formula={calls/max(w,1e-12)/form:.2f}')
for kind, K in [('even',1), ('even',4), ('one class',4), ('junk',1), ('junk',4), ('clumped',4)]: run(kind, K, 'mixed')
print('controls'); run('one class', 4, 'uniform'); run('junk', 1, 'sized')
