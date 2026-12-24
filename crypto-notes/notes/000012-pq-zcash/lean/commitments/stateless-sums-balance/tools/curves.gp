\\ Writes the elliptic-curve certificates of PrimeData.lean. Needs PARI/GP:  gp -q curves.gp > ../PrimeData.lean
\\ A step (t, s, A, B, T) for N gives the curve y^2 = x^3 + A L^2 x + B L^3, with L = T^3 + A T + B, the point
\\ (T L, L^2), the multiple s r of its order and the next number r = (N + 1 - t) / s.  B = -1 stands for B = A.
default(parisizemax, 2^30);
default(nbthreads, 2);
setrand(1);
big(N, r) = (r - 1)^2 > 4 * N;
try(N, s, r, A, B, T) = {
  my(L = Mod(T^3 + A*T + B, N), E, P);
  if (L == 0, return(0));
  E = ellinit([A*L^2, B*L^3], N); if (E == [], return(0));
  P = [T*L, L^2];
  ellmul(E, P, s) != [0] && ellmul(E, P, s*r) == [0];
}
shape(N, s, r, a, b) = {
  my(t = N + 1 - s*r);
  if (a == 0, for (B = 1, oo, for (T = 1, 6, if (try(N, s, r, 0, B, T), return([t, s, 0, B, T])))));
  if (b == 0, for (A = 1, oo, for (T = 1, 6, if (try(N, s, r, A, 0, T), return([t, s, A, 0, T])))));
  my(A = lift(Mod(a, N)^3 / b^2));
  for (T = 1, oo, if (try(N, s, r, A, A, T), return([t, s, A, -1, T])));
}
\\ at the end of the chain: count points on small curves, and take a prime factor just above 2 sqrt(N) + 1
small(N) = {
  for (A = 1, oo,
    my(m = ellcard(ellinit([A, A], N)), f = factor(m)[,1]);
    for (i = 1, #f, if (big(N, f[i]) && f[i]^2 < 64 * N,
      for (T = 1, 20, if (try(N, m/f[i], f[i], A, A, T), return([N + 1 - m, m/f[i], A, -1, T]))))));
}
chain(N) = {
  my(out = List());
  if (N >= 2^64,
    foreach(primecert(N), c,
      my(n = c[1], s = c[3], r = (n + 1 - c[2]) / s, x = c[5][1], y = c[5][2]);
      if (!big(n, r), break);
      listput(out, shape(n, s, r, c[4] % n, (y^2 - x^3 - c[4]*x) % n)); N = r));
  while (N > 2^20, my(c = small(N)); listput(out, c); N = (N + 1 - c[1]) / c[2]);
  [Vec(out), N];
}
cert(N) = {
  my(c = chain(N));
  printf("  prime_of_chain (r := %d) (by norm_num) [\n", c[2]);
  for (i = 1, #c[1], my(v = c[1][i]);
    printf("    ⟨%d, %d, %d, %d, %d⟩%s\n", v[1], v[2], v[3], v[4], v[5], if (i < #c[1], ",", "] _ (by decide +kernel)\n")));
}
\\ the norm N of g = g0 - y + y^a, a common root of g and y^256 + 1 modulo N, and a multiple of y^256 + 1 that is N modulo g
map(name, g0, a) = {
  my(g = g0 - y + y^a, N = abs(polresultant(y^256 + 1, g)), h = gcd(Mod(1, N) * g, Mod(1, N) * (y^256 + 1)));
  printf("def norm%s : ℕ :=\n  %d\n\ndef root%s : ℕ :=\n  %d\n\n", name, N, name, lift(-polcoef(h, 0) / pollead(h)));
  printf("theorem norm%s_prime : norm%s.Prime :=\n", name, name); cert(N);
  printf("theorem norm%s_eq_zero {S : Type} [CommRing S] (y : S) (hg : y ^ %d = y - %d) (h : y ^ 256 = -1) :\n", name, a, g0);
  printf("    (norm%s : S) = 0 := by\n  have h' : (%s) * (y ^ 256 + 1) = 0 := by rw [h]; simp\n", name, lift(N / Mod(y^256 + 1, g)));
  printf("  clear h; simp only [norm%s, Nat.cast_ofNat]; grind (ringSteps := 10000000)\n\n", name);
}
print("import CurvePrimality\n/-! Written by tools/curves.gp. The norms of the two polynomials g, and the moduli of Section D.5, are prime. -/");
print("namespace PrimeData\nopen CurvePrimality\n");
map("S", 11, 15);
map("L", 17, 2);
{foreach([20675789, 1445667989, 1602825517, 1819898669, 37657973, 3939101461, 4253383733, 24674950477], q,
  printf("theorem prime_%d : Nat.Prime %d :=\n", q, q); cert(q))}
print("end PrimeData\n#print axioms PrimeData.normS_prime\n#print axioms PrimeData.normL_prime");
quit
