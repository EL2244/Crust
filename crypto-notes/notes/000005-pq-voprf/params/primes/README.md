# The search for the prime p

The prime p used by the power-residue PRF is the norm of a sparse element t_256 of Z[Y]/(Y^256+1), namely the first hit of the search specified below (index 19423 in the list that search produces). The element t_64 is the relative norm of t_256. Writing y_d for the root of t_d in F_p, we have y_64 = y_256^4. The values are printed in Appendix A of SPEC.md. The script ../prime.py derives the field and its certificates from the hit, and params/primes.json holds the field as its entry cat3.

We write p - 1 = l g, where l is the order of the PRF's output group, and g = s C, with s smooth and C prime. [The paper](../../sylvanite.pdf) denotes s and C by g' and p_g. Its section on the PRF describes the attack based on s. Lean proves that p, C and the prime factors of l are prime.

## Search rule

The parameters are (lambda, b0, Pmax) = (205, 6, 668): the exponent in the lower bound 2^lambda on l (the paper's λ'), the constant term of t and the largest number of bits of p.

1. Family. Let t = b0 + u in Z[Y]/(Y^256+1), where u is the sum of Y and four further terms +-Y^e with distinct exponents e = 1 mod 4, 1 < e < 256. A term +Y^e has code 2e and a term -Y^e has code 2e+1, and the tuple of u consists of its codes in ascending order. Keep u only if its tuple is lexicographically least among the conjugates of u (Y -> Y^j, j odd) that contain +Y. This leaves 1906128 candidates, one per Galois orbit.
2. Order. Sort in ascending order of round(1000 A), with A the maximum of |u(w)|^2 over the roots w of w^256 = -1. Ties are broken by tuple. The first index is 0.
3. Test. Require that p = N(t) is prime, with 2^(3 lambda) <= p < 2^Pmax, and that the smooth part is small: s = the part of p-1 made of primes < 2^20; s < 2^24. Let n = (p-1)/s, and run the stages of step 4 on n until the cofactor C = n/M is prime, where M is the product, with multiplicity, of the primes found so far. After a stage that leaves C composite, continue only if log2 M is at least the bound of that stage. A candidate is a hit if and only if C is prime, M >= 2^lambda, s C >= 2^(2 lambda) and (s M)^3 > p.
4. ECM. Use Suyama curves, with sigma = 6, 7, 8, ... in succession across the stages: u0 = sigma^2-5, v0 = 4 sigma, P = (u0^3 : v0^3), (A+2)/4 = (v0-u0)^3 (3u0+v0)/(16 u0^3 v0). Let k be the product of r^floor(log_r B1) over the primes r <= B1; let Q = [k]P. A prime r | n is found if and only if, modulo r, Q = O or [jD]Q = +-[i]Q for some j and some odd i < D/2 coprime to D with jD+i or jD-i a prime in (B1, B2]. D is 210 when B1 < 2310 and 2310 otherwise. The stages have (curves, B1, B2, bound) = (10, 300, 3e4, none), (30, 2000, 2e5, lambda-170), (100, 11000, 1.1e6, lambda-100) and (300, 5e4, 5e6, last).
5. Result. Return the hit with the smallest index.
6. Splitting. Let l be the least sub-product of the primes of M that is >= 2^lambda (here l = M); g = (p-1)/l.

Primality of the cofactor C is tested before the first curve and again after each prime is found. C = 1 is never a hit. If M > p/2^(2 lambda), the candidate cannot be a hit and may be dropped. The program search.c also finds r when Q has small order dividing D, because its differential chain then degenerates; step 4 does not count this case.

The hit is the first among the candidates that these curves factor completely into parts of the required sizes; a deeper schedule could accept an earlier one. Of the prime norms up to the hit, 369 are rejected on s and 249, the hit among them, pass to step 4.

## Free choices

The rule determines p after these choices have been made:

- lambda, and b0 as the smallest integer satisfying b0^256 > 2^(3 lambda);
- five terms (the norm is odd only if b0 plus the number of terms is odd), with coefficients +-1 and exponents 1 mod 4;
- the key by which step 2 sorts;
- Pmax (96 bytes of hash output exceed p by 100 bits), the bounds 2^20 and 2^24, and the inequalities of the hit test;
- the family of curves, the four stages of ECM and their bounds.

To take one case, requiring s < 2^16 in step 3 (24 changed to 16 in run.sh; cat3_k5_s16.out) puts the hit at index 40915.

## Reproduction

The search needs gcc, GMP and PARI/GP and is run in this directory. The command `./build.sh; ./family 5 13 | sort -k1,1n -s > k5.txt` lists the first 149280 candidates (sha256 2402e354c0990574a224f1e82d64792977847f54ad220fd2b745ccacd8524cd6), and `./run.sh 3 k5.txt` then searches them, in minutes on a few cores. Its output is cat3_k5.out; the order of the lines, and the lines beyond the hit, depend on the number of workers. `./counts.sh` prints the counts quoted above (counts.out). `./mkconst.py` runs derive.sh on the hits, finds with cofactor.c the primes of C - 1 that the certificate for C uses, and compares the results with ../primes.json.

The entry cat1 of primes.json, used in the tests of the field arithmetic, comes from the same rule at (128, 3, 416), with Y and three further terms in place of four. Running `./family 4 16 | sort -k1,1n -s > k4.txt; ./run.sh 1 k4.txt` yields cat1_k4.out, in which the hit is at index 2561.
