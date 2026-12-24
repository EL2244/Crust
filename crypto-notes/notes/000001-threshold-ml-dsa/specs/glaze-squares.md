# Glaze on a pool of squares: specification

This specification defines layouts on squares and a second program for the pool in [Glaze in its joined form](glaze-joined.md). They let a small pool take one ciphertext of [the engine](moulin-unaided-engine.md). Both [Glaze on a lasting engine key](glaze-lasting.md) and [the proof on the narrower key](../proofs/glaze-narrower-key.md) build on the families, the values of a coin, the program and the duties of a build as they are fixed here. [The page](../ideas/test-hidden/glaze-small-pool.md) explains the idea. [The proof](../proofs/glaze-small-pool.md) covers each layout that a party accepts, and keys on groups and the tossed form fall under [Corollary B6](../proofs/glaze-tossed-proof.md#4-the-theorem). [The joined crate](../code/glaze/joined) is the implementation of this specification.

## 1. What changes

"Section J6" is section 6 of the joined specification, whose conventions hold here. Only the task, the layout and the program of J6 change. Keys, rows, the start, Pads, List, Toss, Link, the final check and all steps of signing stay as they are there.

The caller approves a *family* with the set and the count $`B`$ of blocks: *kinds* (J6 as written), *squares*, or *tree* (squares with the flag $`x_{\rm t} = 1`$). [Other forms](glaze-joined-forms.md) keep the layout by kinds, since the proof does not cover them. In the last two families the party derives a *shape* by section 3 and builds its task from it.

```text
refuse unless:  the tests of J6 on set, key, row, pair keys and B pass;   the key has the plain or the tossed form at level 192;   4 <= n <= 23;   section 3 finds a shape;   the coordinator's task is the own one
task  = that of J6, with the design "glaze/sq" and the name H_squares-task(the name of J6, shape)
shape = x_c, x_l, x_h, x_t, g4, g3, g2 in one byte each (one part)
```

The reference seed and the channel keys keep their labels, so one reference string serves all families. The first call hashes the whole task, as in J6.

## 2. Values of a coin

A pool has $`\mathsf{c}`$ coins, four for each quartet of J6. A coin has $`n + d`$ *sources*, with $`d = 7`$ for the comb of 128 points and $`d = 6`$ for that of 64. Sources $`0, \dots, n - 1`$ give the bits $`b_0, \dots, b_{n-1}`$ of the chain, and sources $`n, \dots, n + d - 1`$ the bits $`J_0, \dots, J_{d-1}`$ of the index $`J = \sum_e2^eJ_e`$ of the comb. The *low* bits are $`J_0, J_1, J_2`$, and high bit $`e`$ is $`J_{3+e}`$. Put $`n' = \lceil n/2\rceil`$. The *lower half* holds $`b_0, \dots, b_{n'-1}`$ and the *upper half* the other bits of the chain. A set of low bits or of high bits is written as a number, with the binary digit $`e`$ for bit $`e`$.

Each flag is 0 or 1, and $`x_{\rm c}x_{\rm t} = 0`$. Let ones($`l`$) count the binary digits 1 in the numbers $`0, \dots, l - 1`$. A coin has $`m`$ *square masks* and one *plain value*, so it fills $`\mathsf{v} = n + d + m + 1`$ slots.

```text
m = (n - 2 - 2 x_c, or ones(n') + ones(n - n') if x_t = 1) + 1 + (4 - 3 x_l) + (11 - 5 x_h, or 4 - 3 x_h with 64 points) + 7
```

## 3. Shape and layout

A *group* has four, three or two ciphertexts, and $`g_4, g_3, g_2`$ count the groups. Its *crosses* are the first 5, 3 or 1 of the pairs 01, 02, 12, 03, 13. A place is 16,384 times the number of a ciphertext plus the slot.

```text
ciphertexts  nc = max(ceil(c v / 16384), 4 g4 + 3 g3 + 2 g2):   the groups of four, of three and of two, then single ones
pairs        np = nc + 5 g4 + 3 g3 + g2:   the square of each ciphertext, rising, then the crosses by group
units        u4 = c x_h with 128 points, else 0;   u3 = c x_l, plus c x_h with 64 points;   u2 = 2 c x_c
cost         2 (233472 nc + 2048 bt np) + 11 c (m + 1),   with bt = 40 + the bit length of 15 T'
choice       for (x_c, x_l, x_h) in lexicographic order, with x_c = 0 if x_t = 1;   for g4 = 0 .. 44;   for g3 = 0 .. 58 (ends included):
                 left = 16384 g4 - u4 - max(u3 - 16384 g3, 0);   skip if left < 0
                 g2 = ceil(max(u2 - max(16384 g3 - u3, 0) - 2 left, 0) / 16384);   skip if nc > 176 or np > 192
             the shape is the first one of least cost
```

The cost is twice the number of bytes that a party sends for ciphertexts, products and openings ([the engine's Table 8](moulin-unaided-engine.md#8-sizes)). The largest row of the engine's $`\mathsf{B}^2`$ is at most 23. On ML-DSA-65 no shape holds the full pool of row 213, and with the tree no shape holds that of row 212. These pools have [48,960 and 49,138 attempts](../code/calc/variants/small_pool_prices.py), on which the choice above finds no shape within the caps.

A *unit* is a run of sources of one coin that share a slot. The *slot numbers* of the groups of one size run by group and then by slot, and each is taken in this order. Values are placed as follows, and each kind of unit runs over all coins, from coin 0, before the next kind.

1. The kinds are the high bits if $`x_{\rm h} = 1`$ (four or three sources), the low bits if $`x_{\rm l} = 1`$, then $`b_0, b_1`$ and then $`b_{n'}, b_{n'+1}`$ if $`x_{\rm c} = 1`$.
2. A unit of four takes the next slot number of the groups of four. A unit of three takes the next one of the groups of three, or else of four. Source $`e`$ of the unit lies on ciphertext $`e`$ of the group.
3. A unit of two takes the next slot number of the groups of two, or else of three, on ciphertexts 0 and 1. If none is left it goes to the groups of four, where a slot number holds one unit on ciphertexts 0 and 2 and the next unit on 1 and 3.
4. Coin by coin, the other sources by rising number, the masks $`0, \dots, m - 1`$ and the plain value fill the places that no unit took, rising.

The engine opens the squares at the places of sources, by rising place, and no other slot of any pair. The plain value of coin $`4g + j`$ is $`-\mu_{g,j}`$, and link $`(g, j)`$ is entry $`4g + j`$ of the field of Link.

## 4. The program

A source $`a`$ gives the sign $`s = a/\sqrt{a^2}`$ of the engine's gadget Sign and the bit $`(1 + s)/2`$. The run ends if an opened square is zero or has no root. All arithmetic is modulo $`P`$, $`\ln 2`$ is $`3 \cdot 2^{37}`$ (section G2), far is that of the row (J2), and $`\epsilon_J`$ is entry $`J`$ of the row's comb, [of 128](../code/calc/variants/comb-128.txt) or [of 64 points](../proofs/glaze-lean.md#4-two-savings-in-the-pool). Round $`r`$ of the program is round $`r + 3`$ of the engine.

```text
Times(x, y; x2, y2):  take the coin's next square mask r;   open t = x + y - r;   the result is (t^2 + 2 t r + r^2 - x2 - y2) / 2
And(x, y)           = Times(x, y; x, y)
Cross(a, a')        = (1 + s + s' + a a' / (sqrt(a^2) sqrt(a'^2))) / 4, from the pair that holds a a';   nothing opens

start:   the entries of a half are its bits, numbered from 0;   M_0 = M'_0 = 1;   M and M' at a set of one bit are this low or high bit
         x_c = 1:  entry 1 of each half = Cross of its first two sources;   x_l = 1:  M_3, M_5, M_6 = Cross
         x_h = 1:  M'_3, M'_5, M'_6 and, with 128 points, M'_9, M'_10 = Cross
round r = 1 .. R, the lines in this order:
 1  lower half, then upper half, entries i >= 1 rising, on the values from before the round:
        x_t = 0:  if i = r + x_c, entry i = And(entry i - 1, entry i)
        x_t = 1:  if digit r - 1 of i is 1, entry i = And(entry (i >> (r - 1) << (r - 1)) - 1, entry i)
 2  r = R_c:         join = Times(lo, U; lo, U2), for the last entry lo of the lower half
 3  r = 1, x_l = 0:  M_3, M_5, M_6 = And of both bits
 4  r = 2 - x_l:     M_7 = And(M_3, M_4)
 5  r = 1:           the pairs M'_3, M'_5, M'_6 and, with 128 points, M'_9, M'_10, M'_12 that Cross did not give = And of both bits
 6  r = 2 - x_h:     M'_7 = And(M'_4, M'_3) and, with 128 points, M'_11 = And(M'_8, M'_3), M'_13 = And(M'_8, M'_5), M'_14 = And(M'_8, M'_6), M'_15 = And(M'_5, M'_10)
 7  r = 3 - x_l x_h: for I = 1 .. 7, term_I = Times(M_I, F_I; M_I, F2_I)
end:     E = ln 2 (the sum of the entries of the lower half) + join + F_0 + the sum of term_1 .. term_7
```

Here $`R_{\rm c} = n' - x_{\rm c}`$, or 1 plus the bit length of $`n' - 1`$ if $`x_{\rm t} = 1`$, and $`R = \max(R_{\rm c}, 3 - x_{\rm l}x_{\rm h})`$. A round opens its values coin by coin, and for one coin in the order of the lines. So a coin's masks serve in the order of their numbers, and all $`m`$ have served after round $`R`$. A pool takes $`R + 12`$ rounds, or $`R + 14`$ in [the tossed form](glaze-tossed.md).

*The forms.* Put $`\gamma_0 = 0`$, $`\gamma_i = i\ln 2`$ for $`0 \lt i \lt n - n'`$ and $`\gamma_{n-n'} = \mathrm{far} - n'\ln 2`$. Then U (the form G of the proof) sums $`(\gamma_{i+1} - \gamma_i)`$ times entry $`i`$ of the upper half, and U2 sums $`(\gamma_{i+1}^2 - \gamma_i^2)`$ times it. For a list $`f`$ over all sets let $`\hat{f}(S)`$ sum $`(-1)^{\lvert S\rvert - \lvert S'\rvert}f(S')`$ over the subsets $`S'`$ of $`S`$. For each value $`h`$ of the high bits let $`c_I(h) = \hat{f}(I)`$ for $`f(l) = \epsilon_{l+8h}`$. Then $`F_I`$ sums $`\hat{f}(S)M'_S`$ over all sets $`S`$ of high bits for $`f(h) = c_I(h)`$, and F2 is the same for $`f(h) = c_I(h)^2`$.

After round $`R`$ the session goes on with Pads and List, after Roots and the early toss in the tossed form, on the shares of $`E_k`$ and $`\mu_g`$.

## 5. What a build and its caller must ensure

Section J8 holds, and a build reads each input as [Tables A and B of the proof](../proofs/glaze-small-pool.md#3-the-layouts) say. [The proof](../proofs/glaze-small-pool.md#6-rules-that-must-not-be-dropped) says what fails without each of these rules.

- Only the squares of sources open. No slot of a cross opens, and no square of a mask, of a plain value or of an empty slot.
- Each opening has a mask of its own.
- A false form or a false wire passes all checks of a run, as runs with a false form of [the chain](../code/experiments/attacks-glaze/variants/squares-chain-form.toml) and of [the comb](../code/experiments/attacks-glaze/variants/squares-comb-form.toml) show. So a build tests its program on all pairs of a chain's count and an index, each half with U and U2 on all bit strings, and $`E`$ on each bit string of one half beside each count of the other half, which alone fixes the wires into the join and the sum. All three run with unlike squares of the sources, since a wire to the root of another source passes on like ones, and on each choice of flags, for each chain and comb of the rows that the build serves. They see no mask that serves twice and no opened square of a mask, so the second test of a build in J8 runs on the same choices, chains and combs, with square masks for twins.
- Small pools start often. Each start takes new bytes and a new count.
- The final check tests no hidden slot. A coordinator with no cheater beside it can move the share of a hidden square and take the move out of all openings and links. The pool is then ready with false coins, and no signature forms on a quartet that holds one, after approval and proofs. If the listed shares of the link are true, the sum test refuses, at Answer or, in the tossed form, at Call. If one is changed, the proofs refuse at Answer where $`T' = T`$. Where $`T' \gt T`$ some signers may then answer in both forms, under labels that hold all shares of the link. The member whose share is changed answers under no such label, so these answers are uniform, by [Lemma A10](../proofs/glaze-joined.md#5-after-the-message) and, in the tossed form, [Lemma B1 (e)](../proofs/glaze-tossed-proof.md#3-lemmas). They count as signing queries. A cheater can take the move into its own share and leaf. The coins are then true. If it changes its listed share alone, an honest member refuses its proof.
- The layout stands in the task, which a party builds from the family that its caller approved. It takes no flag and no count of groups from a message.
- A group of four has five crosses, never six.

## 6. Vectors

[The vectors](../code/glaze/joined/vectors/glaze-squares.txt) fix shapes, pairs, places and opened slots for several sizes, all values that the program opens on named slots together with the resulting coins, and a task. [The test](../code/glaze/joined/tests/vectors.rs) names the inputs. [A second program in Python](reference/glaze_squares.py) forms each line except the two tasks by kinds, which it takes as given.
