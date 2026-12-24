import Aggregate.Outer.Statement.Layout
/-! # Steps 4 to 6 of the outer verifier

This module defines steps 4 to 6 of the outer verifier (section 7 of specs/aggregate-proof-system.md): the ring
switch, the row rounds on items 1 and 2 of the constraint system, and the batch of step 6. It also defines the weight
w0 that step 7 opens, as `om0`, and states the soundness of these steps and a completeness control. Challenges lie in
the field `E`, which stands for the field of two words, and matrix entries lie in `E4`. Step 3 is a parameter that
yields the point `rp` and the 64 slices. -/
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

section Points
variable {E : Type} [Field E]

/-- The equality weight eq(a, b) = prod_(k<n) (1 + a_k + b_k) on the first `n` coordinates of two points. -/
def eqPt (n : ℕ) (a b : ℕ → E) : E := ∏ k ∈ range n, (1 + a k + b k)

/-- Reads a run of `n` draws as a point, with draw `k` at coordinate `k` and zero from `n` on. -/
def pt0 {n : ℕ} (d : Fin n → E) : ℕ → E := fun k => if h : k < n then d ⟨k, h⟩ else 0

/-- The point whose coordinate `k` is coordinate `n + k` of `p`, so it drops the first `n` coordinates. -/
def drop (n : ℕ) (p : ℕ → E) : ℕ → E := fun k => p (n + k)

/-- Maps a physical point to its logical point: coordinates 0 to 5 are p[lu..lu+6], the next `lu` are p[0..lu], and the
rest stay. With `lu` = 6 this is logical(p) of section 5 of specs/aggregate-proof-system.md. -/
def logicalPt (ly : Layout) (p : ℕ → E) : ℕ → E :=
  fun b => if b < 6 then p (ly.lu + b) else if b < 6 + ly.lu then p (b - 6) else p b

/-- The weight of step 5 of the outer verifier on the low rows: (1 + tau_4)(1 + x_4) eq(tau[0..4], x[0..4]) + tau_4 x_4.
Here x[0..4] plays xl and x_4 plays xg. -/
def wl (τ x : ℕ → E) : E := (1 + τ 4) * (1 + x 4) * eqPt 4 τ x + τ 4 * x 4

end Points

/-- The data of one outer check besides the proof. `ly` is the layout, `gm` the grinding value of step 6, `MU` and `M` the
column and row bits of the stack, `lty` its table bits and `ty` the number of the system's table; `Ms t j x y` is the
entry of matrix `j` of table `t` at row `x` and logical column `y`. `p₀` and `p₁` are two `E`-linear maps from `E4` to
`E` that serve as coordinates, `β` is a basis of `K` over GF(2) that stands for the words X^z, and `stmt` is the
statement. -/
structure Sys (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4] where
  ly : Layout
  (gm MU M lty ty : ℕ)
  Ms : ℕ → Fin 4 → ℕ → ℕ → E4
  (p₀ p₁ : E4 →ₗ[E] E)
  β : Module.Basis (Fin 64) (ZMod 2) K
  stmt : List K

namespace Sys
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  (S : Sys K E E4)

/-- The map lam_rho(e) = p0(e) + rho p1(e) from `E4` to `E`, linear over `E`. -/
def lam (ρ : E) (e : E4) : E := S.p₀ e + ρ * S.p₁ e

/-- The side conditions that the lemmas use. `p₀` and `p₁` together determine an element of `E4`; mu <= MU, m <= M, sl <=
mu, 2^sl <= top, lu + 6 <= mu, 2^sl divides top, the statement has at most 2^sl words and ty < 2^lty. The grinding
bits of `gm` and of Pow(m + 7) are at most 56. -/
def Ok : Prop :=
  (∀ e, S.p₀ e = 0 → S.p₁ e = 0 → e = 0) ∧ S.ly.mu ≤ S.MU ∧ S.ly.m ≤ S.M ∧ S.ly.sl ≤ S.ly.mu ∧
    2 ^ S.ly.sl ≤ S.ly.top ∧ S.ly.lu + 6 ≤ S.ly.mu ∧ 2 ^ S.ly.sl ∣ S.ly.top ∧
    S.stmt.length ≤ 2 ^ S.ly.sl ∧ S.ty < 2 ^ S.lty ∧ S.gm % 64 ≤ 56 ∧ powG (S.ly.m + 7) ≤ 56

/-- Each round error of steps 4 to 6, times the chance that its nonce passes, is at most `κ`. The lines are (m + 7)/q
under Pow(m + 7), 3/q under Pow(3), 4/q under Pow(4) and (sl + 5)/q under `gm`, where `q` is the size of the challenge
field. -/
def Lines (q : ℕ) (κ : ℚ) : Prop :=
  ((S.ly.m + 7 : ℕ) : ℚ) / q * pass (powG (S.ly.m + 7)) ≤ κ ∧ (3 : ℚ) / q * pass (powG 3) ≤ κ ∧
    (4 : ℚ) / q * pass (powG 4) ≤ κ ∧ ((S.ly.sl + 5 : ℕ) : ℚ) / q * pass S.gm ≤ κ

/-- The stacked matrices at a point `P`, with lam_rho applied to each entry. It sums over tables `t`, matrices `j`, rows
`x` and columns `y` the weight eq(P.tab, t) eq(P.sel, j) eq(P.row, x) eq(P.col, y) times lam_rho of the entry, which
is lam_rho(Tab(P)) for a point in `E`. -/
def tabLam (ρ : E) (P : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ S.lty), ∑ j : Fin 4, ∑ x ∈ range (2 ^ S.M), ∑ y ∈ range (2 ^ S.MU),
    eqv S.lty (drop (S.MU + S.M + 2) P) t * eqv 2 (drop (S.MU + S.M) P) j *
      eqv S.M (drop S.MU P) x * eqv S.MU P y * S.lam ρ (S.Ms t j x y)

/-- The point P of step 7 of the outer verifier: `y` on the first mu coordinates, zeros to MU, `rx` on the next m, zeros
to MU + M, `rs_0` and `rs_1` on the selector, and the bits of `ty` on the table coordinates. -/
def stackPt (y rx rs : ℕ → E) : ℕ → E := fun b =>
  if b < S.ly.mu then y b else if b < S.MU then 0
  else if b < S.MU + S.ly.m then rx (b - S.MU) else if b < S.MU + S.M then 0
  else if b < S.MU + S.M + 2 then rs (b - (S.MU + S.M)) else bitsOf S.ty (b - (S.MU + S.M + 2))

/-- The statement's part of the weight in step 7: eq(ts, y[0..sl]) times eq(y[sl..mu], (top - 2^sl) >> sl). Under `Ok`, it
gives logical address top - 2^sl + i the weight eq(ts, i) for i < 2^sl, and every other address below 2^mu the weight
zero. -/
def stWeight (ts y : ℕ → E) : E :=
  eqPt S.ly.sl ts y *
    eqv (S.ly.mu - S.ly.sl) (drop S.ly.sl y) ((S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl)

/-- The ring switch's part of the weight in step 7: sum_(i<64) eq(delta, i) eq(frob^i(rp), p) on mu coordinates, where
frob squares each coordinate. -/
def switchWeight (δ rp p : ℕ → E) : E :=
  ∑ i ∈ range 64, eqv 6 δ i * eqPt S.ly.mu (fun b => rp b ^ 2 ^ i) p

/-- The weight w0 of step 7 of the outer verifier at a physical point `p`. It is the switch weight at `p`, plus `m₁` times
`tabLam` at the stacked point built from logical(p), `rx` and `rs`, plus `m₂` times the statement weight at
logical(p). -/
def om0 (δ rp rx rs : ℕ → E) (rh : E) (ts : ℕ → E) (m₁ m₂ : E) (p : ℕ → E) : E :=
  S.switchWeight δ rp p + m₁ * S.tabLam rh (S.stackPt (logicalPt S.ly p) rx rs) +
    m₂ * S.stWeight ts (logicalPt S.ly p)

/-- The value T_rows of step 6: eq(rs, 0) lam_rh(va) + eq(rs, 1) lam_rh(vb) + eq(rs, 2) lam_rh(vc), for the triple `v` =
(va, vb, vc). -/
def rowClaim (rs : ℕ → E) (rh : E) (v : E4 × E4 × E4) : E :=
  eqv 2 rs 0 * S.lam rh v.1 + eqv 2 rs 1 * S.lam rh v.2.1 + eqv 2 rs 2 * S.lam rh v.2.2

variable [Algebra K E]

/-- The packed claim T_bits of step 4: sum_(i<64) eq(delta, i) sum_(z<64) X^z frob^i(s_z). The word X^z is basis element
`β z` of `K`, mapped into `E`. -/
noncomputable def switchClaim (δ : ℕ → E) (s : Fin 64 → E) : E :=
  ∑ i ∈ range 64, eqv 6 δ i * ∑ z : Fin 64, algebraMap K E (S.β z) * s z ^ 2 ^ i

/-- The statement's part of the claim in step 6: sum over the statement's words `i` of eq(ts, i) stmt[i]. -/
def stClaim (ts : ℕ → E) : E :=
  ∑ i ∈ range S.stmt.length, eqv S.ly.sl ts i * algebraMap K E (S.stmt.getD i 0)

/-- The value of the table `W` under a weight `om`: the sum over physical addresses y < 2^mu of om(bits of y) W(y). This
is the quantity that the opening of step 7 proves. -/
def valueOf (W : ℕ → K) (om : (ℕ → E) → E) : E :=
  ∑ y ∈ range (2 ^ S.ly.mu), om (bitsOf y) * algebraMap K E (W y)

variable [Algebra K E4]

/-- The entry (M_j W)_x for matrix `j` of the system's table `ty`. Column `y` is logical, so it reads `W` at the physical
address of `y`. -/
def MW (W : ℕ → K) (j : Fin 4) (x : ℕ) : E4 :=
  ∑ y ∈ range (2 ^ S.ly.mu), S.Ms S.ty j x y * algebraMap K E4 (W (S.ly.phys y))

/-- Items 1 and 2 of the constraint system. Each row with xg = 0 has (M_0 W)_x (M_1 W)_x = (M_2 W)_x, and for each xh the
sums of both sides over the 16 rows with xg = 1 agree. -/
def Items12 (W : ℕ → K) : Prop :=
  (∀ x < 2 ^ S.ly.m, x.testBit 4 = false → S.MW W 0 x * S.MW W 1 x = S.MW W 2 x) ∧
  ∀ xh < 2 ^ S.ly.mi,
    ∑ xl ∈ range 16, S.MW W 0 (xl + 16 + 32 * xh) * S.MW W 1 (xl + 16 + 32 * xh) =
      ∑ xl ∈ range 16, S.MW W 2 (xl + 16 + 32 * xh)

/-- Items 1 to 4 of the constraint system. Items 1 and 2 hold, every row has (M_3 W)_x = 0, and logical address top - 2^sl
+ i holds statement word `i` for i < 2^sl, zero past the statement's end. -/
def Items1to4 (W : ℕ → K) : Prop :=
  S.Items12 W ∧ (∀ x < 2 ^ S.ly.m, S.MW W 3 x = 0) ∧
    ∀ i < 2 ^ S.ly.sl, W (S.ly.phys (S.ly.top - 2 ^ S.ly.sl + i)) = S.stmt.getD i 0

end Sys

section Listing
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [Field E4]
  [Algebra E E4] [Algebra K E]

/-- The row rounds of step 5 on the coordinates below `k`, from the highest down, on the state (claim, rx). On coordinates
5 and up the prover sends (ds, c2), a Pow(3) nonce gives `r`, and claim += r (r + 1) c2 + (r + tau_k) ds. On
coordinates 4 down to 0 it sends (c0, c2, c3), a Pow(4) nonce gives `r`, and claim = c0 + r (claim + c2 + c3) + r^2 c2
+ r^3 c3; each round sets rx_k = r. -/
noncomputable def rowRounds (τ : ℕ → E) : ℕ → E × (ℕ → E) → Prot (E × (ℕ → E))
  | 0, st => ret st
  | k + 1, st =>
    if 5 ≤ k then
      send (E × E) fun c => ground (powG 3) E fun r =>
        rowRounds τ k (st.1 + r * (r + 1) * c.2 + (r + τ k) * c.1, Function.update st.2 k r)
    else
      send (E × E × E) fun c => ground (powG 4) E fun r =>
        rowRounds τ k (c.1 + r * (st.1 + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2,
          Function.update st.2 k r)

/-- Steps 4 to 6 of the outer verifier, given `rp` and the slices `s` from step 3. Under Pow(m + 7) it draws delta (6),
tau (m) and rho, runs the row rounds from claim 0, reads (va, vb, vc) and requires wl(tau, rx) lam_rho(va vb + vc) =
claim. Under `gm` it draws rs (2), rh, ts (sl), m1 and m2, and returns the claim T_bits + m1 T_rows + m2 T_stmt with
the weight `om0`. -/
noncomputable def Sys.steps456 (S : Sys K E E4) (rp : ℕ → E) (s : Fin 64 → E) :
    Prot (E × ((ℕ → E) → E)) :=
  ground (powG (S.ly.m + 7)) (Fin (S.ly.m + 7) → E) fun d =>
  let δ := pt0 d
  let τ := drop 6 δ
  let ρ := τ S.ly.m
  (rowRounds τ S.ly.m (0, τ)).bind fun st =>
  send (E4 × E4 × E4) fun v =>
  check (wl τ st.2 * S.lam ρ (v.1 * v.2.1 + v.2.2) = st.1) <|
  ground S.gm (Fin (S.ly.sl + 5) → E) fun d' =>
  let rs := pt0 d'
  let rh := rs 2
  let ts := drop 3 rs
  let m₁ := ts S.ly.sl
  let m₂ := ts (S.ly.sl + 1)
  ret (S.switchClaim δ s + m₁ * S.rowClaim rs rh v + m₂ * S.stClaim ts,
    S.om0 δ rp st.2 rs rh ts m₁ m₂)

/-- Steps 3 to 6 of the outer verifier: runs `step3` for `rp` and the slices, then `steps456`. It returns the claim and
the weight as a table on integer addresses, as the opening takes them. -/
noncomputable def Sys.front (S : Sys K E E4) (step3 : Prot ((ℕ → E) × (Fin 64 → E))) :
    Prot (E × (ℕ → E)) :=
  step3.bind fun o => (S.steps456 o.1 o.2).map fun c => (c.1, fun y => c.2 (bitsOf y))

end Listing

namespace Sys
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  [Algebra K E4] (S : Sys K E E4)

/-- The extension of the column (M_j W) at the row point `rx`: sum over x < 2^m of (M_j W)_x eq(rx, x), with the weight
mapped into `E4`. -/
def ext (W : ℕ → K) (j : Fin 4) (rx : ℕ → E) : E4 :=
  ∑ x ∈ range (2 ^ S.ly.m), S.MW W j x * algebraMap E E4 (eqv S.ly.m rx x)

/-- The point with the bits of `u` on the coordinates below `k` and `rx` from `k` on. -/
def mixPt (k u : ℕ) (rx : ℕ → E) : ℕ → E := fun b => if b < k then bitsOf u b else rx b

/-- The value that the row rounds start from for a table `W`. It sums over rows `x` the weight eq(tau[5..], xh) wl(tau, x)
times lam_rho((M_0 W)_x (M_1 W)_x + (M_2 W)_x). -/
def rowTotal (W : ℕ → K) (τ : ℕ → E) (ρ : E) : E :=
  ∑ x ∈ range (2 ^ S.ly.m), eqv S.ly.mi (drop 5 τ) (x / 32) * wl τ (bitsOf x) *
    S.lam ρ (S.MW W 0 x * S.MW W 1 x + S.MW W 2 x)

/-- The true claim of the row rounds once the coordinates from `k` on are drawn as `rx`. It sums over u < 2^k the factor
prod_(5 <= b < k) (1 + tau_b + bit_b(u)) times `wl` times lam_rho(e_0 e_1 + e_2), where e_j is `ext` of (M_j W) and
`wl` and e_j are taken at `mixPt k u rx`. Drawn coordinates from 5 up carry no factor in tau, since those rounds leave
it out. -/
def rowSum (W : ℕ → K) (τ : ℕ → E) (ρ : E) (k : ℕ) (rx : ℕ → E) : E :=
  ∑ u ∈ range (2 ^ k), (∏ b ∈ Ico 5 k, (1 + τ b + bitsOf u b)) * wl τ (mixPt k u rx) *
    S.lam ρ (S.ext W 0 (mixPt k u rx) * S.ext W 1 (mixPt k u rx) + S.ext W 2 (mixPt k u rx))

/-- The gap d_j of the sent values va, vb, vc and 0 against the extension of (M_j W) at `rx`. In characteristic 2 the sum
is the difference. -/
def gaps (W : ℕ → K) (rx : ℕ → E) (v : E4 × E4 × E4) (j : Fin 4) : E4 :=
  ![v.1, v.2.1, v.2.2, 0] j + S.ext W j rx

end Sys

/-- Claims the soundness of the ring switch of step 4. If `s` are the true slices of `W` at `rp`, then for every delta the
packed claim equals the value of `W` under the switch weight. If they are not, the chance over six uniform draws of
delta that the two agree is at most 6/|E|. -/
def SwitchStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] (S : Sys K E E4) (W : ℕ → K) (rp : ℕ → E) (s : Fin 64 → E),
    (Slices S.β S.ly.mu W rp s → ∀ δ, S.switchClaim δ s = S.valueOf W (S.switchWeight δ rp)) ∧
    (¬ Slices S.β S.ly.mu W rp s →
      chance {d : Fin 6 → E | S.switchClaim (pt0 d) s = S.valueOf W (S.switchWeight (pt0 d) rp)} ≤
        6 / Fintype.card E)

/-- Claims the soundness of the row rounds and of the batch of step 6, under `Ok`. If `W` breaks item 1 or 2, the start
value is zero with chance at most (m + 1)/|E| over tau and rho. The true claims run from the start value at k = m to
the value that step 5 tests at k = 0. Each round is a polynomial of degree at most 2 on coordinates 5 and up, summed
with the weights 1 + tau_k and tau_k, and of degree at most 3 below, summed plainly. A non-zero extension of (M_3 W)
stays non-zero except for at most one value of the next coordinate, and T_rows plus the value of `W` under the
`tabLam` weight equals sum_j eq(rs, j) lam_rh(d_j), which vanishes with chance at most 3/|E| over (rs, rh) if some gap
d_j is non-zero. -/
def RowsStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4) (W : ℕ → K),
    S.Ok →
    (¬ S.Items12 W → chance {d : Fin (S.ly.m + 1) → E | S.rowTotal W (pt0 d) (pt0 d S.ly.m) = 0} ≤
      ((S.ly.m + 1 : ℕ) : ℚ) / Fintype.card E) ∧
    (∀ τ ρ rx, S.rowSum W τ ρ S.ly.m rx = S.rowTotal W τ ρ ∧
      S.rowSum W τ ρ 0 rx = wl τ rx * S.lam ρ (S.ext W 0 rx * S.ext W 1 rx + S.ext W 2 rx) ∧
      ∀ k, ∃ h : E[X], (∀ r, h.eval r = S.rowSum W τ ρ k (Function.update rx k r)) ∧
        if 5 ≤ k then h.natDegree ≤ 2 ∧
          S.rowSum W τ ρ (k + 1) rx = (1 + τ k) * h.eval 0 + τ k * h.eval 1
        else h.natDegree ≤ 3 ∧ S.rowSum W τ ρ (k + 1) rx = h.eval 0 + h.eval 1) ∧
    (∀ k (rx : ℕ → E), (∃ u < 2 ^ (k + 1), S.ext W 3 (Sys.mixPt (k + 1) u rx) ≠ 0) →
      Set.ncard {r : E | ∀ u < 2 ^ k, S.ext W 3 (Sys.mixPt k u (Function.update rx k r)) = 0} ≤ 1) ∧
    ∀ rx v, (∀ rs rh, S.rowClaim rs rh v +
        S.valueOf W (fun p => S.tabLam rh (S.stackPt (logicalPt S.ly p) rx rs)) =
          ∑ j : Fin 4, eqv 2 rs j * S.lam rh (S.gaps W rx v j)) ∧
      ((∃ j, S.gaps W rx v j ≠ 0) → chance {d : Fin 3 → E |
        ∑ j : Fin 4, eqv 2 (pt0 d) j * S.lam (d 2) (S.gaps W rx v j) = 0} ≤ 3 / Fintype.card E)

/-- Claims that steps 4 to 6 are sound round by round. Under `Ok` and `Lines` with bound `κ`, if the slices are false or
`W` breaks one of items 1 to 4, then `steps456` is `Doomed` with `κ` for the test that the returned claim equals the
value of `W` under the returned weight. So each round escapes with chance at most `κ`, and a run that stays doomed
hands on a false claim. -/
def BatchStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4) (κ : ℚ)
    (W : ℕ → K) (rp : ℕ → E) (s : Fin 64 → E),
    S.Ok → S.Lines (Fintype.card E) κ → ¬ Slices S.β S.ly.mu W rp s ∨ ¬ S.Items1to4 W →
    Doomed (ENNReal.ofReal κ) (fun o => S.valueOf W o.2 = o.1) (S.steps456 rp s)

/-- Claims that `om0` is the multilinear extension of its values on Boolean points. Under `Ok`, its value at any point `p`
equals the sum over y < 2^mu of eq(p, y) times its value at the bits of `y`, so the opening may evaluate `om0` at its
last point. -/
def ExtendsStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [CharP E 2] [Field E4] [Algebra E E4]
    (S : Sys K E E4) (δ rp rx rs : ℕ → E) (rh : E) (ts : ℕ → E) (m₁ m₂ : E) (p : ℕ → E), S.Ok →
    S.om0 δ rp rx rs rh ts m₁ m₂ p =
      ∑ y ∈ range (2 ^ S.ly.mu), eqv S.ly.mu p y * S.om0 δ rp rx rs rh ts m₁ m₂ (bitsOf y)

/-- Claims that steps 3 to 6 are sound round by round for any table `W` that breaks one of items 1 to 4 or the predicate
`Item5`. `Item5` is an arbitrary predicate on tables and stands for the items that step 3 checks. The claim assumes
`Ok` and `Lines` with bound `κ`. It also assumes that, if `W` breaks `Item5`, then `step3` is `Doomed` with `κ` for
the test that its slices are true. Then `front` is `Doomed` with `κ` for the test that the returned table weighs `W`
to the returned claim. -/
def FrontStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4) (κ : ℚ)
    (Item5 : (ℕ → K) → Prop) (step3 : Prot ((ℕ → E) × (Fin 64 → E))) (W : ℕ → K),
    S.Ok → S.Lines (Fintype.card E) κ →
    (¬ Item5 W → Doomed (ENNReal.ofReal κ) (fun o => Slices S.β S.ly.mu W o.1 o.2) step3) →
    ¬ (S.Items1to4 W ∧ Item5 W) →
    Doomed (ENNReal.ofReal κ)
      (fun o => ∑ y ∈ range (2 ^ S.ly.mu), o.2 y * algebraMap K E (W y) = o.1) (S.front step3)

/-- A control that rules out a `front` which refuses every proof. Assume `Ok`, let `W` meet items 1 to 4, and let 0 <= `ε`
lie strictly below the pass chances of Pow(m + 7) and of `gm`. Let `step3` not be `Doomed` with `ε` for the test that
its slices are true. Then `front` is not `Doomed` with `ε` for the test that the returned table weighs `W` to the
returned claim. So some prover passes every round with chance above `ε` and hands on a true claim. -/
def FrontCompleteStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4) (ε : ℚ)
    (step3 : Prot ((ℕ → E) × (Fin 64 → E))) (W : ℕ → K),
    S.Ok → S.Items1to4 W → 0 ≤ ε → ε < pass (powG (S.ly.m + 7)) → ε < pass S.gm →
    ¬ Doomed (ENNReal.ofReal ε) (fun o => Slices S.β S.ly.mu W o.1 o.2) step3 →
    ¬ Doomed (ENNReal.ofReal ε)
      (fun o => ∑ y ∈ range (2 ^ S.ly.mu), o.2 y * algebraMap K E (W y) = o.1) (S.front step3)

end Aggregate.Iop
