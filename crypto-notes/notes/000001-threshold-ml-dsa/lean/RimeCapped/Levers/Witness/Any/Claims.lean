import RimeCapped.Levers.Witness.Any.Crew
/-! # Any T of N with levers, witnesses: the premises can be met, and the game can be played and won

No claim here says how often a run on a secure row signs or passes its checks, tells the two wins apart, or drops a rule on masks or tags. The caller that plays the coordinator and the corrupt signers is in Crew. -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row
open RimeCapped.Any (nearest Tag Masked)
open RimeCapped.Wit (nothing smallChoice)
open Levers.Wit (flat)
variable {G : Sharing} {α : Type} (D : Draws G)

/-- **Samplers.** For positive allowances on nonces and on the test, some samplers meet the premise on draws, and all holders pass their checks with
positive chance if some key from the exact laws can pass on samples of fit challenges. -/
def Samplers : Prop := ∀ (G : Sharing) (κ : Choice), 0 ≤ κ.piece → 0 < κ.nonce → 0 ≤ κ.finer → 0 < κ.d0 → ∃ D : Draws G, D.Near κ ∧
  ∀ x ξ s, (∀ U, x U ∈ (exactPiece G).support) → (∀ X : Group G, ξ X ∈ (exactNoise G #X.1).support) →
    (∀ i n, ∃ y ∈ s i n, y.2 + G.ρ.fixed ∈ fits G.ρ) → (Key.of x ξ).Passes s → 0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)

/-- A small row with Off and the score 0, for a piece or rest of variance v: a centred row, V₁° under V₁, two fixed coefficients, and a pick of the best of two
candidates. The whole shift is tested, each vector under the peak is admitted, and the key check has nothing to test. -/
def small (m : ℕ) (stock : Bool) (v : ℝ) : Row :=
  { T := 2, m := m, J := 1, K := 2, ns := 2, Qa := 1024, Q := 1024, nc := 0, Z := 0, L := 32, L' := 4, L'' := 64, nK := 256
    V1 := 25000 ^ 2, VA := 16368 ^ 2, VB := 8184 ^ 2, NA := 1.001 / 16368, NA' := 1.001 / 16368, NB := 1.001 / 4092
    score := 0, gain := 0, S0 := 0, stock := stock, σ1 := √v, σ2 := √v, υ1 := 0, υ2 := 0, M := 81, η := 0, P := 2401, pool1 := 0, pool2 := 0
    χ := 1000, ϑ1 := 0, ϑ2 := 0, B := 0, Ω0 := 750, level := fun _ => 1, count := 0
    centred := true, L0 := 16, V0 := 24000 ^ 2, VW := 32736 ^ 2, NW := 1.001 / 32736, NW' := 1.001 / 32736, off := 0
    G := 2, g := 2, k := 1, moves := fun I _ n p => if p ∈ I.1 then n.val else 0, fixed := fun i => if i.val < 2 then 1 else 0, rate := 0
    passes := fun c => (c + fun i => if i.val < 2 then 1 else 0) ∈ Ball, admits := fun _ c => Peak 2401 c, check := fun _ _ => True }
/-- 2 of 3 on stock pieces. Each rest has m₀ = 5/4. -/
def stock (m : ℕ) (C : {U : Finset (Fin 3) // #U = 1}) : Sharing :=
  { ρ := small m false (25 / 3), N := 3, stock := true, σ1 := √(20 / 3), σ2 := √(20 / 3), γ := 1, sizes := ∅, v := 0, weight := 0
    check := fun _ _ => True, C := C, bound := fun _ => (1.001 / 16368, 1.001 / 32736), bound' := fun _ => (1.001 / 16368, 1.001 / 32736) }
/-- **The premises can be met on stock pieces,** for one signer set and for 2 of 3. These are no rows of the specification, and the bound need not be small at them. -/
def StockFits : Prop := ∀ m, 1 ≤ m → m ≤ 256 → Levers.Fit (small m true (20 / 3)) smallChoice ∧ ∀ C, Fit (stock m C) smallChoice 2

/-- **The shares sum as they should.** The answering shares of a signer set have the same sum as the first parts of all rounded pieces. This sum is the key part s₁ if the
adversary deals its part of t as the image of the rounded shown pieces, which is not claimed. The rest of a holder is 1/h of the hidden piece, for h honest signers,
plus its rest on the shown key. -/
def Shares : Prop := ∀ (G : Sharing) (k : Key G) (S : Signers G), 1 ≤ G.ρ.T → ∑ i ∈ S.1, k.answering i S = ∑ U, (nearest (k.piece U)).1 ∧
  ∀ i ∉ G.C.1, k.rest i S = (1 / #S.honest : ℝ) • real (k.piece G.C) + k.shown.rest i S

/-! ## An honest run, and a guess -/
/-- The session of the signer at the place n, in the state s of the holders or in the state s' of the corrupt signers. -/
def held (s s' : State G) (S : Signers G) (first : ℕ) (n : Fin G.ρ.T) : Option (Party G × Session G) :=
  (if S.at n ∈ G.C.1 then s' else s).sessions[number S first n]?
/-- The response with no mask, y + c' s modulo 2^20, of a session whose attempt j is flagged. -/
def clear (key : Key G) (j : Fin G.ρ.K) : Party G × Session G → Option Masked
  | (i, .flagged u ready) => (ready j).map fun r p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering i u.S)) p)
  | _ => none
/-- The verifier with at most ω hints accepts a signature on msg at a released input. Only msg was approved, and each honest signer gave one response. -/
def Signed (ω : ℕ) (S : Signers G) (msg : Bytes) : View G Forgery → Code D Prop := Verified D fun v input =>
  weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ (msg ∈ v.state.approved ∧ ∀ m ∈ v.state.approved, m = msg) ∧ Released v.state.flags input ∧
    ∀ i ∈ S.honest, (v.state.books i).res = 1
/-- **All reach one pick, tags pass and masks cancel,** for each signer set and each file. No two signers flag an attempt on different views, sets, inputs,
vectors c' or values c~. Once all have passed Reveal, no Sign fails. The responses sum to the sum of the responses with no mask. Each result is nothing or a signature at
a released input, so the honest run wins neither way. -/
def Agrees : Prop := ∀ G : Sharing, 1 ≤ G.ρ.T → ∀ (D : Draws G) ω gid F (S : Signers G) msg chosen,
  odds D (answer D) (run D gid F S fun P => (gather D P msg chosen).run) (fun v => pure (∃ n n' i i' u u' ready ready' j, ∃ r ∈ ready j, ∃ r' ∈ ready' j,
    held v.state v.out.2 S 0 n = some (i, .flagged u ready) ∧ held v.state v.out.2 S 0 n' = some (i', .flagged u' ready') ∧
    (u.vw, r.1.I, r.1.input, r.1.c, r.2) ≠ (u'.vw, r'.1.I, r'.1.input, r'.1.c, r'.2))) = 0 ∧
  odds D (answer D) (run D gid F S fun P => (do signs D P (← reveals D P msg) : OptionT (Crew D) _).run)
    (fun v => pure (∃ x ∈ v.out.1, ∃ n, x n = none)) = 0 ∧
  odds D (answer D) (run D gid F S fun P => (gather D P msg chosen).run) (fun v => pure (∃ x ∈ v.out.1, ¬ ∃ y : Fin G.ρ.T → Masked,
    (∀ n, (held v.state v.out.2 S 0 n).bind (clear v.key x.2.1) = some (y n)) ∧ ∑ n, x.2.2 n = ∑ n, y n)) = 0 ∧
  odds D (answer D) (honest D ω gid F S msg) (fun v => do pure (v.out ≠ nothing ∧ ¬ (← Signed D ω S msg v))) = 0 ∧
  ∀ w, chance D w (honest D ω gid F S msg) = 0
/-- The signature with z = 0 and no hint, under the key t = 0. Its challenge input has w₁ = 0. -/
def blank (a : Rho × Mat) (msg : Bytes) : Lead D Forgery := do
  pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩)
/-- The caller guesses the hidden piece x, deals minus the image of its rounding, and signs under the key t = 0. -/
def guess (x : Pair) (msg : Bytes) : Adversary D := fun (a, _) => do
  discard (call (Move.deal (-image a.2 (nearest x)))); blank D a msg
/-- **A known hidden piece loses the game.** Both wins have at least the chance that the hidden piece is x and all checks pass. -/
def Wins : Prop := ∀ (G : Sharing) (D : Draws G) w x msg,
  (mean D.key fun k => mean D.checks fun s => ind (k.piece G.C = x ∧ k.Passes s)).toReal ≤ chance D w (guess D x msg) ∧
  (D.piece = pure (some x) → (∀ y s, G.check y s) → chance D w (guess D x msg) = 1)
/-- **A check that refuses all ends the game.** If some holder lies in some signer set and the check passes nothing, each adversary has the chance 0. -/
def Refused : Prop := ∀ (G : Sharing) (D : Draws G), (∃ i ∉ G.C.1, ∃ S : Signers G, i ∈ S.1) → (∀ x s, ¬ G.check x s) →
  ∀ w (𝒜 : Adversary D), chance D w 𝒜 = 0

/-! ## Rows 41 to 49 -/
/-- The row with programs that do nothing. It serves to read the values that do not depend on them. -/
def bare (r : Ints) : Row := r.row ⟨0, 0, fun _ => False, fun _ _ => False, fun _ _ => False⟩
/-- The widest sound tests beside any Off and any score: each test passes just what the premises allow. They are formulas on reals, and not the integer
tests of the specification. -/
def widest (r : Ints) (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
    (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin 256 → Challenge) → Fin 256 → ℕ) : Programs r where
  off := off
  rate := rate
  passes c := c + (bare r).fixed ∈ Ball ∧ Peak 490 c
  admits I c := (bare r).Admissible I c
  check x s := (bare r).excess x ≤ 0 ∧ ∀ z < r.counts.length, #{i | ∀ y ∈ s i,
    (bare r).Admissible y.1 y.2 ∧ (bare r).level z < nu (ρ := bare r) y.1 y.2 x} ≤ r.counts.getD z 0
/-- **The premises of Figures hold together at each row** and each corrupt set. The widest tests are sound, some samplers meet the premise on draws within
the allowance of Figures, and all holders pass their checks with positive chance. The caller that guesses the hidden piece 0 lies within the counts and
wins each way with positive chance. The path in the proof has the key 0, whose mass is tiny, so no rate of passing the checks follows. -/
def RowsLive : Prop := ∀ r ∈ rows, ∀ off rate C, let G := r.sharing (widest r off rate) C
  (widest r off rate).Sound ∧ (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧ ∃ D : Draws G, D.Near (r.choice (1 / 2 ^ 60) 0) ∧
    (0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)) ∧
    ∀ msg, Counted D (guess D 0 msg) 4 1 ∧ hashes G 4 1 ≤ 2 ^ 128 ∧ ∀ w, 0 < chance D w (guess D 0 msg)
/-- **The widest tests admit a pair.** At each row the challenge flat + c° is fit, and flat is admitted on the first m places of each scored row. -/
def RowsAdmit : Prop := ∀ r ∈ rows, ∀ off rate, let ρ := r.row (widest r off rate)
  ρ.Fits (flat + ρ.fixed) ∧ ∃ I : ρ.Places, (∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m) ∧ ρ.admits I flat
/-- **The honest run can sign at each row,** for each corrupt set, signer set and score, and each Off that is short on the file at the key 0 and β = 0 (Witness/Offset), with all checks passed. The path in the proof
has the matrix 0, which is not good, the key, the nonces and the masks 0 and a constant hash. There the premise on draws asks nothing of nonces and each
offset has the image 0, so no rate follows. -/
def RowsSign : Prop := ∀ r ∈ rows, ∀ off rate C F, (∀ e, size (off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Draws (r.sharing (widest r off rate) C), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ gid S msg,
    0 < odds D (answer D) (honest D 55 gid F S msg) fun v => (v.key.Passes v.checks ∧ ·) <$> Signed D 55 S msg v
end RimeCapped.Levers.Any.Wit
