import SetW.SpendRun
/-! Theorem E(a), both variants: the statements. Definitions used: System, Types, Circuits, Attack (wins, short, Block, Games,
GamesR, Finders), Layout, Energy, Extra, Chosen, ChosenR, Bud, Budget, eps, bits, gam, kap, LevPar.value. -/
open Finset hiding dens
open Classical
set_option exponentiation.threshold 300
set_option synthInstance.maxSize 1024
noncomputable section
namespace SetW.Results
open QuantumRewinding QueryEngine FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout LedgerJoin LedgerJoin.KeyRoute
variable [CmWidth] {Z : Side} {S0 : KeyCall (par Z)} {W X Y Pl Ty Bl Fo Lk Oth Ex : Type} {m N N' Γ : ℕ} [Fintype W] [Fintype X] [DecidableEq X]
  [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Ty] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [Fintype Ex]
  [Nonempty Ex] [DecidableEq (Point N 6 Y Fo Lk Oth)] {pl : X → Pl} [NeZero N] [NeZero N'] [Nonempty (Pair N)]
  {S : System Z S0 Ty Bl Fo Lk m} {C : ZidChain pl Y Bl N} {β β' : Bg} (A : Attack W Oth Ex S C Γ β β')
/-- The compiled seven-round proof meets every clause of the engine's model, with these errors and densities; the errors after W's grinding. -/
theorem wallet_proof_fits : ((S.ledger Ex).sys C A.out A.bd).data.Hyp 7 N 62 11 ∧
    (∀ ty, ∀ i ≤ 6, ((S.ledger Ex).A.iop ty).ε i ≤ eps i) ∧ (∀ i, dens (S.ledger Ex).A.ok i = 1 / 2 ^ S.T.grind i) ∧
    ∀ i ≤ 6, eps i / 2 ^ bits i ≤ 0.52 / 2 ^ 130 :=
  ⟨Compiled.hyp _, S.T.errors Ex, S.T.density Ex, fun i hi => by interval_cases i <;> norm_num [eps, bits]⟩
/-- A family may hold the two-input types at K = 256 and K = 1,022 and the largest type: 21, 45 and 270 blocks of rows, each with 64
polynomials and 4 points of the third domain, every cell in use, and cells where Layout places the key. -/
theorem types_of_every_age (Ms Dg Lk Wit : Type) [Nonempty Ms] [Nonempty Dg] [Nonempty Lk] [Nonempty Wit] :
    ∃ T : Types (Fin 3) FlatLedger.PaymentProof.GK Ms Dg Lk Wit, T.grind = bits ∧ ∀ ty, Fintype.card (T.R ty).Ic = 64 * ![21, 45, 270] ty ∧
      #((T.R ty).D 2) = 4 * ![21, 45, 270] ty + 1 ∧ (∀ a ∈ (T.R ty).par.cells, (T.R ty).lc a ≠ none) ∧ (T.mon ty).nw = ![3, 4, 5] ty ∧
      ∀ j u, ∃ a, (T.R ty).par7.loc (.inl (.inl a)) = some (T.key ty j, u, 0) :=
  Types.every_age Ms Dg Lk Wit
/-- Lemma S14.2: with the layout of Section S14, the compiled proof meets (SY°) in round 6. -/
alias symbol_round_six := Layout.sy
/-- The two choices of Section S13 exist for every number of turns of Amp. -/
alias choice_exists := chosen
alias choice_exists_read := chosenR
/-- The event. -/
theorem wins_iff (o : Output Z N 6 Bl Lk Y) : (S.ledger Ex).Wins o ↔ (∃ c ⊆ o.game.named, FlatLedger.Par.Sup ((S.ledger Ex).chain o) c) ∨
    FlatLedger.Par.Dbl ((S.ledger Ex).chain o) o.game.named ∨ FlatLedger.Par.Dev o.game.A o.game.lg ((S.ledger Ex).chain o) o.game.named := .rfl
/-- What Games assumes: gaps of collapsing games for H and for its first 472 bits, and the chance that a program outputs a collision of H. -/
theorem games_valid (c : S.Circuits) {j m' : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) {y x e cb : ℝ}
    {P : UP} {Q : EU} (par : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) :
    let I := Ledger.energy (fun _ : Unit => S.ledger Ex) C (fun _ => A.out) (fun _ => A.bd) (fun _ => A.f) eps (den S.T.grind) x e P Q ()
    let D := I.inst.dc (((S.ledger Ex).led C A.out A.bd (c.correct Ex)).seek hj hm)
    let d := I.inst.P.entryD (fun i => gam x Q.lam (eps (min i 6))) 7 N
    let h := I.inst.P.entryH (fun i => gam x Q.lam (eps (min i 6))) 7 N
    let fill := grid P.J 11 ((I.engK 7).gameV P ((I.engK 7).priorF D P Q N))
    let find := (I.engK 7).findF D P Q N
    d.Valid (fun s : Str m => res 512 (ex (res 472 (ex (Z.H s.1))))) ∧ h.Valid (fun s : Str m => Z.H s.1) ∧
    fill.Valid (fun s : Str m => Z.H s.1) ∧ (∀ z, find.wt z ≤ ‖z‖ ^ 2) ∧ ‖A.𝒯.comp.φ‖ ^ 2 = 1 ∧
    ∀ Cd Ch Cf Xc, A.Games c hj hm x e P Q Cd Ch Cf Xc ↔ |d.diff A.𝒯.comp.φ| ≤ Cd ∧ |h.diff A.𝒯.comp.φ| ≤ Ch ∧ |fill.diff 1| ≤ Cf ∧
      find.pr (fun s : Str m × Str m => s.1 ≠ s.2 ∧ Z.H s.1.1 = Z.H s.2.1) 1 ≤ Xc := by
  obtain ⟨a, b, f, g⟩ := Ledger.flat_programs (T := fun _ : Unit => S.ledger Ex) (C := C) (out := fun _ => A.out) (bd := fun _ => A.bd)
    (f := fun _ => A.f) (fun _ => c.correct Ex) (fun _ => S.T.errors Ex) hj hm (fun _ i _ => S.T.density Ex i) par ()
  refine ⟨a, b, f, g, A.𝒯.comp.φ_norm, fun _ _ _ _ => ⟨fun ⟨⟨p, q⟩, r, s⟩ => ?_, fun ⟨p, q, r, s⟩ => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [Fintype.sum_unique, one_mul] at p q r s; exact ⟨p, q, r, s⟩
  all_goals rw [Fintype.sum_unique, one_mul]; assumption
/-- The same for GamesR. Find succeeds when two paths collide, or two calls of the decoded witness and the label. -/
theorem games_valid_read (l : Layout S) {ψ : AddChar FlatLedger.PaymentProof.GB ℂ} (hψ : ψ ≠ 1) {y x e cb : ℝ} {P : UP} {Q : EU}
    (par : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) (read : Extra eps (den S.T.grind) 5 (2 ^ 16) N y x e P Q) :
    let I := A.energyR ψ x e P Q
    let M := A.engR l ψ x e P Q
    let d := I.inst.P.entryD (fun i => gam x Q.lam (eps (min i 6))) 7 N
    let h := I.inst.P.entryH (fun i => gam x Q.lam (eps (min i 6))) 7 N
    let fill := grid P.J 11 (M.gameV P (M.priorV P Q N))
    let find := M.findV P (M.priorV P Q N)
    d.Valid (fun s : Str m => res 512 (ex (res 472 (ex (Z.H s.1))))) ∧ h.Valid (fun s : Str m => Z.H s.1) ∧
    fill.Valid (fun s : Str m => Z.H s.1) ∧ (∀ z, find.wt z ≤ ‖z‖ ^ 2) ∧
    ∀ Cd Ch Cf Xc, A.GamesR l ψ x e P Q Cd Ch Cf Xc ↔ |d.diff A.𝒯.comp.φ| ≤ Cd ∧ |h.diff A.𝒯.comp.φ| ≤ Ch ∧ |fill.diff 1| ≤ Cf ∧
      find.pr (fun o => I.M.CoT o.1 o.2.1 o.2.2 ∨ I.M.CoB o.1 o.2.1 o.2.2) 1 ≤ Xc := by
  have o := Attack.okR (A := A) (l := l) hψ par read
  obtain ⟨a, b⟩ := (o.ok.programs par.cut (NeZero.pos N)).1
  obtain ⟨f, g⟩ := o.programs par.cut (NeZero.pos N)
  refine ⟨a, b, f, g, fun _ _ _ _ => ⟨fun ⟨⟨p, q⟩, r, s⟩ => ?_, fun ⟨p, q, r, s⟩ => ⟨⟨?_, ?_⟩, r, s⟩⟩⟩
  · rw [Fintype.sum_unique, one_mul] at p q; exact ⟨p, q, r, s⟩
  all_goals rw [Fintype.sum_unique, one_mul]; assumption
variable (circuits : S.Circuits) (budget : Compiled.Bud N A.f) {ϵ : ℝ} (block : A.Block N' ϵ) {j m' : ℕ} {v : LevPar}
  (finders : A.Finders N' j m' v) (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) {Cd Ch Cf Xc : ℝ}
include budget block finders
/-- Theorem E(a), searched variant. -/
theorem safety {x e cb : ℝ} {P : UP} {Q : EU} (par : Energy eps (den S.T.grind) 6 63488 62 N x e cb P Q)
    (games : A.Games circuits hj hm x e P Q Cd Ch Cf Xc) {b : ℝ} (hb : b = (4 * Q.m ^ 2 - 1) / (3 * N)) :
    A.wins N' ≤ kap β' Γ (Fintype.card Y) ϵ + A.short
      + 1.002 * (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y)) + N * ∑ i ∈ range 7, gam x Q.lam (eps i) * (Cd + i * Ch)) / Q.e
      + (1 + Q.e / Q.lam) * (1.63 * (P.J * (11 * Cf)) + 4 * Xc + Q.δ) / ((1 - Q.δ) * Q.c0 P 62 * (1 - (1 - b * (1 - 1.1 * b)) ^ Q.C))
      + v.value N N' := by
  have := Attack.bound budget block finders par games
  simp only [NumU.main, NumU.pk, NumU.a, Ledger.num, ← hb, sum_congr rfl fun i (h : i ∈ range (6 + 1)) =>
    congrArg (fun k => gam x Q.lam (eps k) * (Cd + i * Ch)) (min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 h)))] at this
  push_cast at this
  rw [add_zero] at this
  linarith
include circuits hj hm in
/-- Theorem E(a), read variant. -/
theorem safety_read (l : Layout S) {ψ : AddChar FlatLedger.PaymentProof.GB ℂ} (hψ : ψ ≠ 1) {y x e cb : ℝ} {P : UP} {Q : EU}
    (par : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) (read : Extra eps (den S.T.grind) 5 (2 ^ 16) N y x e P Q)
    (games : A.GamesR l ψ x e P Q Cd Ch Cf Xc) {b : ℝ} (hb : b = (4 * Q.m ^ 2 - 1) / (3 * y)) :
    A.wins N' ≤ kap β' Γ (Fintype.card Y) ϵ + A.short
      + 1.002 * (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y)) + N * ∑ i ∈ range 7, gam x Q.lam (eps i) * (Cd + i * Ch)) / Q.e
      + (1.63 * (P.J * (11 * Cf)) + Xc + Q.C * (b * y) * Q.δ) / (Q.c0 P 62 * (1 - (1 - b * (1 - 1.1 * b)) ^ Q.C)) / (1 - Q.δ)
      + v.value N N' := by
  have := Attack.bound_read circuits hj hm budget block finders hψ par read games
  simp only [NumU.main, NumU.ph, NumU.hash, NumU.a, Ledger.num, ← hb, zero_add, add_zero, sum_congr rfl fun i (h : i ∈ range (6 + 1)) =>
    congrArg (fun k => gam x Q.lam (eps k) * (Cd + i * Ch)) (min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 h)))] at this
  push_cast at this
  linarith
variable (hb : S.T.grind = bits) (hN : N = 2 ^ 38) (b : Budget β) (b' : Budget β') (hΓ : Γ ≤ 2 ^ 13) (hY : 2 ^ 256 ≤ Fintype.card Y) (hϵ : ϵ ≤ 1 / 2 ^ 134) {P : UP} {Q : EU}
include hb hN b b' hΓ hY hϵ
/-- At the choices of Section S13, for W's grinding bits, N = 2^38, 2^63 queries, names of 256 bits and a block proof with error 2^-134. -/
theorem safety_figure (h : Chosen 227023 P Q) (games : A.Games circuits hj hm (2 ^ 116) (0.934 / 2 ^ 130) P Q Cd Ch Cf Xc) :
    A.wins N' ≤ 0.36 + A.short + 2 ^ 38 * (23 * Cd + 95 * Ch) + 22500 * Cf + 335 * Xc + v.value N N' := by
  have e : (N : ℝ) = 2 ^ 38 := by rw [hN]; norm_num
  obtain ⟨d, c, f, x⟩ := games.nonneg
  obtain ⟨l0, l, r0, r, -⟩ := b.terms (Γ := 1) (by norm_num) hY
  have k := (b'.terms hΓ hY).2.2.2.2 ϵ block.ϵ0 hϵ
  have s := pow_le_pow_left₀ l0 l 2
  obtain ⟨n, n'⟩ := h.weights (y := N) (by rw [e]; norm_num) (by rw [e]; norm_num) N (B := 1.0274 * (β.Lam ^ 2 * (0.934 / 2 ^ 130) +
    6 * β.res 1 (Fintype.card Y))) (by positivity) d c f x
  have := (Attack.bound budget block finders (hb ▸ h.energy (by rw [e]; norm_num) le_rfl (by norm_num)) games).trans
    (add_le_add le_rfl (add_le_add (add_le_add n n') le_rfl))
  rw [e] at this
  norm_num at s r this ⊢
  linarith
include circuits hj hm in
theorem safety_read_figure (l : Layout S) {ψ : AddChar FlatLedger.PaymentProof.GB ℂ} (hψ : ψ ≠ 1) (h : ChosenR 358955 P Q)
    (games : A.GamesR l ψ (2 ^ 117) (0.8 / 2 ^ 130) P Q Cd Ch Cf Xc) :
    A.wins N' ≤ 0.3 + A.short + 2 ^ 38 * (26 * Cd + 113 * Ch) + 14300 * Cf + 53 * Xc + v.value N N' := by
  have e : (N : ℝ) = 2 ^ 38 := by rw [hN]; norm_num
  obtain ⟨l0, a, r0, r, -⟩ := b.terms (Γ := 1) (by norm_num) hY
  have k := (b'.terms hΓ hY).2.2.2.2 ϵ block.ϵ0 hϵ
  have s := pow_le_pow_left₀ l0 a 2
  obtain ⟨n, n'⟩ := h.weights (y := 2 ^ 38 * 2.5) (by norm_num) (by norm_num) (by norm_num) N (B := 1.0274 * (β.Lam ^ 2 * (0.8 / 2 ^ 130) +
    8 * β.res 1 (Fintype.card Y))) (by positivity) ((abs_nonneg _).trans games.entry.d) ((abs_nonneg _).trans games.entry.h)
    ((abs_nonneg _).trans games.fill) ((Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity).trans games.find)
  have := (Attack.bound_read circuits hj hm budget block finders hψ (hb ▸ h.energy (by norm_num))
    (hb ▸ h.extra (by rw [e])) games).trans (add_le_add le_rfl (add_le_add (add_le_add n n') le_rfl))
  rw [e] at this
  norm_num at s r this ⊢
  linarith
end SetW.Results
namespace SetW.Results
open QueryEngine LedgerJoin SetW.Spend
/-- On a toy ledger all hypotheses of safety hold, for any program with one query to each oracle a step, followed by the prover. -/
alias toy_bound := Spend.bound
/-- The same for the read variant, and for Theorem A2 by Theorem D. -/
alias toy_bound_read := Spend.bound_read
alias toy_bound_nested := Spend.bound_nested
/-- The same with a block proof that has one round and error 2^-256. -/
alias toy_block := Spend.sealed_ok
alias toy_bound_block := Spend.bound_sealed
/-- The run also meets the hypotheses of the two figures, at N = 2^38 and with 2^63 queries. -/
alias toy_at_size := Spend.at_size
/-- The approved deposit and spend are accepted whenever the grinding bits are zero. -/
alias toy_honest := Spend.honest
/-- A spend that overpays its fee is accepted with positive chance. -/
alias toy_wins := Spend.wins
/-- If the circuits do not test the statement, that spend is accepted whenever the grinding bits are zero, and gives Sup and Dev. -/
alias toy_broken := Spend.broken
/-- With no grinding bits: the approved run is always accepted, the bound is still small, and it fails without correct circuits. -/
alias toy_sure := Spend.sure
alias toy_bound_plain := Spend.bound_plain
alias circuits_needed := Spend.needed
/-- Rows of W's shape that hold a given key in the layout of Section S14 and test one bit of the statement. -/
theorem key_rows {Inst : Type} (ok : Inst → Prop) (ky : Fin 16 × Fin 16 → FlatLedger.PaymentProof.F2) (x : Inst) :
    (∀ y, (rows ok ky).par7.Rel x y → ok x ∧ ∀ c, y (cel c) 16 = ky c) ∧ (ok x → (rows ok ky).par7.Rel x (wt ok ky)) :=
  ⟨fun _ => rows_sound ok ky, rows_met ok ky⟩
attribute [local instance 2000] bytes60
local instance strict : Mode := ⟨False⟩
local instance : Fact (¬ Mode.lax) := ⟨id⟩
local instance : Grind := ⟨bits, fun i => by unfold bits; split_ifs <;> omega⟩
/-- The toy's circuits are correct, and are met by the prover's rows. -/
theorem toy_circuits (Lk : Type) [Fintype Lk] [Nonempty Lk] : (S Lk).Circuits ∧
    ∀ b, ((S Lk).T.R b).par7.Rel (KeyRoute.pub (LB false b True)) (wt _ _) := ⟨circuits Lk, fun b => rows_met _ _ (.inr (pays b))⟩
open FlatLedger.Gate.OneCallLayout FlatLedger.SpendWidths in
/-- The toy's commitments are the first 480 bits of the hash, and each of its transactions has two. -/
theorem toy_width (Lk : Type) [Fintype Lk] [Nonempty Lk] : (∀ x, P.cut x = res 480 (ex x)) ∧
    ∀ fo, (((S Lk).form fo).cms : List (Bv 480)).length = 2 :=
  ⟨fun _ => rfl, fun fo => congrArg List.length (cms fo.isNone)⟩
open FlatLedger.Gate.OneCallLayout in
local instance ord {n : ℕ} : LinearOrder (Fin n × Bv 256 × Option Bool) := linearOrderOfSTO WellOrderingRel
open FlatLedger.Gate.OneCallLayout in
/-- Digests of 256 bits, links of 8, no program before, bit 0 of the history digest picks the spend. -/
theorem toy_closed : let A := attack (N := 0) (Lk := Bv 8) (fun (_ : Unit) (y : Bv 256) => y 0 == 1) 0 (idle (0, 0, none))
    0 < A.wins 4 ∧ A.wins 4 ≤ 1 / 2 ^ 72 :=
  ⟨wins _ _ _ (y := 1) fun _ => rfl, (bound _ _ _ rfl fun _ _ => Nat.zero_le _).trans (by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num [idle])⟩
open FlatLedger.Gate.OneCallLayout KeyRoute in
/-- Both figures applied, at N = 2^38, after any program with 2^63 steps. -/
theorem toy_figure {N : ℕ} (hN : N + 4 = 2 ^ 38) {W : Type} [Fintype W] (bit : W → Bv 256 → Bool)
    (𝒯 : Two W (Fin (N + 4) × Bv 256 × Option Bool) (Bv 256) (Point (N + 4) 6 (Bv 256) (Option Bool) (Bv 8) Unit) (Cell (Bv 8)))
    (hq : 𝒯.q ≤ 2 ^ 63) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) : (attack bit 0 𝒯).wins 4 ≤ 0.36 ∧ (attack bit 0 𝒯).wins 4 ≤ 0.3 := by
  obtain ⟨a, b, c, d, e, f⟩ := Spend.at_size bit 0 𝒯 rfl hN hq h1
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  obtain ⟨ψ, -, hψ⟩ := QuantumRewinding.trace_char FlatLedger.PaymentProof.GB
  obtain ⟨P, Q, h⟩ := chosen (m := 227023) (by norm_num)
  obtain ⟨P', Q', h'⟩ := chosenR (m := 358955) (by norm_num)
  have y : 2 ^ 256 ≤ Fintype.card (Bv 256) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have s : (attack bit 0 𝒯).short = 0 := by
    have := no_short bit 0 𝒯
    rwa [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  have p := safety_figure _ (circuits _) a c (d _ m') tq_ex hm rfl hN b b (Nat.zero_le _) y (by norm_num) h (e _ _ _ _ _ _ h)
  have q := safety_read_figure _ (circuits _) a c (d _ m') tq_ex hm rfl hN b b (Nat.zero_le _) y (by norm_num) _ hψ h' (f _ hψ _ _ h')
  simp only [s, LevPar.value, Lv, zero_div, min_self, mul_zero, add_zero] at p q
  exact ⟨p, q⟩
/-- A program of q steps on two bits that starts in superposition. Each step swaps the bits, asks each oracle at the cell named by the
first bit, and adds one bit of each answer to the second. -/
def probe {X Y Pt Val : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Val] [Nonempty Val] (q : ℕ) (x : Bool → X) (z : Bool → Pt)
    (f : Y → Bool) (g : Val → Bool) : Two (Bool × Bool) X Y Pt Val where
  q := q
  v _ := pm Prod.swap
  asks _ w := {z w.1}
  o _ := qm (fun w => z w.1) fun v => pm fun w => (w.1, xor w.2 (g v))
  loc _ g' c y w w' h := qm_loc _ _ g' c y w w' h
  nad _ w := x w.1
  n _ y := pm fun w => (w.1, xor w.2 (y.elim false f))
  uv _ := pm_uni Prod.swap_injective
  uo _ g' := qm_uni (fun w : Bool × Bool => z w.1) (σ := fun v w => (w.1, xor w.2 (g v)))
    (fun v w w' e => by simpa [Prod.ext_iff] using e) (fun _ _ => rfl) g'
  un _ D := qm_uni (fun w : Bool × Bool => x w.1) (σ := fun y w => (w.1, xor w.2 (Option.elim y false f)))
    (fun v w w' e => by simpa [Prod.ext_iff] using e) (fun _ _ => rfl) D
  i w := if w.1 then 0 else if w.2 then 3 / 5 else 4 / 5
  unit := by simp [Fintype.sum_prod_type]; norm_num
open FlatLedger.Gate.OneCallLayout KeyRoute in
/-- The probe on two names and two points of the toy ledger. -/
abbrev probeW [Mode] [Grind] (N q : ℕ) : Two (Bool × Bool) (Fin (N + 4) × Bv 256 × Option Bool) (Bv 256)
    (Point (N + 4) 6 (Bv 256) (Option Bool) (Bv 8) Unit) (Cell (Bv 8)) :=
  probe q (fun b => (0, bif b then 1 else 0, none)) (fun b => .inl ((0, 0, none), 0, 0, bif b then 1 else 0)) (· 0 == 1) (·.2.2.1 0)
open QuantumRewinding FlatLedger.Gate.OneCallLayout KeyRoute in
/-- All hypotheses of safety, safety_read and the two figures hold together, at N = 2^38 after 2^63 steps of the probe and with the toy
block proof of error 2^-256. The hash terms are 0, so the bounds are 0.36 and 0.3, and the run wins with positive chance. -/
theorem toy_figure_closed :
    let β := Script.β 6 (2 ^ 63) (2 ^ 38 - 4)
    let A : Attack _ Unit Unit (S (Bv 8)) _ 0 β β :=
      sealed (fun (w : Bool × Bool) (y : Bv 256) => y 0 == 1 || w.2) 0 (probeW (2 ^ 38 - 4) (2 ^ 63))
    let N := 2 ^ 38 - 4 + 4
    ∃ (j m' : ℕ) (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) (v : LevPar)
      (ψ : AddChar FlatLedger.PaymentProof.GB ℂ) (P P' : UP) (Q Q' : EU),
      (S (Bv 8)).Circuits ∧ (S (Bv 8)).T.grind = bits ∧ N = 2 ^ 38 ∧ Budget β ∧ β.d * β.g = 2 ^ 63 ∧ 2 ^ 256 ≤ Fintype.card (Bv 256) ∧
      Compiled.Bud N A.f ∧ A.Block 4 (1 / 2 ^ 256) ∧ A.Finders 4 j m' v ∧ v.value N 4 = 0 ∧ A.short = 0 ∧
      Chosen 227023 P Q ∧ Energy eps (den bits) 6 63488 62 N (2 ^ 116) (0.934 / 2 ^ 130) 6 P Q ∧
      A.Games (circuits _) hj hm (2 ^ 116) (0.934 / 2 ^ 130) P Q 0 0 0 0 ∧
      ψ ≠ 1 ∧ ChosenR 358955 P' Q' ∧ Energy eps (den bits) 6 63488 62 (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) 8 P' Q' ∧
      Extra eps (den bits) 5 (2 ^ 16) N (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) P' Q' ∧
      A.GamesR (layout _) ψ (2 ^ 117) (0.8 / 2 ^ 130) P' Q' 0 0 0 0 ∧ 0 < A.wins 4 ∧ A.wins 4 ≤ 0.3 := by
  intro β A N
  have hN : N = 2 ^ 38 := by norm_num [N]
  have h1 : ∀ t w, ((probeW (2 ^ 38 - 4) (2 ^ 63)).asks t w).card ≤ 1 := fun _ _ => (card_singleton _).le
  obtain ⟨a, s, d, e, f, w⟩ := sealed_at_size (fun (w : Bool × Bool) (y : Bv 256) => y 0 == 1 || w.2) 0 _ rfl hN le_rfl h1
  have b := budget (q := 2 ^ 63) le_rfl hN
  have c := sealed_ok (fun (w : Bool × Bool) (y : Bv 256) => y 0 == 1 || w.2) 0 _ h1
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  obtain ⟨ψ, -, hψ⟩ := trace_char FlatLedger.PaymentProof.GB
  obtain ⟨P, Q, h⟩ := chosen (m := 227023) (by norm_num)
  obtain ⟨P', Q', h'⟩ := chosenR (m := 358955) (by norm_num)
  have y : 2 ^ 256 ≤ Fintype.card (Bv 256) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have q := safety_read_figure _ (circuits _) a c (d _ m') tq_ex hm rfl hN b b (Nat.zero_le _) y (by norm_num) _ hψ h' (f _ hψ _ _ h')
  simp only [s, LevPar.value, Lv, zero_div, min_self, mul_zero, add_zero] at q
  exact ⟨_, m', tq_ex, hm, _, ψ, P, P', Q, Q', circuits _, rfl, hN, b, by norm_num [β, Script.β], y, a, c, d _ _,
    by simp [LevPar.value, Lv], s, h, h.energy (by rw [hN]; norm_num) le_rfl (by norm_num), e _ _ _ _ _ _ h, hψ, h',
    h'.energy (by norm_num), h'.extra (by rw [hN]; norm_num), f _ hψ _ _ h', w 1 fun _ => rfl, q⟩
section
local instance loose : Mode := ⟨True⟩
local instance bare : Grind := ⟨0, fun _ => Nat.zero_le _⟩
open QuantumRewinding FlatLedger.Gate.OneCallLayout KeyRoute in
/-- With circuits that do not test the statement and no grinding, after one step of the probe: the other hypotheses of the read variant
hold, the attacker always wins, and the circuits are not correct. -/
theorem circuits_needed_closed :
    let A := attack (fun _ (_ : Bv 256) => true) 0 (probeW 0 1)
    ∃ (j m' : ℕ) (v : LevPar) (ψ : AddChar FlatLedger.PaymentProof.GB ℂ) (P : UP) (Q : EU),
      tq (Bv 256) j ^ 2 ≤ 1 ∧ (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2 ∧ ψ ≠ 1 ∧ ChosenR 2 P Q ∧
      Compiled.Bud 4 A.f ∧ A.Block 4 0 ∧ A.Finders 4 j m' v ∧ v.value 4 4 = 0 ∧ A.short = 0 ∧
      Energy eps (den 0) 6 63488 62 20 (2 ^ 117) (0.8 / 2 ^ 110) 8 P Q ∧ Extra eps (den 0) 5 (2 ^ 16) 4 20 (2 ^ 117) (0.8 / 2 ^ 110) P Q ∧
      A.GamesR (layout _) ψ (2 ^ 117) (0.8 / 2 ^ 110) P Q 0 0 0 0 ∧ A.wins 4 = 1 ∧ ¬ (S (Bv 8)).Circuits := by
  intro A
  obtain ⟨m', hm⟩ := exists_nat_ge (Fintype.card (Bv 256) : ℝ)
  obtain ⟨ψ, -, hψ⟩ := trace_char FlatLedger.PaymentProof.GB
  obtain ⟨P, Q, h⟩ := chosenR two_pos
  obtain ⟨a, b, c, d, e, f, g, k⟩ := circuits_needed (0 : Bv 256) (probeW 0 1) trivial rfl (fun _ _ => (card_singleton _).le) h hψ
    ⌈Real.pi / 4 * √(Fintype.card (Bv 256))⌉₊ m'
  refine ⟨_, m', _, ψ, P, Q, tq_ex, hm.trans (by exact_mod_cast (by nlinarith : m' ≤ 2 * m' ^ 2)), hψ, h, a, b, c, by simp [LevPar.value, Lv], d, e, f, g, k, fun r => ?_⟩
  have p := r (LB true false True) _ ⟨⟨_, (clean' true).1.valid.each _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
    by simp [LB, Ledger.lab, FlatLedger.Par.stmt]⟩ (rows_met _ _ (.inl trivial))
  exact absurd p.1.fee (by decide : ¬ 13 ≤ 1)
end
end SetW.Results
#print axioms SetW.Results.toy_figure
#print axioms SetW.Results.toy_width
#print axioms SetW.Results.toy_sure
#print axioms SetW.Results.toy_bound_plain
#print axioms SetW.Results.circuits_needed
#print axioms SetW.Results.wins_iff
#print axioms SetW.Results.games_valid
#print axioms SetW.Results.games_valid_read
#print axioms SetW.Results.choice_exists_read
#print axioms SetW.Results.toy_bound_block
#print axioms SetW.Results.toy_at_size
#print axioms SetW.Results.toy_broken
#print axioms SetW.Results.key_rows
#print axioms SetW.Results.toy_closed
#print axioms SetW.Results.toy_bound_nested
#print axioms SetW.Results.wallet_proof_fits
#print axioms SetW.Results.types_of_every_age
#print axioms SetW.Results.safety
#print axioms SetW.Results.symbol_round_six
#print axioms SetW.Results.choice_exists
#print axioms SetW.Results.safety_read
#print axioms SetW.Results.safety_read_figure
#print axioms SetW.Results.toy_bound_read
#print axioms SetW.Results.safety_figure
#print axioms SetW.Results.toy_bound
#print axioms SetW.Results.toy_honest
#print axioms SetW.Results.toy_wins
#print axioms SetW.Results.toy_circuits
#print axioms SetW.Results.toy_figure_closed
#print axioms SetW.Results.circuits_needed_closed
