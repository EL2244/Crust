import InstanceStatements
import DefinitionStatements
import ClockJoinStatements
/-! Closed toy instances for inverses in a field of 2^128 elements: the forwarding chain with its provers, and Ligero leaves.
Also parameters of Test. -/
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults
open Classical
set_option synthInstance.maxSize 2048

abbrev K128 := GaloisField 2 128
instance : Fintype K128 := Fintype.ofFinite _
instance : Inhabited K128 := ⟨0⟩
theorem card_K128 : Fintype.card K128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)

section chain
open Fwd
/-- Of 128 columns the first 63 are free and the others hold an inverse of x; so x has a witness iff x ≠ 0. -/
def invOk (x : K128) (p : Fin (127 + 1)) (v : K128) : Prop := (p : ℕ) < 63 ∨ x * v = 1
abbrev invRules (d : ℕ) := flat 127 d invOk True
abbrev invInput (d : ℕ) (x : K128) := flatInput (k := 127) 127 d x fun _ => x⁻¹
/-- The chain of depth d with 127 openings, reading the path of the prover for x whose columns are all x⁻¹. -/
abbrev invData (d : ℕ) (x : K128) : Data := (invRules d).honest (invInput d x) fun _ => True
abbrev invTree (d : ℕ) (x : K128) : Tree (invData d x) := (invRules d).tree _ _
abbrev invProver (d : ℕ) (x : K128) : (invData d x).Adv := (invRules d).prover _ _
theorem four_le : 4 ≤ Fintype.card K128 := by rw [card_K128]; norm_num
theorem invData_hyp (d : ℕ) (x : K128) : (invData d x).Hyp := (Rules.hyp (F := invRules d) four_le trivial _).data
theorem invTree_hyp (d : ℕ) (x : K128) : (invTree d x).Hyp := (Rules.hyp (F := invRules d) four_le trivial _).tree
theorem inv_noColl (d : ℕ) (x : K128) : (invData d x).NoColl (invTree d x) := (flat_instance 127 d invOk _ _ True).1
theorem inv_accept (d : ℕ) : (invData d 1).accept (invProver d 1) = 1 :=
  (chain_complete (invRules d) _ (flat_opens 127 d invOk True fun _ => .inr (by simp))).2.1
theorem inv_error {d q qc : ℕ} (hd : d ≤ 64) (hq : q ≤ 65) (hc : qc ≤ 65) {a n c : ℝ} (ha : a ≤ 1.07) (hn : n ≤ 2 ^ 13)
    (c2 : c ≤ 2) : a * chainLam (flatShape K128 K128 127 127 d) q qc ^ 2 * chainEps (flatShape K128 K128 127 127 d)
      + 1 / 2 ^ 112 + n / (Fintype.card K128 - c) ≤ 1 / 2 ^ 110 := by
  have d' : (d : ℝ) ≤ 64 := by exact_mod_cast hd
  have q' : (q : ℝ) ≤ 65 := by exact_mod_cast hq
  have c' : (qc : ℝ) ≤ 65 := by exact_mod_cast hc
  have r : √((qc : ℝ) + 2 * (d + 1)) ≤ 14 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have l : (2 * q + √((qc : ℝ) + 2 * (d + 1))) ^ 2 ≤ 144 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have m := mul_le_mul ha l (by positivity) (by norm_num)
  have e : n / ((2 : ℝ) ^ 128 - c) ≤ 2 ^ 13 / 2 ^ 127 :=
    div_le_div₀ (by norm_num) hn (by norm_num) (by norm_num; linarith)
  simp only [chainLam, chainEps, card_K128]
  norm_num at m e ⊢
  linarith

/-- The right side of main_extraction_bound for a given Λ, when all hash advantages are 0. -/
def errorAt {M : Data} (Λ : ℝ) (P : Par M) (Φ : FP M) (t : Tree M) : ℝ := 1.03 * Λ ^ 2 * (P.εh + 2 * P.τ0) + Φ.ζ
  + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ') + (M.d + 1) * Hash Φ.Jmax M.r t.lb (3 + M.r * (1 + P.εh / P.τ0)) 0 0 0 0 0
theorem inv_par (d : Fin 65) {q qc : ℕ} (hq : q ≤ 65) (hc : qc ≤ 65) : let M := invData d 1; let 𝒜 := invProver d 1
    ∃ (hr : 0 < M.rb) (P : Par M) (Φ : FP M), (P.on 𝒜 hr).Hyp ∧ (P.on 𝒜 hr).Sites ∧ Φ.Hyp P.ν ∧
      errorAt (2 * q + √(qc + M.rb)) P Φ (invTree d 1) ≤ 1 / 2 ^ 110 := by
  intro M 𝒜
  have hr := (invData_hyp d 1).rb_pos (default : Rec (flatShape K128 K128 127 127 d) (flatShape K128 K128 127 127 d).Code).1
  obtain ⟨P, Φ, hP, st, hΦ, -, -, -, k⟩ := par_rounded (invData_hyp d 1) 𝒜 hr (B := Lam q (qc + M.rb) ^ 2)
    (pow_pos (Lam_pos q (by positivity)) 2) (δ := 1 / 2 ^ 112) (by norm_num) (by norm_num)
    (εh := chainEps (flatShape K128 K128 127 127 d)) (le_max_of_le_left (by positivity))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos) ((invRules d).eps_le _ _)
    (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1)
    (fun _ => card_le_univ _) le_rfl
  have d' : ((d : ℕ) : ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_lt_succ d.2
  refine ⟨hr, P, Φ, hP, st, hΦ, ?_⟩
  simp only [errorAt, Hash, mul_zero, add_zero]
  refine k.trans ?_
  rw [lam_eq]
  exact inv_error (n := 2 * (d : ℕ)) (Nat.le_of_lt_succ d.2) hq hc (by norm_num) (by linarith) le_rfl

/-- All hypotheses of main_extraction_bound hold at every depth d ≤ 64 for a prover that is always accepted (at d = 0, those of
depth_zero_bound_form).  The bound is at most 2^(−110), so the extractor returns a witness with probability at least
1 − 2^(−110). -/
theorem inv_extraction (d : Fin 65) : let M := invData d 1; let 𝒜 := invProver d 1
    M.d = d ∧ 𝒜.q = d + 1 ∧ M.accept 𝒜 = 1 ∧
    ∃ (h : M.Hyp) (hr : 0 < M.rb) (P : Par M) (hP : (P.on 𝒜 hr).Hyp) (Φ : FP M), (P.on 𝒜 hr).Sites ∧ Φ.Hyp P.ν ∧
      (invTree d 1).Hyp ∧ Par.AdvFinal hP h Φ (invTree d 1) 𝒜.φ 0 0 0 0 0 ∧
      errorAt (2 * 𝒜.q + √M.rb) P Φ (invTree d 1) ≤ 1 / 2 ^ 110 ∧
      1 - 1 / 2 ^ 110 ≤ (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) 𝒜.φ := by
  intro M 𝒜
  obtain ⟨hr, P, Φ, hP, s, hΦ, k⟩ := inv_par d (q := 𝒜.q) (qc := 0) d.2 (by norm_num)
  rw [Nat.cast_zero, zero_add] at k
  have h := invData_hyp d 1; have ht := invTree_hyp d 1; have nc := inv_noColl d 1
  have a := Par.advFinal_seen h ht nc.dg nc.tr nc.nm 𝒜.φ hP hΦ
  have e := (main_extraction_bound h 𝒜 hr hP s hΦ ht a).trans k
  rw [failure, show ‖_‖ ^ 2 = 1 from inv_accept d] at e
  exact ⟨rfl, rfl, inv_accept d, h, hr, P, hP, Φ, s, hΦ, ht, a, k, by linarith⟩
/-- The same for classical_main_extraction: all d + 1 queries of the prover are flagged. -/
theorem inv_classical (d : Fin 65) : let M := invData d 1; let 𝒜 := invProver d 1
    ∃ (L : Flags 𝒜 0 (d + 1)) (h : M.Hyp) (hr : 0 < M.rb) (P : Par M) (hP : (P.onF L hr).Hyp) (Φ : FP M),
      (P.onF L hr).Sites ∧ Φ.Hyp P.ν ∧ (invTree d 1).Hyp ∧ Par.AdvFinal hP h Φ (invTree d 1) 𝒜.φ 0 0 0 0 0 ∧
      errorAt (2 * (0 : ℕ) + √((d + 1 : ℕ) + M.rb)) P Φ (invTree d 1) ≤ 1 / 2 ^ 110 ∧
      1 - 1 / 2 ^ 110 ≤ (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) 𝒜.φ := by
  intro M 𝒜
  obtain ⟨hr, P, Φ, hP, s, hΦ, k⟩ := inv_par d (q := 0) (qc := d + 1) (by norm_num) d.2
  have h := invData_hyp d 1; have ht := invTree_hyp d 1; have nc := inv_noColl d 1
  have L : Flags 𝒜 0 (d + 1) := (invRules d).proverFlags _ _
  have hP' : (P.onF L hr).Hyp := hP.onF L hr
  have a := Par.advFinal_seen h ht nc.dg nc.tr nc.nm 𝒜.φ hP' hΦ
  have e := (classical_main_extraction h L hr hP' ⟨s.1, s.2⟩ hΦ ht a).trans k
  rw [failure, show ‖_‖ ^ 2 = 1 from inv_accept d] at e
  exact ⟨L, h, hr, P, hP', Φ, ⟨s.1, s.2⟩, hΦ, ht, a, k, by linarith⟩
/-- The same for clock_error_bound, at depth 64. -/
theorem inv_clock : let M := invData 64 1; let 𝒜 := invProver 64 1
    ∃ (h : M.Hyp) (P : CPar M 𝒜) (b : P.Hyp) (Φ : FP M), Φ.Hyp P.apar.ν ∧ Φ.ζ = P.δ / 4 ∧ Φ.ζ' = P.δ / 4 / M.d ∧
      (invTree 64 1).Hyp ∧ APar.AdvFinal (b.apar h) h Φ (invTree 64 1) 𝒜.φ 0 0 0 0 0 ∧
      1.07 * (2 * 𝒜.q + √M.rb) ^ 2 * P.εh + P.δ + 5 * M.d / (Fintype.card M.K - 1) ≤ 1 / 2 ^ 110 ∧
      1 - 1 / 2 ^ 110 ≤ (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) 𝒜.φ := by
  intro M 𝒜
  have h := invData_hyp 64 1; have ht := invTree_hyp 64 1; have nc := inv_noColl 64 1
  have rb : M.rb = 2 * ((64 : ℕ) + 1) := (invRules 64).rb_eq _ _
  have hr : 0 < M.rb := by rw [rb]; norm_num
  have q1 : 1 ≤ 𝒜.q := show 1 ≤ 65 by norm_num
  obtain ⟨v, v1, v2, v3⟩ := segments q1 (n := ⌈2 * √𝒜.q + √M.rb⌉₊)
    (Nat.one_le_ceil_iff.2 (by have := Real.sqrt_pos.2 hr; positivity))
  have c : ∀ (X : Type) [Fintype X] [Nonempty X], (1 : ℝ) ≤ Fintype.card X := fun X _ _ => by
    exact_mod_cast Fintype.card_pos
  obtain ⟨ψ, μT, μR, nT, nR, n', m, k', b⟩ := CPar.Base.ex h (P := ⟨hr, 1, 1 / 2 ^ 112, chainEps (flatShape K128 K128 127 127 64), 1,
    max (𝒜.q + 8 * 1 * M.rb) (1250 * M.d ^ 2 * 1 / (1 / 2 ^ 112)), _, v, fun _ => Fintype.card M.Slot,
    fun _ => Fintype.card (M.Slot × M.Idx × M.Slot), 0, 0, 0, 0, 0, 0, 0⟩) ⟨show 1 ≤ 64 by norm_num, q1, by norm_num, by norm_num,
      Nat.le_ceil _, v1, v2, v3, by rw [rb]; norm_num, le_rfl, fun z => by simp [show dens M.ok z = 1 from (invRules 64).dens_one _ _ z], le_max_left _ _,
      le_max_right _ _, fun _ => c _, fun _ => c _, fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1,
      fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1, le_max_of_le_left (by positivity), (invRules 64).eps_le _ _⟩
  have k := b.apar h
  obtain ⟨J, n, C, hΦ⟩ := fp_ex h (show 0 ≤ APar.ν _ by
      have := k.α_pos; rw [APar.ν]; split_ifs <;> exact add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) this))
    (ζ := 1 / 2 ^ 112 / 4) (ζ' := 1 / 2 ^ 112 / 4 / (64 : ℕ)) (by norm_num) (by norm_num) (by norm_num) (fun _ => card_le_univ _) le_rfl
  have a := APar.advFinal_seen h ht nc.dg nc.tr nc.nm 𝒜.φ k hΦ
  have e := clock_error_bound h b hΦ rfl rfl ht a
  have w := inv_error (d := 64) (q := 𝒜.q) (qc := 0) (a := 1.07) (n := 5 * (64 : ℕ)) (c := 1) le_rfl le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  rw [← lam_eq' (invRules 64) ((invRules 64).path (invInput 64 1)) fun _ => True] at w
  simp only [mul_zero, add_zero] at e
  have e := e.trans w
  rw [show ‖_‖ ^ 2 = 1 from inv_accept 64] at e
  exact ⟨h, _, b, _, hΦ, rfl, rfl, ht, a, w, by linarith⟩
/-- The statement 0 has no witness.  Its prover is accepted with probability between (63/128)^127 and 2^(−110). -/
theorem inv_sound : (∀ w, ¬ (invRules 64).Rel (0 : K128) w) ∧
    (63 / 128) ^ 127 ≤ (invData 64 0).accept (invProver 64 0) ∧ (invData 64 0).accept (invProver 64 0) ≤ 1 / 2 ^ 110 := by
  have c : (univ.filter fun p : Fin (127 + 1) => (p : ℕ) < 63).card = 63 := by rw [Fin.card_filter_val_lt]; rfl
  obtain ⟨no, k⟩ := flat_cheat 127 64 invOk 0 (fun _ => 0⁻¹) (univ.filter fun p : Fin (127 + 1) => (p : ℕ) < 63)
    (by rw [c]; norm_num) (fun p v o => mem_filter.2 ⟨mem_univ _, o.resolve_right (by simp)⟩) fun p o => .inl (mem_filter.1 o).2
  refine ⟨no, le_trans (by rw [c]; norm_num) k, (chain_sound (invRules 64) _ _ four_le trivial (inv_noColl 64 0)
    (invProver 64 0) (δ := 1 / 2 ^ 112) (by norm_num) (by norm_num) fun _ _ w _ e => Sum.inl.inj e ▸ no w).trans
    (inv_error le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl)⟩
end chain

/-- Parameters of Test: explicit ones for τ = 1/8, and some for τ = 2^(−128). -/
theorem testPar_eighth : TestPar (1 / 8) (1 / 2) 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have e : Real.exp 5 ≤ 3 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 5
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact e.trans (by norm_num)
theorem testPar_small : ∃ μ n, TestPar (1 / 2 ^ 128) μ n := (test_calls (by positivity)).imp fun _ h => h.imp fun _ h => h.1

section ligero
open Sig Polynomial
/-- Three rows of 256 entries: row 0 is the statement, row 2 is all ones, and row 0 times row 1 is row 2. -/
def invLin (j : Bool × Fin (255 + 1)) (i : Fin 3) (s : Fin (255 + 1)) : K128 :=
  if i = (if j.1 then 2 else 0) ∧ s = j.2 then 1 else 0
def invCst (x : Fin (255 + 1) → K128) (j : Bool × Fin (255 + 1)) : K128 := if j.1 then 1 else x j.2
theorem invLin_sum (W : Fin 3 → Fin (255 + 1) → K128) (j) : ∑ i, ∑ s, invLin j i s * W i s = W (if j.1 then 2 else 0) j.2 := by
  simp only [invLin, ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
theorem inv_rel {x : Fin (255 + 1) → K128} {W : Fin 3 → Fin (255 + 1) → K128}
    (lin : ∀ j, ∑ i, ∑ s, invLin j i s * W i s = invCst x j) (mul : ∀ (_ : Unit) s, W 0 s * W 1 s = W 2 s) (s) :
    x s * W 1 s = 1 := by
  have a := lin (false, s); have b := lin (true, s)
  rw [invLin_sum] at a b
  exact ((congrArg (· * W 1 s) a).symm.trans (mul () s)).trans b
variable (D : Type) [Fintype D] [Inhabited D]
abbrev invSig (A : Type) [Fintype A] : Sig :=
  (ligSig K128 (Fin (255 + 1) → K128) D A (Bool × Fin (255 + 1)) Unit 255 3 188).lig (Bool × Fin (255 + 1)) Unit (255 + 1) 3 188
/-- The register holds a path of depth 0: a record, a statement and a body. -/
abbrev LeafReg := (invSig D Unit).Rec × (Fin (255 + 1) → K128) × (invSig D Unit).Body
theorem rows_le : 8 * (255 + 1) ≤ Fintype.card K128 := by rw [card_K128]; norm_num
/-- The Ligero type with 2048 columns, of which 188 are opened. -/
abbrev invLeaf : LigT (invSig D (LeafReg D)) (Bool × Fin (255 + 1)) Unit (255 + 1) 3 188 :=
  ligLeaf 188 rows_le invLin invCst fun _ => (0, 1, 2)
variable {D} (hdg htr : (invSig D Unit).Str → D) (hnm : (invSig D Unit).Cont → D)
/-- A binary tree over the columns, for any hashes.  A witness lists the inverses of the entries of x in row 1. -/
abbrev invBase : RoundNodeSpec (invSig D (LeafReg D)) :=
  { rounds _ := 3, node _ := False, io _ := 1, b _ _ := 0, eps _ _ := 0, slots _ := univ, depth _ := 12, hdg := hdg, htr := htr,
    hnm := hnm, root _ m := m.elim (·.1) default,
    child _ p l m := m.elim (fun d => if (p : ℕ) / 2 ^ (12 - l) % 2 = 0 then d.1 else d.2) default,
    ports _ := (), y _ _ _ := 0, pos _ := ∅, Nat0 := default, Natc := default, Dn _ _ _ := True, B _ := ∅,
    Rel x _ W := ∀ s, x s * W 1 s = 1, Ext := default, valid _ _ _ := ∅, slice _ := nofun, Om _ := 0, dep _ := 0,
    rc a _ := a.1, sl _ _ := (), ct a _ := .inl a.2.1, ix _ _ := none, bd a := a.2.2, acc _ := True }
abbrev invSpec : RoundNodeSpec (invSig D (LeafReg D)) :=
  LigT.spec (fun _ => invLeaf D) (invBase hdg htr hnm) (fun _ _ R => R.elim invCst 0) 0
theorem invLeaf_ok : LigT.Ok (fun _ => invLeaf D) (invBase hdg htr hnm) (fun _ _ R => R.elim invCst 0) 0 :=
  ligero_leaf 188 rows_le invLin invCst _ _ (fun _ => id) (fun _ => by norm_num) (fun _ => rfl) fun _ _ => inv_rel
/-- The leaf meets Definition 1, (L) and (N), and has the three-round format. -/
theorem invLeaf_is : (invSpec hdg htr hnm).Hyp ∧ (invLeaf D).Is (invSpec hdg htr hnm) () :=
  (ligero_hypotheses (invLeaf_ok hdg htr hnm)).imp id (· ())

/-- The node of height h and index i over the columns f. -/
def treeNode (f : ℕ → Fin 3 → K128) : ℕ → ℕ → (invSig D Unit).Str
  | 0, i => .inr (.inl (f i))
  | h + 1, i => .inl (htr (treeNode f h (2 * i)), htr (treeNode f h (2 * i + 1)))
theorem ones_lin (j) :
    ∑ i : Fin 3, ∑ s : Fin (255 + 1), invLin j i s * (1 : Fin 3 → Fin (255 + 1) → K128) i s = invCst 1 j := by
  rw [invLin_sum, invCst]; split_ifs <;> rfl
/-- Under every oracle some path for the statement of all ones is accepted. -/
theorem invLeaf_accepts (G) : ∃ a : LeafReg D, a.2.1 = 1 ∧ (invSpec hdg htr hnm).acc (a, G) := by
  let f : ℕ → Fin 3 → K128 := fun i => ligCol (D := D) (A := LeafReg D) 188 rows_le invLin invCst
    (fun _ : Unit => (0, 1, 2)) 1 (Fin.ofNat _ i)
  let β : (invSig D (LeafReg D)).Body := (fun _ => .inl (htr (treeNode htr f 11 0), default), ⟨12, by norm_num⟩,
    fun p l => treeNode htr f (12 - l) (p / 2 ^ (12 - (l : ℕ))))
  have lk : ∀ p l, 0 < l → link β p l = treeNode htr f (12 - min l 12) (p / 2 ^ (12 - min l 12)) := fun p l h => by
    have e : min (min l 12) (255 + 4) = min l 12 := by omega
    rw [link, if_neg (show ¬ min l 12 = 0 by omega)]
    show treeNode htr f (12 - min (min l 12) (255 + 4)) (p / 2 ^ (12 - min (min l 12) (255 + 4))) = _
    rw [e]
  refine (ligero_leaf_complete 188 rows_le invLin invCst (fun _ => (0, 1, 2)) (invBase hdg htr hnm) id (mem_univ _) rfl
    ones_lin (fun _ _ => mul_one _) β rfl (fun p l (hl : l < 12) => ?_) (fun p => ?_) (fun _ => hnm (.inl 1)) G).elim
    fun ρ ⟨β', n, _, ft, ck⟩ => ⟨(ρ, 1, β'), rfl, ⟨⟨id, nofun⟩, fun _ _ => congrFun n (), fun _ _ => ft, ck,
      fun _ a _ b _ => (Nat.le_zero.1 a).trans (Nat.le_zero.1 b).symm⟩, trivial⟩
  · rw [lk p _ l.succ_pos, min_eq_left hl]
    rcases l with _ | l
    · exact congrArg (fun i => htr (treeNode htr f 11 i)) (Nat.div_eq_of_lt p.2)
    · rw [lk p _ l.succ_pos, min_eq_left hl.le, RoundNodeSpec.sel, if_neg (by omega),
        show 12 - (l + 1) = 12 - (l + 1 + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
      show _ = if (p : ℕ) / 2 ^ (12 - (l + 1 + 1)) % 2 = 0 then htr (treeNode htr f _ _) else htr (treeNode htr f _ _)
      generalize (p : ℕ) / 2 ^ (12 - (l + 1 + 1)) = q
      split_ifs <;> refine congrArg (fun i => htr (treeNode htr f (12 - (l + 1 + 1)) i)) ?_ <;> omega
  · rw [lk p _ (by norm_num)]
    show Sum.inr (Sum.inl (f (p / 1))) = _
    rw [Nat.div_one]; simp only [f, Fin.ofNat_val_eq_self]

/-- No challenge is bad when the columns encode wires that meet the constraints and every column fits. -/
theorem not_bad {K Pos Lin Trp Dat : Type} [Field K] [Fintype K] [Fintype Pos] [Fintype Lin] [Fintype Trp] {k0 k1 k : ℕ}
    (L : Lig K Pos Lin Trp Dat k0 k1 k) (k2 : ℕ) {x w ρ m a a' g g'} (h : L.res x w = 0)
    (ft : ∀ p, L.fit (fun p i => (L.ip (w i)).eval (L.θ p)) ρ m a a' g g' p) :
    let f := fun p i => (L.ip (w i)).eval (L.θ p)
    ρ ∉ L.B1 f ∧ a' ∉ L.B2 x f ρ m ∧ ∀ q, q ∉ L.B3 k2 f ρ m a a' g g' := by
  intro f
  have p := L.k0pos
  have dv : ∀ i, (L.ip (w i)).degree < k0 := fun i =>
    degree_le_natDegree.trans_lt (by exact_mod_cast (L.ip_deg _).trans_lt (by omega))
  refine ⟨fun b => ?_, fun b => (mem_filter.1 b).2.1 (h ▸ congrArg _ (funext fun i => funext fun s => ?_)), fun q b => ?_⟩
  · obtain ⟨_, _, -, -, -, i, n⟩ := (mem_filter.1 b).2
    exact n ⟨_, dv i, fun _ _ => rfl⟩
  · have ex : ∃ v : K[X], v.degree < k0 ∧ ∀ p, m.eval (L.θ p) = Lig.comb ρ (f p) → v.eval (L.θ p) = f p i :=
      ⟨_, dv i, fun _ _ => rfl⟩
    rw [Lig.W, Lig.row, dif_pos ex, L.eq_on ex.choose_spec.1 (dv i) univ (by rw [card_univ, L.card]; omega)
      fun p _ => ex.choose_spec.2 p (ft p).1, L.ip_eval]
  · have := (mem_filter.1 b).2.1
    rw [filter_true_of_mem fun p _ => ft p, card_univ, L.card] at this; omega
end ligero

section word
open Sig Polynomial
variable (K X D A Lin Trp : Type) [Field K] [Fintype K] [CharP K 2] [Fintype X] [Fintype D] [Inhabited D] [Fintype A]
  [Fintype Lin] [Fintype Trp] (k0 k1 k2 k : ℕ)
/-- The sets of a Ligero leaf with a word of k entries; a clear part is the symbol. -/
abbrev wordSig : Sig := Sig.lig { ligSig K X D A Lin Trp k0 k1 k2 with k := k, Cl := K, fCl := inferInstance, iCl := ⟨0⟩ }
  Lin Trp (k0 + 1) k1 k2
variable {K X D A Lin Trp k0 k1 k} (h : 8 * (k0 + 1) ≤ Fintype.card K) (a : Lin → Fin k1 → Fin (k0 + 1) → K) (c : X → Lin → K)
  (t : Trp → Fin k1 × Fin k1 × Fin k1) (loc : Fin k → Fin k1 × Fin (k0 + 1))
def wordLeaf : LigT (wordSig K X D A Lin Trp k0 k1 k2 k) Lin Trp (k0 + 1) k1 k2 :=
  { ligLeaf (D := D) (A := A) k2 h a c t with
    L _ := { (ligLeaf (D := D) (A := A) k2 h a c t).L () with cst R := R.1.elim c 0, loc := loc } }
variable (P : RoundNodeSpec (wordSig K X D A Lin Trp k0 k1 k2 k)) (leaf : ¬ P.node ())
include leaf
theorem wordLeaf_ok (depth : P.depth () ≤ k0 + 4) (dep : ∀ a, P.dep a = 0)
    (rel : ∀ x W, (∀ j, ∑ i, ∑ s, a j i s * W i s = c x j) → (∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) →
      P.Rel x () W) : LigT.Ok (fun _ => wordLeaf k2 h a c t loc) P (fun _ _ R => R.elim c 0) 0 :=
  ⟨le_trans (by omega) h, fun _ => depth, fun a => (dep a).le, fun _ => unif_parts _ _ _, fun _ _ _ _ => (add_zero _).symm,
    fun _ _ x _ W _ _ e => rel x W (fun j => sub_eq_zero.1 (congrFun e (.inl j))) fun u s => sub_eq_zero.1 (congrFun e (.inr (u, s))),
    fun _ _ _ _ _ _ _ n => absurd n leaf⟩
/-- Wires that meet the constraints give a good pair for all challenges, whose symbol is that of their word. -/
theorem wordLeaf_good (sl : () ∈ P.slots ()) (y : ∀ v, P.y () v () = v) {x} {W : Fin k1 → Fin (k0 + 1) → K}
    (lin : ∀ j, ∑ i, ∑ s, a j i s * W i s = c x j) (mul : ∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) (ch) :
    ∃ f z m, (LigT.spec (fun _ => wordLeaf k2 h a c t loc) P (fun _ _ R => R.elim c 0) 0).good () (.inl x) f z m ch ∧
      (last (trunc z 2)).2 = (ch 1).1 ⬝ᵥ fun n => W (loc n).1 (loc n).2 := by
  let L := (wordLeaf (D := D) (A := A) k2 h a c t loc).L ()
  let Q := LigT.spec (fun _ => wordLeaf k2 h a c t loc) P (fun _ _ R => R.elim c 0) 0
  have r : L.res (.inl x, .inl default) W = 0 :=
    funext fun j => j.rec (fun j => sub_eq_zero.2 (lin j)) fun u => sub_eq_zero.2 (mul u.1 u.2)
  obtain ⟨m, dm, k'⟩ := L.complete r (ch 0).2.2.1
  obtain ⟨g, g', dg, dg', s1, s2, ft⟩ := k' (ch 1).1 (ch 1).2.2.2.1
  have p1 : poly (fun j : Fin (3 * (k0 + 1)) => m.coeff j) = m := poly_coeff (dm.trans_le (by exact_mod_cast by omega))
  have p2 := poly_coeff dg
  have p3 := poly_coeff dg'
  rw [← p1] at dm ft; rw [← p2] at dg s1 ft; rw [← p3] at dg' s2 ft
  obtain ⟨n1, n2, n3⟩ := not_bad L k2 r ft
  let z : (wordSig K X D A Lin Trp k0 k1 k2 k).Pt := Sig.trunc (((), fun _ => (default : D)), 0,
    fun _ => some ((default : D), (ch 1).1 ⬝ᵥ fun n => W (loc n).1 (loc n).2)) 2
  let l := (List.range 3).map ch
  refine ⟨fun p => .inr (.inl fun i => (L.ip (W i)).eval (L.θ p)), z, fun i => match i with
    | 0 => .inl default
    | 1 => .inr (.inr (fun j => m.coeff j, 0))
    | _ => .inr (.inr (fun j => g.coeff j, fun j => g'.coeff j)), ⟨fun i (hi : i < 3) b => ?_,
    (Q.Nat0 z l, fun s => Q.Natc s z (.inl x) l),
    ⟨⟨Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)), fun i (hi : i < 3) => ?_⟩, fun _ _ => ?_⟩,
    sl, by simpa using leaf, fun i _ => (@mem_filter _ _ (_) _ _).2 ⟨@mem_univ _ (_) _, fun j => j.elim0⟩, rfl, rfl⟩, rfl⟩
  · have b := ((@mem_filter _ _ (_) _ _).1 b).2
    interval_cases i
    exacts [n1 ((@mem_filter _ _ (_) _ _).1 b).2, n2 ((@mem_filter _ _ (_) _ _).1 b).2, n3 _ ((@mem_filter _ _ (_) _ _).1 b).2]
  · exact (ite_eq_left_iff.2 fun u => (if_neg u).symm).symm
  · interval_cases i <;> simp [z, Sig.trunc, cl]
  · refine ⟨dm, dg, dg', s1.trans ?_, s2.trans (y _).symm, fun j => ⟨_, if_pos ?_, ft _⟩⟩
    · simp; rfl
    · exact (@mem_image _ _ (_) _ _ _).2 ⟨j, mem_univ j, rfl⟩
end word

section symbol
open Sig
variable (D : Type) [Fintype D] [Inhabited D]
abbrev symSig (A : Type) [Fintype A] : Sig :=
  wordSig K128 (Fin (255 + 1) → K128) D A (Bool × Fin (255 + 1)) Unit 255 3 188 (255 + 1)
abbrev SymReg := (symSig D Unit).Rec × (Fin (255 + 1) → K128) × (symSig D Unit).Body
/-- The same leaf with row 1 as its word. -/
abbrev symLeaf : LigT (symSig D (SymReg D)) (Bool × Fin (255 + 1)) Unit (255 + 1) 3 188 :=
  wordLeaf 188 rows_le invLin invCst (fun _ => (0, 1, 2)) fun n => (1, n)
variable {D} (hdg htr : (symSig D Unit).Str → D) (hnm : (symSig D Unit).Cont → D)
abbrev symBase : RoundNodeSpec (symSig D (SymReg D)) :=
  { invBase hdg htr default with
    hnm := hnm, y _ v _ := v, pos _ := ∅, Nat0 := default, Natc := default, Dn _ _ _ := True, B _ := ∅, Ext := default,
    valid _ _ _ := ∅, Om _ := 0, slice _ := nofun, dep _ := 0, rc a _ := a.1, sl _ _ := (), ct a _ := .inl a.2.1, ix _ _ := none,
    bd a := a.2.2, acc _ := True }
abbrev symSpec : RoundNodeSpec (symSig D (SymReg D)) :=
  LigT.spec (fun _ => symLeaf D) (symBase hdg htr hnm) (fun _ _ R => R.elim invCst 0) 0
theorem symLeaf_is : (symSpec hdg htr hnm).Hyp ∧ (symLeaf D).Is (symSpec hdg htr hnm) () :=
  (ligero_hypotheses (wordLeaf_ok 188 rows_le invLin invCst _ _ (symBase hdg htr hnm) id (by norm_num) (fun _ => rfl)
    fun _ _ => inv_rel)).imp id (· ())
/-- The premise of the second part of slotRoundBound_type holds for the statement of all ones, and the symbol is Σ aₙ. -/
theorem symLeaf_good (ch) : ∃ f z m, (symSpec hdg htr hnm).good () (.inl 1) f z m ch ∧
    (symSpec hdg htr hnm).y () (last (trunc z 2)).2 () = ∑ n, (ch 1).1 n :=
  (wordLeaf_good 188 rows_le invLin invCst _ _ (symBase hdg htr hnm) id (mem_univ _) (fun _ => rfl) ones_lin
    (fun _ _ => mul_one _) ch).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => And.imp_right fun e =>
      e.trans (sum_congr rfl fun _ _ => mul_one _)
end symbol

end LoggedPcdResults
