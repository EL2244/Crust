import InstanceStatements
import DefinitionStatements
import ClockJoinStatements
import WiderStatements
import KeyedStatements
/-! Toy instances with all data fixed: a forwarding chain over GF(2^128) with its honest prover, a Ligero leaf, frames and games. -/
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults.RootChain
open Classical Fwd
set_option synthInstance.maxSize 2048

abbrev K := GaloisField 2 128
instance : Fintype K := Fintype.ofFinite K
instance : Inhabited K := ⟨0⟩
theorem card_K : Fintype.card K = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
theorem four_le : 4 ≤ Fintype.card K := by rw [card_K]; norm_num

/-- A column is right for x if it is a root of v² + v = x. -/
def root (x : K) (_ : Fin 256) (v : K) : Prop := v * v + v = x
/-- 256 columns, 127 openings, depth d. -/
abbrev shape (d : ℕ) : Shape := flatShape K K 255 127 d
abbrev rules (d : ℕ) : Rules (shape d) (shape d).Code := flat 127 d root True
/-- The statement v² + v with the constant string v. -/
def input (d : ℕ) (v : K) : Input (shape d) := flatInput 127 d (v * v + v) fun _ => v
abbrev sig (d : ℕ) : Sig := (shape d).sig (shape d).Code (Fin (d + 1) → Rules.Val (shape d) (shape d).Code)
variable (d : ℕ) (v : K)
abbrev spec : RoundNodeSpec (sig d) := (rules d).spec ((rules d).path (input d v)) fun _ => True
abbrev M : Data := (rules d).honest (input d v) fun _ => True
abbrev tree : Tree (M d v) := (rules d).tree ((rules d).path (input d v)) fun _ => True
abbrev prover : (M d v).Adv := (rules d).prover (input d v) fun _ => True

theorem spec_hyp : (spec d v).Hyp := chain_hypotheses (rules d) _ _ four_le trivial
theorem hyp : (M d v).Hyp := (spec_hyp d v).data
theorem rb_pos : 0 < (M d v).rb := by rw [Rules.rb_eq]; positivity
theorem noColl : (M d v).NoColl (tree d v) := (flat_instance 127 d root _ _ True).1
theorem opens : (rules d).Opens (input d v) :=
  (flat_instance 127 d root ((rules d).path (input d v)) (fun _ => True) True).2 _ _ fun _ => rfl
theorem accepted : (M d v).accept (prover d v) = 1 ∧ (prover d v).q = d + 1 := ⟨(chain_complete _ _ (opens d v)).2.1, rfl⟩
/-- The relation is not trivial: some statement has no witness. -/
theorem no_witness : ∃ x, ∀ w, ¬ (rules d).Rel x w := by
  have : ¬ Function.Surjective fun v : K => v * v + v := fun s =>
    zero_ne_one (Finite.injective_iff_surjective.2 s (a₁ := 0) (a₂ := 1) (by simp [CharTwo.add_self_eq_zero]))
  obtain ⟨x, hx⟩ := not_forall.1 this
  exact ⟨x, (flat_cheat 127 d root x 0 ∅ (by simp) (fun _ v e => absurd ⟨v, e⟩ hx) (by simp)).1⟩
/-- For v outside {0, 1}, the default string, which stands for columns that the extractor did not fill, is no witness. -/
theorem default_wrong (h0 : v ≠ 0) (h1 : v ≠ 1) : ¬ (rules d).Rel (v * v + v) fun _ => default := fun r => by
  obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le r))
  simp only [mem_filter] at hp
  obtain ⟨u, a, b⟩ := hp.2
  obtain rfl : 0 = u := Sum.inr.inj a
  have : v * (v + 1) = 0 := by rw [root] at b; linear_combination -b
  rcases mul_eq_zero.1 this with c | c
  exacts [h0 c, h1 ((CharTwo.add_eq_zero).1 c)]
theorem exists_outside : ∃ v : K, v ≠ 0 ∧ v ≠ 1 := by
  obtain ⟨v, -, h⟩ := exists_mem_notMem_of_card_lt_card (s := {0, 1}) (t := (univ : Finset K))
    (card_le_two.trans_lt (lt_of_lt_of_le (by norm_num) four_le))
  exact ⟨v, by simpa using h⟩
theorem lam_le : chainLam (shape 64) 65 0 ^ 2 ≤ 142 ^ 2 := by
  have r : √(((0 : ℕ) : ℝ) + 2 * ((64 : ℕ) + 1)) ≤ 12 := Real.sqrt_le_iff.2 (by norm_num)
  exact pow_le_pow_left₀ (by unfold chainLam; positivity) (by unfold chainLam; push_cast at r ⊢; linarith) 2

/-- The error of Theorem 1 without its hash terms, with B for Λ². -/
def err {M : Data} (P : Par M) (Φ : FP M) (B : ℝ) : ℝ :=
  1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
variable {d} in
theorem par (hd : d ≤ 64) {B : ℝ} (B0 : 0 < B) (B1 : B ≤ 142 ^ 2) : ∃ (P : Par (M d v)) (Φ : FP (M d v))
    (hP : (P.on (prover d v) (rb_pos d v)).Hyp), (P.on (prover d v) (rb_pos d v)).Sites ∧ Φ.Hyp P.ν ∧
    P.τ0 = 1 / 8 / (7 * B) ∧ P.εh = chainEps (shape d) ∧
    Φ.Jmax = ⌈Real.logb (5 / 4) (4 * (2 : ℕ) * ((256 : ℕ) + 1) / (1 / 8 / (3 * max (d : ℝ) 1)))⌉₊ ∧ err P Φ B ≤ 0.13 := by
  obtain ⟨P, Φ, hP, st, hΦ, a, b, c, k⟩ := par_rounded (hyp d v) (prover d v) (rb_pos d v) B0 (δ := 1 / 8) (by norm_num)
    (by norm_num) (εh := chainEps (shape d)) (le_max_of_le_left (by positivity))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos) ((rules d).eps_le _ _)
    (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1)
    (np := 256) (fun _ => (card_le_univ _).trans (Fintype.card_fin 256).le) (Fintype.card_fin 256).ge
  refine ⟨P, Φ, hP, st, hΦ, a, b, c, k.trans ?_⟩
  have e : (d : ℝ) ≤ 64 := by exact_mod_cast hd
  rw [show Fintype.card (M d v).K = 2 ^ 128 from card_K, show (M d v).d = d from rfl]
  simp only [chainEps, card_K]
  norm_num at B1 ⊢
  linarith
variable {d} in
theorem lam_sq (hd : d ≤ 64) : 0 < (2 * ((d + 1 : ℕ) : ℝ) + √(2 * (d + 1))) ^ 2 ∧
    (2 * ((d + 1 : ℕ) : ℝ) + √(2 * (d + 1))) ^ 2 ≤ 142 ^ 2 := by
  have e : (d : ℝ) ≤ 64 := by exact_mod_cast hd
  have r : √(2 * (d + 1) : ℝ) ≤ 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2⟩
theorem lam_M : 2 * (prover d v).q + √(M d v).rb = 2 * ((d + 1 : ℕ) : ℝ) + √(2 * (d + 1)) := by rw [Rules.rb_eq]; rfl

variable {d} in
/-- All hypotheses of main_extraction_bound and programs, and of depth_zero_bound_form at d = 0, for a prover that is
accepted with probability 1.  The bound is at most 0.13, so the extractor finds a witness with probability at least 0.87. -/
theorem extraction (hd : d ≤ 64) : (M d v).accept (prover d v) = 1 ∧ (M d v).d = d ∧
    ∃ (h : (M d v).Hyp) (hr : 0 < (M d v).rb) (P : Par (M d v)) (hP : (P.on (prover d v) hr).Hyp) (Φ : FP (M d v)),
      (P.on (prover d v) hr).Sites ∧ Φ.Hyp P.ν ∧ (tree d v).Hyp ∧
      Par.AdvFinal hP h Φ (tree d v) (prover d v).φ 0 0 0 0 0 ∧ err P Φ ((2 * (prover d v).q + √(M d v).rb) ^ 2) ≤ 0.13 ∧
      0.87 ≤ (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) (prover d v).φ := by
  obtain ⟨P, Φ, hP, s, hΦ, -, -, -, e⟩ := par v hd (lam_sq hd).1 (lam_sq hd).2
  rw [← lam_M d v] at e
  have t := (spec_hyp d v).tree
  have a := Par.advFinal_seen (hyp d v) t (noColl d v).dg (noColl d v).tr (noColl d v).nm (prover d v).φ hP hΦ
  refine ⟨(accepted d v).1, rfl, hyp d v, _, P, hP, Φ, s, hΦ, t, a, e, ?_⟩
  have k := main_extraction_bound (hyp d v) _ _ hP s hΦ t a
  rw [failure, show ‖pj _ (prover d v).φ‖ ^ 2 = 1 from (accepted d v).1] at k
  simp only [Hash, mul_zero, add_zero] at k
  unfold err at e
  linarith
variable {d} in
/-- All hypotheses of classical_main_extraction: the prover's d + 1 queries are classical.  The bound is at most 0.13. -/
theorem classical (hd : d ≤ 64) : ∃ (L : Flags (prover d v) 0 (d + 1)) (h : (M d v).Hyp) (hr : 0 < (M d v).rb)
    (P : Par (M d v)) (hP : (P.onF L hr).Hyp) (Φ : FP (M d v)), (P.onF L hr).Sites ∧ Φ.Hyp P.ν ∧ (tree d v).Hyp ∧
      Par.AdvFinal hP h Φ (tree d v) (prover d v).φ 0 0 0 0 0 ∧
      err P Φ ((2 * (0 : ℕ) + √((d + 1 : ℕ) + (M d v).rb)) ^ 2) ≤ 0.13 := by
  have e : (d : ℝ) ≤ 64 := by exact_mod_cast hd
  have p : (0 : ℝ) < (d + 1 : ℕ) + (M d v).rb := add_pos (by positivity) (rb_pos d v)
  obtain ⟨P, Φ, hP, s, hΦ, -, -, -, k⟩ := par v hd (B := (2 * (0 : ℕ) + √((d + 1 : ℕ) + (M d v).rb)) ^ 2)
    (pow_pos (Lam_pos 0 p) 2) (by
      rw [Nat.cast_zero, mul_zero, zero_add, Real.sq_sqrt p.le, Rules.rb_eq]; push_cast; linarith)
  have t := (spec_hyp d v).tree
  have hP' := hP.onF ((rules d).proverFlags (input d v) _) (rb_pos d v)
  exact ⟨_, hyp d v, _, P, hP', Φ, ⟨s.1, s.2⟩, hΦ, t,
    Par.advFinal_seen (hyp d v) t (noColl d v).dg (noColl d v).tr (noColl d v).nm _ hP' hΦ, k⟩
variable {d} in
omit v in
/-- main_extraction_keyed with a uniform key v, which fixes the statement v² + v: the mean failure is at most 0.13. -/
theorem keyed (hd : d ≤ 64) : ∃ (P : ∀ v, Par (M d v)) (Φ : ∀ v, FP (M d v))
    (hP : ∀ v, ((P v).on (prover d v) (rb_pos d v)).Hyp),
    ∑ v, (1 / 2 ^ 128 : ℝ) * failure (hP v) (hyp d v) (Φ v) (prover d v).φ ≤ 0.13 := by
  choose P Φ hP s hΦ e1 e2 e3 k using fun v => par v hd (lam_sq hd).1 (lam_sq hd).2
  have t := fun v => (spec_hyp d v).tree
  have a := fun v => Par.advFinal_seen (hyp d v) (t v) (noColl d v).dg (noColl d v).tr (noColl d v).nm (prover d v).φ
    (hP v) (hΦ v)
  have z : ∀ f : K → ℝ, (∀ v, |f v| ≤ 0) → |∑ v, (1 / 2 ^ 128 : ℝ) * f v| ≤ 0 := fun f h => by
    simp [fun v => abs_nonpos_iff.1 (h v)]
  have y : ∀ (f : K → ℝ) c, (∀ v, f v ≤ c) → ∑ v, (1 / 2 ^ 128 : ℝ) * f v ≤ c := fun f c h =>
    (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (by positivity)).trans_eq (by
      rw [sum_const, card_univ, card_K, nsmul_eq_mul]; push_cast; ring)
  have J : ∀ v, (Φ v).Jmax = (Φ 0).Jmax := fun v => (e3 v).trans (e3 0).symm
  refine ⟨P, Φ, hP, (main_extraction_keyed _ (fun _ => by positivity) (M d) (hyp d) (prover d) (rb_pos d) P hP s Φ hΦ
    (tree d) t (r := 2) (d := d) (J := (Φ 0).Jmax) (lb := 2) (α := 1 + (P 0).εh / (P 0).τ0)
    (add_nonneg zero_le_one (div_nonneg (hP 0).εh0 (hP 0).τ0.le))
    (fun v => ⟨rfl, rfl, J v, rfl, by rw [e1, e1, e2, e2]⟩) le_rfl
    (fun i hi j hj => z _ fun v => (a v).dg i hi j (J v ▸ hj)) (fun j hj l hl => z _ fun v => (a v).tr j (J v ▸ hj) l hl)
    (z _ fun v => (a v).nm) (z _ fun v => (a v).nm1) (z _ fun v => (a v).nm2) (y _ _ fun v => (a v).cdg)
    (y _ _ fun v => (a v).ctr)).trans ?_⟩
  simp only [Hash, mul_zero, add_zero]
  exact y _ _ fun v => by rw [lam_M]; exact k v
/-- All hypotheses of clock_error_bound and clock_error_programs at depth 64, with the extractor's chance. -/
theorem clock : ∃ (h : (M 64 v).Hyp) (P : CPar (M 64 v) (prover 64 v)) (b : P.Hyp) (Φ : FP (M 64 v)), Φ.Hyp P.apar.ν ∧
    Φ.ζ = P.δ / 4 ∧ Φ.ζ' = P.δ / 4 / (M 64 v).d ∧ (tree 64 v).Hyp ∧
    APar.AdvFinal (b.apar h) h Φ (tree 64 v) (prover 64 v).φ 0 0 0 0 0 ∧
    0.87 ≤ (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) (prover 64 v).φ := by
  obtain ⟨h, P, b, Φ, a, c, e, f, k⟩ := chain_clock _ _ _ four_le trivial (noColl 64 v) (prover 64 v)
    (δ := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by rw [(accepted 64 v).2]; norm_num)
  refine ⟨h, P, b, Φ, a, c, e, (spec_hyp 64 v).tree, f, ?_⟩
  have l := lam_le
  rw [(accepted 64 v).1, (accepted 64 v).2] at k
  simp only [chainEps, card_K] at k
  generalize chainLam _ _ _ ^ 2 = B at l k
  norm_num at l k ⊢
  linarith
open WideBottomModel in
/-- All hypotheses of whole_chain_bound and programs_chain at depth 64, with the extractor's chance. -/
theorem whole : let W := wide (M 64 v); let e := (rules 64).nodeExt ((rules 64).path (input 64 v)) fun _ => True
    let nx := fun _ : W.Item => (some 0, ())
    ∃ h : W.Hyp, ¬ W.bot ∧ W.Chain nx ∧ e.Hyp ∧ (wideT (tree 64 v)).Hyp ∧
    ∃ (P : Par W.ext) (hP : P.Hyp) (Φ : FP W.ext) (B : ℝ), Φ.Hyp ∧ 2 + (W.d + 1) * (W.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧
      Φ.ζ = Φ.ζ' ∧ ‖(prover 64 v).φ‖ ^ 2 = 1 ∧ P.Forks (prover 64 v).φ B ∧
      Par.AdvLevels hP h.ext Φ e.ext (wideT (tree 64 v)).ext (prover 64 v).φ 0 0 0 0 ∧
      (∀ k, (P.keyT nx k).adv (prover 64 v).φ ≤ 0 ∧ (P.keyR nx k).adv (prover 64 v).φ ≤ 0) ∧
      0.87 ≤ (Par.chainX hP h.ext Φ e.ext).pr (Par.okSuccess e.ext) (prover 64 v).φ := by
  obtain ⟨h, a, b, c, hr, P, hP, Φ, h1, h2, h3, h4, h5, h6, k⟩ := chain_whole _ _ _ four_le trivial (noColl 64 v)
    (prover 64 v) (δ := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨h, id, a, b, c, _, hP, Φ, _, h1, h2, h3, (prover 64 v).φ_norm, h4, h5, h6, ?_⟩
  have l := lam_le
  rw [(accepted 64 v).1, (accepted 64 v).2] at k
  simp only [chainEps, card_K] at k
  generalize chainLam _ _ _ ^ 2 = B at l k
  norm_num at l k ⊢
  linarith
/-- All hypotheses of main_extraction_rounded and concrete_hypotheses, with ε̂ = 2^(−127) and 127 openings. -/
theorem rounded_hyps : (spec d v).Hyp ∧ (∀ τ i, (spec d v).b τ i ≤ (sig d).bm) ∧ (∀ τ, ((spec d v).slots τ).Nonempty) ∧
    (∀ τ i, ((spec d v).slots τ).card * (1 / 2 ^ (spec d v).b τ i) * (spec d v).eps τ i ≤ (1 / 2 ^ 127 : ℝ)) ∧
    (∀ nv, ((spec d v).pos nv).card ≤ 127) ∧ 127 ≤ Fintype.card (sig d).Pos ∧
    (M d v).accept (prover d v) = 1 ∧ ∀ (P : Par (M d v)) (hP : (P.on (prover d v) (rb_pos d v)).Hyp) (Φ : FP (M d v)),
      Φ.Hyp P.ν → Par.AdvFinal hP (hyp d v) Φ (tree d v) (prover d v).φ 0 0 0 0 0 :=
  ⟨spec_hyp d v, fun _ _ => le_rfl, fun _ => univ_nonempty, fun τ _ => by
    dsimp only; split_ifs
    · norm_num
    · simp only [card_K]; norm_num,
    fun _ => (@card_image_le _ _ _ _ (_)).trans (by simp), (Fintype.card_fin 256).symm ▸ (by norm_num : 127 ≤ 256),
    (accepted d v).1, fun _ hP _ hΦ =>
      Par.advFinal_seen (hyp d v) (spec_hyp d v).tree (noColl d v).dg (noColl d v).tr (noColl d v).nm _ hP hΦ⟩

/-- The frames of the prover, and those of Deutsch's algorithm with a bad set of density 1/2 read from the other cell. -/
def frames : Frames (Fin (d + 2)) (M d v).Hs := (prover d v).frames (rb := 2 * (d + 1)) (by positivity)
theorem frames_diag : (frames d v).Diag := (prover d v).frames_comm _
def deutschFrames : Frames (Fin 2) (Sp Bool Bool Bool) := deutsch.frames one_pos
theorem deutsch_bad_set : deutschFrames.Diag ∧ ∃ D : (Bool → Bool) → Finset Bool,
    (∀ g v, D (Function.update g false v) = D g) ∧ ∀ g, (((univ ∩ D g).card : ℕ) : ℝ) = 1 / 2 * (univ : Finset Bool).card :=
  ⟨deutsch.frames_comm _, fun g => {g true}, by simp, by simp⟩

/-- Measure a qubit, hand on the outcome as the digest, and test the uniform state. -/
def basisGame : Game (Reg Bool ℂ) (Reg Bool ℂ) Bool Bool :=
  Prog.meas (fun b => { dig := b, B := fun m => pj (· = m), T := onPlus }) fun b => pj (· = b)
/-- The hypotheses of game_injective, for a game of full weight. -/
theorem basisGame_valid : basisGame.Valid id ∧ Function.Injective (id : Bool → Bool) ∧ ∀ ψ, basisGame.wt ψ = ‖ψ‖ ^ 2 := by
  have w : ∀ ψ, basisGame.wt ψ = ‖ψ‖ ^ 2 := fun ψ => by
    simp only [Prog.wt, basisGame, Prog.ex_meas, pj_norm]
    rw [reg_norm]; simp
  refine ⟨⟨fun ψ => (w ψ).le, fun b ψ => ⟨pj_orth fun _ _ _ a b => a.symm.trans b, ?_, onPlus_proj.pos,
    fun y => (onPlus_proj.ev_eq y).trans_le ((onPlus_proj.le y).trans_eq (ev_one y).symm)⟩⟩, fun _ _ => id, w⟩
  refine (sum_eq_single (ι := Bool) b (fun m hm ne => absurd (mem_filter.1 hm).2 ne)
    fun n => (n (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim).trans ((pj_proj _).ap ψ)
/-- A valid game with advantage 1/2 for the constant hash on two strings. -/
theorem constant_game : (pairGame (fun _ : Bool => ()) false true).Valid (fun _ => ()) ∧ ‖plus‖ ^ 2 = 1 ∧
    (pairGame (fun _ : Bool => ()) false true).adv plus = 1 / 2 := game_collision Bool.false_ne_true rfl

section ligero
open Sig
variable (D : Type) [Fintype D] [Inhabited D]
/-- Two wires, eight columns, 189 openings; the register holds a record, a statement and a body. -/
abbrev ligS (A : Type) [Fintype A] : Sig := (ligSig K K D A Unit Unit 0 2 189).lig Unit Unit 1 2 189
abbrev Path := (ligS D Unit).Rec × K × (ligS D Unit).Body
variable {D} (hdg htr : (ligS D Unit).Str → D) (hnm : (ligS D Unit).Cont → D)
/-- A leaf with a binary Merkle tree and arbitrary hashes.  The witness holds a root of v² + v = x. -/
def leaf : RoundNodeSpec (ligS D (Path D)) where
  rounds _ := 3
  node _ := False
  io _ := 1
  b _ _ := 0
  eps _ _ := 0
  slots _ := univ
  depth _ := 4
  hdg := hdg
  htr := htr
  hnm := hnm
  root _ m := m.elim Prod.fst default
  child _ p l m := m.elim (if (p : ℕ) / 2 ^ (4 - l) % 2 = 0 then Prod.fst else Prod.snd) default
  ports _ := ()
  y _ _ _ := 0
  pos _ := ∅
  Nat0 _ _ := default
  Natc _ _ _ _ := default
  Dn _ _ _ := True
  B _ := ∅
  Rel x _ W := W 0 0 * W 0 0 + W 0 0 = x
  Ext _ := 0
  valid _ _ _ := ∅
  slice _ := nofun
  Om _ := nofun
  dep _ := 0
  rc a _ := a.1
  sl _ _ := ()
  ct a _ := .inl a.2.1
  ix _ _ := none
  bd a := a.2.2
  acc _ := True
theorem eight : 8 * (0 + 1) ≤ Fintype.card K := by rw [card_K]; norm_num
/-- The constraints W₀ + W₁ = x and W₀² = W₁. -/
abbrev ligT : LigT (ligS D (Path D)) Unit Unit 1 2 189 :=
  ligLeaf 189 eight (fun _ _ _ => 1) (fun x _ => x) fun _ => (0, 0, 1)
abbrev ligSpec : RoundNodeSpec (ligS D (Path D)) :=
  LigT.spec (fun _ => ligT) (leaf hdg htr hnm) (fun _ _ R => R.elim (fun x _ => x) 0) 0
theorem lig_ok : LigT.Ok (fun _ => ligT) (leaf hdg htr hnm) (fun _ _ R => R.elim (fun x _ => x) 0) 0 :=
  ligero_leaf 189 eight _ _ _ _ (fun _ => id) (fun _ => le_rfl) (fun _ => rfl) fun x W a b => by
    have := a (); have := b () 0
    show W 0 0 * W 0 0 + W 0 0 = x
    simp_all [add_comm]
/-- Node i at height j of the tree over the columns. -/
def node (col : Fin 8 → (ligS D Unit).Str) : ℕ → ℕ → (ligS D Unit).Str
  | 0, i => col (Fin.ofNat 8 i)
  | j + 1, i => .inl (htr (node col j (2 * i)), htr (node col j (2 * i + 1)))
def body (col : Fin 8 → (ligS D Unit).Str) : (ligS D (Path D)).Body :=
  (fun _ => .inl (htr (node htr col 3 0), default), Fin.last 4, fun p l => node htr col (4 - l) (p / 2 ^ (4 - (l : ℕ))))
theorem body_tree (col : Fin 8 → (ligS D Unit).Str) (p : Fin 8) : (∀ l < 4, htr (link (body htr col) p (l + 1))
    = (leaf hdg htr hnm).sel () p (l + 1) (link (body htr col) p l)) ∧ link (body htr col) p 4 = col p := by
  refine ⟨fun l hl => ?_, ?_⟩
  · interval_cases l <;> fin_cases p <;> simp [link, body, RoundNodeSpec.sel, leaf, cl, msg, node]
  · simp [link, body, cl, node]
/-- The hypotheses of ligero_leaf, ligero_hypotheses, slotRoundBound_type and ligero_leaf_complete hold together:
the system meets Definition 1 with round errors at most 2^(−124), and under every oracle some path for v² + v is accepted. -/
theorem ligero : (ligSpec hdg htr hnm).Hyp ∧ ligT.Is (ligSpec hdg htr hnm) () ∧
    (∀ i, (ligSpec hdg htr hnm).eps () i ≤ 1 / 2 ^ 124) ∧
    ∀ G, ∃ ρ β, (ligSpec hdg htr hnm).acc ((ρ, v * v + v, β), G) := by
  have k := ligero_hypotheses (lig_ok hdg htr hnm)
  refine ⟨k.1, k.2 (), fun i => ?_, fun G => ?_⟩
  · rcases i with _ | _ | i <;> simp only [LigT.eps, card_K] <;> norm_num
  obtain ⟨ρ, β, a, -, b, c⟩ := ligero_leaf_complete 189 eight (fun _ _ _ => 1) (fun x _ => x) (fun _ : Unit => (0, 0, 1))
    (leaf hdg htr hnm) id (mem_univ _) rfl (x := v * v + v) (W := fun i _ => if i = 0 then v else v * v)
    (fun _ => by simp [add_comm]) (fun _ _ => by simp) (body htr _) rfl (fun p => (body_tree hdg htr hnm _ p).1)
    (fun p => (body_tree hdg htr hnm _ p).2) (fun _ => hnm (.inl (v * v + v))) G
  exact ⟨ρ, β, ⟨⟨id, fun _ => nofun⟩, fun _ _ => congrFun a (), fun _ _ => b, c,
    fun _ h _ h' _ => (Nat.le_zero.1 h).trans (Nat.le_zero.1 h').symm⟩, trivial⟩
end ligero

end LoggedPcdResults.RootChain
