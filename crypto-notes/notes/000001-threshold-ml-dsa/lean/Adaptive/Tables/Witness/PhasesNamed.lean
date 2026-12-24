import Adaptive.Tables.Witness.CellsNamed
/-! # Phases: the premise on places, and the second bound -/
noncomputable section
namespace Adaptive.Tables.Witness.Phases
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases Box Function Witness
open scoped ENNReal

/-- A box with two encapsulations, each counted only beside its own ciphertext, in one cell: b = 1 and m = 1 < n = 2. -/
abbrev besideBox (K : Type) [Fintype K] [Nonempty K] : Box K :=
  { Witness.pair K with X := (Witness.pair K).CT, may := fun pub x _ e => pub.2 e = x }
abbrev oneCell (K : Type) [Fintype K] [Nonempty K] : (besideBox K).Cells := ⟨Unit, fun _ => (), fun _ => (), fun _ => rfl⟩
/-- The premise on places holds there, and the search terms count one target for two encapsulations. -/
def Counted : Prop := (besideBox (Fin 1024)).Few 1 ∧ (oneCell (Fin 1024)).targets 1 = 1 ∧ Fintype.card (besideBox (Fin 1024)).E = 2
/-- The last clause of PBoth without the premise Few. -/
def NoFewP : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b F : ℕ) (B B' : ℝ) P, Cuts A F →
  C.Phased E A F B → C.AtCalls State.entry E A B' →
  let n : ℝ := Fintype.card M.E; let m : ℝ := C.targets b; let μ : ℝ := M.ν / Fintype.card K
  let η := (√(h * μ) + 2 * √(d * q * μ)) ^ 2
  let y := 2 * √((2 * F + 1) * (B + m * η)); let ε := B' + n * (n - 1) / Fintype.card K + m * h * μ + n * M.fails + M.twins
  |Box.chance State.point E A P - Box.chance (fun s => (C.whole s).entry) E A P| ≤ y + ε
/-- A classical player that reads the key from its ciphertext meets Phased at B = 0, and PBoth forces B' alone. -/
def Second : Prop := ∀ B' : ℝ, Named.single.AtCalls State.entry .closed (reader true) B' →
  Named.single.Phased .closed (reader true) 0 0 ∧ 87 / 100 ≤ B'
def Claim : Prop := Counted ∧ ¬ NoFewP ∧ Second

section
variable {Q G α σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
  (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
/-- With no layer the two halves stay equal. -/
theorem no_layer (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt cut touch quit P) {t : Tree S Q R α} {o ok q n}
    (ht : t.Caps o ok q 0 n) : ∀ s m fr u e,
    fm (S := twin S) E val (phased ans halt cut touch quit P t s m fr) (Textbook.ind (· = true)) (Phases.pair u u) e = 0 := by
  have leaf (u : S.Basis → ℂ) : ∑ o : Fin 2, Textbook.ind (· = true) (decide (o = 1)) * Textbook.M (readBit o *ᵥ Phases.pair u u) = 0 := by
    rw [read_leaf]; simp [Textbook.M, mass]
  induction t generalizing q n with
  | ret a => intro s m fr u e; rw [phased]; simp only [fm_act, fm_ret]; exact leaf u
  | draw p k ih =>
    intro s m fr u e
    rw [phased, fm_draw]
    refine ENNReal.tsum_eq_zero.2 fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (ht b ((PMF.mem_support_iff p b).2 hb)), mul_zero]
  | ask x k ih =>
    intro s m fr u e
    rw [phased]
    by_cases c1 : cut x ∧ fr = true ∧ m = P
    · rw [if_pos c1]; simp only [fm_act, fm_ret]; exact leaf u
    rw [if_neg c1]
    by_cases c2 : quit x
    · rw [if_pos c2, fm_ret]; simp [Textbook.ind]
    rw [if_neg c2]
    by_cases c3 : halt m s x
    · rw [if_pos c3]; simp only [fm_act, fm_ret]; exact leaf u
    rw [if_neg c3, fm_after]
    exact ENNReal.tsum_eq_zero.2 fun r => by rw [ih r.1.1 (ht.2 r.1.1), mul_zero]
  | act m op k ih =>
    intro s m' fr u e
    rw [phased, fm_act]
    have w (o) : Unrolled.widen apart (op o) *ᵥ Phases.pair u u = Phases.pair (op o *ᵥ u) (op o *ᵥ u) := widen_pair (m := m) (op o) u u
    simp only [w, fun o => ih o (ht.2 o), Finset.sum_const_zero]
  | layer l f k ih => exact absurd ht.2.2.1 (by omega)
end
theorem lead_none {K G α : Type} {RG : G → Type} {M : Box K} [Fintype K] [Nonempty K] (C : M.Cells) {E : Env G RG} {A : M.Player RG α}
    {a : G → Bool} {q h : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q 0 h) (hE : Tabled E a) (P V γ) : C.lead E A P V γ = 0 := by
  have z (s) : valP C E A P V (quits C γ) s = 0 := by
    unfold valP; split_ifs; swap; · rfl
    refine le_antisymm ((val_congr hE _ (t' := ⟨.ret (), 0⟩) fun E hs g x => ?_).trans (by simp [Term.val, avg])) zero_le
    exact ((at_term hA hs (fun _ _ => plain_pointwise _) _ _ _ _ g x).trans (no_layer _ _ _ _ _ _ _ _ (hA.2 _) _ _ _ _ _)).trans_le zero_le
  have m (b) : M.many (C.In γ) E (fun i => (· = true) <$> aside (fun _ => unif M.Y) ((C.phaser A P V γ).shadow i)) b = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 (by rw [phaser_eq C hA hE]; simp [z])) ENNReal.toReal_nonneg
  simp only [Cells.lead, m, sub_self]
open Witness.Named in
theorem few_needed_P : ¬ NoFewP := fun H => by
  have cu : Cuts guess' 0 := fun i => by simp [guess', agree, Phases.Tree.Cuts, Exposure]
  have ph : Named.single.Phased .closed guess' 0 0 := fun P _ => by simp [lead_none _ fit still]
  have ac : Named.single.AtCalls State.entry .closed guess' 0 := by
    simp only [Cells.AtCalls, Finset.univ_unique, Finset.sum_singleton]; exact (czero _ regular_entry true 1 zero_le_one le_rfl).le
  have w := H _ _ _ _ (toy true) .closed guess' _ 0 0 1 fit still Named.single 0 0 0 0 id cu ph ac
  have t : (toy true).twins = 0 := by
    have : (fun z : (toy true).Coins => ¬ Distinct ((toy true).deal (fun b => ((toy true).gen (z.1 b)).1) z).pub) = fun _ => False := by
      funext z; exact propext ⟨fun h => h fun _ _ _ => rfl, False.elim⟩
    rw [twins, this]; simp [Textbook.pr]
  simp only [whole_single] at w
  rw [gpoint, show Box.chance (fun s => s.entry) .closed guess' id = 1 / 16 from gentry, shown.2.1, t] at w
  simp [Cells.targets] at w
  norm_num at w
theorem one_le_targets {K : Type} {M : Box K} (C : M.Cells) (e : M.E) : 1 ≤ C.targets 1 := by
  have pos : 0 < Fintype.card (C.In (C.cell e)) := Fintype.card_pos_iff.2 ⟨⟨e, rfl⟩⟩
  unfold Cells.targets
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (C.cell e)))
  exact le_min pos le_rfl
theorem named_met (K : Type) [Fintype K] [Nonempty K] : (besideBox K).Few 1 ∧ (oneCell K).targets 1 = 1 ∧ Fintype.card (besideBox K).E = 2 :=
  ⟨beside_one K _ (fun x _ => x) fun _ _ _ _ u => u,
    le_antisymm (by simpa using (psizes K _ (oneCell K)).2.2 1) (one_le_targets _ true), rfl⟩
open Witness.Named in
theorem second_bound_forced (B' : ℝ) (c : Named.single.AtCalls State.entry .closed (reader true) B') :
    Named.single.Phased .closed (reader true) 0 0 ∧ 87 / 100 ≤ B' := by
  obtain ⟨-, ⟨fit, f0, p1, p2, -⟩, -⟩ := Adaptive.Tables.witnesses
  have few : (toy true).Few 1 := fun _ _ _ _ => (Set.ncard_le_one (Set.toFinite _)).2 fun _ _ _ _ => rfl
  have cu : Cuts (reader true) 0 := fun i => by simp [reader, agree, Phases.Tree.Cuts, Exposure]
  have ph : Named.single.Phased .closed (reader true) 0 0 := fun P _ => by simp [lead_none _ fit.1 fit.2]
  refine ⟨ph, ?_⟩
  have w := (phases.2.2.1 _ _ _ _ (toy true) .closed (reader true) _ 0 0 1 fit.1 fit.2 Named.single 1 0 0 B' id few cu ph c).2.2
  have t : (toy true).twins = 0 := by
    have : (fun z : (toy true).Coins => ¬ Distinct ((toy true).deal (fun b => ((toy true).gen (z.1 b)).1) z).pub) = fun _ => False := by
      funext z; exact propext ⟨fun h => h fun _ _ _ => rfl, False.elim⟩
    rw [twins, this]; simp [Textbook.pr]
  have m : (Named.single.targets 1 : ℝ) ≤ 1 := by exact_mod_cast (by simpa using (psizes _ _ Named.single).2.2 1 : Named.single.targets 1 ≤ 1)
  have m0 : (0 : ℝ) ≤ Named.single.targets 1 := Nat.cast_nonneg _
  simp only [whole_single] at w
  rw [p1, show Box.chance (fun s => s.entry) .closed (reader true) id = 1 / 16 from p2, f0, t] at w
  generalize (Named.single.targets 1 : ℝ) = x at w m m0
  simp only [Fintype.card_fin, Fintype.card_unit, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, Real.sqrt_zero, add_zero, zero_add, one_mul, mul_one, sub_self, zero_div] at w
  rw [Real.sq_sqrt (by positivity), abs_of_nonneg (by norm_num)] at w
  have r : √(x * (1 / ((1024 : ℕ) : ℝ))) ≤ 1 / 32 := Real.sqrt_le_iff.2 ⟨by norm_num, by push_cast; nlinarith⟩
  push_cast at w r
  nlinarith
theorem witnesses : Claim := ⟨named_met _, few_needed_P, second_bound_forced⟩
end Adaptive.Tables.Witness.Phases
