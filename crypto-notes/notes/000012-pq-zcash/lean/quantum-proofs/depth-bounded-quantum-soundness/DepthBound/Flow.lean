import DepthBound.Run
/-! A run with projections between the batches, the facts (F1) to (F3), and Lemma 9 for it. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {W X Y : Type} [Fintype W] [Fintype X] [Fintype Y] [Nonempty Y]
/-- A projector as an additive map. -/
def cutHom {B : Type} [Fintype B] (P : B → Prop) : (B → ℂ) →+ (B → ℂ) := AddMonoidHom.mk' (cut P) (cut_add P)

theorem cut_off {B : Type} [Fintype B] {P : B → Prop} {v : B → ℂ} (h : On (fun b => ¬ P b) v) : nm (cut P v) = 0 := by
  rw [show cut P v = 0 from funext fun b => by_contra fun k => h b (fun z => k (by simp [cut, z])) (cut_on _ _ _ k), nm_zero]

namespace Core
variable (C : Core W X Y)
/-- Stages after s do not change f. -/
def Kept {α : Type} (s : ℕ) (f : W → α) : Prop := ∀ t, s < t → ∀ w' w, C.stage t w' w ≠ 0 → f w' = f w

variable (P Q : ℕ → W × DB X Y → Prop)
/-- The compressed state after stage s, in the run that projects on P s after stage s and on Q s after batch s. -/
def flow : ℕ → W × DB X Y → ℂ
  | 0 => cut (P 0) fun b => amp (fun H => C.state H 0) b.1 b.2
  | s + 1 => cut (P (s + 1)) (onFst (C.stage (s + 1)) (cut (Q s) (onSnd (fun w => bat (C.ask s w) (C.u s w)) (flow s))))
variable (part : ℕ → W → X → ℕ)
def fΨ (s j : ℕ) : W × DB X Y → ℂ := onSnd (fun w => bat (C.done part s j w) (C.u s w)) (C.flow P Q s)
def fex (s j : ℕ) (f : W → DB X Y → ℝ) : ℝ := ∑ b : W × DB X Y, f b.1 b.2 * ‖C.fΨ P Q part s j b‖ ^ 2

theorem flow_true (s : ℕ) :
    C.flow (fun _ _ => True) (fun _ _ => True) s = fun b => amp (fun H => C.state H s) b.1 b.2 := by
  have e : ∀ v : W × DB X Y → ℂ, cut (fun _ => True) v = v := fun v => funext fun _ => if_pos trivial
  induction s with
  | zero => exact e _
  | succ s ih => rw [flow, e, e, ih, amp_succ]
omit [Nonempty Y] in
theorem flow_on (s : ℕ) : On (P s) (C.flow P Q s) := by cases s <;> exact cut_on _ _
omit [Fintype W] [Fintype X] [Fintype Y] [Nonempty Y] in
theorem cut_ne {B : Type} {P : B → Prop} {v : B → ℂ} {b : B} (h : cut P v b ≠ 0) : v b ≠ 0 := fun z => h (by simp [cut, z])
theorem flow_zero {b : W × DB X Y} (h : C.flow P Q 0 b ≠ 0) : b.2 = fun _ => none :=
  amp_const (i := C.stage 0 *ᵥ C.init) (cut_ne (P := P 0) (b := b) h)
omit [Nonempty Y] in
theorem flow_succ {s : ℕ} {b : W × DB X Y} (h : C.flow P Q (s + 1) b ≠ 0) :
    ∃ w, C.stage (s + 1) b.1 w ≠ 0 ∧ Q s (w, b.2) := by
  obtain ⟨w, a, k⟩ := onFst_ne (cut_ne h)
  exact ⟨w, a, cut_on _ _ _ k⟩
omit [Nonempty Y] in
theorem fΨ_zero (s : ℕ) : C.fΨ P Q part s 0 = C.flow P Q s := by
  funext b; simp [fΨ, done, bat_empty, onSnd]
omit [Nonempty Y] in
theorem fΨ_step (s j : ℕ) :
    C.fΨ P Q part s (j + 1) = onSnd (fun w => bat (C.sub part s j w) (C.u s w)) (C.fΨ P Q part s j) := by
  funext b
  have e : C.done part s (j + 1) b.1 = C.sub part s j b.1 ∪ C.done part s j b.1 := by
    ext x; simp only [done, sub, mem_union, mem_filter]; rw [← and_or_left]; exact and_congr_right fun _ => by omega
  show (bat (C.done part s (j + 1) b.1) (C.u s b.1) *ᵥ fun Γ => C.flow P Q s (b.1, Γ)) b.2 = _
  rw [e, bat_union (A := C.sub part s j b.1) (A' := C.done part s j b.1)
    (Finset.disjoint_filter.2 fun x _ a b => by omega), ← mulVec_mulVec]; rfl
omit [Nonempty Y] in
theorem fΨ_last {m : ℕ} (hm : ∀ s w, ∀ x ∈ C.ask s w, part s w x < m) (s : ℕ) :
    C.fΨ P Q part s m = onSnd (fun w => bat (C.ask s w) (C.u s w)) (C.flow P Q s) := by
  unfold fΨ done
  simp only [fun w => Finset.filter_true_of_mem (hm s w)]
omit [Nonempty Y] in
theorem fex_mono {s j : ℕ} {f f' : W → DB X Y → ℝ} (h : ∀ w Γ, C.fΨ P Q part s j (w, Γ) ≠ 0 → f w Γ ≤ f' w Γ) :
    C.fex P Q part s j f ≤ C.fex P Q part s j f' := Finset.sum_le_sum fun b _ => by
  by_cases z : C.fΨ P Q part s j b = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (h b.1 b.2 z) (sq_nonneg _)
omit [Nonempty Y] in
theorem fex_sum {ι : Type} (I : Finset ι) (s j : ℕ) (f : ι → W → DB X Y → ℝ) :
    ∑ i ∈ I, C.fex P Q part s j (f i) = C.fex P Q part s j fun w Γ => ∑ i ∈ I, f i w Γ := by
  simp only [fex, Finset.sum_mul]; exact Finset.sum_comm
omit [Nonempty Y] in
theorem fex_lin (s j : ℕ) (a : ℝ) (f g : W → DB X Y → ℝ) :
    a * C.fex P Q part s j f + C.fex P Q part s j g = C.fex P Q part s j fun w Γ => a * f w Γ + g w Γ := by
  simp only [fex, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
omit [Nonempty Y] in
theorem fex_mul (s j : ℕ) (a : ℝ) (f : W → DB X Y → ℝ) :
    a * C.fex P Q part s j f = C.fex P Q part s j fun w Γ => a * f w Γ := by
  simp only [fex, Finset.mul_sum, mul_assoc]
omit [Nonempty Y] in
theorem fex_nonneg (s j : ℕ) {f : W → DB X Y → ℝ} (f0 : ∀ w Γ, 0 ≤ f w Γ) : 0 ≤ C.fex P Q part s j f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (f0 _ _) (sq_nonneg _)
omit [Nonempty Y] in
theorem fex_part (part' : ℕ → W → X → ℕ) (s : ℕ) : C.fex P Q part s 0 = C.fex P Q part' s 0 := by
  funext f; unfold fex; rw [fΨ_zero, fΨ_zero]
theorem flow_entries (s : ℕ) : ∀ w Γ, C.flow P Q s (w, Γ) ≠ 0 →
    (univ.filter fun x => Γ x ≠ none).card ≤ ∑ s' ∈ range s, C.wid s' w := by
  induction s with
  | zero => intro w Γ h; rw [show Γ = _ from C.flow_zero P Q h]; simp
  | succ s ih =>
    intro w Γ h
    obtain ⟨w', a, k⟩ := onFst_ne (b := (w, Γ)) (cut_ne h)
    obtain ⟨Γ', c, k⟩ := onSnd_ne (cut_ne k)
    rw [Finset.sum_congr rfl fun s' m => C.keep _ _ _ a s' (mem_range.1 m), Finset.sum_range_succ]
    exact (entries_bat c).trans (add_le_add (ih _ _ k) (C.ask_le _ _))
/-- The database has no more entries than queries were made. -/
theorem fentries {s j : ℕ} {w : W} {Γ : DB X Y} (h : C.fΨ P Q part s j (w, Γ) ≠ 0) :
    (univ.filter fun x => Γ x ≠ none).card ≤ ∑ s' ∈ range s, C.wid s' w + (C.done part s j w).card := by
  obtain ⟨Γ', c, k⟩ := onSnd_ne h
  exact (entries_bat c).trans (add_le_add (C.flow_entries P Q s _ _ k) le_rfl)

theorem bat_weight (s : ℕ) (A : W → Finset X) {f : W → ℝ} (f0 : ∀ w, 0 ≤ f w) (v : W × DB X Y → ℂ) :
    ∑ b, f b.1 * ‖onSnd (fun w => bat (A w) (C.u s w)) v b‖ ^ 2 ≤ ∑ b, f b.1 * ‖v b‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← nm_sq]
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nm_nonneg _)
    (C.con_u s w (A w) fun Γ => v (w, Γ)) 2) (f0 w)
omit [Nonempty Y] in
theorem cut_weight (P : W × DB X Y → Prop) {f : W → ℝ} (f0 : ∀ w, 0 ≤ f w) (v : W × DB X Y → ℂ) :
    ∑ b, f b.1 * ‖cut P v b‖ ^ 2 ≤ ∑ b, f b.1 * ‖v b‖ ^ 2 := Finset.sum_le_sum fun b _ =>
  mul_le_mul_of_nonneg_left (by unfold cut; split_ifs <;> simp) (f0 _)
/-- Steps do not raise the weight of a basis state of the attacker. -/
theorem fex_step (s j : ℕ) {f : W → ℝ} (f0 : ∀ w, 0 ≤ f w) :
    C.fex P Q part s j (fun w _ => f w) ≤ C.fex P Q part s 0 fun w _ => f w := by
  unfold fex
  rw [fΨ_zero]
  exact C.bat_weight s _ f0 _
/-- A function that later stages keep does not gain weight from batch s to batch s + 1. -/
theorem fex_next (s : ℕ) {f : W → ℝ} (f0 : ∀ w, 0 ≤ f w) (l : C.Kept s f) :
    C.fex P Q part (s + 1) 0 (fun w _ => f w) ≤ C.fex P Q part s 0 fun w _ => f w := by
  unfold fex
  rw [fΨ_zero, fΨ_zero, flow]
  refine (cut_weight _ f0 _).trans (le_trans ?_ ((cut_weight (Q s) f0 _).trans (C.bat_weight s (C.ask s) f0 _)))
  generalize cut (Q s) _ = v
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact Finset.sum_le_sum fun Γ _ => weight_le (C.con (s + 1)) f (l _ s.lt_succ_self) id f0 fun w => v (w, Γ)
/-- (F3), over stages 0 to n - 1. -/
theorem fex_budget (n : ℕ) {f : ℕ → W → ℝ} {c : ℝ} (f0 : ∀ s w, 0 ≤ f s w) (l : ∀ s, C.Kept s (f s))
    (b : ∀ w, ∑ s ∈ range n, f s w ≤ c) (c0 : 0 ≤ c) :
    ∑ s ∈ range n, C.fex P Q part s 0 (fun w _ => f s w) ≤ c := by
  have rest : ∀ t ≤ n, ∀ w, 0 ≤ c - ∑ s ∈ range t, f s w := fun t le w => sub_nonneg.2
    ((Finset.sum_le_sum_of_subset_of_nonneg (range_mono le) fun s _ _ => f0 s w).trans (b w))
  have main : ∀ t ≤ n, ∑ s ∈ range t, C.fex P Q part s 0 (fun w _ => f s w)
      + C.fex P Q part t 0 (fun w _ => c - ∑ s ∈ range t, f s w) ≤ c := fun t => by
    induction t with
    | zero =>
      intro _
      simp only [range_zero, sum_empty, zero_add, sub_zero, fex, fΨ_zero, flow]
      refine (cut_weight _ (f := fun _ => c) (fun _ => c0) _).trans ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      exact mul_le_of_le_one_right c0 (amp_total fun H => C.state_le H 0)
    | succ t ih =>
      intro le
      have a := C.fex_next P Q part t (rest _ le) fun t' lt w' w k => by
        rw [Finset.sum_congr rfl fun s m => l s t' ((Nat.lt_succ_iff.1 (mem_range.1 m)).trans_lt lt) w' w k]
      have e : C.fex P Q part t 0 (fun w _ => c - ∑ s ∈ range t, f s w) = C.fex P Q part t 0 (fun w _ => f t w)
          + C.fex P Q part t 0 (fun w _ => c - ∑ s ∈ range (t + 1), f s w) := by
        simp only [fex, ← Finset.sum_add_distrib, Finset.sum_range_succ]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have := ih (Nat.le_of_succ_le le)
      rw [Finset.sum_range_succ]; linarith
  have z : 0 ≤ C.fex P Q part n 0 fun w _ => c - ∑ s ∈ range n, f s w :=
    Finset.sum_nonneg fun b _ => mul_nonneg (rest _ le_rfl _) (sq_nonneg _)
  linarith [main _ le_rfl]
/-- Lemma 9 from stage s0 to stage s1, for predicates Z s of the log and the database. -/
theorem faccumulate {m : ℕ} (hm : ∀ s w, ∀ x ∈ C.ask s w, part s w x < m) {s0 s1 : ℕ} (le : s0 ≤ s1)
    (Z : ℕ → W → DB X Y → Prop)
    (back : ∀ s ∈ Ico s0 s1, ∀ w' w Γ, C.stage (s + 1) w' w ≠ 0 → P (s + 1) (w', Γ) → Z (s + 1) w' Γ → Z s w Γ)
    {ι : Type} (I : Finset ι) (E : ℕ → ℕ → ι → W → Prop) (l : ∀ s j γ, C.Kept s (E s j γ))
    (cover : ∀ s ∈ Ico s0 s1, ∀ j < m, ∀ w, (C.sub part s j w).Nonempty → ∃ γ ∈ I, E s j γ w)
    (uq : ∀ s j γ γ' w, E s j γ w → E s j γ' w → γ = γ')
    (once : ∀ s j s' j' γ w, E s j γ w → E s' j' γ w → s = s' ∧ j = j')
    (a : ℕ → ℕ → W → DB X Y → ℝ) (a0 : ∀ s j w Γ, 0 ≤ a s j w Γ)
    (ab : ∀ s j w Γ Γ', Off (C.sub part s j w) Γ Γ' → a s j w Γ = a s j w Γ')
    (lk : ∀ s ∈ Ico s0 s1, ∀ j < m, ∀ w Γ0, Lk (Z s w) (bat (C.sub part s j w) (C.u s w))
      (fun Γ => ¬ Z s w Γ ∧ Off (C.sub part s j w) Γ0 Γ) √(a s j w Γ0)) :
    nm (cut (fun b => Z s1 b.1 b.2) (C.flow P Q s1)) ≤ nm (cut (fun b => Z s0 b.1 b.2) (C.flow P Q s0)) +
      ∑ γ ∈ I, √(∑ s ∈ Ico s0 s1, ∑ j ∈ range m,
        C.fex P Q part s j fun w Γ => if E s j γ w then a s j w Γ else 0) := by
  set t : ℕ → ℕ → ι → ℝ := fun s j γ => C.fex P Q part s j fun w Γ => if E s j γ w then a s j w Γ else 0 with ht
  let L : ℕ → ℕ → Option ι → W × DB X Y → Prop := fun s j γ b =>
    ∀ g ∈ γ, ∃ s' j', (s' < s ∨ s' = s ∧ j' < j) ∧ E s' j' g b.1
  have step : ∀ s ∈ Ico s0 s1, ∀ j < m, ∀ c : Option ι → ℝ,
      Parts (insertNone I) (fun b => Z s b.1 b.2) (C.fΨ P Q part s j) (L s j) c →
      Parts (insertNone I) (fun b => Z s b.1 b.2) (C.fΨ P Q part s (j + 1)) (L s (j + 1))
        fun γ => c γ + γ.elim 0 (t s j) := fun s hs j hj c k => by
    rw [fΨ_step]
    refine k.step (E := fun γ b => ∃ g ∈ γ, E s j g b.1) _ (onSnd_con fun w => C.con_u s w _) (fun γ v o b ne => ?_)
      (fun γ b ⟨g, e, k⟩ g' e' => ⟨s, j, Or.inr ⟨rfl, Nat.lt_succ_self j⟩, Option.mem_unique e e' ▸ k⟩)
      (fun γ γ' b ⟨g, e, k⟩ ⟨g', e', k'⟩ => by rw [Option.mem_def.1 e, Option.mem_def.1 e', uq s j g g' b.1 k k'])
      (fun b ne => ?_) fun γ => add_le_add le_rfl ?_
    · obtain ⟨Γ, -, k⟩ := onSnd_ne ne
      refine ⟨fun g e => ?_, fun ⟨g, e, e'⟩ => ?_⟩ <;> obtain ⟨s', j', lt, e⟩ := o _ k g e
      exacts [⟨s', j', by omega, e⟩, by have := once _ _ _ _ _ _ e e'; omega]
    · have ne' : (C.sub part s j b.1).Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => ne (by
        have : onSnd (fun w => bat (C.sub part s j w) (C.u s w)) (cut (fun x => ¬ Z s x.1 x.2) (C.fΨ P Q part s j)) b
            = cut (fun x => ¬ Z s x.1 x.2) (C.fΨ P Q part s j) b := by
          show (bat (C.sub part s j b.1) (C.u s b.1) *ᵥ
            fun Γ => cut (fun x => ¬ Z s x.1 x.2) (C.fΨ P Q part s j) (b.1, Γ)) b.2 = _
          rw [e, bat_empty]; simp
        rw [cut, this, cut]; split_ifs <;> rfl)
      obtain ⟨g, hg, e⟩ := cover s hs j hj b.1 ne'
      exact ⟨some g, some_mem_insertNone.2 hg, g, rfl, e⟩
    · cases γ with
      | none => simp [nm_sq, cut]
      | some γ =>
      rw [nm_fst, ht]
      simp only [fex, Fintype.sum_prod_type, Option.elim]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases e : E s j γ w
      · simp only [e, if_true]
        have k := blocks (P := Z s w) (Q := fun Γ => ¬ Z s w Γ) (T := bat (C.sub part s j w) (C.u s w))
          (fun Γ x => if x ∈ C.sub part s j w then none else Γ x)
          (fun Γ Γ' ne => funext fun x => by split_ifs with c; exacts [rfl, bat_off ne x c]) (a s j w) (a0 s j w)
          (fun Γ0 => (lk s hs j hj w Γ0).mono (fun _ _ _ _ z => z) fun Γ z =>
            ⟨z.1, fun x c => by rw [← z.2]; exact (if_neg c).symm⟩)
          (cut_on (fun Γ => ¬ Z s w Γ) fun Γ => C.fΨ P Q part s j (w, Γ))
        refine le_trans (le_of_eq ?_) (k.trans (Finset.sum_le_sum fun Γ _ => ?_))
        · congr 2; funext Γ; exact if_pos ⟨γ, rfl, e⟩
        · rw [ab s j w _ Γ fun x c => (if_neg c).symm]
          refine mul_le_mul_of_nonneg_left ?_ (a0 _ _ _ _)
          unfold cut; split_ifs <;> simp
      · simp [nm_sq, cut, e]
  have steps : ∀ s ∈ Ico s0 s1, ∀ c : Option ι → ℝ,
      Parts (insertNone I) (fun b => Z s b.1 b.2) (C.fΨ P Q part s 0) (L s 0) c → ∀ j ≤ m,
      Parts (insertNone I) (fun b => Z s b.1 b.2) (C.fΨ P Q part s j) (L s j)
        fun γ => c γ + γ.elim 0 fun g => ∑ j' ∈ range j, t s j' g := fun s hs c k j => by
    induction j with
    | zero => intro _; convert k using 2 with γ; cases γ <;> simp
    | succ j ih =>
      intro le
      convert step s hs j le _ (ih (Nat.le_of_succ_le le)) using 2 with γ
      cases γ <;> simp [Finset.sum_range_succ, add_assoc]
  have all : ∀ s, s0 ≤ s → s ≤ s1 → Parts (insertNone I) (fun b => Z s b.1 b.2) (C.flow P Q s) (L s 0)
      fun γ => γ.elim (nm (cut (fun b => Z s0 b.1 b.2) (C.flow P Q s0)) ^ 2)
        fun g => ∑ s' ∈ Ico s0 s, ∑ j ∈ range m, t s' j g := fun s le => by
    induction s, le using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun γ => γ.elim (cut (fun b => Z s0 b.1 b.2) (C.flow P Q s0)) 0, by simp [sum_insertNone], ?_⟩
      rintro (_ | g)
      exacts [⟨fun _ _ _ e => (by cases e), le_rfl⟩, ⟨fun _ k => absurd rfl k, by simp [nm_zero]⟩]
    | succ s le ih =>
      intro le'
      have hs : s ∈ Ico s0 s1 := mem_Ico.2 ⟨le, le'⟩
      have k := steps s hs _ (C.fΨ_zero P Q part s ▸ ih (Nat.le_of_succ_le le')) m le_rfl
      rw [C.fΨ_last P Q part hm] at k
      let V := (cutHom (P (s + 1))).comp ((onFst (C.stage (s + 1))).comp (cutHom (Q s)))
      have ne : ∀ {v b}, V v b ≠ 0 → P (s + 1) b ∧ ∃ w, C.stage (s + 1) b.1 w ≠ 0 ∧ v (w, b.2) ≠ 0 := fun {v b} k =>
        ⟨cut_on _ _ _ k, (onFst_ne (cut_ne (P := P (s + 1)) k)).imp fun _ k => ⟨k.1, cut_ne (P := Q s) k.2⟩⟩
      refine k.step (E := fun _ _ => False) V (fun v => (cut_le _ _).trans ((onFst_con (C.con _) _).trans (cut_le _ _)))
        (fun γ v o b k => ⟨fun g e => ?_, id⟩) (fun _ _ => False.elim) (fun _ _ _ => False.elim) (fun b k => ?_)
        fun γ => by cases γ <;> simp [nm_sq, cut, Finset.sum_Ico_succ_top le]
      · obtain ⟨-, w, ne, k⟩ := ne k
        obtain ⟨s', j', lt, e⟩ := o _ k g e
        exact ⟨s', j', by omega, (l s' j' g _ (by omega) _ _ ne).symm ▸ e⟩
      · obtain ⟨p, w, ne, k'⟩ := ne (cut_ne k)
        exact absurd (back s hs _ _ _ ne p (cut_on (fun b : W × DB X Y => Z (s + 1) b.1 b.2) _ _ k))
          (cut_on (fun b : W × DB X Y => ¬ Z s b.1 b.2) _ _ k')
  have := (all _ le le_rfl).bound
  rwa [sum_insertNone, Option.elim, Real.sqrt_sq (nm_nonneg _)] at this

/-! ### The run without projections -/
abbrev ex := C.fex (fun _ _ => True) (fun _ _ => True) part
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem LogOnly.kept {α : Type} {s : ℕ} {f : W → α} (l : C.LogOnly s f) : C.Kept s f :=
  fun t lt _ _ k => l _ _ fun s' le => C.keep t _ _ k s' (le.trans_lt lt)
theorem final_eq (Z : DB X Y → Prop) : compressed C.final (fun _ Γ => Z Γ)
    = nm (cut (fun b => Z b.2) (C.flow (fun _ _ => True) (fun _ _ => True) C.S)) ^ 2 := by
  rw [flow_true, compressed_eq]; rfl
/-- Lemma 9 for the whole run and a predicate Z of the database. -/
theorem accumulate {m : ℕ} (hm : ∀ s w, ∀ x ∈ C.ask s w, part s w x < m) {Z : DB X Y → Prop} (z0 : ¬ Z fun _ => none)
    {ι : Type} (I : Finset ι) (E : ℕ → ℕ → ι → W → Prop) (l : ∀ s j γ, C.LogOnly s (E s j γ))
    (cover : ∀ s < C.S, ∀ j < m, ∀ w, (C.sub part s j w).Nonempty → ∃ γ ∈ I, E s j γ w)
    (uq : ∀ s j γ γ' w, E s j γ w → E s j γ' w → γ = γ')
    (once : ∀ s j s' j' γ w, E s j γ w → E s' j' γ w → s = s' ∧ j = j')
    (a : ℕ → ℕ → W → DB X Y → ℝ) (a0 : ∀ s j w Γ, 0 ≤ a s j w Γ)
    (ab : ∀ s j w Γ Γ', Off (C.sub part s j w) Γ Γ' → a s j w Γ = a s j w Γ')
    (lk : ∀ s < C.S, ∀ j < m, ∀ w Γ0, Lk Z (bat (C.sub part s j w) (C.u s w))
      (fun Γ => ¬ Z Γ ∧ Off (C.sub part s j w) Γ0 Γ) √(a s j w Γ0)) :
    √(compressed C.final fun _ Γ => Z Γ) ≤ ∑ γ ∈ I, √(∑ s ∈ range C.S, ∑ j ∈ range m,
      C.ex part s j fun w Γ => if E s j γ w then a s j w Γ else 0) := by
  have := C.faccumulate (fun _ _ => True) (fun _ _ => True) part hm (Nat.zero_le C.S) (fun _ _ => Z)
    (fun _ _ _ _ _ _ _ => id) I E (fun s j γ => (l s j γ).kept) (fun s k => cover s (mem_Ico.1 k).2) uq once a a0 ab
    fun s k => lk s (mem_Ico.1 k).2
  rw [cut_off (v := C.flow _ _ 0) fun b k z => z0 (C.flow_zero _ _ k ▸ z), zero_add, ← range_eq_Ico] at this
  rwa [final_eq, Real.sqrt_sq (nm_nonneg _)]
end Core

end DepthBound
