import Ml87.Glaze.Centred.Proof.Plants.RareOps
-- A copy of `Glaze.Centred.Proof.Plants.RareWorld` at the constants of ML-DSA-87.
/-! # Before its shift, a deal shows only its early values and the verdicts -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rarely
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr j : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X' : Fin R → Full Γ} {k : Fin R}

theorem mem_under {y s r} (hr : r ∈ (under (D := D) test C n Qr j z u X y s).support) : r.elim (· = true → y = .stop true) fun r =>
    (∃ x, y = .safe x) ∧ r.2.2 = s.2 ∨ ∃ x, ∃ e : y = .ext x, ∃ a ∈ (outside test C n Qr X x s.2).support, r.2.2 = a.2 := by
  rcases y with x | x | v
  · simp only [under, world] at hr; split at hr
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl ⟨⟨x, rfl⟩, rfl⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact nofun
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨x, rfl, a, ha, rfl⟩
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact congrArg _
/-- A quiet program does not end with the verdict true. -/
theorem reach_quiet {P : α → Prop} {p : Code π D R α} (t : Quiet P p) (s) :
    ∀ r ∈ (ends (under test C n Qr j z u X) p s).support, r.elim (¬ · = true) (P ·.1) := fun r hr => by
  have := t.reach (B := (· = true)) (I := fun _ => True) (fun x s r o _ hr => ?_) trivial r hr
  · cases r <;> [exact this; exact this.1]
  · have := mem_under hr
    cases r <;> [exact fun b => o (this b ▸ trivial); trivial]
theorem val_quiet {P : α → Prop} {p : Code π D R α} (t : Quiet P p) (F s) :
    val (under test C n Qr j z u X) early₁ p F s = val (under test C n Qr j z u X) (fun _ => 0) p F s :=
  mean_congr _ fun r hr => by have := reach_quiet t s r hr; cases r <;> [exact ind_neg this; rfl]
/-- The key `k` has no state yet. -/
def Unset (k : Fin R) (s : Safe π Γ R₀ × Outer D R) : Prop := s.2.1 k = none
theorem unset_keeps {y s r} (o : ¬ Shifts k y) (i : Unset k s) (hr : .inr r ∈ (under (D := D) test C n Qr j z u X y s).support) : Unset k r.2 := by
  obtain ⟨-, e⟩ | ⟨x, rfl, a, ha, e⟩ := mem_under hr
  · exact (congrArg (fun o : Outer D R => o.1 k) e).trans i
  refine (congrArg (fun o : Outer D R => o.1 k) e).trans ?_
  rcases x with x | x <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  swap
  · exact i
  rcases x with x | ⟨k', x | x⟩
  · obtain ⟨c, -, rfl⟩ := mem_lawWith_map.1 hb; exact i
  swap
  · cases mem_lawWith_pure.1 hb; exact i
  obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hb
  by_cases e : k = k'
  swap
  · exact (update_of_ne e ..).trans i
  subst e
  refine (update_self ..).trans ?_
  rw [show s.2.1 k = none from i] at hc
  rcases x with x | w
  · cases x with
    | oracle => obtain ⟨d, -, rfl⟩ := mem_lawWith_map.1 hc; rfl
    | _ => cases mem_lawWith_pure.1 hc; rfl
  · exact (o ⟨w, rfl⟩).elim
section
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (M : Model S) (start start' : Pair → _)
theorem idle_same (x : Move S) : shifting M C start (.inl x) none = shifting M C start' (.inl x) none := rfl
theorem shift_none (w : Pair) : shifting M C start (.inr w) none = pure (some ((start w).1, fun i => if i ∈ C then some ((start w).2.1 i) else none),
    some ⟨⟨(start w).1, C.toList.map .corrupt⟩, (start w).2.1, (start w).2.2⟩) := rfl
end
theorem offering_move (Y : Fin R → Drawn Γ.ρ) (r x g) : offering (D := D) test C n Qr Y (.inr (r, .inl x)) g =
    (fun y => (y.1, update g r y.2)) <$> shifting (model₇ D n.Qa n.Qs Qr) C ((signing D).begun (Y r)) x (g r) := rfl
theorem offering_verdict (Y : Fin R → Drawn Γ.ρ) (r i g) : offering (D := D) test C n Qr Y (.inr (r, .inr i)) g = pure (i ∉ C → Clear Γ.Δ test (Y r).2.1 i, g) := rfl
theorem unset_same {a a' : Full Γ} (v : Clear Γ.Δ test a.1.2.1 = Clear Γ.Δ test a'.1.2.1) {y s} (o : ¬ Shifts k y) (i : Unset k s) :
    under (D := D) test C n Qr j z u (update X k a) y s = under test C n Qr j z u (update X k a') y s := by
  rcases y with x | x | v
  · rfl
  swap
  · rfl
  refine congrArg (PMF.map _) ?_
  rcases x with x | ⟨k', f⟩
  · refine congrArg (fun p => (lawWith (ro laws₇) p s.2.2).map _) ?_
    rcases x with x | ⟨k', x | l⟩
    · rfl
    all_goals by_cases e : k' = k
    · subst e
      rw [offering_move, offering_move, show s.2.1 k' = none from i]
      rcases x with x | w
      exacts [congrArg _ (idle_same ..), (o ⟨w, rfl⟩).elim]
    · rw [offering_move, offering_move, update_of_ne e, update_of_ne e]
    · subst e; rw [offering_verdict, offering_verdict, update_self, update_self, v]
    · rw [offering_verdict, offering_verdict, update_of_ne e, update_of_ne e]
  · refine congrArg (fun p => (lawWith (ro laws₇) p s.2.2).map _) ?_
    by_cases e : k' = k
    · subst e; rw [show s.2.1 k' = none from i]; rfl
    · rw [update_of_ne e, update_of_ne e]
/-- The value of `t` after the shift `w`. -/
def shifted (a : Full Γ) (w : Pair) : Common.Vec 8 Fq := image a.1.1.2 (shift a.1.2.1 w).secret
theorem val_shift {s} (i : Unset k s) (w) : ∃ (y : Option (Input (signing D).scheme)) (s' : Safe π Γ R₀ × Outer D R), y.elim 0 (·.1.1.2) = shifted (X k) w ∧
    ∀ E F, val (under test C n Qr j z u X) E (move k (.inr w)) F s = F (y, s') := by
  let b := (signing D).begun (X k).1 w
  refine ⟨some (b.1, fun i => if i ∈ C then some (b.2.1 i) else none), (s.1, update s.2.1 k (some ⟨⟨b.1, C.toList.map .corrupt⟩, b.2.1, b.2.2⟩), s.2.2), rfl, fun E F => ?_⟩
  refine (val_call _).trans ((mean_map ..).trans ((mean_map ..).trans ?_))
  rw [offering_move, show s.2.1 k = none from i, shift_none, map_pure, mean_lawWith_pure]
  rfl

variable {μ : PMF (Full Γ)} {cls : Full Γ → Prop} (v : ∀ a a', cls a → cls a' → Clear Γ.Δ test a.1.2.1 = Clear Γ.Δ test a'.1.2.1)
include v
/-- A program that names no shift of `k` runs alike for all deals of a class. -/
theorem swap {P : α → Prop} {p : Code π D R α} (t : Tame (Shifts k) P p) {G : Full Γ → α × Safe π Γ R₀ × Outer D R → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ r, P r.1 → Unset k r.2 → mean μ (fun a => ind (cls a) * G a r) ≤ b) {s} (i : Unset k s) :
    mean μ (fun a => ind (cls a) * val (under test C n Qr j z u (update X k a)) (fun _ => 0) p (G a) s) ≤ b := by
  by_cases c : ∃ a, cls a
  swap
  · exact (mean_le _ fun a _ => by rw [ind_neg fun e => c ⟨a, e⟩, zero_mul]).trans zero_le
  obtain ⟨a₀, c⟩ := c
  have e (a) : ind (cls a) * val (under test C n Qr j z u (update X k a)) (fun _ => 0) p (G a) s =
      mean (ends (under test C n Qr j z u (update X k a₀)) p s) fun r => ind (cls a) * Sum.elim (fun _ => 0) (G a) r := by
    by_cases d : cls a
    · rw [mean_mul, val, t.same (I := Unset k) (fun _ _ => unset_same (v a a₀ d c)) (fun _ _ _ => unset_keeps) i]
    · simp [ind_neg d]
  simp only [e]
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  have := t.reach (B := fun _ => False) (I := Unset k) (fun x s r o i hr => by cases r <;> [exact id; exact unset_keeps o i hr]) i r hr
  rcases r with r | r
  · simp
  · exact h r this.1 this.2
/-- A guess among `Q` records. -/
theorem Guess.le {S : Set Record} {P : α → Prop} {p p' : Code π D R α} (g : Guess k S P p p') {M : ℝ≥0∞} {Q : ℕ} (few : S.encard ≤ Q)
    (hM : ∀ w t, mean μ (fun a => ind (cls a ∧ shifted a w = t)) ≤ M) {s} (i : Unset k s) :
    mean μ (fun a => ind (cls a) * val (under test C n Qr j z u (update X k a)) early₁ p (fun _ => 0) s) ≤ Q * M := by
  induction g generalizing s with
  | halt => exact (mean_le _ fun a _ => by rw [val_quiet (P := fun _ => True) quiet_stop]; exact mul_le_of_le_one_of_le (ind_le_one _) (val_le _ (by simp) (by simp))).trans zero_le
  | shift w f q =>
    lift S to Finset Record using Set.finite_of_encard_le_coe few
    refine le_trans (mean_mono _ fun a _ => ?_) ((mean_ind_exists_le S μ fun x a => cls a ∧ shifted a w = x.t).trans
      ((sum_le_card_nsmul _ _ M fun x _ => hM w x.t).trans ?_))
    · obtain ⟨y, s', e, h⟩ := val_shift (test := test) (C := C) (n := n) (Qr := Qr) (j := j) (z := z) (u := u) (X := update X k a) i w
      rw [val_seq, h, e, update_self]
      by_cases d : cls a
      swap
      · simp [ind_neg d]
      rw [ind_pos d, one_mul, stopIf]; split
      · next c => obtain ⟨x, m, c⟩ := c; rw [ind_pos ⟨x, m, d, c.symm⟩]; exact val_le _ (fun _ => ind_le_one _) (by simp)
      · rw [pure_bind, val_quiet (q y)]; exact (val_le _ (by simp) (by simp)).trans zero_le
    · rw [nsmul_eq_mul]; gcongr; exact_mod_cast few
  | first q f f' t _ ih =>
    simp only [val_seq, val_quiet t]
    exact swap v (t.fewer fun _ ⟨w, e⟩ => e ▸ trivial) (fun r _ i => ih r.1 i) i

end Glaze.Game.Generated.Plants.Rarely
