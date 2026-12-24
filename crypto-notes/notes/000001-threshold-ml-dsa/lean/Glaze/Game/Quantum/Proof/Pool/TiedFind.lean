import Glaze.Game.Quantum.Proof.Pool.TiedCalls
/-! # Measurements of listed commitments, in any order -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ}
/-- Measures the preimages of the commitments in order. -/
def finds (s : Lists Γ) (ys : List (Label Γ × Dig)) : Deep₂ Γ (Lists Γ) := ys.foldlM (fun t y => t.find y.1 y.2) s
theorem finds_nil (s : Lists Γ) : finds s [] = pure s := rfl
theorem finds_cons (s : Lists Γ) (y ys) : finds s (y :: ys) = s.find y.1 y.2 >>= fun t => finds t ys := List.foldlM_cons ..
theorem finds_append (s : Lists Γ) (ys zs) : finds s (ys ++ zs) = finds s ys >>= fun t => finds t zs := List.foldlM_append ..
theorem law_find (s : Lists Γ) (y : Label Γ × Dig) (e : ¬ (s.made y.1 = some y.2 ∨ s.found y ≠ none)) (d : τ) :
    lawWith (deskM g D) (s.find y.1 y.2) (d, ()) = (D.pick y d).map fun r => ({ s with found := update s.found y (some (r.1.map (·.2))) }, r.2, ()) := by
  rw [Lists.find, if_neg e, lawWith_map, lawWith_call]; exact PMF.map_comp ..
theorem find_swap (sw : D.Swaps) (s : Lists Γ) (y z : Label Γ × Dig) (u) :
    lawWith (deskM g D) (s.find y.1 y.2 >>= fun t => t.find z.1 z.2) u = lawWith (deskM g D) (s.find z.1 z.2 >>= fun t => t.find y.1 y.2) u := by
  by_cases ne : y = z
  · rw [ne]
  obtain ⟨d, ⟨⟩⟩ := u
  have skip {y z : Label Γ × Dig} (ne : y ≠ z) (e : s.made y.1 = some y.2 ∨ s.found y ≠ none) :
      (s.find y.1 y.2 >>= fun t => t.find z.1 z.2) = s.find z.1 z.2 >>= fun t => t.find y.1 y.2 := by
    rw [show s.find y.1 y.2 = pure s from if_pos e, pure_bind, Lists.find]
    split_ifs
    · exact (if_pos e).symm
    · rw [bind_map_left, ← bind_pure_comp]
      exact congrArg _ (funext fun c => (if_pos (by simpa only [update_of_ne ne] using e)).symm)
  by_cases a : s.made y.1 = some y.2 ∨ s.found y ≠ none
  · rw [skip ne a]
  by_cases b : s.made z.1 = some z.2 ∨ s.found z ≠ none
  · rw [skip (Ne.symm ne) b]
  have := congrArg (PMF.map fun r => (({ s with found := update (update s.found y (some (r.1.map (·.2)))) z (some (r.2.1.map (·.2))) } : Lists Γ), r.2.2, ()))
    (sw y z d)
  simp only [PMF.map_bind, PMF.map_comp, comp_def] at this
  rw [lawWith_seq, lawWith_seq, law_find s y a, law_find s z b, PMF.bind_map, PMF.bind_map]
  refine .trans (congrArg _ (funext fun r => law_find _ z (by simpa only [update_of_ne (Ne.symm ne)] using b) _)) (this.trans (congrArg _ (funext fun r => ?_)))
  refine .trans ?_ (law_find _ y (by simpa only [update_of_ne ne] using a) _).symm
  simp only [update_comm ne]
theorem law_finds_perm (sw : D.Swaps) {ys zs : List (Label Γ × Dig)} (e : ys.Perm zs) (s : Lists Γ) (u) :
    lawWith (deskM g D) (finds s ys) u = lawWith (deskM g D) (finds s zs) u := by
  induction e generalizing s u with
  | nil => rfl
  | cons y _ ih => simp only [finds_cons, lawWith_seq, ih]
  | swap y z l =>
    rw [finds_cons, finds_cons]; simp only [finds_cons]
    rw [← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc (s.find y.1 y.2), lawWith_seq, lawWith_seq (p := _ >>= _), find_swap sw]
  | trans _ _ a b => exact (a s u).trans (b s u)
/-- What the measurements change. -/
structure Finds (s : Lists Γ) (ys : List (Label Γ × Dig)) (t : Lists Γ) : Prop where
  (made : t.made = s.made) (opened : t.opened = s.opened) (written : t.written = s.written) (seeds : t.seeds = s.seeds)
  old : ∀ y, s.found y ≠ none → t.found y = s.found y
  new : ∀ y, t.found y ≠ none → s.found y ≠ none ∨ y ∈ ys ∧ s.made y.1 ≠ some y.2
  all : ∀ y ∈ ys, s.made y.1 = some y.2 ∨ t.found y ≠ none
theorem leaves_find (s : Lists Γ) (y : Label Γ × Dig) : Leaves (Finds s [y]) (s.find y.1 y.2) := by
  unfold Lists.find
  split_ifs with e
  · exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .inl, by simpa using e⟩
  · refine Hybrid.leaves_map fun c => ⟨rfl, rfl, rfl, rfl, fun z hz => update_of_ne (fun (x : z = y) => e (.inr (by subst x; exact hz))) .., fun z hz => ?_, by simp⟩
    by_cases x : z = y
    · exact .inr ⟨by simp [x], x ▸ fun u => e (.inl u)⟩
    · exact .inl (by simpa only [update_of_ne x] using hz)
theorem leaves_finds (s : Lists Γ) (ys) : Leaves (Finds s ys) (finds s ys) := by
  induction ys generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .inl, by simp⟩
  | cons y ys ih =>
    rw [finds_cons]
    refine Hybrid.leaves_bind' (leaves_find s y) fun t a => leaves_imp (ih t) fun t' b =>
      ⟨b.made.trans a.made, b.opened.trans a.opened, b.written.trans a.written, b.seeds.trans a.seeds,
        fun z hz => (b.old z (a.old z hz ▸ hz)).trans (a.old z hz), fun z hz => ?_, fun z hz => ?_⟩
    · rcases b.new z hz with x | x
      · exact (a.new z x).imp_right fun u => ⟨List.mem_cons.2 (.inl (List.mem_singleton.1 u.1)), u.2⟩
      · exact .inr ⟨List.mem_cons_of_mem _ x.1, a.made ▸ x.2⟩
    · rcases List.mem_cons.1 hz with rfl | x
      · exact (a.all z (List.mem_singleton_self _)).imp_right fun u => b.old z u ▸ u
      · exact a.made ▸ b.all z x
/-- Honest commitments are not measured. -/
theorem law_finds_filter (made) (ys) (s : Lists Γ) (e : s.made = made) (u) :
    lawWith (deskM g D) (finds s ys) u = lawWith (deskM g D) (finds s (ys.filter fun y => made y.1 ≠ some y.2)) u := by
  induction ys generalizing s u with
  | nil => rfl
  | cons y ys ih =>
    by_cases x : made y.1 = some y.2
    · rw [List.filter_cons_of_neg (by simpa using x), finds_cons, show s.find y.1 y.2 = pure s from if_pos (.inl (e ▸ x)), pure_bind, ih s e]
    · rw [List.filter_cons_of_pos (by simpa using x), finds_cons, finds_cons, lawWith_seq, lawWith_seq]
      exact bind_congr_support _ fun r hr => ih _ ((lawWith_leaves (leaves_find s y) u r hr).made.trans e) _
theorem inside_finds {ι : Type} (f : ι → Label Γ × Dig) (l : List ι) (s : Lists Γ) :
    l.foldlM (fun t x => inside (V := V) (t.find (f x).1 (f x).2)) s = inside (finds s (l.map f)) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldlM_cons, List.map_cons, finds_cons, inside, inside, via_bind]; exact congrArg _ (funext ih)
/-- The bureau after the measurements. -/
def Bureau.heard (b : Bureau Γ) (ys : List (Label Γ × Dig)) (t : Lists Γ) : Bureau Γ := { b with toLists := t, listed := {y | y ∈ ys ∨ y ∈ b.listed} }
theorem law_hold (b : Bureau Γ) (kind id S cms) (u) : lawWith (deskL g D) ((kit₂ C).raise (b.hold 6 kind id S cms)) u =
    (lawWith (deskM g D) (finds b.toLists (S.toList.map fun l => ((kind, id, l), cms l))) u).map fun r =>
      (b.heard (S.toList.map fun l => ((kind, id, l), cms l)) r.1, r.2) := by
  rw [law_raise, Bureau.hold, if_pos (by decide)]
  generalize S.toList = ls
  induction ls generalizing b u with
  | nil => exact .trans (by simp [Bureau.heard]) (PMF.pure_map ..).symm
  | cons l ls ih =>
    rw [List.foldlM_cons, List.map_cons, finds_cons, lawWith_seq, lawWith_map, law_deepL, PMF.bind_map, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => (ih _ _).trans (congrArg (PMF.map · _) (funext fun r => ?_)))
    simp only [Bureau.heard, Set.mem_insert_iff, List.mem_cons, or_assoc, or_left_comm]
end Glaze.Game.Quantum.Pool
