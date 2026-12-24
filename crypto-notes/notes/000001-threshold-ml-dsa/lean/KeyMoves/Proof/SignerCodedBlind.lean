import KeyMoves.Proof.SignerCodedLate
import MoulinTables.Proof.Ruled.Table

/-! # The simulators of all books are one simulator -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables
open MoulinCores (Chal bits)
open Nat (pair unpair)
open scoped ENNReal
variable {p : Profile} {rank : Mat → Moulin.Digits → Fin 16 → Fin 8192}

abbrev Dark (rank : Mat → Moulin.Digits → Fin 16 → Fin 8192) := Blind mixed (common rank)
/-- The common state holds the state of the book under its names, with faces for the kits in `K`. -/
structure Shows (b : Slot p rank) (K : Set Name) (t : Blind (three p.seeds) p) (S : Dark rank) : Prop where
  covers : ∀ a, fit b.size (S.covers (pair b.c a)) = t.covers a
  faces : ∀ κ, pair b.c κ ∈ K → S.faces (pair b.c κ) = ⟨b.size, t.faces κ⟩
  ahead : ∀ a, S.ahead (pair b.c a) = t.ahead a
  plans : ∀ κ, S.plans (pair b.c κ) = (t.plans κ).map fun y => (pair b.c y.1, y.2)
  shifts : ∀ z, S.shifts (b.point z) = t.shifts z
/-- The states agree outside the book number `c`. -/
structure Aside (c : ℕ) (S S' : Dark rank) : Prop where
  covers : ∀ n, ¬ Mine c n → S'.covers n = S.covers n
  faces : ∀ n, ¬ Mine c n → S'.faces n = S.faces n
  ahead : ∀ n, ¬ Mine c n → S'.ahead n = S.ahead n
  plans : ∀ n, ¬ Mine c n → S'.plans n = S.plans n
  shifts : ∀ z, ¬ Mine c z.2.1.coin → S'.shifts z = S.shifts z
variable {b : Slot p rank} {K K' : Set Name} {t : Blind (three p.seeds) p} {S S' S₀ : Dark rank}
theorem Shows.aside (h : Shows b K t S) {c} (n : b.c ≠ c) (a : Aside c S S') (e : ∀ n, ¬ Mine c n → n ∈ K' → n ∈ K) : Shows b K' t S' :=
  have o := other_pair n
  ⟨fun _ => a.covers _ (o _) ▸ h.covers _, fun _ w => (a.faces _ (o _)).trans (h.faces _ (e _ (o _) w)), fun _ => (a.ahead _ (o _)).trans (h.ahead _),
    fun _ => (a.plans _ (o _)).trans (h.plans _), fun _ => (a.shifts _ (o _)).trans (h.shifts _)⟩

theorem mean_both {α β γ : Type} (l : PMF α) {f : α → PMF β} {g : α → PMF γ} {φ ψ} (h : ∀ a, mean (f a) φ ≤ mean (g a) ψ) :
    mean (l >>= f) φ ≤ mean (l >>= g) ψ := by
  rw [mean_bind', mean_bind']; exact mean_mono _ fun a _ => h a
theorem Shows.walk (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) (made : ∀ x ∈ xs, pair b.c x.kit ∈ K) {φ ψ}
    (next : ∀ w t' S', Shows b K t' S' → Aside b.c S₀ S' → ψ (w, S') ≤ φ (w, t')) (i live) (h : Shows b K t S) (a : Aside b.c S₀ S) :
    mean (blindWalk A (b.list l) κ (xs.map (place b.c)) i live S) ψ ≤ mean (blindWalk A l κ xs i live t) φ := by
  induction xs generalizing i live t S φ ψ with
  | nil => simp only [List.map_nil, blindWalk, mean_pure']; exact next _ _ _ h a
  | cons x xs ih =>
    have e₁ : Ruled.look S.shifts (κ, b.list l, i) = Ruled.look t.shifts (κ, l, i) := congrArg (Option.elim · _ _) (h.shifts (κ, l, i))
    have e₂ : S.ahead (place b.c x).attempt = t.ahead x.attempt := h.ahead _
    have e₃ (c D) : passRate (fit (S.faces (place b.c x).kit).1 (S.covers (place b.c x).attempt)) (S.faces (place b.c x).kit).2 c D =
        passRate (t.covers x.attempt) (t.faces x.kit) c D := by
      rw [show S.faces (place b.c x).kit = _ from h.faces _ (made x List.mem_cons_self), ← h.covers]; rfl
    have tail (y o D) (u : Bool) (g : Prop) [Decidable g] (lv) : mean (blindWalk A (b.list l) κ (xs.map (place b.c)) (i + 1) lv { S with
          shifts := update S.shifts (κ, b.list l, i) (some y)
          plans := if g then update S.plans (place b.c x).kit (some ((place b.c x).attempt, (t.ahead x.attempt).chal.getD 0, D, u)) else S.plans })
          (fun w => ψ (opened A l x y o :: w.1, w.2)) ≤ mean (blindWalk A l κ xs (i + 1) lv { t with
          shifts := update t.shifts (κ, l, i) (some y)
          plans := if g then update t.plans x.kit (some (x.attempt, (t.ahead x.attempt).chal.getD 0, D, u)) else t.plans })
          fun w => φ (opened A l x y o :: w.1, w.2) := by
      refine ih (fun y hy => made y (List.mem_cons_of_mem _ hy)) (fun w t' S' => next (opened A l x y o :: w) t' S') _ _ ?_ ?_
      · refine { h with shifts := update_along b.point_inj (j := id) h.shifts (κ, l, i) _, plans := ?_ }
        dsimp only; split_ifs
        exacts [update_along (pair_inj _) (j := Option.map _) h.plans x.kit (some (x.attempt, _)), h.plans]
      · refine { a with shifts := fun z e => (update_of_ne (by rintro rfl; exact e (mine_pair ..)) ..).trans (a.shifts z e), plans := fun n e => ?_ }
        dsimp only; split_ifs
        exacts [(update_of_ne (Mine.ne e _) ..).trans (a.plans n e), a.plans n e]
    cases live <;> simp only [List.map_cons, blindWalk, Ruled.lookUp_eq, mean_bind', mean_map, mean_pure', e₁, e₂, e₃, Slot.opened_eq, if_true, if_false,
      Bool.false_eq_true]
    · exact mean_mono _ fun y _ => mean_mono _ fun o _ => mean_mono _ fun D _ => mean_mono _ fun u _ => tail y o D u _ _
    · exact mean_mono _ fun y _ => mean_mono _ fun D _ => mean_mono _ fun u _ => tail y _ D u _ _

theorem Shows.answer (h : Shows b K t S) (ball) (k : Public) {x : Use₃ p} (ready : Ready K (b.send x)) (φ : x.Shown × Blind (three p.seeds) p → ℝ≥0∞)
    (ψ : (b.send x).Shown × Dark rank → ℝ≥0∞)
    (next : ∀ r w t' S', Shows b (grown K (b.send x)) t' S' → Aside b.c S S' → ψ ((b.forth x r, w), S') ≤ φ ((r, w), t')) :
    mean (blind ball k (b.send x) S) ψ ≤ mean (blind ball k x t) φ := by
  have a : Aside b.c S S := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have i := pair_inj b.c
  cases x with
  | key | coin => exact (mean_pure' ..).trans_le ((next _ _ _ _ h a).trans (Eq.ge (mean_pure' ..)))
  | nonce n v =>
    simp only [blind, Slot.send, Functor.map_map]
    refine mean_two _ fun r => next _ _ _ _ { h with covers := fun m => ?_ } { a with covers := fun _ e => update_of_ne (Mine.ne e _) .. }
    by_cases c : m = n
    · subst c; simp only [update_self, fit_same]
    · simp only [update_of_ne c, update_of_ne (i.ne c), h.covers]
  | kit n v =>
    simp only [blind, Slot.send, Functor.map_map]
    refine mean_two _ fun r => next _ _ _ _ { h with faces := fun m e => ?_ } { a with faces := fun _ e => update_of_ne (Mine.ne e _) .. }
    by_cases c : m = n
    · subst c; simp only [update_self]
    · simp only [update_of_ne c, update_of_ne (i.ne c), h.faces m (e.resolve_left (i.ne c))]
  | commit n v =>
    refine mean_both _ fun o => mean_both _ fun e => mean_both _ fun z => mean_both _ fun Ω => ?_
    refine (mean_pure' ..).trans_le (le_trans (next _ _ _ _ ?_ ?_) (Eq.ge (mean_pure' ..)))
    exacts [{ h with ahead := update_along i (j := id) h.ahead n _ }, { a with ahead := fun _ e => update_of_ne (Mine.ne e _) .. }]
  | plus κ l j =>
    have e : Ruled.look S.shifts (κ, b.list l, j) = Ruled.look t.shifts (κ, l, j) := congrArg (Option.elim · _ _) (h.shifts (κ, l, j))
    simp only [blind, Slot.send, Ruled.lookUp_eq, e, ← PMF.monad_map_eq_map, Functor.map_map]
    exact mean_two _ fun y => next _ _ _ _ { h with shifts := update_along b.point_inj (j := id) h.shifts (κ, l, j) _ }
      { a with shifts := fun z e => update_of_ne (by rintro rfl; exact e (mine_pair ..)) .. }
  | complete l =>
    refine mean_both _ fun κ => (Common.mean_map' ..).trans_le (le_trans ?_ (Common.mean_map' ..).ge)
    rw [show (b.list l).positions = l.positions.map (place b.c) from rfl, ← List.map_take]
    refine Shows.walk _ l κ _ (fun x hx => ready _ (List.mem_map_of_mem (List.mem_of_mem_take hx))) ?_ 0 true h a
    exact next κ
  | mask n κ c =>
    simp only [blind, Slot.send, h.plans]
    refine mean_two _ fun D => le_of_eq_of_le (congrArg (fun y => ψ ((y, []), S)) ?_) (next _ _ _ _ h a)
    cases t.plans κ <;> simp [Slot.forth] <;> rfl
  | verdict n κ c D =>
    refine (mean_pure' ..).trans_le (le_trans (le_of_eq_of_le (congrArg (fun y => ψ ((y, []), S)) ?_) (next _ _ _ _ h a)) (Eq.ge (mean_pure' ..)))
    rw [h.plans, h.ahead]
    cases t.plans κ <;> rfl

variable {ι : Type} {s : ι → KeyMoves.Crew} (ball : Seed → Out) (k : Public) (b : (i : ι) → Slot (s i).p rank) {T : Set ι}
theorem blinds_le (inj : ∀ i ∈ T, ∀ j ∈ T, (b i).c = (b j).c → i = j) (D : Viewer s) (z : (i : ι) → Blind (three (s i).p.seeds) (s i).p) (S : Dark rank)
    (K : Set Name) (only : Only (·.1 ∈ T) D) (shows : ∀ i ∈ T, Shows (b i) K (z i) S) :
    worth (blind ball k) (fun _ => True) (coded b D K) S ≤ worth (joint fun i => through (blind (p := (s i).p) ball k)) (fun _ => ∀ _ : ι, True) D z := by
  induction D generalizing z S K with
  | ret w => rw [coded, worth_ret, worth_ret]; exact ind_mono fun e => ⟨e.1, fun _ => trivial⟩
  | draw q f ih => rw [coded, worth_draw, worth_draw]; exact mean_mono _ fun y hy => ih y z S K (only y hy) shows
  | ask x f ih =>
    obtain ⟨i, x⟩ := x
    rw [coded]
    split_ifs with ready
    swap
    · rw [worth_ret, ind_neg fun e => e.1]; exact zero_le
    rw [worth_ask, worth_ask]
    simp only [joint, through, Common.mean_map']
    refine (shows i only.1).answer ball k ready _ _ fun r w t' S' h a => ?_
    rw [Slot.back_forth]
    refine ih _ _ _ _ (only.2 _) fun j hj => ?_
    by_cases c : j = i
    · subst c; rwa [update_self]
    · rw [update_of_ne c]
      refine (shows j hj).aside (fun z => c (inj j hj i only.1 z)) a fun n e w => ?_
      cases x <;> first | exact w | exact w.resolve_left (Mine.ne e _)

end ManyBooks
