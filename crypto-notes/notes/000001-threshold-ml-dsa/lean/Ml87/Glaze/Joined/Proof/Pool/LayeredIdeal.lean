import Ml87.Glaze.Joined.Proof.Pool.LayeredRel
-- A copy of `Glaze.Joined.Proof.Pool.LayeredIdeal` at the constants of ML-DSA-87.
/-! # The calls of cheaters on the session and the board -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {z w : Board Γ} {c : Option (Party Γ.ρ)}

section
variable {α ι : Type} {φ : α → α} {a a' o o' : Option α} {y : α} {p : Prop} {f f' : ι → Option α} {r x : ι}
theorem ite_or_map {_ : Decidable p} (e : a' = a.map φ) (e' : o' = o.map φ) : (if p then a'.or o' else a') = (if p then a.or o else a).map φ := by
  subst e e'; split_ifs
  · cases a <;> rfl
  · rfl
theorem ite_or_old {_ : Decidable p} (ne : p → o ≠ some y) (h : (if p then a.or o else a) = some y) : a = some y := by
  cases a
  · split_ifs at h with m; exact absurd h (ne m)
  · rwa [Option.some_or, ite_self] at h
theorem update_or (f : ι → Option α) {_ : DecidableEq ι} (o) : update f r ((f r).or o) x = if x = r then (f x).or o else f x := by
  split_ifs with e
  · subst e; exact update_self ..
  · exact update_of_ne e ..
theorem update_or_map {_ : DecidableEq ι} (e : f' x = (f x).map φ) (e' : o' = o.map φ) : update f' r ((f' r).or o') x = (update f r ((f r).or o) x).map φ := by
  rw [update_or, update_or]; exact ite_or_map e e'
theorem update_or_old {_ : DecidableEq ι} (ne : x = r → o ≠ some y) (h : update f r ((f r).or o) x = some y) : f x = some y := ite_or_old ne ((update_or ..).symm.trans h)
variable {d : α} {b b' : Option (Option (Option (Party Γ.ρ) × α))}
theorem strip_bad (hc : ∀ i ∈ c, i ∈ C) (y : α) : strip C d (c, y) = (c, y) := by rw [strip, if_pos hc]
theorem owned (e : b' = b.map (Option.map (strip C d))) (hc : ∀ i ∈ c, i ∈ C) (y) : b' = some (some (c, y)) ↔ b = some (some (c, y)) := by
  subst e
  rcases b with _ | _ | ⟨c', e'⟩
  · simp
  · simp
  · by_cases a : c' = c
    · subst a; simp [strip_bad hc]
    · simp [strip, a]
theorem own (e : b' = b.map (Option.map (strip C d))) (c) : (∃ y, b' = some (some (c, y))) ↔ ∃ y, b = some (some (c, y)) := by
  subst e; rcases b with _ | _ | ⟨c', e'⟩ <;> simp [strip]
theorem free (e : b' = b.map (Option.map (strip C d))) : (∀ i y, b' ≠ some (some (some i, y))) ↔ ∀ i y, b ≠ some (some (some i, y)) :=
  forall_congr' fun i => by simpa using (own e (some i)).not
end
theorem Boards.prove (h : Boards C z w) (y) (a b : ℤ) :
    Boards C { z with proved := update z.proved y (some a) } { w with proved := update w.proved y (some b) } := by
  refine ⟨h.bound, h.keyed, fun x => ?_, h.tied⟩
  by_cases e : x = y
  · subst e; simp
  · simp only [update_of_ne e, h.proved]
theorem cp_board (h : Boards C z w) (hc : ∀ i ∈ c, i ∈ C) (x : Post Γ) :
    Cp (fun r r' => r.1 = r'.1 ∧ Boards C r.2 r'.2 ∧ ∀ l ∉ C, ∀ id, Kept z r.2 id l) (board (fun _ => ν) (· ∈ C) c x z) (board (fun _ => ν) (· ∈ C) c x w) := by
  have ne {α : Type} : ∀ l ∉ C, ∀ e e' : α, some (some (c, e)) ≠ some (some (some l, e')) := fun l hl e e' a => by
    cases a; exact hl (hc l rfl)
  have same : Boards C z w ∧ ∀ l ∉ C, ∀ id, Kept z z id l := ⟨h, fun _ _ _ => Kept.refl ..⟩
  have bad : ¬ ∃ i ∈ c, i ∉ C := fun ⟨i, a, b⟩ => b (hc i a)
  cases x with
  | commit id B κ μ e =>
    cases c with
    | none => exact .pure ⟨rfl, same⟩
    | some i =>
      refine Cp.maps _ fun x _ => ⟨rfl, ⟨fun r => ite_or_map (h.bound r) ?_, fun r => update_or_map (h.keyed r) ?_, h.proved, h.tied⟩, fun l hl _ =>
        ⟨fun _ _ _ _ => ite_or_old fun _ => ne l hl _ _, fun _ _ _ => update_or_old fun _ => ne l hl _ _⟩⟩ <;> simp only [Option.map_some, strip_bad hc]
  | bind id l x y k =>
    simp only [board]
    split_ifs with m
    swap; · exact .pure ⟨trivial, same⟩
    refine .pure ⟨trivial, ⟨fun r => ite_or_map (h.bound r) ?_, fun r => update_or_map (h.keyed r) ?_, h.proved, h.tied⟩, fun l hl _ =>
      ⟨fun _ b _ _ => ite_or_old fun _ => ?_, fun _ _ _ => update_or_old fun _ => ?_⟩⟩
    · cases y r.2.2.1 <;> simp only [Option.map_some, Option.map_none, strip_bad hc]
    · cases k <;> simp only [Option.map_some, Option.map_none, strip_bad hc]
    · dsimp only; cases y b
      · nofun
      · exact ne l hl _ _
    · cases k
      · nofun
      · exact ne l hl _ _
  | accept id l x =>
    exact .pure ⟨rfl, ⟨fun r => ite_or_map (h.bound r) rfl, fun r => update_or_map (h.keyed r) rfl,
      h.proved, h.tied⟩, fun l hl _ => ⟨fun _ _ _ _ => ite_or_old (by simp), fun _ _ _ => update_or_old (by simp)⟩⟩
  | prove r s a mine =>
    simp only [board, if_neg bad, owned (h.bound r) hc, free (h.bound r), dite_eq_ite]
    by_cases m : ∃ x y, z.bound r = some (some (c, y)) ∧ y.Proves x s a
    · rw [if_pos m, if_pos m]; refine Cp.maps _ fun _ _ => ⟨rfl, ?_⟩
      dsimp only; split_ifs; exacts [same, ⟨h.prove .., same.2⟩]
    · rw [if_neg m, if_neg m]
      by_cases m' : c = none ∧ r.2.1 ∉ C ∧ ∀ i y, z.bound r ≠ some (some (some i, y))
      · simp only [if_pos m', reduceCtorEq, if_false]; exact .pure ⟨rfl, h.prove .., same.2⟩
      · simp only [if_neg m', if_true]; exact .pure ⟨rfl, same⟩
  | verify r s => exact .pure ⟨by simp only [ne_eq, h.proved], same⟩
  | proveKey r s =>
    simp only [board, owned (h.keyed r) hc, free (h.keyed r)]
    split_ifs
    · exact .pure ⟨decide_eq_decide.2 Iff.rfl, ⟨h.bound, h.keyed, h.proved, congrArg (insert _) h.tied⟩, same.2⟩
    · exact .pure ⟨decide_eq_decide.2 Iff.rfl, same⟩
  | verifyKey r s => exact .pure ⟨by simp only [h.tied], same⟩

variable {f : Sid → Option (Late Γ)} {bad : Party Γ.ρ → Prop}
theorem Later.set {id o} (h : ∀ P, f id = some P →
    ∃ P', o = some P' ∧ P'.set = P.set ∧ P'.order = P.order ∧ P.taken ⊆ P'.taken ∧ P.sealed ⊆ P'.sealed ∧ ∀ u, P.shares = some u → P'.shares = some u) :
    Later f (update f id o) := fun id' P e => by
  by_cases a : id' = id
  · subst a; rw [update_self]; exact h P e
  · rw [update_of_ne a]; exact Later.refl f id' P e
theorem later_net (x) : ∀ r ∈ ((late Γ).net bad x f).support, Later f r.2 := by
  intro r hr
  cases x <;> simp only [] at hr
  case finish id named =>
    rcases e : f id with _ | P
    · rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .refl _
    simp only [e, Option.bind_eq_bind, Option.bind_some] at hr
    rcases a : P.due with _ | due <;> rw [a] at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact .refl _
    rcases b : P.vouched P.last with _ | v <;> rw [b] at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact .refl _
    simp only [Option.bind_some, Option.pure_def, Option.elim_some] at hr
    split_ifs at hr with m
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .set fun P' e' => by cases e.symm.trans e'; exact ⟨_, rfl, rfl, rfl, Subset.refl _, Subset.refl _, fun _ c => nomatch m.1.symm.trans c⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact .refl _
  all_goals cases (PMF.mem_support_pure_iff ..).1 hr
  case make =>
    dsimp only; split_ifs with m
    · exact .set fun P e => nomatch m.1.symm.trans e
    · exact .refl _
  case look => exact .refl _
  all_goals exact .set fun P e => ⟨_, congrArg _ e, by (try dsimp only); (try split_ifs) <;> simp⟩
theorem later_own (i x) : ∀ r ∈ ((late Γ).own bad i x f).support, Later f r.2 := by
  intro r hr
  cases x <;> cases (PMF.mem_support_pure_iff ..).1 hr
  case take id S B =>
    rcases e : f id with _ | P
    · exact .refl _
    simp only [Option.elim_some]; split_ifs
    · exact .set fun P' e' => by cases e.symm.trans e'; exact ⟨_, rfl, rfl, rfl, subset_insert .., Subset.refl _, fun _ c => c⟩
    · exact .refl _
  case passed => exact .refl _
  all_goals exact .set fun P e => ⟨_, congrArg _ e, by (try dsimp only); (try split_ifs) <;> simp⟩

variable {k : Public} {J : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ} {s : Shared Γ × Table Γ} {H : Bytes → Option Out} {u : Up Γ}
  {t : CoinSt Γ × BaseSt Γ}
theorem Rel.coined (h : Rel C K k J rs s H u t) {f} (l : Later s.1.1 f) : Rel C K k J rs ((f, s.1.2), s.2) H u ({ t.1 with coins := f }, t.2) :=
  h.move h.tabs (Grow.refl _) rfl l rfl h.board (fun _ _ _ => Kept.refl ..) rfl rfl rfl
/-- A call of the session that the coins pass on. -/
theorem sim_run (h : Rel C K k J rs s H u t) {i x} (e : owning C i t.1 x = ((late Γ).own (· ∈ C) i x t.1.coins).map fun r => (r.1, { t.1 with coins := r.2 }))
    {α β : Type} {f : x.Ans → Calls₂ Γ α} {g : x.Ans → Low Γ β} {Post} (next : ∀ r ∈ ((late Γ).own (· ∈ C) i x s.1.1).support,
      Rel C K k J rs ((r.2, s.1.2), s.2) H u ({ t.1 with coins := r.2 }, t.2) →
      Sim (bot ν C (some i)) (low C) (f r.1) ((r.2, s.1.2), s.2) (g r.1) ({ t.1 with coins := r.2 }, t.2) Post) :
    Sim (bot ν C (some i)) (low C) (run₂ x >>= f) s (coin (.own i x) >>= g) t Post := by
  unfold Sim; rw [lawWith_seq, lawWith_seq, bot_run, low_own, e, ← h.coins]
  simp only [PMF.map_comp, PMF.bind_map]
  exact Cp.draw _ fun r hr => next r hr (h.coined (later_own (bad := (· ∈ C)) _ _ r hr))
theorem sim_ideal (h : Rel C K k J rs s H u t) (Qa) (hc : ∀ i ∈ c, i ∈ C) (x : Late.Net Γ ⊕ Ask₂ Γ) :
    Cp (fun a b => some a.1 = b.1.1 ∧ Rel C K k J rs (a.2, s.2) H b.1.2 b.2) (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) c x s.1)
      (lawWith (low C) (upper ν C Qa (.ideal c x) u) t) := by
  rcases x with x | x | x <;> simp only [ideal₂, upper, if_pos hc]
  · rw [lawWith_map, show lawWith (low C) _ t = _ from low_coin C _ t.1 t.2]
    simp only [coinLayer, lawWith_map, lawWith_sample, PMF.map_comp, ← h.coins]
    exact Cp.maps _ fun r hr => ⟨rfl, h.coined (later_net _ r hr)⟩
  · cases c with
    | none => exact .pure ⟨rfl, h⟩
    | some i =>
      have e : owning C i t.1 x = ((late Γ).own (· ∈ C) i x t.1.coins).map fun r => (r.1, { t.1 with coins := r.2 }) := by
        cases x <;> simp only [owning, hc i rfl, true_or, if_true]
        refine Eq.trans ?_ (PMF.pure_map ..).symm
        simp only [Option.map_bind, Function.comp_def]
      rw [Option.elim_some, Option.elim_some, lawWith_map, show lawWith (low C) _ t = _ from low_own x t, e, PMF.map_comp, PMF.map_comp, ← h.coins]
      exact Cp.maps _ fun r hr => ⟨rfl, h.coined (later_own (bad := (· ∈ C)) _ _ r hr)⟩
  · simp only [posting, lawWith_map, lawWith_sample, PMF.map_comp]
    exact Cp.map ((cp_board h.board hc x).mono fun r r' e => ⟨congrArg some e.1,
      h.move h.tabs (Grow.refl _) h.coins (Later.refl _) rfl e.2.1 e.2.2 rfl rfl rfl⟩)

end Glaze.Game.Joined.Hybrid.Lay
