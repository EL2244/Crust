import Graupel.Keygen.Links.Proof.Sim.Steps
/-! # Pads on the last store and in the ideal run: closed forms, and the coupling of their draws -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open Whole.Order (update_twice)

section
variable {M : Type} [AddCommGroup M] [Fintype M] {split last : Prop} [Decidable split] [Decidable last] {y₀ : M} {X : M → M}
omit [Decidable split] in
/-- The value of the last party is fixed on both sides, and that of another party is uniform. -/
theorem last_tie (h₁ : ¬ last → ∀ u, X u = u) (h₂ : last → ∀ u, X u = y₀) :
    Exact (fun y u => X u = y) (if last then .pure y₀ else unif M) (unif M) := by
  split_ifs with l
  · exact .of_support fun y hy u _ => by rw [(PMF.mem_support_pure_iff ..).1 hy, h₂ l]
  · exact Exact.imp (Coupled.refl _) fun y _ u _ e => by rw [h₁ l, e]
/-- If the names differ, a uniform value takes up the gap at the last party. -/
theorem pad_tie (h₁ : ¬ last → ∀ u, X u = u) (h₂ : last → ¬ split → ∀ u, X u = y₀) :
    Exact (fun (r r' : M × M) => r.2 + r.1 = X r'.1 + r'.2 ∧ (X r'.1 = r.2 ∨ last))
      ((if split then unif M else .pure 0).bind fun u => (if last then .pure y₀ else unif M).map (u, ·))
      ((unif M).bind fun u => (if split then unif M else .pure 0).map (u, ·)) := by
  by_cases l : last
  · simp only [if_pos l, PMF.pure_map]
    refine .right fun u _ => ?_
    split_ifs with s
    · exact Exact.equiv (g := fun z => .pure (u, z)) (.addRight (y₀ - X u)) fun z => .pure ⟨by simp; abel, .inr l⟩
    · rw [PMF.pure_bind, PMF.pure_map]; exact .pure ⟨by rw [h₂ l s], .inr l⟩
  · simp only [if_neg l]
    rw [show ∀ D : PMF M, (D.bind fun u => (unif M).map (u, ·)) = (unif M).bind fun y => D.map (·, y) from
      fun D => PMF.bind_comm ..]
    exact .same fun y _ => .same_map fun u _ => ⟨by rw [h₁ l], .inl (h₁ l y)⟩
end

variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}
namespace Mid
variable (m : Mid Λ) (i : Party) (ι : ℕ) (h : Λ.Hist) (x u y : Padded)
/-- The store after i has fixed x in round ι, and after it has shown y. -/
def fixedAt : Mid Λ := { m with
  t := { m.t with said := update m.t.said ι (update (m.t.said ι) i (m.t.names i, h)) }
  fixed := update m.fixed ι (update (m.fixed ι) i x), more := update m.more ι (update (m.more ι) i u) }
def shownAt : Mid Λ := { m with shown := update m.shown ι (update (m.shown ι) i y) }
variable {m i ι}
theorem fix_new (hi : i ∈ honest N C) (e : m.fixed ι i = none) :
    m.fix N C i ι h x = (if m.t.Split N C i ι h then unif Padded else .pure 0).map (m.fixedAt i ι h x) := if_pos ⟨hi, e⟩
theorem reveal_new (hi : i ∈ honest N C) {x} (e : m.fixed ι i = some x) (e' : m.shown ι i = none) : m.reveal N C i ι =
    (if ∀ j ∈ (honest N C).erase i, (m.shown ι j).isSome then PMF.pure (x + ∑ j ∈ (honest N C).erase i, (m.fixed ι j).getD 0 -
      ∑ j ∈ (honest N C).erase i, (m.shown ι j).getD 0) else unif Padded).map fun y => (y + m.more ι i, m.shownAt i ι y) := by
  rw [reveal, if_neg (by simp [e]), ← add_sum_erase _ _ hi]
  simp only [e, e', Option.getD_some]; rfl
theorem pad_new (hi : i ∈ honest N C) (e : m.fixed ι i = none) (e' : m.shown ι i = none) : answer N C v (.pad i ι h x) m =
    ((if m.t.Split N C i ι h then unif Padded else .pure 0).bind fun u =>
      (if ∀ j ∈ (honest N C).erase i, (m.shown ι j).isSome then PMF.pure (x + ∑ j ∈ (honest N C).erase i, (m.fixed ι j).getD 0 -
        ∑ j ∈ (honest N C).erase i, (m.shown ι j).getD 0) else unif Padded).map (u, ·)).map fun r =>
      (r.2 + r.1 + m.t.sides N C i ι h, (m.fixedAt i ι h x r.1).shownAt i ι r.2) := by
  rw [answer, fix_new h x hi e, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  have a : (m.fixedAt i ι h x u).fixed ι = update (m.fixed ι) i (some x) := update_self ..
  have b : (m.fixedAt i ι h x u).more ι i = u := (update_twice ..).trans (if_pos ⟨rfl, rfl⟩)
  rw [comp, reveal_new (m := m.fixedAt i ι h x u) hi (x := x) (by rw [a, update_self]) e', PMF.map_comp, PMF.map_comp, a, b,
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.1 hj).1]]
  rfl
end Mid

namespace World
variable {W : World Λ} {i j : Party} {κ : ℕ} {a : Seat Λ} {w : View}
theorem own_errors (f : Draw) (e : Errors) : ({ f with e } : Draw).own = f.own := rfl
theorem Ready.share (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) (h : κ ≠ 31) :
    Seat.share T { a with round := κ } = W.s.share T i w := by
  have own : (if i.val < T then a.draw.own else 0) = if i.val < T then (W.s.draws i).own else 0 := by
    split_ifs with p
    · rw [r.draw p, c.first.1]; split_ifs
      exacts [(own_errors _ _).symm, rfl]
    · rfl
  rw [Seat.share, Run.share, r.view.1 h, ← own, ← r.held, ← r.me]
theorem Core.of_shown (c : W.Core T N C v) {ι} (e : (W.m.shown ι j).isSome) : ∃ h, W.log j ι = some h := by
  rcases l : W.log j ι with _ | h
  · rw [((c.now j).unsent ι l).2] at e; cases e
  · exact ⟨h, rfl⟩
/-- While an honest party has not sent, the ideal run pads with its uniform string. -/
theorem padded_free (c : W.Core T N C v) (p : PadRound κ ∨ κ = 31) (l : ¬ ∀ j ∈ (honest N C).erase i, (W.m.shown κ j).isSome) (u : Padded) :
    Order.padded T N C (W.noted T N C i κ a) i κ w u = u := by
  refine if_neg fun n => l fun j hj => ?_
  have := n j (mem_of_mem_erase hj)
  rw [update_of_ne (mem_erase.1 hj).1] at this
  rcases e : W.log j κ with _ | h
  · rw [show (W.noted T N C i κ a).sent j κ = none from ((c.now j).unsent κ e).1] at this; cases this
  · rcases p with p | rfl
    · obtain ⟨-, -, y, q, -⟩ := (c.sent _ _ _ e).pad p; simp [q]
    · simp [((c.sent _ _ _ e).opening rfl).2.2.1]
/-- If all others have sent on views with one name, the ideal run completes the sum. -/
theorem padded_last (hi : i ∈ honest N C) (l : ∀ j ∈ (honest N C).erase i, ∃ w', W.s.sent j κ = some w' ∧ w'.padName κ = w.padName κ ∧
      W.m.fixed κ j = some (W.s.share T j w κ) ∧ W.m.shown κ j = some (W.s.pads j κ)) (u : Padded) :
    Order.padded T N C (W.noted T N C i κ a) i κ w u = W.s.share T i w κ + ∑ j ∈ (honest N C).erase i, (W.m.fixed κ j).getD 0 -
      ∑ j ∈ (honest N C).erase i, (W.m.shown κ j).getD 0 := by
  rw [Order.padded, if_pos, ← add_sum_erase _ _ hi, noted_share]
  · congr 1
    · exact congrArg _ (sum_congr rfl fun j hj => by obtain ⟨_, -, -, e, -⟩ := l j hj; rw [e]; rfl)
    · exact sum_congr rfl fun j hj => by obtain ⟨_, -, -, -, e⟩ := l j hj; rw [e]; rfl
  · intro j hj
    by_cases e : j = i
    · subst e; simp
    · obtain ⟨w', x, y, -⟩ := l j (mem_erase.2 ⟨e, hj⟩)
      rw [update_of_ne e, show (W.noted T N C i κ a).sent j κ = some w' from x, Option.map_some, y]
end World
end Graupel.Keygen.Links
