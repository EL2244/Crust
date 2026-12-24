import Refine.Yedoma.Proof.Script.ModelLate
import Refine.Yedoma.Proof.Script.Ball
/-! One round keeps the tie to the view. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
open _root_.ExactSeeds (Reply Step tail Shut Decided BandPasses doubt sure PerSlot RunReq unmarked)
open Refine.SeedEngine (bit)
open Common (Vec Fq q)
variable {t : List ℕ} {v : List Reply} [X : Engine]

/-- The marks that a reply shows on a side. -/
def marksOn (s : Script) (y : Replies) (k : ℕ) : ℕ → PerSlot (ZMod 2) := s.onSide k fun x j => (bit (marksOf y x).toList j).toNat
theorem filter_alive {y side s b s'} (h : filter y side s = some (b, s')) (hs : side ≤ 1) :
    Like s.core s'.core ∧ s'.core.alive = s.core.alive.filter (marksOn s y side · = 0) ∧ (b = true ↔ s'.core.alive ≠ []) ∧
      s'.program = s.program ∧ ∃ m, s'.core = { s.core with minds := m } := by
  obtain ⟨e0, some', hb, m, e, hm, hg⟩ := filter_core h
  have len : s.core.minds.length = s.tries.length := by simp [Script.core]
  have get : ∀ a : ℕ, m[a]!.w1 = s.core.minds[a]!.w1 ∧ m[a]!.c = s.core.minds[a]!.c := fun a => by
    by_cases ha : a < s.tries.length
    · rw [hg a ha]; exact ⟨rfl, rfl⟩
    · rw [getElem!_neg m a (by omega), getElem!_neg s.core.minds a (by omega)]; exact ⟨rfl, rfl⟩
  refine ⟨by rw [e]; exact ⟨rfl, rfl, rfl, hm.trans len.symm, rfl, rfl, get⟩, ?_, hb, e0, m, e⟩
  rw [e]
  simp only [Core.alive, hm, len, List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  rw [hg a (List.mem_range.1 ha)]
  refine (Bool.and_comm _ _).trans (congrArg (· && _) (decide_eq_decide.2 ?_))
  constructor
  · intro u
    funext P j
    simp only [marksOn, onSide]
    split
    · next e => rw [u _ e]; exact (word_zero _).2 rfl j
    · rfl
  · intro u part e
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (some' _ e)
    obtain ⟨P, rfl⟩ : ∃ P, Script.number P = part := by
      rw [living_eq] at e
      obtain ⟨_, _, e⟩ := List.mem_flatMap.1 e
      split at e
      · rcases List.mem_pair.1 e with e | e <;> cases e
        exacts [⟨.kept, rfl⟩, ⟨.fresh, rfl⟩]
      · cases List.mem_singleton.1 e; exact ⟨.low, by simp [Script.number]; omega⟩
    have : ∀ j, marksOn s y side a P j = 0 := fun j => by rw [u]; rfl
    simp only [marksOn, onSide, if_pos e, hw, Option.toList_some] at this
    rw [hw, (word_zero w).1 this]

omit X in
theorem clear_snoc (k : Core) (l φ) : k.clear (l ++ [φ]) = (k.clear l).filter (φ · = 0) := by
  simp only [Core.clear, List.filter_filter]
  exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp [or_imp, forall_and, and_comm]
omit X in
theorem alive_one {k : Core} (h : k.minds.length = 1) (ne : k.alive ≠ []) : k.alive = [0] := by
  simp only [Core.alive, h, List.range_one] at ne ⊢
  cases e : k.minds[0]!.alive <;> simp_all
theorem single_iff (s : Script) : s.single ↔ s.core.minds.length = 1 := by simp [Script.single, Script.core]

theorem marks_core {y side s b s'} (h : marks y side s = some (b, s')) (ne : side = 1 → s.core.alive ≠ []) (b0 : s.begun = 0)
    (g : 0 < s.gates) : b = true ∧ ∃ c n x, s'.core = { s.core with stage := .mark side, check := c, begun := n, current := x } ∧
      if side = 1 ∧ s.single then n = 1 ∧ x = 0 else n = 0 := by
  have one : ∀ {u : Script} {b u'}, u.core = s.core → side = 1 ∧ s.single → begin u = some (b, u') →
      b = true ∧ ∃ c, u'.core = { s.core with check := c, begun := 1, current := 0 } := fun {u b u'} e p h => by
    have e1 : u.begun = 0 := (congrArg Core.begun e).trans b0
    have e2 : u.gates = s.gates := congrArg Core.gates e
    have al := alive_one ((single_iff s).1 p.2) (ne p.1)
    rcases begin_core h with ⟨_, _, x | x⟩ | ⟨rfl, a, more, c, ha, _, x⟩
    · rw [e, al] at x; cases x
    · omega
    · rw [e, al] at ha; cases ha; exact ⟨rfl, some c, by rw [x, e, e1]⟩
  have all := Keeps.forM (l := s.living side) (f := fun x : ℕ × ℕ => mark y x.1 x.2) fun x => keeps_mark y x.1 x.2
  have fin : ∀ {u : Script} {b u'}, (if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1 >>= fun _ =>
      (modify ({ · with stage := .mark side }) >>= fun _ => pure true : Grows Bool) else
      (modify ({ · with stage := .mark side }) >>= fun _ => pure true)) u = some (b, u') → b = true ∧ u'.core = { u.core with stage := .mark side } := by
    intro u b u' h
    split at h
    · obtain ⟨_, u1, h1, e⟩ := run_bind.1 h
      cases e; exact ⟨rfl, by rw [← keeps_afterwards _ _ _ _ h1]; rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
  simp only [marks, run_bind, run_get] at h
  obtain ⟨_, _, e, h⟩ := h
  cases e
  by_cases p : side = 1 ∧ s.single
  · simp only [if_pos p]
    cases fl : s.p.flat
    · simp only [p, fl, Bool.false_eq_true, and_false, if_false, pure_bind, not_true, not_false_eq_true, and_true, true_and, if_true,
        run_bind, false_and] at h
      obtain ⟨_, u1, h1, b1, u2, h2, h3⟩ := h
      obtain ⟨rfl, c, e⟩ := one (all _ _ _ (by simpa only [p] using h1)) p h2
      simp only [not_true, if_false] at h3
      cases h3; exact ⟨rfl, c, 1, 0, by simp only [Script.core, Core.mk.injEq, p] at e ⊢; simp [e], rfl, rfl⟩
    · simp only [p, fl, and_true, if_true, run_bind, true_and] at h
      obtain ⟨b1, u1, h1, h⟩ := h
      obtain ⟨rfl, c, e⟩ := one rfl p h1
      simp only [not_true, if_false, run_bind, and_false, pure_bind] at h
      obtain ⟨_, u2, h2, _, _, e1, e2⟩ := h
      cases e1; cases e2
      have := all _ _ _ (by simpa only [p] using h2)
      exact ⟨rfl, c, 1, 0, by simp only [Script.core, Core.mk.injEq, p] at e this ⊢; simp [e, this], rfl, rfl⟩
  · simp only [if_neg p]
    simp only [p, false_and, if_false, pure_bind, not_true, run_bind] at h
    obtain ⟨_, u1, h1, h⟩ := h
    obtain ⟨rfl, e⟩ := fin h
    exact ⟨rfl, s.check, 0, s.current, by rw [e, all _ _ _ h1, ← b0]; rfl, rfl⟩

end Refine.Yedoma.Sign.Model
