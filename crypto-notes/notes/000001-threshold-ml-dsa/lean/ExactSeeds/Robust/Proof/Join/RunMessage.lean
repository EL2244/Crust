import ExactSeeds.Robust.Proof.Join.RunGate
import ExactSeeds.Robust.Proof.Join.RunNeeds
/-! # A party sends the same messages and entries on both sides -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Shares (Rg Place Wire)
open Engine (Sight Seen Mem)
open Robust.Proof.Setup.Congr (Gated not_gated gated_check places_holds level_clock clock_lt clock_folding)

variable {X : Robust.Proof.Setup} {φ : ℕ → ℕ} {u u' : X.G.Sight} {m : X.G.Mem noRule} {p p' : X.G.Store}
  (h : Sights φ m u u') (g : X.Grown u) (g' : X.Grown u') (d : Fed φ m p p' u)

namespace Forms
variable {a : ℕ} {o : Prop} {c : Rg} {k : Check}
include h g d in
theorem twin_run {r l} (q : u.task = .run r l) (lt : a < r.attempts.length) (e : o → GateOf φ r a (u.seen a) (u'.seen a)) :
    Twin φ o (u.seen a) (u'.seen a) p p' :=
  twin_of (d.run r l q) (List.getElem?_eq_getElem lt) (h.run r l q a _ (List.getElem?_eq_getElem lt)) (lay_run g q a).1 (lay_run g q a).2 e
include h d in
theorem twin_audit {ys y} (q : u.task = .audit ys) (z : ys[a]? = some y) (e : o → GateOf φ y.req y.a (u.seen a) (u'.seen a)) :
    Twin φ o (u.seen a) (u'.seen a) p p' :=
  let ⟨lt, _, s, e₁, e₂⟩ := d.audit ys q a y z
  twin_of s (by simp [Refusal.name, Request.name, lt]) (h.audit ys q a y z) e₁ e₂ e
include h g d in
theorem twin_at (lt : a < u.count) : Twin φ False (u.seen a) (u'.seen a) p p' := by
  rcases q : u.task with ⟨r, l⟩ | ys
  · exact twin_run h g d q (by simpa only [Sight.count, Sight.key, q, Sum.elim_inl] using lt) False.elim
  · exact twin_audit h d q (List.getElem?_eq_getElem (by simpa only [Sight.count, Sight.key, q, Sum.elim_inr] using lt)) False.elim
include h g d in
theorem match_run {r l} (q : u.task = .run r l) (lt : a < r.attempts.length)
    (e : c ≠ .long ∨ (k = .second ∨ k = .third → GateOf φ r a (u.seen a) (u'.seen a))) : Match φ c (u.test k a) (u'.test k a) p p' := by
  have q' : u'.task = .run (onRun φ r) l := h.task.trans (by rw [q]; rfl)
  have s (i) : (u.test k a).seen i = u.seen a := by simp only [Sight.test, q]
  have s' (i) : (u'.test k a).seen i = u'.seen a := by simp only [Sight.test, q']
  refine ⟨(like h).test k a, ?_, fun i y z => ?_⟩ <;> rw [s, s']
  · exact twin_run h g d q lt False.elim
  · simp only [Sight.test, q] at z
    exact twin_run h g d q lt fun w => e.elim (fun n => absurd w (not_gated n y)) fun n => n (gated_check z.2 w)
include h g g' d
theorem match_audit {ys} (q : u.task = .audit ys) (lt : 0 < u.count) : Match φ c (u.test k a) (u'.test k a) p p' := by
  have q' : u'.task = .audit (ys.map (onRefusal φ)) := h.task.trans (by rw [q]; rfl)
  have s (i) : (u.test k a).seen i = u.seen i := by simp only [Sight.test, q]
  have s' (i) : (u'.test k a).seen i = u'.seen i := by simp only [Sight.test, q']
  refine ⟨(like h).test k a, ?_, fun i y z => ?_⟩ <;> rw [s, s']
  · exact twin_at h g d lt
  · simp only [Sight.test, q] at z
    obtain ⟨w, e, z⟩ := z
    exact twin_audit h d q e (audit_gate (like h) g g' q e z)
theorem match_folding {n} (q : u.clock X.t = some (a, n)) (l : c ≠ .long) : Match φ c (u.folding X.t) (u'.folding X.t) p p' := by
  rw [clock_folding q, clock_folding (((like h).clock X.t).trans q)]
  have lt := clock_lt g q
  rcases e : u.task with ⟨r, l'⟩ | ys
  · exact match_run h g d e (by simpa only [Sight.count, Sight.key, e, Sum.elim_inl] using lt) (.inl l)
  · exact match_audit h g g' d e (Nat.zero_lt_of_lt lt)
theorem match_check {x x'} (q : u.check X.t = some x) (q' : u'.check X.t = some x') : Match φ c x x' p p' := by
  rcases e : u.task with ⟨r, l⟩ | ys
  · obtain ⟨k, a, rfl, w, lt, o⟩ := check_gate (like h) g g' e q
    obtain rfl := Option.some.inj (w.symm.trans q')
    exact match_run h g d e lt (.inr o)
  · obtain ⟨-, _, _, lt, -⟩ := g.check q
    rcases (like h).check X.t with ⟨w, -⟩ | ⟨k, a, w, w'⟩
    · rw [w] at q; cases q
    obtain rfl := Option.some.inj (w.symm.trans q)
    obtain rfl := Option.some.inj (w'.symm.trans q')
    exact match_audit h g g' d e (Nat.zero_lt_of_lt lt)
theorem part_eq {w} (q : u.Holds X.t a (.plain c w)) (t) :
    (u'.seen a).part X.A p' u'.full c w t = (u.seen a).part X.A p u.full c w t := by
  rw [(like h).full]
  obtain ⟨lt, -, -, o⟩ := g.holds_lt q
  rcases e : u.task with ⟨r, l⟩ | ys
  · exact (twin_run h g d e (by simpa only [Sight.count, Sight.key, e, Sum.elim_inl] using lt) (holds_gate (like h) g g' e q)).part id _ _
  · exact ((o (by simp only [Sight.au, Sight.mode, e, decide_true])).2.2 c w rfl).elim
theorem term_eq (j) : ∀ e : X.G.Elem c, u.Sends X.t e → u'.term X.A X.t j p' e = u.term X.A X.t j p e
  | .packed _, _ | .summed _, _ | .bare _, _ => by
    simp only [Sight.term, (like h).places, (like h).factor, (like h).weight]
    exact sum_congr rfl fun w o => by simp only [part_eq h g g' d (places_holds o)]
  | .level .., ⟨a, q⟩ => by
    obtain ⟨l, _, i⟩ := level_clock q.2.1
    have o := match_folding h g g' d i l
    simp only [Sight.term, (like h).weight, o.atNode, o.blocks, o.tag, o.mask]
    rw [o.au]
  | .opened _, ⟨a, q⟩ => by
    have o := match_folding h g g' d q.2.1 q.2.2.1.2.1
    simp only [Sight.term, (like h).weight, o.folded, o.blocks]
omit h g' d in
theorem sends_pos : ∀ e : X.G.Elem c, u.Sends X.t e → 0 < u.count
  | .packed _, ⟨_, q⟩ | .summed _, ⟨_, q⟩ | .bare _, ⟨_, q⟩ => Nat.zero_lt_of_lt (g.holds_lt (places_holds q)).1
  | .level .., ⟨_, q⟩ | .opened _, ⟨_, q⟩ => Nat.zero_lt_of_lt (g.holds_lt q).1
end Forms

include h g g' d
theorem message_eq (j : X.G.H) : u'.message X.A X.t j p' = u.message X.A X.t j p := by
  have l := like h
  funext c e
  simp only [Sight.message, l.sends]
  split_ifs with o
  · rw [Forms.term_eq h g g' d j e o]
    have w := (Forms.twin_at h g d (Forms.sends_pos g e o)).words.1
    cases e <;> simp only [Sight.cover, l.weight, l.round, l.g, l.O, l.zone, w]
  · rfl
theorem entry_eq {x x'} (q : u.check X.t = some x) (q' : u'.check X.t = some x') (j : X.G.H) :
    u'.entry X.A x' j p' = u.entry X.A x j p := by
  have l := like h
  funext c
  have o := Forms.match_check (c := c) h g g' d q q'
  simp only [Sight.entry, o.uses, o.tag, o.size.2.2.1, o.zero.blind, o.zero.words.2, o.tested, l.O, l.last, l.g]
end ExactSeeds.Robust.Join.Proof.Runs
