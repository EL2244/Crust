import Refine.MoulinMajorityFull.Proof.QuorumCalls
import Refine.MoulinMajorityFull.Proof.WireFieldForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {cr : quorum.Quorum} {t : MoulinMajority.Task G}

theorem vec_extend_spec (v : alloc.vec.Vec wire.Vector) (s : Slice wire.Vector) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := wire.Vector.Insts.CoreCloneClone.clone) (s := s) fun _ _ => rfl)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem vector_clone' (v : alloc.vec.Vec wire.Vector) : alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := wire.Vector.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem route_is (c : wire.Field) : c.route ⦃ r => r = routeOf c ⦄ := by
  simp only [wire.Field.route, routeOf]
  split <;> split <;> simp_all

def isPacked : MoulinMajority.Field G → Bool | .packed _ => true | _ => false
theorem kind_packed (hc : QuorumIs cr t) : cr.kind = .Packed ↔ t.slots ≠ 0 := hc.kind ▸ kindOf_packed
def addsEnd (t : MoulinMajority.Task G) (c : wire.Field) : ℕ := if t.slots ≠ 0 ∧ (routeOf c matches .Echo _) then t.signers.card else dealersEnd t
theorem addsEnd_zero (h : t.slots = 0) (c : wire.Field) : addsEnd t c = dealersEnd t := if_neg fun x => x.1 h
theorem addsEnd_kind {c : wire.Field} (h : c.kind.val ≠ 2) : addsEnd t c = dealersEnd t := if_neg fun x => by
  have : ∃ w, routeOf c = .Echo w := by have := x.2; cases e : routeOf c <;> simp_all
  obtain ⟨w, this⟩ := this
  unfold routeOf at this
  split at this <;> first | (cases this; done) | (rename_i e; rw [e] at h; exact h rfl)
def entryAt (t : MoulinMajority.Task G) (c : wire.Field) (p : ℕ) : List wire.Vector := if p < addsEnd t c then c.entry.val else c.other_entry.val
theorem entry_of_spec' (hc : QuorumIs cr t) (hs : Small t) (c : wire.Field) (p : Usize) :
    c.entry_of cr p ⦃ r => r.val = entryAt t c p.val ⦄ := by
  have pk := kind_packed hc
  have dealer (e : addsEnd t c = dealersEnd t) : (do
      let adds ← cr.is_dealer p
      if adds then ok (alloc.vec.Vec.deref c.entry) else ok (alloc.vec.Vec.deref c.other_entry)) ⦃ r => r.val = entryAt t c p.val ⦄ := by
    refine spec_bind (quorum_is_dealer_spec hc hs p) fun b hb => ?_
    subst hb
    by_cases h : p.val < dealersEnd t <;> simp [h, alloc.vec.Vec.deref, entryAt, e]
  unfold wire.Field.entry_of
  by_cases z : t.slots = 0 <;> cases hk : cr.kind <;> simp only [hk, z, ne_eq, not_true, not_false_iff, reduceCtorEq, iff_false, iff_true] at pk
  all_goals simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, ← hk]
  iterate 3 exact dealer (addsEnd_zero z c)
  obtain ⟨r, er, rfl⟩ := spec_imp_exists (route_is c)
  rw [er]
  cases e : routeOf c <;> simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true]
  case Echo =>
    refine spec_bind (quorum_is_signer_spec hc hs p) fun b hb => ?_
    subst hb
    by_cases h : p.val < t.signers.card <;> simp [h, alloc.vec.Vec.deref, entryAt, addsEnd, z, e]
  all_goals exact dealer (if_neg (by simp [e]))
theorem addsEnd_echo (ok : t.Ok) {c : wire.Field} (h : c.kind.val = 2) {p : ℕ} (hp : p < (allParties t).length) :
    p < addsEnd t c ↔ (allParties t)[p] ∈ (if t.slots = 0 then t.dealers else MoulinMajority.Packed.holders t true) := by
  by_cases z : t.slots = 0
  · rw [addsEnd_zero z, if_pos z, dealersEnd_parties ok hp]
  · rw [addsEnd, if_pos ⟨z, by rw [routeOf_kind h (by norm_num)]; rfl⟩, if_neg z, signers_parties ok hp]

def takersOf (t : MoulinMajority.Task G) (c : wire.Field) : ℕ × ℕ := if routeOf c matches .Dealt then placesOf t c.to else targetOf t c.to
theorem takersOf_le (c : wire.Field) : (takersOf t c).1 ≤ (takersOf t c).2 := by
  unfold takersOf; split
  exacts [placesOf_le _ _, (targetOf_le _ _).1]
theorem takersOf_other {c : wire.Field} (h : routeOf c ≠ .Dealt) : takersOf t c = targetOf t c.to := by
  unfold takersOf; cases e : routeOf c <;> first | rfl | exact absurd e h
theorem takersOf_zero (h : t.slots = 0) (c : wire.Field) : takersOf t c = placesOf t c.to := by
  unfold takersOf; rw [targetOf_zero h, ite_self]
theorem takers_spec' (hc : QuorumIs cr t) (hs : Small t) (c : wire.Field) :
    c.takers cr ⦃ r => r.start.val = (takersOf t c).1 ∧ r.end.val = (takersOf t c).2 ⦄ := by
  unfold wire.Field.takers takersOf
  refine spec_bind (route_is c) fun r hr => ?_
  subst hr
  cases routeOf c <;> first | exact quorum_targeted_spec hc hs _ | exact quorum_places_spec hc hs _
theorem takes_spec' (hc : QuorumIs cr t) (hs : Small t) (c : wire.Field) (p : Usize) :
    c.takes cr p ⦃ b => b = decide ((takersOf t c).1 ≤ p.val ∧ p.val < (takersOf t c).2) ⦄ := by
  unfold wire.Field.takes
  refine spec_bind (takers_spec' hc hs c) fun r ⟨h1, h2⟩ => ?_
  split
  · simp only [spec_ok]; rw [decide_eq_decide]; scalar_tac
  · simp only [spec_ok]; rw [eq_comm, decide_eq_false_iff_not]; scalar_tac
theorem other_takers_spec' (hc : QuorumIs cr t) (hs : Small t) (c : wire.Field) (h : routeOf c ≠ .Dealt) (p : Usize) :
    c.other_takers cr p ⦃ r => r.val = (targetParties t c.to).length - if inTarget t c.to p.val then 1 else 0 ⦄ := by
  unfold wire.Field.other_takers
  refine spec_bind (takers_spec' hc hs c) fun r ⟨h1, h2⟩ => ?_
  have le := takersOf_le (t := t) c
  step as ⟨i, hi⟩
  refine spec_bind (takes_spec' hc hs c p) fun b hb => ?_
  subst hb
  rw [takersOf_other h] at *
  rw [targetParties_length]
  by_cases m : inTarget t c.to p.val
  · have m' : (targetOf t c.to).1 ≤ p.val ∧ p.val < (targetOf t c.to).2 := m
    simp only [m, m', and_self, decide_true, if_true]
    step*
  · have m' : ¬ ((targetOf t c.to).1 ≤ p.val ∧ p.val < (targetOf t c.to).2) := m
    simp only [m, m', decide_false, if_false]
    step*
theorem at_spec' (forms : Slice (alloc.vec.Vec wire.Vector)) (p : Usize) (hp : p.val < forms.val.length) :
    packed.routes.at forms p ⦃ r => r = forms.val[p.val] ⦄ := by
  unfold packed.routes.at
  dsimp only
  rw [if_pos (by scalar_tac)]
  step as ⟨v, hv⟩
  simp [vector_clone', hv]

end Refine.MoulinMajorityFull.Loops
