import Coordinator.LFollow
import Coordinator.LLedgerL
import Moulin.JBorneA
import Moulin.JStepA
/-! The number of replies that a process has taken. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {U : Setup}

/-- The number of replies that were taken. -/
def rank (π : Pub) : Nat := if π.rid = none then 0 else (π.cs.getD π.tr).length + 1
theorem bw_rank (hI : SInv U P) (e : Entry) (a m : Bytes) : rank (pub (call o U P e a m).2.1) ≤ rank (pub P) + 1 := by
  by_cases hS : Stuck P
  · rw [stuck_call hI hS]; exact Nat.le_succ _
  rcases three (o := o) hI hS e a m with ⟨-, _, h, -⟩ | ⟨n, -, k, d | g⟩
  · rw [h]; exact Nat.le_succ _
  · rcases d.2.2 with h | ⟨t, h, -, -, -, -, u⟩ <;> rw [h]
    · exact Nat.le_succ _
    · simp only [rank, pub, u]; exact Nat.le_succ _
  rw [g.pub]
  have f := (pinv hI).fresh
  clear g
  generalize pub P = π at k f
  cases k <;> simp only [rank] <;> try exact Nat.le_succ _
  case first h => simp [h, (f h).1]
  all_goals rename (π.cs = _) => hc; rw [hc]; split <;> simp
def Soft (P : SP) (r : Spec.Res) : Prop := ∃ d u k φ, r.2.1 = { P with dead := d, unused := u, psk := k, phases := φ }
attribute [local irreducible] form evalH picksOf Counted Spec.tagsFor shuts valV Spec.sealed in
theorem bw_steps {rid cs k φ t r b} : Soft P (steps o U P rid cs k φ t r b) := by
  have s : Soft P (still P) := ⟨_, _, _, _, rfl⟩
  have a : ∀ x, Soft P (Spec.opening o U P φ x) := fun _ => by unfold Spec.opening; dsimp only; split <;> exact ⟨_, _, _, _, rfl⟩
  have c : ∀ j x, Soft P (Spec.check o U P rid φ j x) := fun _ _ => by unfold Spec.check; split <;> exact ⟨_, _, _, _, rfl⟩
  have d : ∀ x y z, Soft P (Spec.online o U P cs k t φ x y z) := fun _ _ _ => by
    unfold Spec.online
    dsimp only
    repeat' split
    all_goals exact ⟨_, _, _, _, rfl⟩
  unfold steps
  dsimp only
  repeat' split
  all_goals first | exact s | exact a _ | exact c .. | exact d ..
attribute [local irreducible] form evalH Spec.tagsFor Spec.sealed steps in
theorem bw_other {e : Entry} (he : e ∉ [Entry.first, .step]) (a m : Bytes) : Soft P (call o U P e a m) := by
  unfold call
  dsimp only
  cases e
  case first | step => simp at he
  all_goals
    simp only [Spec.begin, Spec.free, Spec.close, Spec.handed]
    repeat' split
    all_goals first | exact bw_steps | exact ⟨_, _, _, _, rfl⟩
theorem Follows.rank (h : Follows o c B P) : rank (pub P) + 1 = B.round := by
  obtain ⟨r1, r2, r3, r4⟩ := h.round
  unfold L.rank
  split
  · next e => exact (r3.2 e).symm
  next e =>
  cases hc : P.cs with
  | some cs => rw [show (pub P).cs = some cs from hc, r4 cs hc]; rfl
  | none =>
    obtain ⟨eR, -, -, -, -, k10, -⟩ := h.facts
    have l := (h.inv.run (Option.isSome_iff_ne_none.2 e)).2 hc
    have st : c.R.stop P.i ≤ 17 := by unfold Par.stop; rw [k10]; repeat' split
                                      all_goals omega
    rw [show (pub P).cs = none from hc, Option.getD_none, show (pub P).tr.length = _ from List.length_map ..]
    rw [eR] at l; omega
/-- The reply to round 19 has no entries, and the reply to round 20 has some. -/
theorem bw_com (hI : SInv U P) (hb : P.hd.kind = .batch) (l : 18 ≤ rank (pub P)) {e a} (he : e ∈ [Entry.first, .step]) (n : call o U P e y a ≠ still P)
    {v : Common} {r : Bytes} (hv : ComOk v) (hy : y = encC v ++ r) : rank (pub P) = 18 ↔ (v.ents ((U.par P.hd).S.headD 0)).p = [] := by
  obtain ⟨pk, k10, K⟩ := Hon.kind_bt hI.ok hb
  have f := hI.ok.f_le; have s := hI.ok.S_len
  unfold rank at l ⊢
  cases hr : P.rid with
  | none => rw [if_pos (show (pub P).rid = none from hr)] at l; omega
  | some rid =>
  rw [if_neg (show ¬ (pub P).rid = none by rw [show (pub P).rid = _ from hr]; nofun)] at l ⊢
  cases hc : P.cs with
  | none =>
    have := (hI.run (by rw [hr]; rfl)).2 hc
    rw [show (pub P).cs = none from hc, Option.getD_none, show (pub P).tr.length = _ from List.length_map ..] at l
    unfold Par.stop Par.keeps at this
    rw [show (U.par P.hd).kind = .batch from hb, k10] at this
    by_cases m : P.i ∈ (U.par P.hd).S <;> simp [m, pk] at this <;> omega
  | some cs =>
  rw [show (pub P).cs = some cs from hc, Option.getD_some]
  have nr : ¬ P.hd.kind = .reshare := by rw [hb]; decide
  have ef : (P.at U).f = (U.par P.hd).f := if_neg nr
  have sm : Share.groups (P.at U).f 3840 < 2 ^ 32 ∧ Share.groups (P.at U).f (2048 * P.hd.K) < 2 ^ 32 := by
    rw [ef, show P.hd.K = 32 from K]
    exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega), Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)⟩
  have key : ∀ p : Plan, Hon.Small p → p.roots = false → p.read y ≠ none → ∀ j, (v.ents j).p.length = (p.ent j).1 := fun p a b z j => by
    obtain ⟨g, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨F, u⟩ := fo_some z
    simp only [Plan.wire, b, hy, List.append_assoc, Bool.false_eq_true, if_false] at u
    exact (encC_pre (Hon.fits_ok a F).1 ⟨hv.1, hv.2.1, hv.2.2.1⟩ u).2.1 ▸ (F.2.2.2.2.1 j).1.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  unfold call stepPlan at n
  rcases he with rfl | rfl <;> simp only [hr, hc, hb, k10, Option.isSome_some, if_true, ite_self, ne_eq, not_true] at n
  by_cases c : cs.length = 17
  · exact iff_of_true (by omega) (List.eq_nil_of_length_eq_zero (key _ (Hon.small_spread U P sm 64 _) rfl
      (fun z => n (by rw [if_pos c, Option.bind_some, z, ite_self])) _))
  refine iff_of_false (by omega) fun e => ?_
  have := key _ (Hon.small_echo U P sm 64 (listed U P.hd P.round).length) rfl (fun z => n (by
    rw [if_neg c]; by_cases d : cs.length = 10 + 8
    · rw [if_pos d, Option.bind_some, z, ite_self]
    · rw [if_neg d]; exact ite_self _)) ((U.par P.hd).S.headD 0)
  rw [e, show ((echoPlan ..).ent _) = _ from if_pos (by
    rw [show (P.at U).G = (U.par P.hd).S from if_neg nr]; cases h : (U.par P.hd).S <;> simp [h] at s ⊢)] at this
  exact absurd this (Nat.ne_of_lt (Nat.div_pos (by omega) (by omega)))
end Threshold.Moulin.Out.L
