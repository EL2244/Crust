import Refine.GyreHelped.Proof.Lead
/-! # The coordinator -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow
attribute [-simp] List.ofFn_succ

section
variable [Wide] [X : Ext] {O : Oracles} {P : Setting} {p : key.Public} {x : finish.Session} {s : Session P} (hX : Plays X O)
include hX

theorem claim_one_spec (h : IsSession x s) (v : Slice U32) {e} (hv : Holds v.val (ofFn e)) :
    x.claim_one v ⦃ r x' => Gives Sent r (.ok (s.claimOne O e).1) ∧ IsSession x' (s.claimOne O e).2 ⦄ := by
  unfold finish.Session.claim_one
  have : v.len = key.E_VALUES := UScalar.eq_of_val_eq (by simpa [sizes] using hv.length)
  simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false]
  step with digits_of_spec v hv as ⟨dg, hdg⟩
  step with w1_of_spec x.d_low.deref dg.deref (by rw [deref_val]; exact h.share.d) (by rw [deref_val]; exact hdg) as ⟨w1, hw1⟩
  step with challenge_spec x.mu w1.deref (by rw [deref_val]; exact hw1) as ⟨ct, ch, hct, hc⟩
  step with next_link_spec hX x.chain v hv (by simp) as ⟨d, hd⟩
  step with to_vec_words as ⟨u, hu⟩
  step with request_two_spec x.label x.group x.lane v h.share.id hv as ⟨b, hb⟩
  rw [h.mu] at hct hc
  rw [h.chain] at hd
  exact ⟨hb, h.share, h.mu, hd, ⟨hu ▸ hv, hw1, hct, hc⟩, h.second⟩

theorem claim_two_spec (hp : IsPublic p P) (h : IsSession x s) (u v : Slice U32) {w : Vec 5 Fq × Vec 6 Fq} (hu : Holds u.val (ofFn w.1))
    (hv : Holds v.val (ofFn w.2)) : x.claim_two p u v ⦃ r x' =>
      Gives (fun a b => Sent a.1 b.1 ∧ a.2 = b.2) r (s.claimTwo O w).1 ∧ IsSession x' (s.claimTwo O w).2 ⦄ := by
  obtain ⟨-, -, -, -, he, -⟩ := h.facts
  have l1 : u.val.length = 1280 := by simpa using hu.length
  have l2 : v.val.length = 1536 := by simpa using hv.length
  have wide := Wide.max
  have first := h.first
  unfold finish.Session.claim_two Session.claimTwo
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vec_len_val, Slice.len_val, sizes, he, not_not, Slice.length, l1, l2, not_true, if_false]
  rcases e0 : s.e with _ | e <;> rw [e0] at first
  · exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [reduceCtorEq, if_false]
  have hc : IsHat x.c_hat (Wrapped.chal H s.mu (Layer.highOfPacked s.a.d e)) := first.challenge
  step with ct0_spec x.c_hat hp hc as ⟨c0, hc0⟩
  step with (tests x.d_low.deref x.w1.deref u v c0.deref).1 s.a.d (Layer.highOfPacked s.a.d e, w) P.t _
    (by rw [deref_val]; exact h.share.d) h.share.formed.2.2 (by rw [deref_val]; exact first.high) hu hv
    (by rw [deref_val]; exact hc0) as ⟨pass, hpass⟩
  step with to_vec_words as ⟨c1, hc1⟩
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) c1 v (by rw [hc1]; omega) as ⟨cl, hcl⟩
  step with next_link_spec hX x.chain cl.deref (by rw [deref_val, hcl, hc1]; exact hu.append hv) (by simp) as ⟨d, hd⟩
  step with to_vec_words as ⟨u', hu'⟩
  step with to_vec_words as ⟨v', hv'⟩
  step with request_three_spec x.label x.group x.lane u v h.share.id hu hv as ⟨b, hb⟩
  exact ⟨⟨hb, hpass⟩, h.share, h.mu, h.chain ▸ hd, by simpa only [e0] using first, hu' ▸ hu, hv' ▸ hv⟩

theorem finish_call (hp : IsPublic p P) (h : IsSession x s) (rs : Slice (alloc.vec.Vec U8)) (sm : ∀ v ∈ rs.val, Small v.val) :
    x.finish p rs ⦃ r => Gives Sent r (s.finish O (owned rs.val)) ⦄ := by
  unfold finish.Session.finish Session.finish
  step with unlock_spec hX h rs sm as ⟨r, hr⟩
  have some : ∀ m, s.unlock O (owned rs.val) = .ok m → s.psi ≠ none := fun m e t => by
    rw [Session.unlock, Session.locks, if_pos t] at e; cases e
  revert hr some
  rcases s.unlock O (owned rs.val) with err | m <;> rcases r with v | err' <;> intro hr some <;> simp only [Gives] at hr
  · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact hr
  have first := h.first
  have second := h.second
  obtain ⟨w, e2⟩ := Option.ne_none_iff_exists'.1 (some m rfl)
  rcases e1 : s.e with _ | e <;> rw [e1] at first
  · exact absurd first.2.1 (some m rfl)
  rw [e2] at second
  simp only [branch_ok, bind_tc_ok, e2, Option.getD_some, Std.lift, key.SET]
  have := signature_spec (v := (Layer.highOfPacked s.a.d e, w)) hp x.psi.deref v.deref x.w1.deref x.c_tilde first.hash (by simp [take])
    (by rw [deref_val]; exact first.high) (by rw [deref_val]; exact second.1) (by rw [deref_val]; exact hr)
  step with this as ⟨z, hz⟩
  step with hz as ⟨c, hc⟩
  step with hc as ⟨o, ho⟩
  have err : ∀ ct v m e, P.signature ct v m = .error e → e = .Signature := fun ct v m e t => by
    unfold Setting.signature at t
    dsimp only at t
    split_ifs at t
    exact (Except.error.inj t).symm
  have := err (take 48 (H (s.mu ++ w1Encode (Layer.highOfPacked s.a.d e)))) (Layer.highOfPacked s.a.d e, w) m
  simp only [Bind.bind, Except.bind]
  generalize P.signature _ _ m = z at ho this
  rcases z with e | z <;> rcases o with _ | b <;> simp_all [Except.toOption, Gives, Sent]

theorem open_spec (hp : IsPublic p P) {y} {h : Handed P} (hy : IsHanded y h) (i j : Usize) (m : Slice U8) (hm : Small m.val) :
    finish.Session.open p y i j m ⦃ r => Gives (fun a b => IsSession a.1 b.1 ∧ Sent a.2 b.2) r (h.open O i.val j.val (bytes m.val)) ⦄ := by
  unfold finish.Session.open Handed.open
  have l1 : y.shares.val.length = h.request.groups.length := by simpa using congrArg List.length hy.shares
  have l2 : y.d_low.val.length = h.request.groups.length := by simpa using congrArg List.length hy.dLow
  have l3 : y.void.val.length = h.request.groups.length := by simpa using congrArg List.length hy.void
  have l4 := hy.request.groups.length
  simp only [ge_iff_le, UScalar.le_equiv, vec_len_val, l1]
  by_cases c : h.request.groups.length ≤ i.val
  · rw [if_pos c, dif_neg (by omega)]; exact (spec_ok _).2 rfl
  rw [if_neg c]
  have hi : i.val < h.request.groups.length := by omega
  have r1 := congrArg (·[i.val]?) hy.shares
  have r2 := congrArg (·[i.val]?) hy.dLow
  have r3 := congrArg (·[i.val]?) hy.void
  simp only [List.getElem?_map, List.getElem?_ofFn, hi, dif_pos, List.getElem?_eq_getElem (l1 ▸ hi), List.getElem?_eq_getElem (l2 ▸ hi),
    List.getElem?_eq_getElem (l3 ▸ hi), Option.map_some, Option.some.injEq] at r1 r2 r3
  have k1 : y.shares.val[i.val].val.length = P.k := by simpa using congrArg List.length r1
  have k2 : y.d_low.val[i.val].val.length = P.k := by simpa using congrArg List.length r2
  have k3 : y.void.val[i.val].val.length = P.k := by simpa using congrArg List.length r3
  step as ⟨v, hv⟩
  subst hv
  rw [k1]
  by_cases c : P.k ≤ j.val
  · rw [if_pos c, dif_neg (by omega)]; exact (spec_ok _).2 rfl
  have hj : j.val < P.k := by omega
  rw [if_neg c, dif_pos ⟨hi, hj⟩]
  have t1 := congrArg (·[j.val]?) r1
  have t2 := congrArg (·[j.val]?) r2
  have t3 := congrArg (·[j.val]?) r3
  simp only [List.getElem?_map, List.getElem?_ofFn, hj, dif_pos, List.getElem?_eq_getElem (k1 ▸ hj), List.getElem?_eq_getElem (k2 ▸ hj),
    List.getElem?_eq_getElem (k3 ▸ hj), Option.map_some, Option.some.injEq] at t1 t2 t3
  step as ⟨v, hv⟩
  subst hv
  step as ⟨b, hb⟩
  rw [hb, t3]
  split_ifs with void
  · exact (spec_ok _).2 rfl
  rw [if_neg void] at t1
  step as ⟨g, hg⟩
  have big := P.helpers
  have cast : (UScalar.cast .U32 j).val = j.val := by scalar_tac
  have eg : g.val = h.request.groups[i.val].val := by
    have := hy.request.groups.get hi
    rwa [getElem!_pos y.request.groups.val i.val (by omega), ← hg] at this
  have hn : IsName y.label g (UScalar.cast .U32 j) (h.label, .ofNat _ h.request.groups[i.val].val, .ofNat _ j.val) :=
    ⟨hy.label, by rw [← eg]; exact (Nat.mod_eq_of_lt g.hBounds).symm, by rw [cast]; exact (Nat.mod_eq_of_lt (by omega)).symm⟩
  simp only [Std.lift, clone_words, bind_tc_ok]
  step with mu_spec hp m as ⟨mu, hmu⟩
  step as ⟨v3, h3⟩
  subst h3
  step as ⟨v4, h4⟩
  step as ⟨v6, h6⟩
  subst h6
  step as ⟨v7, h7⟩
  step with first_link_spec hX y.label g _ m hn hm as ⟨d, hd⟩
  step with request_one_spec y.label g _ m hn hm as ⟨r, hr⟩
  obtain ⟨-, -, -, len, nd, below, -⟩ := hy.rules
  have all : (h.request.S P).map Fin.val = h.request.signers.map ZMod.val := by
    unfold Request.S
    generalize h.request.signers = l at below
    induction l with
    | nil => rfl
    | cons a l ih => simp [below a List.mem_cons_self, ih fun b hb => below b (List.mem_cons_of_mem _ hb)]
  have small (c) : (((h.lane ⟨_, hi⟩ ⟨_, hj⟩).2 c).val : Fq).val = ((h.lane ⟨_, hi⟩ ⟨_, hj⟩).2 c).val :=
    ZMod.val_cast_of_lt (by have := ((h.lane ⟨_, hi⟩ ⟨_, hj⟩).2 c).2; unfold q; omega)
  refine ⟨⟨⟨hn, all ▸ hy.request.signers, ?_, h7 ▸ t1, ?_, ?_, fun c => ?_⟩, hmu, hd, ⟨rfl, rfl, show bytes (Array.repeat 64#usize 0#u8).val = _ by decide⟩, rfl⟩, hr⟩
  · rw [Holds, h4, t2, List.map_ofFn]; exact congrArg ofFn (funext fun c => (small c).symm)
  · exact List.Nodup.of_map Fin.val (all ▸ nd.map (ZMod.val_injective q))
  · simpa [len] using congrArg List.length all
  · exact (small c).trans_lt (Fin.is_lt _)
end

theorem leads [Wide] : Leads := by
  intro X O P p hX hp
  refine ⟨fun x h i j m hx hm => open_spec hX hp hx i j m hm, fun x s h => ⟨rfl, rfl, fun v e hv => claim_one_spec hX h v hv, fun v hv => ?_,
    fun u v w hu hv => claim_two_spec hX hp h u v hu hv, fun u v hv => ?_, fun rs sm =>
    ⟨sum_one_spec h rs sm, sum_two_spec hp h rs sm, ?_, ?_, locks_spec h rs sm, unlock_spec hX h rs sm, finish_call hX hp h rs sm⟩⟩⟩
  · unfold finish.Session.claim_one
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length, sizes, hv, not_false_iff, if_true]
  · unfold finish.Session.claim_two
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length, sizes]
    split_ifs <;> first | rfl | omega
  · unfold finish.Session.round_two Session.roundTwo
    step with sum_one_spec h rs sm as ⟨r, hr⟩
    revert hr
    rcases s.sumOne (owned rs.val) with err | e <;> rcases r with v | err' <;> intro hr <;> simp only [Gives] at hr
    · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact ⟨hr, h⟩
    simp only [branch_ok, bind_tc_ok]
    exact claim_one_spec hX h v.deref (by rw [deref_val]; exact hr)
  · unfold finish.Session.round_three Session.roundThree
    step with sum_two_spec hp h rs sm as ⟨r, hr⟩
    revert hr
    rcases s.sumTwo (owned rs.val) with err | w <;> rcases r with ⟨u, v⟩ | err' <;> intro hr <;> simp only [Gives] at hr
    · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact ⟨hr, h⟩
    simp only [branch_ok, bind_tc_ok]
    step with claim_two_spec hX hp h u.deref v.deref (by rw [deref_val]; exact hr.1) (by rw [deref_val]; exact hr.2) as ⟨r, y, h1, h2⟩
    revert h1
    rcases (s.claimTwo O w).1 with err | ⟨b, c⟩ <;> rcases r with ⟨a, d⟩ | err' <;> intro h1 <;> simp only [Gives] at h1
    · simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact ⟨h1, h2⟩
    obtain ⟨h1, rfl⟩ := h1
    simp only [branch_ok, bind_tc_ok]
    cases d
    · exact (spec_ok _).2 ⟨rfl, h2⟩
    · exact (spec_ok _).2 ⟨h1, h2⟩
end Refine.GyreHelped
