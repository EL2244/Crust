import Refine.MoulinHelped.Proof.Short.Last
import Refine.MoulinHelped.Proof.Sign.Phase
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The message of a round, and the first shares -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Tags (holds_nil)
open Refine.Helped.Sign (AttemptIs Loaded LiveIs rel_get)
variable {G : Setup} {X : Tables} {role : Role} {b : deposit.Ready} {H0 H : Here G} {keep o : OutputShares} {p : ReadyBatch}
  {s : short.Short}

theorem in_p {l : List U64} {n z} : Tags.Holds fpLaws l n (fun i => (z i).1) ↔ HoldsIn (m := modulus false) fpLaws false l n z :=
  holds_in (b := false) (L := fpLaws)
theorem in_q {l : List U32} {n z} : Tags.Holds fqLaws l n (fun i => (z i).2) ↔ HoldsIn (m := modulus true) fqLaws true l n z :=
  holds_in (b := true) (L := fqLaws)
/-- The form of n.1 values mod P and n.2 values mod q, where an empty vector is left out. -/
def formOf (n : ℕ × ℕ) : Form := (if n.1 = 0 then [] else [(false, n.1)]) ++ if n.2 = 0 then [] else [(true, n.2)]
theorem pack_formOf (n : ℕ × ℕ) (z : Vals) : MoulinHelped.pack (formOf n) z = MoulinHelped.pack [(false, n.1)] z ++ MoulinHelped.pack [(true, n.2)] z := by
  obtain ⟨a, c⟩ := n
  cases a <;> cases c <;> simp [formOf, MoulinHelped.pack, Form.size, span, skip, le]
theorem form_push {T : Type} {v : alloc.vec.Vec T} {n : ℕ} (h : v.val.length = n) (q : Bool) (mk : Usize → Result pack.Vector)
    (hm : ∀ i, mk i ⦃ x => FormIs x (q, i.val) ⦄) {form : alloc.vec.Vec pack.Vector} {M : Form} (hf : List.Forall₂ FormIs form.val M) (h1 : M.length ≤ 1) :
    (if v.val.isEmpty then ok form else do let x ← mk v.len; form.push x) ⦃ r => List.Forall₂ FormIs r.val (M ++ if n = 0 then [] else [(q, n)]) ⦄ := by
  subst h
  split <;> rename_i e
  · rw [if_pos (by simpa using e), List.append_nil]; exact (spec_ok _).2 hf
  · have := hf.length_eq
    refine spec_bind (hm _) fun x hx => ?_
    step as ⟨r, er⟩
    rw [er, if_neg (by simpa using e)]
    exact List.rel_append hf (.cons (by simpa using hx) .nil)
variable (hb : Signer role b H0 keep o p) (hc : ChannelIs role false 0 s.ch H) (ht : H.l.task = H0.l.task) (hs : H.l.party = H0.l.party)
include hb hc ht hs
/-- The loop that holds back the own verdicts in round 3. -/
theorem shown_spec {v : alloc.vec.Vec U32} {n : ℕ} {x : ℕ → Fq} (hv : Tags.Holds fqLaws v.val n x) :
    short.Short.send_loop ⟨0#usize, v.len⟩ s b v ⦃ r => r.1 = s ∧ Tags.Holds fqLaws (alloc.vec.Vec.val r.2) n fun k =>
      if s.ch.round.val = 3 ∧ k % #H0.l.task.signers = placeAs role H0 then 0 else x k ⦄ := by
  unfold short.Short.send_loop
  have lv : v.len.val = n := by simpa using hv.1
  refine index_loop _ (fun i (r : alloc.vec.Vec U32) => Tags.Holds fqLaws r.val n fun k =>
    if k < i ∧ s.ch.round.val = 3 ∧ k % #H0.l.task.signers = placeAs role H0 then 0 else x k) _ _ _ _ (by simp) (hv.congr (by simp)) ?_ ?_
  · intro i it it' r hi e J
    have same (c : ¬ (s.ch.round.val = 3 ∧ i.val % #H0.l.task.signers = placeAs role H0)) : Tags.Holds fqLaws r.val n fun k =>
        if k < i.val + 1 ∧ s.ch.round.val = 3 ∧ k % #H0.l.task.signers = placeAs role H0 then 0 else x k :=
      J.congr fun k _ => if_congr ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨by by_contra u; exact c ((show k = i.val by omega) ▸ a.2), a.2⟩⟩ rfl rfl
    simp only [short.Short.send_loop.body, e, bind_tc_ok, unc]
    split
    · have r3 : s.ch.round.val = 3 := by rw [‹s.ch.round = _›]; rfl
      refine spec_bind (own_spec hb hc ht hs i) fun u eu => ?_
      split
      · have := J.1
        simp only [secret_deref_mut, bind_tc_ok, unc]
        step as ⟨_, back, _, eb⟩
        refine ⟨_, rfl, ?_⟩
        rw [eb, alloc.vec.Vec.set_val_eq]
        exact holds_set J ⟨zero_q.1, zero_q.2.trans (if_pos ⟨by omega, r3, by simpa [eu] using ‹u = true›⟩).symm⟩ fun j _ c => by
          simp only [show j < i.val + 1 ↔ j < i.val by omega]
      · exact (spec_ok _).2 ⟨_, rfl, same fun a => ‹¬ u = true› (by simp [eu, a.2])⟩
    · exact (spec_ok _).2 ⟨_, rfl, same fun a => ‹¬ s.ch.round = _› (UScalar.eq_of_val_eq (a.1.trans (by simp)))⟩
  · intro it it' r e J
    simp only [short.Short.send_loop.body, e, bind_tc_ok, unc]
    exact (spec_ok _).2 ⟨_, rfl, rfl, J.congr fun k hk => by simp only [lv, hk, true_and]⟩
/-- send pads the values v, keeps them in full as y, and sends them without the own verdicts. H is the state in which the
message has left. -/
theorem send_spec (hx : bytes s.context.val = H.context) (fl : Flies role H) (hk : H.keys = H0.keys) {n : ℕ × ℕ} (hn : n.1 ≤ 2 ^ 21 ∧ n.2 ≤ 2 ^ 21)
    (fs : H.l.fields = [.sum (H0.l.task.signers.sort (· ≤ ·)) (formOf n)]) {both} {v y : Vals} (hv : Both both n v) (pads : Bool)
    (hy : y = if pads ∧ role ≠ .follower then v + H.padsAt X else v)
    (last : role ≠ .follower → (∀ k < n.1, (H.l.last.sum k).1 = (y k).1) ∧ ∀ k < n.2, (H.l.last.sum k).2 =
      if s.ch.round.val = 3 ∧ k % #H0.l.task.signers = placeAs role H0 then 0 else (y k).2) :
    short.Short.send (X := X.ext) s b both pads ⦃ r => bytes r.1.val = sentAt X role H H.l.last ∧ ∃ c full, r.2 = { s with ch := c, last := full } ∧
      ChannelIs role false 0 c H ∧ Waits X role c H ∧ Both full n y ⦄ := by
  obtain ⟨u, z⟩ := both
  have new : H.l.task.receivers = ∅ := ht ▸ hb.plain.2.1
  unfold short.Short.send
  simp only [unc, secret_deref, secret_new, alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_bind (form_push hv.1.1 false _ values_spec (M := []) .nil (by simp)) fun f1 h1 =>
    spec_bind (form_push hv.2.1 true _ values_q_spec h1 (by split <;> simp)) fun f2 h2 =>
    spec_bind (Pₘ := fun r : short.Short × deposit.Ready × alloc.vec.Vec U64 × alloc.vec.Vec U32 => r.1 = s ∧ r.2.1 = b ∧ Both r.2.2 n y) ?_ ?_
  · split
    · refine spec_bind hc.is_party fun c ec => spec_bind (Pₘ := fun r : deposit.Ready × alloc.vec.Vec U64 × alloc.vec.Vec U32 =>
        r.1 = b ∧ Both r.2 n y) ?_ fun r hr => (spec_ok _).2 ⟨rfl, hr⟩
      split
      · have nf : role ≠ .follower := by simpa [ec] using ‹c = true›
        obtain ⟨rfl, m⟩ := hb.kind.resolve_left nf
        have K : H.Keyed := by rw [Here.Keyed, ht, hs, hk]; exact hb.keyed rfl
        rw [hy, if_pos ⟨‹_›, nf⟩]
        exact spec_bind (padded_spec (b := false) side_p hc K (hs ▸ ht ▸ m) hx (ht ▸ hb.sorted.2.2) (in_p.1 hv.1) hn.1) fun u' hu =>
          spec_bind (padded_spec (b := true) side_q hc K (hs ▸ ht ▸ m) hx (ht ▸ hb.sorted.2.2) (in_q.1 hv.2) hn.2) fun z' hz' =>
          (spec_ok _).2 ⟨rfl, in_p.2 hu, in_q.2 hz'⟩
      · rw [hy, if_neg fun a => ‹¬ c = true› (by simpa [ec] using a.2)]; exact (spec_ok _).2 ⟨rfl, hv⟩
    · rw [hy, if_neg fun a => ‹¬ pads = true› a.1]; exact (spec_ok _).2 ⟨rfl, rfl, hv⟩
  rintro ⟨s', b', u', z'⟩ ⟨es, eb, g1, g2⟩
  obtain rfl : s = s' := es.symm
  obtain rfl : b = b' := eb.symm
  have w := hb.wide
  refine spec_bind (entry_spec (b := false) side_p (n := n.1) (in_p.1 (deref g1)) (by omega)) fun e1 he1 =>
    spec_bind (Tags.to_vec_spec fqLaws.clone _) fun z2 ez2 => spec_bind (shown_spec hb hc ht hs (ez2 ▸ deref g2)) ?_
  rintro ⟨s', z3⟩ ⟨es, g3⟩
  obtain rfl : s = s' := es.symm
  let sh : Vals := fun k => (0, if s.ch.round.val = 3 ∧ k % #H0.l.task.signers = placeAs role H0 then 0 else (y k).2)
  refine spec_bind (entry_spec (b := true) side_q (z := sh) (n := n.2) (in_q.1 (deref g3)) (by omega)) fun e2 he2 => ?_
  have l1 := (Bits.packs_iff.1 ⟨_, he1⟩).1; have l2 := (Bits.packs_iff.1 ⟨_, he2⟩).1
  simp only [bytes_length, Bits.size_one, width, Bool.false_eq_true, if_false, if_true] at l1 l2
  refine spec_bind (Sign.extend_secret _ (fun _ => rfl) e1 _ (by rw [deref_val]; omega)) fun e3 he3 =>
    spec_bind (plain_spec (l := H.l) (f := .sum (H0.l.task.signers.sort (· ≤ ·)) (formOf n)) hc.group rfl rfl (ht ▸ hb.sorted.2.2) fun j _ => ?_) fun c F => ?_
  · rw [deref_val]; exact List.forall₂_map_right_iff.2 h2
  refine spec_bind (single_spec c e3) ?_
  rintro ⟨m1, m2⟩ ⟨em1, em2⟩
  have hm : MessageIs X role H H.l.last (m1, m2) := ⟨by rw [FieldsAre, em1, fs]; exact .cons F .nil, by
    rw [em2, fs]
    refine .cons (fun r _ => ?_) .nil
    rw [he3, bytes_append, deref_val, he1, he2, Here.entryAt, if_pos new, pack_formOf]
    simp only [Bits.pack_one, Bits.wordsOf]
    congr 2 <;> refine List.map_congr_left fun k hk => ?_
    exacts [by simp [(last r).1 k (by simpa using hk)], by simp [(last r).2 k (by simpa using hk), sh]]⟩
  refine spec_bind (hc.send_spec fl (fun _ => sized_of_values (by simp [fs])) hm) ?_
  rintro ⟨m, _⟩ ⟨em, rfl⟩
  exact (spec_ok _).2 ⟨em, _, _, rfl, hc.fields .., ⟨hm, by simp [fs]⟩, g1, g2⟩
end Refine.Helped.Short
