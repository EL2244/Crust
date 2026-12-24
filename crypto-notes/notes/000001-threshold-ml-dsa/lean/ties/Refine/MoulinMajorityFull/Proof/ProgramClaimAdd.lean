import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeWait
import Refine.MoulinMajorityFull.Proof.Slots
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Claim
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull Refine.MoulinMajorityFull.Prog
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

def RecOk (m : Prog) (c : program.Program) (r : program.Claims) : Prop :=
  r.x.len.val = r.per.val * r.len.val ∧ r.y.len.val = r.x.len.val ∧ (r.v.len.val = 0 ∨ r.v.len.val = r.len.val) ∧
    r.less.val ≤ 1 ∧ ∀ w ∈ [r.x, r.y, r.v], IsW c w (wv w) ∧ ∀ i < w.len.val, (wv w).get m.lists i < m.wires

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  have := Usize.max_succ_eq_pow
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at this <;> omega
theorem cast_u32 (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 32 := by scalar_tac
  have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega)
  omega

theorem NodeIs.more_claims {n : program.Node} (h : NodeIs c m n) (cl : alloc.vec.Vec program.Claims) (n1 n2 : Usize)
    (cs : List CW) (hc : m.count ≤ cs.length) :
    NodeIs { c with claims := cl, count := n1, products := n2 } { m with claims := cs } n := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨a1, a2, a3, ?_⟩
  rcases a4 with A | ⟨b1, b2, l, b3, b4, b5⟩ | C
  · exact .inl A
  · refine .inr (.inl ⟨b1, b2, l, b3, fun z hz => ?_, b5⟩)
    obtain ⟨d1, d2, d3, d4⟩ := b4 z hz
    exact ⟨d1, d2, fun e he => lt_of_lt_of_le (d3 e he) hc, d4⟩
  · exact .inr (.inr C)

def added (m : Prog) (r : program.Claims) (mk : Option (Bool × ℕ)) : List CW :=
  (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2.claims.drop m.claims.length
theorem claims_claim (m : Prog) (r : program.Claims) (mk : Option (Bool × ℕ)) :
    (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2.claims = m.claims ++ added m r mk := by
  simp [added, Prog.claim]
theorem added_length (m : Prog) (r : program.Claims) (mk : Option (Bool × ℕ)) : (added m r mk).length = r.len.val := by
  simp [added, Prog.claim]

theorem cw_claim (m : Prog) (r : program.Claims) (mk : Option (Bool × ℕ)) :
    cw m.lists r = (added m r mk).map CW.shape := by
  simp [cw, added, Prog.claim, CW.shape, List.map_map, Function.comp_def, wv]
  intro a _
  by_cases hv0 : r.v.len.val = 0 <;> simp [hv0]

theorem Is.claimed (h : Is c m) (r : program.Claims) (cl : alloc.vec.Vec program.Claims) (n1 n2 : Usize)
    (hcl : cl.val = c.claims.val ++ [r]) (hn1 : n1.val = c.count.val + r.len.val) (hn2 : n2.val = c.products.val + r.x.len.val)
    (hr : RecOk m c r) (pre : m.PreClaim (wv r.x) (wv r.y) (wv r.v)) (hpos : 0 < r.len.val) (mk : Option (Bool × ℕ)) :
    Is { c with claims := cl, count := n1, products := n2 }
      (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2 := by
  obtain ⟨hlx, hly, hlv, hless, hw⟩ := hr
  obtain ⟨hxm, hym, hvm, hxw, hyw, hvw⟩ := pre
  have e := claims_claim m r mk
  have el := added_length m r mk
  have hcount : m.count ≤ (m.claims ++ added m r mk).length := by simp [Prog.count]
  refine
    { h with
      sizes := ?_
      claims := ?_
      count := ?_
      shown := ?_
      recs := ?_
      products := ?_
      landed := ?_
      ready := ?_
      nodes := ?_ }
  · refine ⟨?_, h.sizes.2⟩
    show cl.val.length ≤ Prog.count _
    have := h.sizes.1
    rw [hcl, Prog.count, e, List.length_append, List.length_append, el]
    simp only [Prog.count] at this
    simp only [List.length_singleton]
    omega
  · show cl.val.flatMap (cw m.lists) = _
    rw [e, hcl, List.flatMap_append, h.claims, List.map_append, List.flatMap_singleton, cw_claim m r mk]
  · show n1.val = _
    rw [hn1, h.count, Prog.count, Prog.count, e, List.length_append, el]
  · show m.values.length ≤ _
    exact h.shown.trans (by rw [Prog.count, Prog.count, e]; simp)
  · intro r' hr'
    rw [hcl, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact h.recs r' hr'
    · exact ⟨hlx, hly, hlv, hless, hw⟩
  · show n2.val = ((m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2.claims.map (·.pairs.length)).sum
    rw [hn2, h.products, Prog.products, e, List.map_append, List.sum_append, hlx]
    congr 1
    simp [added, Prog.claim, List.map_map, Function.comp_def, Nat.mul_comm]
  · refine ⟨by have := h.landed.1; rw [hcl]; simp; omega, ?_⟩
    show ((cl.val.take c.received.val).flatMap (cw m.lists)).length = m.landed
    rw [hcl, List.take_append_of_le_length h.landed.1]
    exact h.landed.2
  · intro x hx
    rw [e, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.ready x hx
    · simp only [added, Prog.claim, List.drop_left', List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      refine ⟨fun p hp => ?_, fun w hw => ?_⟩
      · simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hkj : r.per.val * k + j < r.per.val * r.len.val := by nlinarith
        have hix : r.per.val * k + j < (wv r.x).len := by simp only [wv]; omega
        have hiy : r.per.val * k + j < (wv r.y).len := by simp only [wv]; omega
        exact ⟨Bool.eq_false_iff.2 fun hc => hxw ⟨_, hix, hc⟩, Bool.eq_false_iff.2 fun hc => hyw ⟨_, hiy, hc⟩⟩
      · dsimp only at hw
        split at hw
        · cases hw
        · next hv0 =>
          rw [Option.mem_some_iff] at hw
          subst hw
          have hkv : k < (wv r.v).len := by simp only [wv] at hv0 ⊢; omega
          exact Bool.eq_false_iff.2 fun hc => hvw ⟨_, hkv, hc⟩
  · refine ⟨fun n hn => NodeIs.more_claims (h.nodes.1 n hn) cl n1 n2 _ (by simp [Prog.count]), h.nodes.2⟩

theorem claim_spec (h : Is c m) (r : program.Claims) (hr : RecOk m c r) (pre : m.PreClaim (wv r.x) (wv r.y) (wv r.v))
    (hq : m.count + r.len.val < 2 ^ 32 ∧ m.products + r.x.len.val < 2 ^ 32) (mk : Option (Bool × ℕ)) :
    c.claim r ⦃ z => Is z.2 (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2 ∧
      Places z.1 (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).1 ∧
      ∃ cl n1 n2, z.2 = { c with claims := cl, count := n1, products := n2 } ∧
        cl.val = if r.len.val = 0 then c.claims.val else c.claims.val ++ [r] ⦄ := by
  unfold program.Program.claim
  obtain ⟨hxm, hym, hvm, hxw, hyw, hvw⟩ := pre
  have hx := (hr.2.2.2.2 r.x (by simp)).1
  have hy := (hr.2.2.2.2 r.y (by simp)).1
  have hv := (hr.2.2.2.2 r.v (by simp)).1
  step with Node.waits_spec h hx hxm as ⟨b, hb⟩
  rw [hb, decide_eq_false hxw]
  simp only [Bool.false_eq_true, if_false]
  step with Node.waits_spec h hy hym as ⟨b1, hb1⟩
  rw [hb1, decide_eq_false hyw]
  simp only [Bool.false_eq_true, if_false]
  step with Node.waits_spec h hv hvm as ⟨b2, hb2⟩
  rw [hb2, decide_eq_false hvw]
  simp only [Bool.false_eq_true, not_false_eq_true, massert, if_true, bind_tc_ok]
  have hs := h.sizes.1
  have hc := h.count
  have hpr := h.products
  have ub := usize_big
  split
  · next hpos =>
    have hpos' : 0 < r.len.val := by scalar_tac
    step*
    have hi : i.val = r.len.val := by rw [i_post, cast_u32]
    have hi4 : i4.val = r.len.val := by rw [i4_post, cast_u32]
    refine ⟨Is.claimed h r x i1 i3 x_post (by rw [i1_post, hi]) (by rw [i3_post, i2_post])
      hr ⟨hxm, hym, hvm, hxw, hyw, hvw⟩ hpos' mk, ⟨?_, ?_⟩, x, i1, i3, rfl, ?_⟩
    · show i5.val = m.count
      rw [i5_post, i1_post, hi, hi4, hc]; omega
    · show i1.val = m.count + r.len.val
      rw [i1_post, hi, hc]
    · rw [if_neg (by omega)]; simp_all
  · next hpos =>
    have h0 : r.len.val = 0 := by scalar_tac
    have hx0 : r.x.len.val = 0 := by rw [hr.1, h0]; simp
    step*
    have hi : i.val = 0 := by rw [i_post, cast_u32, h0]
    have hi4 : i4.val = 0 := by rw [i4_post, cast_u32, h0]
    have e1 : i1 = c.count := UScalar.eq_of_val_eq (by rw [i1_post, hi]; simp)
    have e3 : i3 = c.products := UScalar.eq_of_val_eq (by rw [i3_post, i2_post, hx0]; simp)
    have em : (m.claim (wv r.x) (wv r.y) (wv r.v) r.len.val r.per.val (decide (r.less.val = 1)) mk).2 = m := by
      simp [Prog.claim, h0]
    rw [em, e1, e3]
    refine ⟨h, ⟨?_, ?_⟩, c.claims, c.count, c.products, rfl, by rw [if_pos h0]⟩
    · show i5.val = m.count
      rw [i5_post, i1_post, hi, hi4, hc]; simp
    · show c.count.val = m.count + r.len.val
      rw [hc, h0]; rfl
end Refine.MoulinMajorityFull.Prog.Claim
