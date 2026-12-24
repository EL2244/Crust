import Aggregate.Circuit.Proof.BallBase.Bits
import Aggregate.Circuit.Proof.BallBase.RouteAcc

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem getD_modify {α : Type} (l : List α) (n i : ℕ) (f : α → α) (d : α) :
    (l.modify n f).getD i d = if n = i ∧ i < l.length then f (l.getD i d) else l.getD i d := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_modify]
    by_cases h : n = i <;> simp [h, hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    simp [hi]

theorem foldl_disj {α β : Type} (d : α) (a b : ℕ → ℕ) (Wf : ℕ → α → α → β) (Ua Ub : ℕ → α → α) :
    ∀ (vs : List ℕ) (acc : List β) (x : List α), vs.Nodup →
      (∀ v ∈ vs, a v ≠ b v ∧ a v < x.length ∧ b v < x.length) →
      (∀ v ∈ vs, ∀ v' ∈ vs, v ≠ v' → a v ≠ a v' ∧ a v ≠ b v' ∧ b v ≠ a v' ∧ b v ≠ b v') →
      let r := vs.foldl (fun st v => (st.1 ++ [Wf v (st.2.getD (a v) d) (st.2.getD (b v) d)],
        (st.2.modify (a v) (Ua v)).modify (b v) (Ub v))) (acc, x)
      r.1 = acc ++ vs.map (fun v => Wf v (x.getD (a v) d) (x.getD (b v) d)) ∧ r.2.length = x.length ∧
      (∀ v ∈ vs, r.2.getD (a v) d = Ua v (x.getD (a v) d) ∧ r.2.getD (b v) d = Ub v (x.getD (b v) d)) ∧
      (∀ i, (∀ v ∈ vs, i ≠ a v ∧ i ≠ b v) → r.2.getD i d = x.getD i d)
  | [], acc, x, _, _, _ => by simp
  | v :: vs, acc, x, hnd, hlen, hdisj => by
      intro r
      rw [List.nodup_cons] at hnd
      set x1 := (x.modify (a v) (Ua v)).modify (b v) (Ub v) with hx1
      have hl1 : x1.length = x.length := by simp [hx1]
      obtain ⟨hab, ha, hb⟩ := hlen v List.mem_cons_self
      have hx1i : ∀ i, i ≠ a v → i ≠ b v → x1.getD i d = x.getD i d := by
        intro i h1 h2; rw [hx1, getD_modify, getD_modify]; simp [Ne.symm h1, Ne.symm h2]
      have hx1a : x1.getD (a v) d = Ua v (x.getD (a v) d) := by
        rw [hx1, getD_modify, getD_modify]; simp [hab, Ne.symm hab, ha]
      have hx1b : x1.getD (b v) d = Ub v (x.getD (b v) d) := by
        rw [hx1, getD_modify, getD_modify]; simp [hab, Ne.symm hab, hb]
      have ih := foldl_disj d a b Wf Ua Ub vs (acc ++ [Wf v (x.getD (a v) d) (x.getD (b v) d)]) x1 hnd.2
        (fun v' hv' => by rw [hl1]; exact hlen v' (List.mem_cons_of_mem _ hv'))
        (fun v1 h1 v2 h2 hne => hdisj v1 (List.mem_cons_of_mem _ h1) v2 (List.mem_cons_of_mem _ h2) hne)
      have hsep : ∀ v' ∈ vs, a v' ≠ a v ∧ a v' ≠ b v ∧ b v' ≠ a v ∧ b v' ≠ b v := by
        intro v' hv'
        have hne : v' ≠ v := fun e => hnd.1 (e ▸ hv')
        exact hdisj v' (List.mem_cons_of_mem _ hv') v List.mem_cons_self hne
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (vs.foldl _ (acc ++ [_], x1)).1 = _
        rw [i1]
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
        congr 2
        refine List.map_congr_left fun v' hv' => ?_
        obtain ⟨s1, s2, s3, s4⟩ := hsep v' hv'
        rw [hx1i _ s1 s2, hx1i _ s3 s4]
      · show (vs.foldl _ (acc ++ [_], x1)).2.length = _
        rw [i2, hl1]
      · intro v' hv'
        rcases List.mem_cons.1 hv' with rfl | hv'
        · have hna : ∀ w ∈ vs, a v' ≠ a w ∧ a v' ≠ b w := fun w hw => ⟨(hsep w hw).1.symm, (hsep w hw).2.2.1.symm⟩
          have hnb : ∀ w ∈ vs, b v' ≠ a w ∧ b v' ≠ b w := fun w hw => ⟨(hsep w hw).2.1.symm, (hsep w hw).2.2.2.symm⟩
          show (vs.foldl _ (acc ++ [_], x1)).2.getD _ d = _ ∧ (vs.foldl _ (acc ++ [_], x1)).2.getD _ d = _
          rw [i4 _ hna, i4 _ hnb, hx1a, hx1b]; exact ⟨rfl, rfl⟩
        · obtain ⟨j1, j2⟩ := i3 v' hv'
          obtain ⟨s1, s2, s3, s4⟩ := hsep v' hv'
          show (vs.foldl _ (acc ++ [_], x1)).2.getD _ d = _ ∧ (vs.foldl _ (acc ++ [_], x1)).2.getD _ d = _
          rw [j1, j2, hx1i _ s1 s2, hx1i _ s3 s4]; exact ⟨rfl, rfl⟩
      · intro i hi
        show (vs.foldl _ (acc ++ [_], x1)).2.getD i d = _
        rw [i4 i fun w hw => hi w (List.mem_cons_of_mem _ hw)]
        exact hx1i i (hi v List.mem_cons_self).1 (hi v List.mem_cons_self).2

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

def loLm (l : ℕ) : W := (List.range 8).foldl (fun a b => if (b / 2 ^ l) % 2 = 0 then a ||| 0xff#64 <<< (8 * b) else a) 0
def loR (l : ℕ) : ℤ := 8 * 2 ^ l

def dfE (l : ℕ) (e : WordExpr) : WordExpr := (e ^^^ e.rot (-(loR l))).mask (loLm l)

theorem foldl_push_if {α β : Type} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → α → β) :
    ∀ (vs : List ℕ) (acc : List β) (x : α),
      vs.foldl (fun st v => if P v then (st.1 ++ [f v st.2], st.2) else st) (acc, x) =
        (acc ++ (vs.filter P).map (f · x), x)
  | [], acc, x => by simp
  | v :: vs, acc, x => by
      by_cases h : P v
      · simp only [List.foldl_cons, h, if_true]
        rw [foldl_push_if P f vs]
        simp [h]
      · simp only [List.foldl_cons, h, if_false]
        rw [foldl_push_if P f vs]
        simp [h]

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem lm_bit (l : ℕ) (hl : l < 3) : ∀ p < 64, (loLm l).getLsbD p = decide (p / 8 / 2 ^ l % 2 = 0) := by
  interval_cases l <;> decide +kernel

theorem rotk (x : W) (k p : ℕ) (hk : k < 64) (hp : p < 64) :
    (x.rotateLeft k).getLsbD p = x.getLsbD ((p + 64 - k) % 64) := by
  rw [getLsbD_rotl _ _ _ hp]; congr 1; omega

theorem bv_bit (l : ℕ) (hl : l < 3) (Xa Xb : W) (q : ℕ) (hq : q < 64) :
    (((Xa ^^^ Xa.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l) ^^^
        (((Xb ^^^ Xb.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l).rotateLeft (8 * 2 ^ l))).getLsbD q =
      if q / 8 / 2 ^ l % 2 = 0 then (Xa.getLsbD q ^^ Xa.getLsbD (q + 8 * 2 ^ l))
      else (Xb.getLsbD (q - 8 * 2 ^ l) ^^ Xb.getLsbD q) := by
  have hr : 8 * 2 ^ l < 64 := by interval_cases l <;> norm_num
  have hr0 : 0 < 8 * 2 ^ l := by positivity
  have hq1 : (q + 64 - 8 * 2 ^ l) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor, rotk _ _ _ (by omega) hq,
    rotk _ _ _ hr hq, BitVec.getLsbD_and, BitVec.getLsbD_xor, rotk _ _ _ (by omega) hq1,
    lm_bit l hl q hq, lm_bit l hl _ hq1]
  by_cases hlow : q / 8 / 2 ^ l % 2 = 0
  · have h1 : ¬ ((q + 64 - 8 * 2 ^ l) % 64 / 8 / 2 ^ l % 2 = 0) := by interval_cases l <;> simp at * <;> omega
    have h2 : (q + 64 - (64 - 8 * 2 ^ l)) % 64 = q + 8 * 2 ^ l := by interval_cases l <;> simp at * <;> omega
    simp only [hlow, h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.xor_false, if_true]
  · have h1 : (q + 64 - 8 * 2 ^ l) % 64 = q - 8 * 2 ^ l := by interval_cases l <;> simp at * <;> omega
    have h2 : (q - 8 * 2 ^ l) / 8 / 2 ^ l % 2 = 0 := by interval_cases l <;> simp at * <;> omega
    have h3 : (q - 8 * 2 ^ l + 64 - (64 - 8 * 2 ^ l)) % 64 = q := by interval_cases l <;> simp at * <;> omega
    simp only [hlow, h1, h2, h3, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_xor, if_false]

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem sel (x y c : Bool) : (x ^^ (c && (x ^^ y))) = (if c then y else x) := by
  cases x <;> cases y <;> cases c <;> rfl

theorem sel' (x y c : Bool) : (x ^^ (c && (y ^^ x))) = (if c then y else x) := by
  cases x <;> cases y <;> cases c <;> rfl

theorem lo_a (l : ℕ) (hl : l < 3) (Xa Xb A T : W)
    (hT : ∀ q < 64, T.getLsbD q = (A.getLsbD q && (((Xa ^^^ Xa.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l) ^^^
        (((Xb ^^^ Xb.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l).rotateLeft (8 * 2 ^ l))).getLsbD q))
    (q : ℕ) (hq : q < 64) :
    (Xa ^^^ (T &&& loLm l) ^^^ (T &&& loLm l).rotateLeft (8 * 2 ^ l)).getLsbD q =
      if q / 8 / 2 ^ l % 2 = 0 then (if A.getLsbD q then Xa.getLsbD (q + 8 * 2 ^ l) else Xa.getLsbD q)
      else (if A.getLsbD (q - 8 * 2 ^ l) then Xa.getLsbD (q - 8 * 2 ^ l) else Xa.getLsbD q) := by
  have hr : 8 * 2 ^ l < 64 := by interval_cases l <;> norm_num
  have hq1 : (q + 64 - 8 * 2 ^ l) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, rotk _ _ _ hr hq, BitVec.getLsbD_and,
    lm_bit l hl q hq, lm_bit l hl _ hq1, hT q hq, hT _ hq1, bv_bit l hl _ _ q hq, bv_bit l hl _ _ _ hq1]
  by_cases hlow : q / 8 / 2 ^ l % 2 = 0
  · have h1 : ¬ ((q + 64 - 8 * 2 ^ l) % 64 / 8 / 2 ^ l % 2 = 0) := by interval_cases l <;> simp at * <;> omega
    simp only [hlow, h1, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.xor_false, if_true, if_false]
    exact sel _ _ _
  · have h1 : (q + 64 - 8 * 2 ^ l) % 64 = q - 8 * 2 ^ l := by interval_cases l <;> simp at * <;> omega
    have h2 : (q - 8 * 2 ^ l) / 8 / 2 ^ l % 2 = 0 := by interval_cases l <;> simp at * <;> omega
    have h3 : q - 8 * 2 ^ l + 8 * 2 ^ l = q := by interval_cases l <;> simp at * <;> omega
    simp only [hlow, h1, h2, h3, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.xor_false, if_true,
      if_false]
    exact sel' _ _ _

theorem lo_b (l : ℕ) (hl : l < 3) (Xa Xb A T : W)
    (hT : ∀ q < 64, T.getLsbD q = (A.getLsbD q && (((Xa ^^^ Xa.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l) ^^^
        (((Xb ^^^ Xb.rotateLeft (64 - 8 * 2 ^ l)) &&& loLm l).rotateLeft (8 * 2 ^ l))).getLsbD q))
    (q : ℕ) (hq : q < 64) :
    (Xb ^^^ (T &&& ~~~loLm l) ^^^ (T &&& ~~~loLm l).rotateLeft (64 - 8 * 2 ^ l)).getLsbD q =
      if q / 8 / 2 ^ l % 2 = 0 then (if A.getLsbD (q + 8 * 2 ^ l) then Xb.getLsbD (q + 8 * 2 ^ l) else Xb.getLsbD q)
      else (if A.getLsbD q then Xb.getLsbD (q - 8 * 2 ^ l) else Xb.getLsbD q) := by
  have hr : 8 * 2 ^ l < 64 := by interval_cases l <;> norm_num
  have hr0 : 0 < 8 * 2 ^ l := by positivity
  have hq1 : (q + 64 - (64 - 8 * 2 ^ l)) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, rotk _ _ _ (by omega) hq, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_not, lm_bit l hl q hq, lm_bit l hl _ hq1, hT q hq, hT _ hq1,
    bv_bit l hl _ _ q hq, bv_bit l hl _ _ _ hq1]
  simp only [hq, hq1, decide_true, Bool.true_and]
  by_cases hlow : q / 8 / 2 ^ l % 2 = 0
  · have h0 : (q + 64 - (64 - 8 * 2 ^ l)) % 64 = q + 8 * 2 ^ l := by interval_cases l <;> simp at * <;> omega
    have h1 : ¬ ((q + 8 * 2 ^ l) / 8 / 2 ^ l % 2 = 0) := by interval_cases l <;> simp at * <;> omega
    have h3 : q + 8 * 2 ^ l - 8 * 2 ^ l = q := by omega
    simp only [h0, hlow, h1, h3, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.and_false, Bool.xor_false, if_true, if_false]
    exact sel _ _ _
  · have h1 : ¬ ((q + 64 - (64 - 8 * 2 ^ l)) % 64 / 8 / 2 ^ l % 2 = 0) ∨
        (q + 64 - (64 - 8 * 2 ^ l)) % 64 / 8 / 2 ^ l % 2 = 0 := by tauto
    have hx : (q + 64 - (64 - 8 * 2 ^ l)) % 64 / 8 / 2 ^ l % 2 = 0 := by interval_cases l <;> simp at * <;> omega
    simp only [hlow, hx, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.xor_false, if_true, if_false]
    exact sel' _ _ _

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem loR_pos (l : ℕ) (hl : l < 3) : ((loR l) % 64).toNat = 8 * 2 ^ l := by
  interval_cases l <;> decide
theorem loR_neg (l : ℕ) (hl : l < 3) : ((-(loR l)) % 64).toNat = 64 - 8 * 2 ^ l := by
  interval_cases l <;> decide

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

variable (z : ℕ → W)

theorem and_ones_ok (a b c : WordExpr) (h : AndW.Ok (a.mask ones, b.mask ones, c.mask ones, ones) z) :
    ∀ q < 64, (c.eval z).getLsbD q = ((a.eval z).getLsbD q && (b.eval z).getLsbD q) := by
  intro q hq
  have := (AndW.ok_push_iff a b c ones z).1 h q hq (by rw [ones, BitVec.getLsbD_allOnes]; simp [hq])
  exact this.symm

theorem ite_testBit (c : Bool) (a b : ℕ) (i : ℕ) :
    (if c = true then a.testBit i else b.testBit i) = (if c = true then a else b).testBit i := by
  split_ifs <;> rfl

end Aggregate.Circuit.Rounds.Circ.Route
