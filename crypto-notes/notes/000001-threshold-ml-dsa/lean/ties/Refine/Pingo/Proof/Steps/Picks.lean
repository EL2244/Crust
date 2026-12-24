import Refine.Pingo.Proof.Steps.Commit.Loops
import Refine.Pingo.Proof.Score
/-! # The picks of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open ControlFlow
variable {Γ : Family}
namespace Sr

theorem flat_cut (l : List (Std.Array U16 256#usize)) (a n : ℕ) :
    ((l.drop a).take n).flatMap (nats ·.val) = ((l.flatMap (nats ·.val)).drop (256 * a)).take (256 * n) := by
  induction l generalizing a n with
  | nil => simp
  | cons x l ih =>
    have lx : (nats x.val).length = 256 := by simp [nats]
    rcases a with _ | a
    · rcases n with _ | n
      · simp
      · have := ih 0 n
        simp only [List.drop_zero, Nat.mul_zero] at this ⊢
        rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, this, List.take_append, List.take_of_length_le (l := nats x.val) (by omega), lx,
          show 256 * (n + 1) - 256 = 256 * n by omega]
    · rw [List.drop_succ_cons, List.flatMap_cons, List.drop_append, List.drop_of_length_le (l := nats x.val) (by omega), lx, List.nil_append, ih,
        show 256 * (a + 1) - 256 = 256 * a by omega]
/-- The list holds the pick of each attempt on the cells l, and none for a void one. -/
def Picked (O : Outside) (mu : Bytes) (l : List ℕ) (a : List Attempt) (picks : List (Option Pick)) : Prop :=
  picks.length = a.length ∧ ∀ k (hk : k < a.length),
    picks[k]! = (if a[k].void then none else O.steer mu ((l.drop (1536 * k)).take 1536)) ∧
      ∀ c ∈ picks[k]!, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false
theorem Picked.take {O mu l a picks} (h : Picked O mu l a picks) {k} (hk : k < a.length) : picks.take (k + 1) = picks.take k ++ [picks[k]!] := by
  rw [getElem!_pos picks k (h.1 ▸ hk), List.take_succ_eq_append_getElem]

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
theorem steer_all_spec (c : Ctx key K O live) (mu : Digest) (cells : Slice (Std.Array U16 256#usize)) (void : Slice Bool) (a : List Attempt)
    (hv : void.val = a.map (·.void)) (ha : a.length = K.size) (l : List ℕ) (hl : cells.val.flatMap (nats ·.val) = l)
    (ll : l.length = K.size * 1536) (sm : ∀ x ∈ l, x < 1024) :
    session.steer_all key mu cells void ⦃ r => Picked O (bytes mu.val) l a r.val ⦄ := by
  have mx := c.words.max
  have sz := c.size
  have lc : cells.val.length = 6 * K.size := by have := Cm.flat_length cells.val; rw [hl, ll] at this; omega
  have lv : void.val.length = a.length := by simp [hv]
  unfold session.steer_all session.steer_all_loop
  refine index_loop _ (fun n (v : alloc.vec.Vec (Option Pick)) => v.val.length = n ∧ ∀ k (hk : k < a.length), k < n →
    v.val[k]! = (if a[k].void then none else O.steer (bytes mu.val) ((l.drop (1536 * k)).take 1536)) ∧
      ∀ c ∈ v.val[k]!, (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ a[k].void = false) _ _ _ _ (by simp) ⟨rfl, fun _ _ h => nomatch h⟩ ?_ ?_
  · rintro k it it' v hk e ⟨l1, l2⟩
    have hk : k.val < a.length := by simpa [lv] using hk
    simp only [session.steer_all_loop.body, e, bind_tc_ok, Cm.arc]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨u, eu', _⟩
    have eu : u.val = (cells.val.drop (6 * k.val)).take 6 := by rw [eu', List.slice, e3, e2, e1]; simp
    have fu : u.val.flatMap (nats ·.val) = (l.drop (1536 * k.val)).take 1536 := by
      rw [eu, flat_cut, hl, show 256 * (6 * k.val) = 1536 * k.val by omega]
    refine spec_bind (c.meets.steer mu u (by simp [eu]; omega) fun p hp x hx => sm _ ?_) ?_
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (fu ▸ List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem hx⟩))
    rintro pick ⟨ep, tp⟩
    rw [fu] at ep
    step as ⟨w, ew⟩
    obtain rfl : w = a[k.val].void := by simp [ew, hv]
    rw [show (if a[k.val].void = true then ok none else ok pick) = ok (if a[k.val].void = true then none else pick) by split <;> rfl, bind_tc_ok]
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', l1], fun j hj lt => ?_⟩
    by_cases q : j < k.val
    · rw [hv', getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val j (by omega)]
      exact l2 j hj q
    obtain rfl : j = k.val := by omega
    rw [hv', getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton, ← ep]
    refine ⟨rfl, ?_⟩
    split
    · simp
    · exact fun c hc => ⟨tp c hc, Bool.eq_false_iff.2 ‹_›⟩
  · rintro it it' v e ⟨l1, l2⟩
    simp only [session.steer_all_loop.body, e, bind_tc_ok]
    have n : void.len.val = a.length := by simp [lv]
    exact (spec_ok _).2 ⟨_, rfl, l1.trans n, fun k hk => l2 k hk (n ▸ hk)⟩
end Sr
end Refine.Pingo
