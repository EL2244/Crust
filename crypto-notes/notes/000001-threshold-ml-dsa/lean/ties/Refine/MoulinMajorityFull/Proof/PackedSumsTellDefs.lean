import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def tlAt (seats : List U8) (dg r : ℕ) (dealer : U8) (g : ℕ) : List U8 := toldB seats dg (g % r) dealer
def cntT (seats : List U8) (dg r : ℕ) (dealer : U8) (s g : ℕ) : ℕ :=
  ((List.range g).filter (fun g' => decide (seats.getD s 0#u8 ∈ tlAt seats dg r dealer g'))).length
def zS (L : Laws I m) (streams : List F) (D : ℕ) : ℕ → ℕ → ZMod m := fun o g => (streams.map L.val).getD (D * o + g) 0

theorem cntT_succ (seats : List U8) (dg r : ℕ) (dealer : U8) (s g : ℕ) :
    cntT seats dg r dealer s (g + 1) = cntT seats dg r dealer s g +
      if seats.getD s 0#u8 ∈ tlAt seats dg r dealer g then 1 else 0 := by
  unfold cntT; rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : seats.getD s 0#u8 ∈ tlAt seats dg r dealer g
  · rw [if_pos h]; simp only [List.filter_cons, List.filter_nil, decide_eq_true h, if_true, List.length_singleton]
  · rw [if_neg h]; simp only [List.filter_cons, List.filter_nil, decide_eq_false h, Bool.false_eq_true, if_false, List.length_nil]

theorem toldB_nodup (seats : List U8) (hsn : seats.Nodup) (dg q : ℕ) (d : U8) : (toldB seats dg q d).Nodup := by
  have hOn : ((seats.rotate q).take (seats.length - dg - 1)).Nodup := ((List.nodup_rotate).2 hsn).sublist (List.take_sublist _ _)
  unfold toldB; dsimp only
  split_ifs
  · exact hOn.filter _
  · exact hOn.sublist (List.drop_sublist _ _)
  · exact hOn

theorem toldB_not_dealer (seats : List U8) (dg q : ℕ) (d : U8) : d ∉ toldB seats dg q d := by
  unfold toldB; dsimp only
  split_ifs with h1 h2
  · intro h; have := (List.mem_filter.1 h).2; simp at this
  · intro h; exact h2 (List.mem_of_mem_drop h)
  · intro h; exact h1 (List.mem_rotate.1 (List.mem_of_mem_take h))

theorem cntT_mono (seats : List U8) (dg r : ℕ) (dealer : U8) (s : ℕ) {a b : ℕ} (h : a ≤ b) :
    cntT seats dg r dealer s a ≤ cntT seats dg r dealer s b := by
  unfold cntT; exact ((List.range_sublist.2 h).filter _).length_le

theorem cntT_lt (seats : List U8) (dg r : ℕ) (dealer : U8) (s : ℕ) {a b : ℕ} (h : a < b)
    (ht : seats.getD s 0#u8 ∈ tlAt seats dg r dealer a) : cntT seats dg r dealer s a < cntT seats dg r dealer s b := by
  have h1 := cntT_succ seats dg r dealer s a
  rw [if_pos ht] at h1
  have h2 := cntT_mono seats dg r dealer s (show a + 1 ≤ b by omega)
  omega

def TellAt (L : Laws I m) (seats others : List U8) (dg r : ℕ) (dealer : U8) (streams : List F) (D : ℕ) (atL : List F)
    (own : ZMod m) (N0 : ℕ → ℕ) (E0 : ℕ) (p : ℕ)
    (st : alloc.vec.Vec F × alloc.vec.Vec Usize × secret.Secret (alloc.vec.Vec F) × secret.Secret (alloc.vec.Vec F) ×
      secret.Secret (alloc.vec.Vec F)) : Prop :=
  let ss := seats.map (·.val); let z := zS L streams D
  let ent : alloc.vec.Vec F := st.1; let nx : alloc.vec.Vec Usize := st.2.1
  let ow : alloc.vec.Vec F := st.2.2.1; let vs : alloc.vec.Vec F := st.2.2.2.1; let cl : alloc.vec.Vec F := st.2.2.2.2
  Goods L ent.val ∧ ent.val.length = E0 ∧
  (∀ g < p, ∀ s < r, seats.getD s 0#u8 ∈ tlAt seats dg r dealer g →
    (ent.val.map L.val).getD (N0 s + cntT seats dg r dealer s g) 0 =
      polyZ ss dg dealer.val z g ((seats.getD s 0#u8).val : ZMod m) - z (others.idxOf (seats.getD s 0#u8)) g) ∧
  nx.val.length = r ∧ (∀ s (hs : s < nx.val.length), (nx.val[s]).val = N0 s + cntT seats dg r dealer s p) ∧
  Goods L ow.val ∧ ow.val.length = D ∧ (∀ g < p, (ow.val.map L.val).getD g 0 = polyZ ss dg dealer.val z g own) ∧
  Goods L vs.val ∧ vs.val.length = D * atL.length ∧
  (∀ g < p, ∀ q < atL.length, (vs.val.map L.val).getD (atL.length * g + q) 0 =
    polyZ ss dg dealer.val z g ((atL.map L.val).getD q 0)) ∧
  Goods L cl.val ∧ cl.val.length = dg + 1
end Refine.MoulinMajorityFull.Packed
