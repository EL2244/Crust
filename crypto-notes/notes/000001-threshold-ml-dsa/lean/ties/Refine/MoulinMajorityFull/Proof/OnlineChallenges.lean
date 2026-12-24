import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.LocalFlow
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.SteerBase
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireRounds
import Rust.MoulinMajorityFull.Funs.Signing
open Common
open Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority

def chalBytes (c : Fin 256 → ℤ) : Bytes := List.ofFn fun e => .ofNat 256 (c e % 3).toNat
theorem one_challenge (a : Std.Array I64 256#usize) {c : Fin 256 → ℤ} (hc : IntsAre a.val c) (v : alloc.vec.Vec U8) (n : Usize)
    (hn : n.val = 256) (hv : v.val.length + 256 ≤ Usize.max) :
    challenges_loop0_loop0 ⟨0#usize, n⟩ v a ⦃ r => bytes r.val = bytes v.val ++ chalBytes c ⦄ := by
  unfold challenges_loop0_loop0
  refine Fips.range_loop _ 256 (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes v.val ++ (chalBytes c).take k ∧ r.val.length = v.val.length + k)
    _ _ _ hn (by simp) (by simp) ?_ ?_
  · intro k it it' r hk en ⟨hr, hl⟩
    simp only [challenges_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : x.val = c ⟨k.val, hk⟩ := by
      have := congrArg (·[k.val]?) hc
      simp only [ints, List.getElem?_map, List.getElem?_ofFn, hk, _root_.dite_true,
        List.getElem?_eq_getElem (show k.val < a.val.length by simpa using hk), Option.map_some, Option.some.injEq] at this
      rw [hx]; exact this
    step as ⟨i1, h1⟩
    have hm := Int.tmod_add_mul_tdiv x.val 3
    have r1 : -3 < i1.val ∧ i1.val < 3 := by
      rw [h1]; exact ⟨Int.lt_tmod_of_pos _ (by decide), Int.tmod_lt_of_pos _ (by decide)⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have e3 : i3.val = i2.val.toNat := by rw [h3, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨r', hr'⟩
    refine ⟨r', rfl, ?_, by rw [hr', List.length_append, hl]; rfl⟩
    rw [hr', List.take_add_one, ← List.append_assoc, ← hr]
    simp only [bytes, List.map_append, List.map_cons, List.map_nil, chalBytes, List.getElem?_ofFn, hk, _root_.dite_true, Option.toList_some]
    congr 2
    apply Fin.ext
    simp only [byte, Fin.val_ofNat, ← ex]
    omega
  · intro it r en ⟨hr, _⟩
    simp only [challenges_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, List.take_of_length_le (by rw [chalBytes, List.length_ofFn])]

theorem challenges_places {live : Slice (Option (pick.Pick × Attempt))} {n : ℕ} (hl : live.val.length = n) (hn : n ≤ 255)
    {c : ℕ → Fin 256 → ℤ} (h : ∀ j < n, ∃ x, live.val[j]? = some (some x) ∧ IntsAre x.1.c.val (c j)) :
    challenges live ⦃ r => bytes r.val = (List.range n).flatMap fun j => chalBytes (c j) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold challenges challenges_loop0
  step as ⟨i1, h1⟩
  refine Fips.range_loop _ n (fun k (r : alloc.vec.Vec U8) => bytes r.val = (List.range k).flatMap (fun j => chalBytes (c j)) ∧
    r.val.length = 256 * k) _ _ _ (by simp [hl]) (by simp) (by simp [alloc.vec.Vec.with_capacity, bytes]) ?_ ?_
  · intro k it it' r hk en ⟨hr, hlen⟩
    obtain ⟨⟨pk, tr⟩, hx, hc⟩ := h k.val hk
    simp only [challenges_loop0.body, en, bind_tc_ok]
    step as ⟨o, ho⟩
    have eo : o = some (pk, tr) := by
      rw [List.getElem?_eq_getElem (by omega)] at hx
      rw [ho]; exact Option.some.inj hx
    subst eo
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (one_challenge pk.c hc r _ (by simp) (by omega)) fun r' hr' => (spec_ok _).2 ⟨r', rfl, ?_, ?_⟩
    · rw [hr', hr, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · have := congrArg List.length hr'
      simp only [bytes, List.length_map, List.length_append, chalBytes, List.length_ofFn] at this
      omega
  · intro it r en ⟨hr, _⟩
    simp only [challenges_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

theorem picksOf_eq {y : ℕ → Option Shared.Gauss.Chal} {l : List ℕ} (hr : l.Pairwise (· < ·)) (hm : ∀ τ, τ ∈ l ↔ τ < 32 ∧ y τ ≠ none) :
    Here.picksOf y = (List.range l.length).flatMap fun j => chalBytes ((y (l.getD j 0)).getD 0) := by
  have e : l = (List.range 32).filter fun τ => y τ ≠ none :=
    (List.perm_ext_iff_of_nodup (hr.imp ne_of_lt) (List.nodup_range.filter _)).2 (fun τ => by simp [hm]) |>.eq_of_sortedLE
      (hr.imp le_of_lt).sortedLE ((List.pairwise_lt_range.filter _).imp le_of_lt).sortedLE
  have e1 : ((List.range l.length).flatMap fun j => chalBytes ((y (l.getD j 0)).getD 0)) =
      l.flatMap fun τ => chalBytes ((y τ).getD 0) := by
    conv_rhs => rw [show l = (List.range l.length).map (l.getD · 0) from
      List.ext_getElem (by simp) fun n h1 h2 => by simp [List.getElem?_eq_getElem h1]]
    rw [List.flatMap_map]
  rw [e1, e]
  show (List.range 32).flatMap (fun τ => (y τ).elim [] chalBytes) = _
  generalize chalBytes = B
  induction List.range 32 with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases h : y a
    · simp
    · simp [h]
end Refine.MoulinMajorityFull.Online
