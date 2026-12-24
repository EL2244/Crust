import Refine.Ogive.Proof.Lists.PickLoops
import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Steer
/-! # The late shift and the pick of a place -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (Poly SignedPoly AllRed)
open Rime.Tie (vz In)
variable [X : ogive.Ext] {φ : Fns}
open AllLive.Tie (int fqs toVec_vq fqs_apply toRq_si copies_spec)

/-- v holds the shift y, whose values have size at most 4. -/
def IsShift (v : List SignedPoly) (y : Vec 5 ℤ) : Prop := v.length = 5 ∧ vz 5 v = y ∧ In (-4) 5 v
theorem shift_spec (hX : Computes φ) {x g} (h : IsGroup x g) (coin : Slice U8) (d1 : Array U8 64#usize) (k : Usize) (hk : k.val < 2 ^ 16) :
    list.shift x coin d1 k ⦃ r => Option.Rel (fun v y => IsShift v.val y) r (lateShift φ g (bytes coin.val) (bytes d1.val) k.val) ⦄ := by
  unfold list.shift
  simp only [lift, bind_tc_ok, Lists.five]
  have c : (UScalar.cast .U16 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hk
  refine spec_bind (h_lit hX _ "shift") fun f0 hf => spec_bind (part_spec hX hf _) fun f1 h1 =>
    spec_bind (part_spec hX h1 _) fun f2 h2 => spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (public_spec hX h3 _) fun b hb => ?_
  have eb : bytes b.val = φ.H g.τ.form "shift" [bytes coin.val, bytes d1.val, le 2 k.val] 1536 := by
    rw [hb, H_eq, c, Array.val_to_slice, h.terms.form]; rfl
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun y hy => ?_
  step as ⟨n, hn⟩
  refine spec_bind (Lists.shift_loop_spec b y hy n (by simpa using hn)) ?_
  rintro ⟨v, a⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  step as ⟨m, hm⟩
  have e : lateShift φ g (bytes coin.val) (bytes d1.val) k.val = if 1280 ≤ (Lists.lowHalves (bytes b.val) 3072).length then
      some fun p => 4 - (((Lists.lowHalves (bytes b.val) 3072)[p.val]! : ℕ) : ℤ) else none := by rw [eb]; rfl
  rw [e]
  split
  · rename_i c
    have c : a.val = 1280 := by rw [c]; exact hm
    rw [if_pos (by omega)]
    refine (spec_ok _).2 (.some ⟨h2, funext fun p => h3 p.val (by have := p.isLt; omega), fun u hu j hj => ?_⟩)
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hu
    have := h4 (256 * l + j) (by omega)
    rwa [AllLive.Tie.int_at _ _ _ hj, getElem!_pos v.val l hl] at this
  · rename_i c
    have c : a.val ≠ 1280 := fun e => c (UScalar.eq_of_val_eq (e.trans hm.symm))
    rw [if_neg (by omega)]
    exact (spec_ok _).2 .none
theorem pick_spec (hX : Computes φ) {x g W} (h : IsGroup x g) (mu : Array U8 64#usize) (w : Slice Poly) (hw : IsImage w.val W)
    (coin : Slice U8) (d1 : Array U8 64#usize) (k : Usize) (hk : k.val < 2 ^ 16) :
    list.pick x mu w coin d1 k ⦃ r => Option.Rel (fun a b => IsPick g.τ a.1 b.1 ∧ IsShift a.2.val b.2) r
      (pick φ g (bytes mu.val) W (bytes coin.val) (bytes d1.val) k.val) ⦄ := by
  unfold list.pick pick
  refine spec_bind (shift_spec hX h coin d1 k hk) fun o ho => ?_
  generalize lateShift φ g (bytes coin.val) (bytes d1.val) k.val = s at ho
  cases ho with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
  | @some v y hv =>
    obtain ⟨-, B, -, hB, eB⟩ := h.matrix
    simp only [branch_some, bind_tc_ok, kept_eq, if_true, Lists.five, Lists.six]
    refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun z hz => spec_bind (copies_spec _ (fun _ => rfl) _ _) fun out ho => ?_
    refine spec_bind (Lists.lift_loop_spec v hv.1 hv.2.2 z (by simp [hz])) fun o1 ⟨l1, k1⟩ => ?_
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have lo : out.slice.val.length = 6 := by rw [show out.slice.val = out.val from rfl, ho]; simp
    refine spec_bind (Refine.Mldsa.times_spec x.a B o1.deref out.slice hB
      ⟨by rw [deref_val]; exact l1.ge, fun l hl => by rw [deref_val]; exact (k1 l hl).1⟩ lo.ge) fun t ⟨t1, t2, t3, _⟩ => ?_
    have e5 : Fips204.flat (Refine.Mldsa.vq o1.val 5) = modq y := by
      rw [← Fips204.toVec_eq, toVec_vq, ← hv.2.1]
      exact funext fun j => by have := j.isLt; rw [fqs_apply, (k1 _ (by show _ < 5; omega)).2, toRq_si]; rfl
    have e6 : fqs 6 t.val = g.A.app (modq y) := by
      rw [← toVec_vq, t2, deref_val, Fips204.toVec_eq, Fips204.applied, e5, ← eB]
      exact funext fun c => Finset.sum_congr rfl fun j _ => by rw [← Fips204.intt_get]; rfl
    refine spec_bind (Lists.add_loop_spec w hw.2.1 ⟨t⟩ t1 (t3.trans lo)) fun u hu => ?_
    replace hu : IsImage u.deref.val (W + g.A.app (modq y)) := by rw [deref_val, ← e6, ← hw.2.2]; exact hu
    refine spec_bind (steer_spec hX h mu _ hu) fun o1 ho1 => ?_
    simp only [Option.bind_eq_bind, Option.bind_some]
    generalize g.steer (bytes mu.val) (W + g.A.app (modq y)) = p at ho1
    cases ho1 with
    | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
    | some hp => simp only [branch_some, bind_tc_ok]; exact (spec_ok _).2 (.some ⟨hp, hv⟩)
theorem list_pick_spec (hX : Computes φ) {x g y l} (h : IsGroup x g) (hl : IsListing g.τ y l) (k : Usize) (hk : k.val < l.attempts.length) :
    list.List.pick y x k ⦃ r => Option.Rel (IsPick g.τ) r (l.pick φ g k.val) ⦄ := by
  obtain ⟨-, -, e1, e2, e3, -⟩ := hl.names
  obtain ⟨ha, h64⟩ := hl.attempts
  have len := ha.length_eq
  unfold list.List.pick Listing.pick
  step as ⟨a, ea⟩
  have hw : IsImage a.w.deref.val (l.attempts[k.val]!).w := by
    rw [deref_val, ea, getElem!_pos l.attempts k.val hk]
    exact (List.forall₂_iff_get.1 ha).2 k.val (by omega) hk |>.w
  refine spec_bind (pick_spec hX h y.mu _ hw y.coin.deref y.d1 k (by omega)) fun o ho => ?_
  rw [deref_val, e1, e2, show bytes y.coin.val = l.coin from e3] at ho
  generalize pick φ g l.mu (l.attempts[k.val]!).w l.coin l.d1 k.val = p at ho
  cases ho with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
  | some hp => simp only [branch_some, bind_tc_ok]; exact (spec_ok _).2 (.some hp.1)
end Refine.Ogive
