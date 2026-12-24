import Refine.ChainDesk.Proof.Lookups
/-! # The delivery of a closed round -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}

/-- One more item of a list of which all must be there. -/
def gatherAll {A R : Type} (f : A → Option R) (acc : Option (List R)) (x : A) : Option (List R) :=
  acc.bind fun l => (f x).map (l ++ [·])
theorem foldl_gatherAll {A R : Type} (f : A → Option R) (l : List A) (acc : Option (List R)) :
    l.foldl (gatherAll f) acc = acc.bind fun a => (l.mapM f).map (a ++ ·) := by
  induction l generalizing acc with
  | nil => cases acc <;> simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.mapM_cons]
    cases acc <;> cases h : f x <;> cases l.mapM f <;> simp [gatherAll, h]

/-- The head and the part of a counted post. -/
def one (t : Spec.Shelf P) (st : varve.setup.Setup) (void : ChainBoard.Spec.Dig) (reader : ℕ) (x : ℕ × ChainBoard.Spec.Place) :
    Option (ℕ × Common.Bytes × Common.Bytes) :=
  (t.head st x.2.post).bind fun signed =>
    match t.part st void x.2.post reader with
    | .ok b => some (x.1, signed, b)
    | .error _ => if reader ∈ x.2.owed then none else some (x.1, signed, [])

theorem counted_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (a : board.Place)
    (j : U16) (hj : Party j) (k : ℕ) : desk.shelf.Shelf.counted c o s st a j ⦃ r =>
      r.map (fun x => (k, bytes x.1.val, bytes x.2.val)) = one (toShelf s) st (H.part []) j.val (k, ChainBoard.place a) ⦄ := by
  unfold desk.shelf.Shelf.counted one
  refine spec_bind (head_spec w g hs a.post) fun r hr => ?_
  rw [show (ChainBoard.place a).post = post a.post from rfl, ← hr]
  cases r with
  | none => exact Rust.try_none rfl (by simp)
  | some b =>
    refine Rust.try_some (spec_bind (part_spec w hH g hs a.post j hj.1) fun y hy => ?_)
    rw [hy]
    cases y with
    | Ok y => simp
    | Err n =>
      refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun z hz => ?_
      have e : a.owed &&& z = 0#u128 ↔ j.val ∉ (ChainBoard.place a).owed := by
        have := meets a.owed z hz
        rw [bne_iff_ne] at this
        exact not_iff_not.1 (by simpa [ChainBoard.place] using this)
      simp only [lift, bind_tc_ok, e, bytes.bytes.Bytes.new]
      split_ifs with q <;> simp [q]

theorem deliver_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st)
    (counted : Slice (Option board.Place)) (j age : U16) (hl : counted.length ≤ 128) (hj : Party j) :
    desk.shelf.Shelf.deliver c o s st counted j age ⦃ r =>
      toDelivery r = (toShelf s).deliver st (H.part []) (places counted.val) j.val age.val ⦄ := by
  have hl : counted.val.length ≤ 128 := hl
  have := Rust.usize_big
  have e : (placed (places counted.val)).mapM (one (toShelf s) st (H.part []) j.val) =
      (placed (places counted.val)).foldl (gatherAll (one (toShelf s) st (H.part []) j.val)) (some []) := by
    rw [foldl_gatherAll]; simp
  have spec : (toShelf s).deliver st (H.part []) (places counted.val) j.val age.val =
      match (placed (places counted.val)).mapM (one (toShelf s) st (H.part []) j.val) with
      | some held => .due held
      | none => if 2 < age.val then .lapsed else .waits := rfl
  rw [spec, e, foldl_placed _ hl]
  unfold desk.shelf.Shelf.deliver desk.shelf.Shelf.deliver_loop
  refine spec_bind (index_fold _ (fun x : alloc.vec.Vec _ × Bool => if x.2 then some (toHeld x.1) else none)
    (fun s' y => (y.1.map fun a => gatherAll (one (toShelf s) st (H.part []) j.val) s' (y.2 + 1, ChainBoard.place a)).getD s')
    (fun n x => x.1.val.length ≤ n) (fun x => (if x.2 then some (toHeld x.1) else none) = counted.val.zipIdx.foldl
      (fun s' y => (y.1.map fun a => gatherAll (one (toShelf s) st (H.part []) j.val) s' (y.2 + 1, ChainBoard.place a)).getD s') (some []))
    counted.val _ (by simp) _ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨v, whole⟩ hi e hv
    simp only [desk.shelf.Shelf.deliver_loop.body, e, bind_tc_ok]
    cases whole
    · cases counted.val[i.val] <;> simp [gatherAll] <;> exact Nat.le_succ_of_le hv
    · simp only [if_true]
      step as ⟨y, hy⟩
      rw [← hy]
      cases y with
      | none => simpa using Nat.le_succ_of_le hv
      | some a =>
        refine spec_bind (counted_spec w hH g hs a j hj (i.val + 1)) fun r hr => ?_
        simp only [Option.map_some, Option.getD_some, gatherAll, Option.bind_some, ← hr]
        rcases r with _ | ⟨x, y⟩
        · simpa using Nat.le_succ_of_le hv
        · have : (UScalar.cast .U16 i).val = i.val := by scalar_tac
          have hv : v.val.length ≤ i.val := hv
          simp only [uncurry_apply_pair, lift, bind_tc_ok]
          step as ⟨k, hk⟩
          step as ⟨v', hv'⟩
          exact ⟨_, rfl, by simp [toHeld, hv', hk, this], by simp [hv', hv]⟩
  · rintro it it' ⟨v, whole⟩ e hx _
    simp only [desk.shelf.Shelf.deliver_loop.body, e, bind_tc_ok]
    exact ret ⟨_, rfl, by simpa [toHeld] using hx⟩
  · rintro ⟨v, whole⟩ hx
    rw [← hx]
    have e2 : age > 2#u16 ↔ 2 < age.val := by rw [gt_iff_lt, UScalar.lt_equiv]; simp
    cases whole
    · simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, e2]
      split_ifs <;> simp [toDelivery]
    · simp [toDelivery]

theorem lookups (w : Words64) (hH : CallsAre H) (hP : Peers c o) : Lookups H c o := fun _ _ g =>
  ⟨fun n => ⟨holds_spec g.maps.1 n, data_spec g.maps.1 n, uncoded_spec g.maps.1 n, offer_spec g.maps.1 n⟩,
    fun ch n hc => ⟨committee_spec g.voted.1 ch n, knows_spec g ch n, fun p => allowed_spec hP g.maps.2.1 ch hc.lists.1 p n⟩,
    fun _ hs => ⟨head_spec w g.maps.1 hs, fun p j hj => part_spec w hH g.maps.1 hs p j hj.1,
      fun l j age hl hj => deliver_spec w hH g.maps.1 hs l j age hl hj⟩⟩
end Refine.ChainDesk
