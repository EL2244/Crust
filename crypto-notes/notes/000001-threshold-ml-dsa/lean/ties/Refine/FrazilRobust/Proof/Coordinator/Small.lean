import Refine.FrazilRobust.Proof.Coordinator.Base
import Refine.Frazil.Proof.View
/-! # Vectors, bodies and blame -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {α : Type} {n j : ℕ}

/-! ## Vectors -/
theorem clone_vec (i : core.clone.Clone α) (h : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨r, e, k⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← k]
theorem clone_vecs (i : core.clone.Clone α) (h : ∀ x, i.clone x = ok x) (v) : (core.clone.CloneallocvecVec i).clone v = ok v := clone_vec i h v
theorem clone_pair (x : α) : (BuiltinClone α).clone x = ok x := rfl
/-- n empty vectors, and n missing answers. -/
theorem empties_spec (i : core.clone.Clone α) (h : ∀ x, i.clone x = ok x) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec i) (.new α) n ⦃ v => v.val = .replicate n.val (.new α) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ _ (clone_vecs i h _)) fun _ k => k.1
theorem nones_spec [frazil_robust.Ext] (i : core.clone.Clone α) (n : Usize) :
    alloc.vec.from_elem (frazil_robust.core.option.Option.Insts.CoreCloneClone i) none n ⦃ v => v.val = .replicate n.val none ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun _ k => k.1
theorem take_eq [frazil_robust.Ext] (v : alloc.vec.Vec α) : core.mem.take (frazil_robust.alloc.vec.Vec.Insts.CoreDefaultDefault α) v = ok (v, .new α) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem append_spec (v w : alloc.vec.Vec α) (h : v.val.length + w.val.length ≤ Usize.max) :
    alloc.vec.Vec.append Global v w ⦃ r u => r.val = v.val ++ w.val ∧ u = .new α ⦄ := by
  rw [alloc.vec.Vec.append, dif_pos (by simpa using h)]; simp
theorem clear_eq (v : alloc.vec.Vec α) : alloc.vec.Vec.clear Global v = ok (.new α) := rfl
theorem remove_spec (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove Global v i ⦃ x r => x = v.val[i.val] ∧ r.val = v.val.eraseIdx i.val ⦄ := by
  simp [alloc.vec.Vec.remove, List.getElem?_eq_getElem h]
theorem split_off_spec (v : alloc.vec.Vec α) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.split_off core.core.clone.CloneGlobal v i ⦃ x r => x.val = v.val.drop i.val ∧ r.val = v.val.take i.val ⦄ := by
  rw [alloc.vec.Vec.split_off, if_pos h]
  simp [alloc.vec.Vec.val, Slice.part]
theorem min_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by step*
theorem single_val (x : α) : (alloc.slice.Slice.into_vec (Array.make 1#usize [x]).to_slice).val = [x] := by simp [alloc.slice.Slice.into_vec]
theorem low_byte (x : Usize) : bytes [UScalar.cast .U8 x] = le 1 x.val := SeedEngineFirm.Proof.low_byte x
theorem owned_at (v : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < v.length) : bytes v[i].val = (owned v)[i]! := map_at! (f := fun s : alloc.vec.Vec U8 => bytes s.val) rfl i h

/-! ## Answers and blame -/
theorem gotIn_at (l : List (Option (alloc.vec.Vec U8))) (j : ℕ) (h : j < l.length) : (gotIn l)[j]?.join = l[j].map (bytes ·.val) := by
  simp [gotIn, List.getElem?_eq_getElem h]
@[simp] theorem gotIn_length (l) : (gotIn l).length = l.length := List.length_map ..
theorem gotIn_back (l) : (gotIn l).map (·.map bytesOf) = l := by
  rw [gotIn, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x _ => by cases x <;> simp
theorem FitGot.at {g got} (h : FitGot g got) (j : ℕ) : (got.at j).length < 2 ^ 40 := by
  unfold Got.at
  rcases e : got[j]? with _ | _ | x <;> simp
  exact h.2 x (List.mem_of_getElem? e)
theorem FitGot.some {g got x} (h : FitGot g got) (e : got[j]?.join = some x) : x.length < 2 ^ 40 := by
  simpa [Got.at, e] using h.at j
/-- One more holder that fails. -/
def faulted (b : Blamed) (j : ℕ) (came : Prop) : Blamed := if came then ⟨b.named ||| 2 ^ j, b.late⟩ else ⟨b.named, b.late ||| 2 ^ j⟩
@[simp] theorem blame_nil (got : Got) (bad) : got.blame [] bad = {} := rfl
@[simp] theorem join_empty (b : Blamed) : b.join {} = b := by simp [Blamed.join]
@[simp] theorem empty_join (b : Blamed) : Blamed.join {} b = b := by simp [Blamed.join]
@[simp] theorem any_empty : Blamed.any {} = 0 := rfl
/-- The blame after one more holder, on top of b. -/
theorem blame_concat (b : Blamed) (got : Got) (l : List ℕ) (bad : ℕ → Prop) (j : ℕ) :
    b.join (got.blame (l ++ [j]) bad) = if bad j then faulted (b.join (got.blame l bad)) j got[j]?.join.isSome else b.join (got.blame l bad) := by
  by_cases c : bad j <;> rcases e : got[j]?.join with _ | x <;> simp [Got.blame, Blamed.join, faulted, those_concat, c, e, Nat.lor_assoc]
theorem blame_concat' (got : Got) (l : List ℕ) (bad : ℕ → Prop) (j : ℕ) :
    got.blame (l ++ [j]) bad = if bad j then faulted (got.blame l bad) j got[j]?.join.isSome else got.blame l bad := by
  simpa using blame_concat {} got l bad j
theorem blame_any (got : Got) (l : List ℕ) (bad : ℕ → Prop) : (got.blame l bad).any = those l bad := by
  refine bits_ext fun j => ?_
  simp only [Blamed.any, Got.blame, Nat.testBit_or, Bool.or_eq_true]
  rw [testBit_those, testBit_those, testBit_those]
  cases got[j]?.join <;> simp
theorem blame_lt (got : Got) {l : List ℕ} (bad : ℕ → Prop) (h : ∀ j ∈ l, j < n) : (got.blame l bad).any < 2 ^ n := blame_any .. ▸ those_lt h
theorem those_zero {l : List ℕ} {f : ℕ → Prop} : those l f = 0 ↔ ∀ j ∈ l, ¬ f j :=
  ⟨fun h j m c => by simpa [h] using (testBit_those l f j).2 ⟨m, c⟩, fun h => bits_ext fun j => by simpa [testBit_those] using h j⟩
theorem any_lt {b : Blamed} : b.any < 2 ^ n ↔ b.named < 2 ^ n ∧ b.late < 2 ^ n := or_lt_iff
theorem join_lt {a b : Blamed} : (a.join b).any < 2 ^ n ↔ a.any < 2 ^ n ∧ b.any < 2 ^ n := by
  simp only [any_lt, Blamed.join, or_lt_iff]; tauto
theorem fault_spec (b : Blame) (j : Usize) (came : Bool) (h : j.val < 32) : Blame.fault b j came ⦃ r => blamed r = faulted (blamed b) j.val came ⦄ := by
  unfold Blame.fault faulted
  split <;> step with bit_spec j h as ⟨i, hi⟩ <;> simp [Std.lift, blamed, hi]
theorem any_spec (b : Blame) : Blame.any b ⦃ r => r.val = (blamed b).any ⦄ := by simp [Blame.any, blamed, Blamed.any]
theorem default_spec : Blame.Insts.CoreDefaultDefault.default ⦃ r => blamed r = {} ⦄ := (spec_ok _).2 rfl
theorem is_some_got {l : List (Option (alloc.vec.Vec U8))} (h : j < l.length) : core.option.Option.is_some l[j] = (gotIn l)[j]?.join.isSome := by
  rw [gotIn_at l j h]; cases l[j] <;> rfl

/-! ## Bodies -/
theorem kind_SALT : letter.SALT.val = 0 := by unfold letter.SALT; rfl
theorem kind_JOIN : letter.JOIN.val = 1 := by unfold letter.JOIN; rfl
theorem kind_TAKE : letter.TAKE.val = 5 := by unfold letter.TAKE; rfl
theorem kind_ABANDON : letter.ABANDON.val = 6 := by unfold letter.ABANDON; rfl
theorem kind_SPEND : letter.SPEND.val = 7 := by unfold letter.SPEND; rfl
theorem kind_LIST : letter.LIST.val = 8 := by unfold letter.LIST; rfl
theorem kind_NEXT : letter.NEXT.val = 9 := by unfold letter.NEXT; rfl
theorem kind_SHOW : letter.SHOW.val = 10 := by unfold letter.SHOW; rfl
theorem kind_DISMISS : letter.DISMISS.val = 12 := by unfold letter.DISMISS; rfl
theorem kind_LANES : letter.LANES.val = 13 := by unfold letter.LANES; rfl
theorem kind_PLACES : letter.PLACES.val = 14 := by unfold letter.PLACES; rfl
theorem kind_DISPUTE : letter.DISPUTE.val = 15 := by unfold letter.DISPUTE; rfl
theorem kind_SKETCH : letter.SKETCH.val = 16 := by unfold letter.SKETCH; rfl
theorem kind_PAIR : letter.PAIR.val = 17 := by unfold letter.PAIR; rfl
theorem kind_ACCOUNT : letter.ACCOUNT.val = 18 := by unfold letter.ACCOUNT; rfl
theorem kind_ANSWER : letter.ANSWER.val = 19 := by unfold letter.ANSWER; rfl
theorem kind_KEY : letter.KEY.val = 21 := by unfold letter.KEY; rfl
theorem kind_SEAL : letter.SEAL.val = 22 := by unfold letter.SEAL; rfl
theorem one_bytes (x : U8) : bytes (Array.make 1#usize [x]).to_slice.val = le 1 x.val := by simp [le_one]
theorem no_bytes : (Std.Array.empty U8).to_slice.val = [] := by simp [Std.Array.empty]
theorem bytes_spec (got : Slice (Option (alloc.vec.Vec U8))) (j : Usize) (h : j.val < got.val.length) :
    coordinator.bytes got j ⦃ r => bytes r.val = (gotIn got.val).at j.val ⦄ := by
  unfold coordinator.bytes Got.at
  step as ⟨o, ho⟩
  rw [gotIn_at _ _ h, ← ho]
  cases o <;> simp [Shared0Slice.Insts.CoreDefaultDefault.default]
theorem nameBytes_le (n : ℕ) (x : Ident) : (nameBytes n x).length ≤ n + 2 := by simp [nameBytes]
theorem body_spec [frazil_robust.Ext] (W : Words64) (x : Name) (a b c : Slice U8) (h : a.val.length + b.val.length + c.val.length < 2 ^ 60) :
    coordinator.body x a b c ⦃ r => bytes r.val = nameBytes 8 (ident x) ++ bytes a.val ++ bytes b.val ++ bytes c.val ∧
      r.val.length ≤ 10 + a.val.length + b.val.length + c.val.length ⦄ := by
  unfold coordinator.body
  have M := usize_max W
  step with (Frazil.Proof.digests_holds W).1 x 8#usize (.new U8) (by simp) (by simp) as ⟨o, ho⟩
  have l : o.val.length ≤ 10 := by simpa [← bytes_length, ho] using nameBytes_le 8 (ident x)
  step as ⟨o1, h1⟩
  have := congrArg List.length h1
  rw [List.length_append] at this
  step as ⟨o2, h2⟩
  have := congrArg List.length h2
  rw [List.length_append] at this
  step as ⟨o3, h3⟩
  exact ⟨by simp [h3, h2, h1, ho], by simp [h3, h2, h1]; omega⟩
theorem led_spec (W : Words64) (x : U8) (b : Slice U8) (h : b.val.length < 2 ^ 60) :
    coordinator.led x b ⦃ r => bytes r.val = le 1 x.val ++ bytes b.val ∧ r.val.length = 1 + b.val.length ⦄ := by
  unfold coordinator.led
  have M := usize_max W
  simp only [Std.lift, bind_tc_ok]
  step as ⟨o, ho⟩
  · rw [single_val]; simp; omega
  rw [ho, single_val, le_one]; simp [Nat.add_comm]
theorem body_for_spec (l : Slice (alloc.vec.Vec U8)) (i : Usize) (h : l.val.length = 1 ∨ i.val < l.val.length) :
    coordinator.body_for l i ⦃ r => bytes r.val = Office.bodyFor (owned l.val) i.val ∧ r ∈ l.val ⦄ := by
  unfold coordinator.body_for Office.bodyFor
  refine spec_bind (Pₘ := fun k : Usize => k.val = if l.val.length = 1 then 0 else i.val) (by split <;> rw [spec_ok] <;> scalar_tac) fun k hk => ?_
  have : k.val < l.val.length := by split at hk <;> omega
  step as ⟨v, hv⟩
  rw [vec_clone, spec_ok, hv, owned_at]
  exact ⟨by rw [hk]; simp [owned], List.getElem_mem _⟩

end Refine.FrazilRobust.Proof.Bureau
