import Refine.Nilas.Proof.Replies
import Refine.Nilas.Proof.Bridge
import Refine.Nilas.Proof.List
import Refine.Nilas.Proof.Certificate
import Refine.Nilas.Proof.PublicKey
/-! # Facts that the coordinator's steps share -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {grp : list.Group}

theorem GroupIs.small (h : GroupIs O grp P L set) : P.T ≤ 128 := by
  obtain ⟨hL, -, -, -, -, -, -, -, -, hT, -⟩ := h
  exact hT ▸ hL.2.1.trans hL.2.2.1
theorem GroupIs.hash (h : GroupIs O grp P L set) : bytes grp.list.hash.val = List.ofFn (ans O set P.b (.list L)) := by
  rw [← h.2.2.2.2.2.2.2.2.1]
  exact (ofFn_fixed 64 _ grp.list.hash.property).symm
theorem GroupIs.listHolds (h : GroupIs O grp P L set) : ListHolds O set L grp.list := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rw [h9]
  exact ofFn_fix _ _ (by simp)

theorem bytes64 (a : Std.Array U8 64#usize) : bytes a.val = List.ofFn (Rust.fixed 64 a.val) := (ofFn_fixed 64 _ a.property).symm
theorem bytes32 (a : Std.Array U8 32#usize) : bytes a.val = List.ofFn (Rust.fixed 32 a.val) := (ofFn_fixed 32 _ a.property).symm

theorem zero_within (m : ℕ) (hm : 0 < m) : Within m 6 (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val := by
  intro i hi
  have h1 : i / 256 < 6 := by omega
  have h2 : i % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have e : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val[i / 256]! = Array.repeat 256#usize 0#u32 := by
    rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h1), List.getElem_replicate]
  rw [nat, e, Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact h2), List.getElem_replicate]
  exact hm
theorem zero_nat (i : ℕ) (hi : i < 256 * 6) : nat (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val i = 0 :=
  Nat.lt_one_iff.1 (zero_within 1 one_pos i hi)
theorem zero_modQ : modQ 6 (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val = 0 := by
  funext i; rw [modQ, zero_nat i (by have := i.isLt; omega)]; simp
theorem zero_modB (b : ℕ) : modB b 6 (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val = 0 := by
  funext i; rw [modB, zero_nat i (by have := i.isLt; omega)]; simp

theorem rot_nought {n : ℕ} {S : Type} [CommRing S] (v : Vec n S) : rot (0 : ZMod 512) v = v := by
  funext i
  simp only [rot, scale, ringMul, ZMod.val_zero]
  rw [Finset.sum_eq_single i.modNat]
  · simp only [le_refl, if_true, sub_self, Fin.val_zero, Int.cast_one, one_mul]
    exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  · intro k _ hk
    have : i.modNat - k ≠ 0 := fun e => hk (sub_eq_zero.1 e).symm
    simp [this]
  · simp
theorem rot_half {n : ℕ} {S : Type} [CommRing S] (v : Vec n S) : rot ((256 : ℕ) : ZMod 512) v = -v := by
  have := rot_negated 0 (by norm_num) v
  rwa [Nat.cast_zero, rot_nought] at this
theorem rot_minus {n : ℕ} {S : Type} [CommRing S] (g : ZMod 512) (v w : Vec n S) : rot g (v - w) = rot g v - rot g w := by
  funext i
  simp only [rot, scale, ringMul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (j : Usize) (h : j.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v j ⦃ x => x = v.val[j.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val j.val h]

theorem getD_bang {α : Type} [Inhabited α] (l : List α) {j : ℕ} (h : j < l.length) (d : α) : l.getD j d = l[j]! := by
  simp [h]

theorem map_bang {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) {j : ℕ} (h : j < l.length) :
    (l.map f)[j]! = f l[j]! := by simp [List.getElem?_eq_getElem h]

theorem ans_turn (O : Oracles) (set b : ℕ) (kid : Dig) :
    words (O.g (label "nilas/turn") (List.ofFn kid)) = ans O set b (.turn kid) := rfl
theorem ans_spin (O : Oracles) (set b : ℕ) (kid : Dig) (mu : Bytes) (salt : Nilas.Salt) (ds : List Dig) :
    words (O.g (label "nilas/spin") (List.ofFn kid ++ mu ++ List.ofFn salt ++ joined ds)) = ans O set b (.spin kid mu salt ds) := rfl
theorem hashOf_ans (O : Oracles) (set b : ℕ) (x : Bytes) : Nilas.hashOf (ans O set b) x = O.h x := rfl

theorem sum_getD {α : Type} [AddCommMonoid α] (l : List α) : l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
    · simp

/-- The value that a map over the signers and their decoded replies takes at place j. -/
theorem zip_at {α β γ : Type} [Inhabited α] [Inhabited γ] (S : List ℕ) (xs : List α) (g : α → β) (f : ℕ × β → γ)
    (h : xs.length = S.length) {j : ℕ} (hj : j < S.length) : ((S.zip (xs.map g)).map f)[j]! = f (S[j]!, g xs[j]!) := by
  simp [hj, h]

/-- Replies of 48 bytes, joined, are the decoded openings one after the other. -/
theorem joined_openings (ops : Slice (alloc.vec.Vec U8)) (hl : ops.val.length ≤ 128) (h : ∀ x ∈ ops.val, x.val.length = 48) :
    coordinator.joined ops 48#usize ⦃ r => bytes r.val = (((replies ops).map (fix 48)).map List.ofFn).flatten ⦄ := by
  have big := usize_big
  refine spec_mono (joined_spec ops 48#usize (fun x hx => (h x hx).ge) (by simp; omega)) fun r hr => ?_
  rw [hr.2, flatten_fix 48 _ fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [bytes_length, h x hx]]
  rfl

theorem terms_copy (τ : certificate.Terms) : certificate.Terms.Insts.CoreCloneClone.clone τ = ok τ := by
  simp [certificate.Terms.Insts.CoreCloneClone.clone, vec_clone, lift]

end Refine.Nilas
