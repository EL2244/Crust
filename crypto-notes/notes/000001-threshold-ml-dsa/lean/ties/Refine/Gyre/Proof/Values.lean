import Refine.Gyre.Proof.Basic
import Refine.Gyre.Statement.Hash
import Refine.Mldsa.Proof.Keccak
/-! # hash.rs: values from a stream -/
noncomputable section
namespace Refine.Gyre.Hash
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Mldsa

/-- After `m` triples the vector holds the values that were kept, up to `n`. -/
def Taken (f : ℕ → Fin 256) (n m : ℕ) (v : List U32) : Prop := Has v (min n (Nat.count (triple f · < q) m)) (kept f)
theorem block_spec (f : ℕ → Fin 256) (n : Usize) (m : ℕ) (v : alloc.vec.Vec U32) (block : Array U8 408#usize)
    (hb : bytes block.val = Mldsa.read f (3 * m) 408) (hv : Taken f n.val m v.val) :
    gyre_hash.hash.values_loop0_loop0 ⟨0#usize, 136#usize⟩ n v block ⦃ w => Taken f n.val (m + 136) w.val ⦄ := by
  unfold gyre_hash.hash.values_loop0_loop0
  have at' (j : ℕ) (hj : j < 408) : (block.val[j]'(by simpa using hj)).val = (f (3 * m + j)).val := by
    have := congrArg (·[j]?) hb
    simp only [bytes, Mldsa.read, List.getElem?_map, List.getElem?_ofFn, hj, _root_.dite_true,
      List.getElem?_eq_getElem (show j < block.val.length by simpa using hj), Option.map_some, Option.some.injEq] at this
    rw [← this]; rfl
  refine index_loop _ (fun k (w : alloc.vec.Vec U32) => Taken f n.val (m + k) w.val) _ 0#usize 136#usize v (by simp) hv ?_ ?_
  · intro i it it' w hi e h
    have hi : i.val < 136 := by simpa using hi
    have hq := Mldsa.Q_val
    simp only [gyre_hash.hash.values_loop0_loop0.body, e, bind_tc_ok, lift, ct.open]
    step as ⟨i1, e1⟩; step as ⟨a, ea⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨b, eb⟩
    have la : a.val < 256 := by scalar_tac
    have lb : b.val < 256 := by scalar_tac
    step as ⟨i8, e8⟩; step as ⟨i9, e9⟩; step as ⟨i10, e10⟩; step as ⟨i11, e11⟩; step as ⟨c, ec⟩; step as ⟨d, ed⟩
    have ld : d.val < 128 := by omega
    step as ⟨i15, e15⟩; step as ⟨x, ex⟩
    have hx : x.val = triple f (m + i.val) := by
      have a0 : a.val = (f (3 * m + i1.val)).val := by rw [ea]; exact at' _ (by omega)
      have b0 : b.val = (f (3 * m + i5.val)).val := by rw [eb]; exact at' _ (by omega)
      have c0 : c.val = (f (3 * m + i11.val)).val := by rw [ec]; exact at' _ (by omega)
      simp only [UScalar.cast_val_eq, UScalarTy.numBits] at e8 e9 e15
      rw [triple, show 3 * (m + i.val) = 3 * m + i1.val by omega, ← a0, show 3 * m + i1.val + 1 = 3 * m + i5.val by omega, ← b0,
        show 3 * m + i1.val + 2 = 3 * m + i11.val by omega, ← c0]
      omega
    have len := h.1
    split
    · rename_i c1
      have c1 : triple f (m + i.val) < q := by rw [← hx]; simp only [q]; scalar_tac
      have cs : Nat.count (triple f · < q) (m + (i.val + 1)) = Nat.count (triple f · < q) (m + i.val) + 1 := by
        rw [← Nat.add_assoc, Nat.count_succ, if_pos c1]
      split
      · rename_i c2
        have c2 : w.val.length < n.val := by scalar_tac
        step as ⟨w', ew⟩
        refine ⟨_, rfl, ?_⟩
        have lt : Nat.count (triple f · < q) (m + i.val) < n.val := by omega
        unfold Taken at *
        rw [cs, min_eq_right (by omega), ew]
        rw [min_eq_right lt.le] at h
        exact h.push ⟨hx ▸ c1, by rw [kept, Nat.nth_count (p := (triple f · < q)) c1, hx]⟩
      · rename_i c2
        have c2 : n.val ≤ w.val.length := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        unfold Taken at *
        rwa [cs, min_eq_left (by omega), ← min_eq_left (show n.val ≤ Nat.count (triple f · < q) (m + i.val) by omega)]
    · rename_i c1
      have c1 : ¬ triple f (m + i.val) < q := by rw [← hx]; simp only [q]; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      unfold Taken at *
      rwa [← Nat.add_assoc, Nat.count_succ, if_neg c1]
  · intro it it' w e h
    simp only [gyre_hash.hash.values_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem each_ends {Z : Type} (g : Z → Result Z) (h : ∀ x, g x ⦃ _ => True ⦄) (l : List Z) : zeroize.each g l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons a l ih => unfold zeroize.each; exact spec_bind (h a) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem values_all : ∀ s f (n : Usize), Mldsa.Gives s f 0 → Enough f n.val →
    gyre_hash.hash.values s n ⦃ r => Holds r.val ((List.range n.val).map (kept f)) ⦄ := by
  rintro s f n hs ⟨M, hM⟩
  unfold gyre_hash.hash.values gyre_hash.field.Shares.with_room gyre_hash.hash.values_loop0
  simp only [bind_tc_ok]
  let S (x : mldsa.keccak.Stream × alloc.vec.Vec U32 × Array U8 408#usize) : Set ℕ :=
    {k | ∃ m, M ≤ m + 136 * k ∧ Gives x.1 f (3 * m) ∧ Taken f n.val m x.2.1.val}
  refine spec_bind (Pₘ := fun r => Has r.1.val n.val (kept f)) (loop.spec_decr_nat (fun x => sInf (S x)) (fun x => (S x).Nonempty) _ _ _ ?_
    ⟨M, 0, by omega, hs, by simp [Taken, alloc.vec.Vec.with_capacity, has_nil]⟩) ?_
  · rintro ⟨s, v, block⟩ h
    obtain ⟨m, h1, h2, h3⟩ := Nat.sInf_mem h
    dsimp only at h2 h3
    have len := h3.1
    show gyre_hash.hash.values_loop0.body n s v block ⦃ _ ⦄
    unfold gyre_hash.hash.values_loop0.body
    dsimp only
    split
    · rename_i c
      have c : v.val.length < n.val := by scalar_tac
      have : m < M := by
        by_contra d
        have := Nat.count_monotone (triple f · < q) (not_lt.1 d)
        omega
      step as ⟨sl, back, e1, e2⟩
      step with squeeze_spec s sl h2 as ⟨t, y, l1, l2, l3⟩
      have l4 : sl.val.length = 408 := by rw [e1]; simp
      have l5 : bytes (block.from_slice y).val = Mldsa.read f (3 * m) 408 := by
        rw [Array.from_slice_val block y (l1.trans l4), l2, l4]
      refine spec_bind (block_spec f n m v _ (e2 ▸ l5) h3) fun w hw => (spec_ok _).2 ?_
      have mem : sInf (S (s, v, block)) - 1 ∈ S (t, w, back y) :=
        ⟨m + 136, by omega, by rw [l4] at l3; exact (show 3 * m + 408 = 3 * (m + 136) by omega) ▸ l3, hw⟩
      exact ⟨⟨_, mem⟩, (Nat.sInf_le mem).trans_lt (by omega)⟩
    · rename_i c
      have c : n.val ≤ v.val.length := by scalar_tac
      refine (spec_ok _).2 ?_
      unfold Taken at h3
      rwa [min_eq_left (by omega)] at h3
  · rintro ⟨v, block⟩ h
    refine spec_bind (Pₘ := fun _ => True) (spec_bind (each_ends _ (fun x => by simp [zeroize.Zeroize.Blanket.zeroize]) _)
      fun _ _ => (spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 (holds_range.2 h)
theorem values : Values := fun s f n _ => values_all s f n
end Refine.Gyre.Hash
