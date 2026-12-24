import Refine.Ogive.Proof.Desk.Pools
import Refine.Ogive.Proof.Halves.Strings
import Refine.Ogive.Proof.Halves.Words
import Refine.Ogive.Proof.Halves.Shapes
import Refine.Ogive.Proof.Sets
/-! # The sums of the padded parts -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator}

/-- Half j of the reply of place p. -/
def halfAt (c : Coordinator) (replies : List Bytes) (j p : ℕ) : Option (List ℕ) :=
  c.g.τ.row.dec (part replies[p]! (64 + c.g.τ.row.h * j) c.g.τ.row.h)
/-- Replies that hold K parts after cm. -/
def Long (c : Coordinator) (replies : List Bytes) (K : ℕ) : Prop :=
  K ≤ 64 ∧ replies.length = c.g.τ.width ∧ c.places.length = c.g.τ.width ∧ ∀ p < replies.length, 64 + K * c.g.τ.row.h ≤ replies[p]!.length
variable (h : IsDesk y c) (replies : Slice (alloc.vec.Vec U8)) {K : ℕ} (hl : Long c (owned replies.val) K)
include h hl
theorem part_spec (p j : Usize) (hp : p.val < c.g.τ.width) (hj : j.val < K) : coordinator.part y replies p j ⦃ r =>
    Gave (fun v l => nats v.val = l) r (must .malformed (halfAt c (owned replies.val) j.val p.val)) ⦄ := by
  have := usize_big
  obtain ⟨k64, l1, l2, l3⟩ := hl
  have hb := Row.h_bounds h.g.terms.row.1
  have lp : p.val < replies.val.length := by rw [← owned_length, l1]; exact hp
  have l4 := l3 p.val (by rwa [owned_length])
  rw [owned_get _ lp, bytes_length] at l4
  unfold coordinator.part group.Group.row
  simp only [bind_tc_ok]
  refine spec_bind (half_len_spec h.g.terms.row) fun n hn => spec_bind (slice_index _ _ lp) fun v hv => ?_
  have b1 : n.val * (j.val + 1) ≤ K * c.g.τ.row.h := by rw [hn, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hj
  have b2 : K * c.g.τ.row.h ≤ 64 * 960 := Nat.mul_le_mul k64 hb.2.1
  have b3 : n.val * (j.val + 1) = n.val * j.val + n.val := by ring
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  refine spec_bind (vec_part v i1 i4 n.val (by rw [hi4, hi3, hi2]; omega) (by rw [hi4, hi3, hi2, hv]; omega)) fun s hs => ?_
  refine spec_mono (take_half_spec h.g.terms.row s) fun r hr => ?_
  rwa [hs, bytes_part, hv, ← owned_get _ lp, hi1, hi, hn] at hr
omit hl in
theorem sum_loop_spec (a b : alloc.vec.Vec U16) (n : Usize) (hn : n.val = 768) (la : a.val.length = 768) (lb : b.val.length = 768)
    (ha : ∀ v ∈ nats a.val, v < c.g.τ.row.m) (hb : ∀ v ∈ nats b.val, v < c.g.τ.row.m) :
    coordinator.sum_loop ⟨0#usize, n⟩ y.g.terms.row a b ⦃ r => nats r.val = plus c.g.τ.row.m (nats a.val) (nats b.val) ⦄ := by
  have hm := Row.h_bounds h.g.terms.row.1
  have get (v : alloc.vec.Vec U16) (lv : v.val.length = 768) (hv : ∀ x ∈ nats v.val, x < c.g.τ.row.m) (i : ℕ) (hi : i < 768) :
      (v.val[i]!).val < c.g.τ.row.m := by
    rw [← nats_get _ (by omega), getElem!_pos _ _ (by rw [nats_length]; omega)]
    exact hv _ (List.getElem_mem _)
  unfold coordinator.sum_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U16) => x.val.length = 768 ∧ ∀ i < 768,
    (x.val[i]!).val = if i < k then ((a.val[i]!).val + (b.val[i]!).val) % c.g.τ.row.m else (a.val[i]!).val) _ _ _ _ (by simp)
    ⟨la, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨g1, g2⟩
    rw [hn] at hi
    unfold coordinator.sum_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (vec_index _ _ (by omega)) fun u hu => spec_bind (vec_index _ _ (by omega)) fun v hv =>
      spec_bind (modulus_spec h.g.terms.row) fun m em => ?_
    have eu : u.val = (a.val[i.val]!).val := by rw [hu, g2 _ hi, if_neg (by omega)]
    have bu := get a la ha _ hi
    have bv := get b lb hb _ hi
    refine spec_bind (add_spec _ _ m (by simp only [core.convert.num.FromU32U16.from_val_eq]; rw [eu, hv, em]; omega) (by omega)) fun s hs => ?_
    simp only [core.convert.num.FromU32U16.from_val_eq] at hs
    refine spec_bind (vec_index_mut _ _ (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hk⟩
    refine (spec_ok _).2 ⟨_, rfl, by rw [hk]; simpa using g1, fun j hj => ?_⟩
    have : s.val < c.g.τ.row.m := by rw [hs, em]; exact Nat.mod_lt _ (by omega)
    rw [hk, get_set _ _ _ _ (by omega)]
    split
    · rename_i k
      rw [k, if_pos (by omega), ← eu, ← hv, ← em, ← hs]
      scalar_tac
    · rw [g2 j hj]; split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨g1, g2⟩
    unfold coordinator.sum_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [plus, g1, la, lb]) fun i h1 h2 => ?_⟩
    have hi : i < 768 := by simpa [g1] using h1
    have := g2 i hi
    rw [if_pos (by omega), getElem!_pos _ _ (by omega), getElem!_pos a.val _ (by omega), getElem!_pos b.val _ (by omega)] at this
    simpa [plus, nats] using this
end Refine.Ogive.Desk
