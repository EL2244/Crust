import Refine.RimeWider.Proof.Keygen.Setup.Tools
/-! # Constants, enrolments and the keys of a description -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Describing

theorem SIGNATURE_val : keygen.SIGNATURE = 4627#usize := by unfold keygen.SIGNATURE; rfl
theorem SEED_DIGEST_val : keygen.SEED_DIGEST = 64#usize := by unfold keygen.SEED_DIGEST; rfl
@[step] theorem ENROLMENT_spec : keygen.ENROLMENT ⦃ n => n.val = 4160 ⦄ := by
  unfold keygen.ENROLMENT; rw [IDENTITY_val, KEM_val]; step*
@[step] theorem NAME_spec : keygen.NAME ⦃ n => n.val = 69 ⦄ := by
  unfold keygen.NAME; step*
@[step] theorem IMAGE_spec : keygen.IMAGE ⦃ n => n.val = 4416 ⦄ := by
  unfold keygen.IMAGE; rw [K_val]; step*
theorem CONTEXT_val : bytes keygen.CONTEXT.val = Rime.ascii "rime-wider/keygen" := by
  unfold keygen.CONTEXT; decide
/-- What a description that was read satisfies. -/
theorem described {φ : Fns} {b : Bytes} {d : Description} (h : Description.read φ b = .ok d) : d.bytes = b ∧ d.ρ ∈ rows ∧
    b.length = 69 + 4160 * d.ρ.N ∧ ∀ j ∈ d.ρ.parties, (d.enrolment j).length = 4160 ∧ φ.valid ((d.enrolment j).drop 2592) := by
  unfold Description.read at h
  obtain ⟨-, h⟩ := need_ok h
  cases e : Row.named (b.take 5) with
  | none => rw [e] at h; cases h
  | some ρ =>
    rw [e] at h
    obtain ⟨-, h⟩ := need_ok (k := fun _ => _) h
    obtain ⟨hl, h⟩ := need_ok (k := fun _ => _) h
    generalize ef : ρ.parties.forM (m := Except Why) _ = y at h
    cases y with
    | error w => cases h
    | ok u =>
      obtain rfl : (⟨ρ, b, false⟩ : Description) = d := Except.ok.inj h
      refine ⟨rfl, (named_some e).1, hl, fun j hj => ⟨?_, (need_ok (forM_ok ef j hj)).1⟩⟩
      have : 1 ≤ j ∧ j ≤ ρ.N := mem_parties.1 hj
      have : 4160 * (j - 1) + 4160 ≤ 4160 * ρ.N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      exact part_length _ (by dsimp only; omega)
theorem described_nine {φ : Fns} {b : Bytes} {d : Description} (h : Description.read φ b = .ok d) : d.ρ ∈ nine ∧ d.bound = false := by
  unfold Description.read at h
  obtain ⟨-, h⟩ := need_ok h
  cases e : Row.named (b.take 5) with
  | none => rw [e] at h; cases h
  | some ρ =>
    rw [e] at h
    obtain ⟨-, h⟩ := need_ok (k := fun _ => _) h
    obtain ⟨-, h⟩ := need_ok (k := fun _ => _) h
    generalize ρ.parties.forM (m := Except Why) _ = y at h
    cases y <;> cases h
    exact ⟨named_nine e, rfl⟩
/-- The mark changes neither the grid nor the sets of a row. -/
theorem row_grid (d : Description) : d.row.grid = d.ρ.grid := by unfold Description.row; split <;> rfl
theorem row_fills {φ : Fns} {d : Description} (h : Fills φ d.ρ) : Fills φ d.row := by unfold Description.row; split <;> exact h
theorem Describing.setup_length {φ : Fns} {x : keygen.Setup} {d : Description} (h : IsKeys φ x d) :
    x.description.val.length = 69 + 4160 * d.ρ.N ∧ d.ρ.N ≤ 64 := by
  obtain ⟨-, hρ, hl, -⟩ := described h.read
  exact ⟨by rw [← bytes_length, h.description, hl], (tame hρ).sizes.2.2.1⟩

variable [rime_wider.Ext] {φ : Fns}
theorem identity_spec {x : keygen.Setup} {d : Description} (h : IsKeys φ x d) (j : U16) (hj : j.val ∈ d.ρ.parties) :
    keygen.Setup.identity x j ⦃ s => bytes s.val = (d.enrolment j.val).take 2592 ⦄ := by
  have ⟨hl, hN⟩ := setup_length h
  have ⟨j1, j2⟩ := mem_parties.1 hj
  have big := usize_big
  unfold keygen.Setup.identity
  rw [IDENTITY_val]
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have e := from16 i
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [ha] at hb
  step as ⟨c, hc⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  refine spec_mono (vec_part _ s t (n := 2592) (by simp [ht]) (by omega)) fun y hy => ?_
  rw [hy, bytes_part, h.description, Description.enrolment, part_take _ _ (by omega)]
  congr 1; omega
theorem kem_spec {x : keygen.Setup} {d : Description} (h : IsKeys φ x d) (j : U16) (hj : j.val ∈ d.ρ.parties) :
    keygen.Setup.kem x j ⦃ s => s.val.length = 1568 ∧ bytes s.val = (d.enrolment j.val).drop 2592 ⦄ := by
  have ⟨hl, hN⟩ := setup_length h
  have ⟨j1, j2⟩ := mem_parties.1 hj
  have big := usize_big
  unfold keygen.Setup.kem
  rw [IDENTITY_val, KEM_val]
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have e := from16 i
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [ha] at hb
  step as ⟨c, hc⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  refine spec_mono (vec_part _ t u (n := 1568) (by simp [hu]) (by omega)) fun y hy => ?_
  refine ⟨by rw [hy]; exact part_length _ (by omega), ?_⟩
  rw [hy, bytes_part, h.description, Description.enrolment, part_drop]
  congr 1; omega
variable (hX : Computes φ)
include hX
theorem enrol_spec' (s : Array U8 64#usize) :
    keygen.enrol s ⦃ v => v.val.length ≤ 4160 ∧ Same v (enrol φ (bytes s.val)) ⦄ := by
  have big := usize_big
  unfold keygen.enrol
  simp only [lift, wipe.Wiped.new, bind_tc_ok]
  step as ⟨room, _⟩
  refine spec_bind (hX.subSeed _ _) fun w hw => spec_bind (hX.identity _) fun out ⟨l1, ho⟩ => ?_
  have l1 : out.val.length ≤ 2592 := l1
  have empty : (alloc.vec.Vec.with_capacity U8 room).val = [] := rfl
  refine spec_bind (extend_spec _ _ (by rw [deref_val, empty, List.length_nil]; omega)) fun front hf => ?_
  rw [deref_val, empty, List.nil_append] at hf
  refine spec_bind (hX.subSeed64 _ _) fun w1 hw1 => spec_bind (hX.ek _) fun v ⟨l2, hv⟩ => ?_
  have l2 : v.val.length = 1568 := l2
  refine spec_mono (extend_spec _ _ (by rw [deref_val, hf]; omega)) fun r hr => ?_
  rw [deref_val, hf] at hr
  refine ⟨by rw [hr, List.length_append]; omega, ?_⟩
  unfold Same at ho hv ⊢
  rw [hr, bytes_append, ho, hv, hw, hw1]; rfl
theorem id_spec (x : params.Row) (b : Slice U8) : group.id x b ⦃ a => bytes a.val = φ.H "group" [bytes b.val] ⦄ := hX.group b
end Refine.RimeWider
