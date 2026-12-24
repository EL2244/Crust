import Refine.RimeWider.Proof.Keygen.Split.Bodies
/-! # Draws, entries, and the tests of a reply -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem draw_of (x : keygen.KeyGen) {u : Run} (h : bytes x.run.val = u.run) (title : Slice U8) (t : String)
    (ht : bytes title.val = Rime.ascii t) (k : U64) :
    keygen.KeyGen.draw x title k 32#usize ⦃ v => v.val.length = 32 ∧ bytes v.val = u.draw φ t k.val ⦄ :=
  Lengths.draw_of hX x h title t ht k
/-- The entry of the round that is due. -/
theorem entry_spec {x : keygen.KeyGen} {w : Run} (h : Core φ x w w.round) (r : U8) (hr : r.val = w.round ∧ x.round = r ∧ r.val ≤ 8)
    (hv : bytes x.view.val = w.view φ (w.round - 1)) (body : alloc.vec.Vec U8) (hb : body.val.length < 2 ^ 31) :
    keygen.KeyGen.entry x r body
      ⦃ y x' => Gives (fun m z => IsRun φ x' z.1 ∧ Same m z.2) y (w.entry φ (bytes body.val)) ⦄ :=
  Lengths.entry_spec hX h r hr hv body hb
theorem split_spec {x : keygen.KeyGen} {u : Run} (h : IsRun φ x u) (b : Slice U8) : keygen.KeyGen.split x b x.round ⦃ (Gives
    (fun v _ => Closed φ v.val { u with replies := u.replies ++ [bytes b.val] } u.round ∧ b.val.length < 2 ^ 31) ·
    (u.tests φ (bytes b.val))) ⦄ := by
  have hs := h.core.setup
  have hr := h.round.1
  have ⟨i1, i2⟩ := mem_parties.1 h.core.party.2
  have hi := h.core.party.1
  have top := entryAt_lt (φ := φ) hs.row.listed u.round
  unfold keygen.KeyGen.split Run.tests
  dsimp only
  rw [Lengths.body_last, bytes_length]
  refine spec_bind (Lengths.bodies_spec hs b x.round) fun o ho => ?_
  rw [hr] at ho
  split_ifs at ho with c
  swap
  · rw [ho, need_bind_neg c]; exact (spec_ok _).2 rfl
  obtain ⟨v, rfl, hv⟩ := ho
  rw [need_bind_pos c]
  have closed : Closed φ v.val { u with replies := u.replies ++ [bytes b.val] } u.round := by
    refine ⟨by rw [Lengths.body_last]; exact hv, fun j hj => ?_⟩
    have ⟨j1, j2⟩ := mem_parties.1 hj
    have k1 := entryAt_succ (φ := φ) (ρ := u.d.ρ) u.round j1
    have k2 := entryAt_mono (φ := φ) (ρ := u.d.ρ) u.round (show j + 1 ≤ u.d.ρ.N + 1 from Nat.succ_le_succ j2)
    rw [Lengths.body_last]
    exact Lengths.part_length (by rw [bytes_length]; omega)
  have lv : v.val.length = u.d.ρ.N := closed.length
  have own := (closed.get (j := u.i) h.core.party.2).1
  rw [Lengths.body_last] at own
  simp only [lift, bind_tc_ok]
  step as ⟨k, ek⟩
  have ek : k.val = u.i - 1 := by rw [← hi]; simpa using ek
  refine spec_bind (AllLive.Tie.vec_index v k (by omega)) fun y ey => ?_
  refine spec_bind (same_spec _ _) fun s es => ?_
  have same : s = true ↔ Lengths.cutAt φ u.d.ρ u.round (bytes b.val) u.i = u.mine := by
    rw [es, deref_val, deref_val, ← own, ← h.body, bytes_inj, ey, ek]
  split_ifs with c2
  swap
  · rw [need_bind_neg (mt same.2 c2)]; exact (spec_ok _).2 rfl
  rw [need_bind_pos (same.1 c2)]
  refine spec_bind (Lengths.unsigned_spec hs hX b x.round _ (Lengths.over_spec h.core x.round hr h.view) (by rw [hr, c])
    (by rw [hr, deref_val]; exact hv)) fun j hj => ?_
  rw [hr] at hj
  rw [blame_first (zero_not_party _), ← hj]
  split_ifs with c3 c4 c4
  · exact (spec_ok _).2 ⟨closed, by omega⟩
  · exact absurd (by rw [c3]; rfl) c4
  · exact absurd (UScalar.eq_of_val_eq c4) c3
  · exact (spec_ok _).2 rfl
end Refine.RimeWider
