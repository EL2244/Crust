import Refine.RimeWider.Proof.Keygen.Fifth.Contribution
/-! # Coins, and the masked contributions under their pad -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Late

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {w : Run} (v : Values)
include hX
theorem commit_spec (h : Ready φ x w 4 v.val) : keygen.KeyGen.commit x v ⦃ r x' => Gives (Made φ x w 5 x') r (w.fifth φ) ⦄ := by
  have big := usize_big
  have hc := h.core
  have T := tame hc.setup.row.listed
  have hN := T.sizes.2.2.1
  have hg : w.d.ρ.grid ≤ 10 := by have := T.grid; omega
  unfold keygen.KeyGen.commit Run.fifth
  refine spec_bind (false_coin_spec hX v h) fun j ej => ?_
  simp only [blame_bad, ← ej]
  split
  · rename_i c
    have c : j.val ≠ 0 := by have := bne_iff_ne.1 c; scalar_tac
    rw [if_neg c, error_bind]
    exact (spec_ok _).2 rfl
  rename_i c
  have c : j.val = 0 := by simp at c; scalar_tac
  rw [if_pos c, ok_bind]
  have ej : (owned v.val).flatten = w.d.ρ.parties.flatMap (w.body φ 4) := by rw [h.closed.1, List.flatMap_def]
  have lj : (owned v.val).flatten.length ≤ w.d.ρ.parties.length • 32 := by
    rw [ej, List.length_flatMap, ← List.length_map (f := fun a => (w.body φ 4 a).length)]
    refine List.sum_le_card_nsmul _ _ fun n hn => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    exact (h.closed.2 a ha).le
  refine spec_bind (joined_spec v (by simp only [Row.parties, List.length_range', smul_eq_mul] at lj; omega)) fun coins ec => ?_
  refine spec_bind (hX.salt _ _ _) ?_
  rintro ⟨salt, rho⟩ es
  have es : bytes salt.val ++ bytes rho.val = w.toss φ := by
    rw [es, deref_val, ec, ej, hc.setup.did, hc.first (by omega)]; rfl
  have e1 : bytes salt.val = w.salt φ := by rw [Run.salt, ← es, List.take_left' (by simp)]
  have e2 : bytes rho.val = w.rho φ := by rw [Run.rho, ← es, List.drop_left' (by simp)]
  refine spec_bind (contribution_spec hX hc (by omega) salt rho) ?_
  rw [e1, e2]
  rintro _ (⟨all, y, rfl, ey⟩ | ⟨no, rfl⟩)
  swap
  · rw [every, if_neg no]
    simp only [branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 rfl
  obtain ⟨p, ep, sp⟩ := every_eq _ _ all
  rw [ep]
  rw [← sp] at ey
  simp only [branch_ok, bind_tc_ok, Std.lift, whole_array, alloc.vec.Vec.deref_mut]
  have ly : y.val.length = 352 * w.d.ρ.grid + 4416 := by
    rw [← bytes_length, ey, masked, List.length_append, packed_len, packed_len]; omega
  refine spec_bind (hX.drawOn _ _ _) fun sd ed => ?_
  have ed : bytes sd.val = w.sd φ := by rw [ed, hc.run, h.view]; rfl
  refine spec_bind (hX.contributionPad _ _ _ _ _ (by rw [vec_len_val]; omega)) fun pad ea => ?_
  have ea : bytes pad.val = w.pad φ w.i (w.sd φ) := by
    rw [ea, hc.setup.did, h.view, hc.party.1, to_slice_val, ed, vec_len_val, ly]; rfl
  have la : pad.val.length = 352 * w.d.ρ.grid + 4416 := by rw [← bytes_length, ea, Run.pad, H_length]
  refine spec_bind (xor_spec y.slice _ (by rw [deref_val, la]; exact ly.le)) fun z ⟨lz, ez⟩ => ?_
  have lz : z.val.length = y.val.length := lz
  have ez : bytes z.val = Rime.xorBytes (bytes y.val) (w.pad φ w.i (w.sd φ)) := by rw [ez, deref_val, ea]; rfl
  refine spec_bind (hX.contribution _ _ _ _) fun cm em => ?_
  obtain ⟨b, eb⟩ : ∃ b : Slice U8, b = cm.to_slice := ⟨_, rfl⟩
  rw [← eb]
  replace eb : b.val = cm.to_slice.val := by rw [eb]
  rw [to_slice_val, ed, hc.setup.did, h.view, hc.party.1] at em
  rw [to_slice_val] at eb
  have lb : b.val.length = 64 := by rw [eb]; simp
  refine spec_bind (Lengths.both_spec b _ (by rw [deref_val]; show _ + z.val.length < _; omega)) fun out eo => ?_
  have eo : out.val = b.val ++ z.val := by rw [eo, deref_val]; rfl
  refine (spec_ok _).2 ⟨by rw [Same, eo, bytes_append, eb, em, ez, ey]; rfl, by rw [eo, List.length_append]; omega, ?_, rfl, rfl⟩
  exact ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin, ⟨hc.seeds.1, fun m hm _ => hc.seeds.2 m hm (.inl (by omega))⟩,
    fun c => by omega, fun _ => hc.pairs (by omega), fun _ => hc.first (by omega), fun _ => hc.coins (by omega),
    fun _ => ⟨e1, e2, h.view, ed⟩, fun c => by omega, fun c => by omega⟩
end Refine.RimeWider
