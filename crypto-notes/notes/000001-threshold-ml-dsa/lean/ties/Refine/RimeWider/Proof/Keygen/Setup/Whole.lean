import Refine.RimeWider.Proof.Keygen.Setup.Read
/-! # Reading a description -/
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

theorem Describing.places_spec {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) (holders : Slice U64)
    (h : IsSets holders.val (ρ.holders φ)) (n : U16) (hn : n.val = ρ.N) : keygen.all_places holders n ⦃ y => y.val.length = ρ.N ∧ ∀ j ∈ ρ.parties,
      (y.val[j - 1]!).val.length = (ρ.holders φ).length ∧
        ∀ m ∈ ρ.held φ j, ((y.val[j - 1]!).val[m]!).val = (ρ.held φ j).idxOf m ⦄ := by
  have hN := (tame hρ).sizes.2.2.1
  have big := usize_big
  have within : ∀ S ∈ ρ.holders φ, S ⊆ Finset.Icc 1 64 := fun S hS =>
    (holders_mem hF hρ hS).2.trans (Finset.Icc_subset_Icc_right hN)
  unfold keygen.all_places keygen.all_places_loop
  step as ⟨stop, hs⟩
  rw [hn] at hs
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U32)) => y.val.length = k - 1 ∧ ∀ j, 1 ≤ j → j < k →
    (y.val[j - 1]!).val.length = (ρ.holders φ).length ∧ ∀ m ∈ ρ.held φ j, ((y.val[j - 1]!).val[m]!).val = (ρ.held φ j).idxOf m)
    _ _ _ _ ⟨by simp, fun j h1 h2 => by simp at h2; omega⟩ ?_ ?_
  · rintro j it it' y j1 j2 e ⟨h1, h2⟩
    have j1 : 1 ≤ j.val := j1
    simp only [keygen.all_places_loop.body, e, bind_tc_ok]
    refine spec_bind (places_of_spec _ j h within
      ((holders_length hρ).trans_lt (by norm_num))) fun w hw => ?_
    step as ⟨y', hy⟩
    refine .inl ⟨_, rfl, by rw [hy, List.length_append, h1]; simp; omega, fun l l1 l2 => ?_⟩
    by_cases c : l = j.val
    · have : y'.val[l - 1]! = w := by
        rw [hy, c, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h1]; simp
      rw [this, c]; exact hw
    · have : y'.val[l - 1]! = y.val[l - 1]! := by
        rw [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      rw [this]; exact h2 l l1 (by omega)
  · rintro it it' y e ⟨h1, h2⟩
    simp only [keygen.all_places_loop.body, e, bind_tc_ok]
    rw [show max (1#u16 : U16).val stop.val = ρ.N + 1 by rw [hs]; simp] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by omega, fun j hj => have := mem_parties.1 hj; h2 j this.1 (by omega)⟩

theorem setup_keys_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (b : Slice U8) (hF : Served φ (bytes b.val)) :
    keygen.Setup.keys b ⦃ (Gives (IsKeys φ) · (Description.read φ (bytes b.val))) ⦄ := by
  have big := usize_big
  generalize ez : Description.read φ (bytes b.val) = z
  have ez' := ez
  unfold Description.read at ez
  unfold keygen.Setup.keys
  step as ⟨n, hn⟩
  split_ifs with c1
  · rw [need_bind_neg (by rw [bytes_length]; scalar_tac)] at ez
    exact (spec_ok _).2 (ez ▸ rfl)
  have long : 69 ≤ b.val.length := by scalar_tac
  rw [need_bind_pos (by rwa [bytes_length])] at ez
  refine spec_bind (range_to b 5#usize (by simp; omega)) fun s hs => spec_bind (named_spec s) fun o ho => ?_
  rw [hs, bytes_take, List.take_take] at ho
  simp only [show (5#usize : Usize).val = 5 from rfl, min_self] at ho
  unfold Served at hF
  generalize Row.named ((bytes b.val).take 5) = o' at ho ez hF
  cases ho with
  | none => exact (spec_ok _).2 (ez ▸ rfl)
  | @some x ρ h =>
    have hN := (tame h.listed).sizes.2.2.1
    have hF := hF ρ rfl
    simp only [must, ok_bind] at ez
    dsimp only
    step as ⟨n2, hn2⟩
    refine spec_bind (range_part b 5#usize n2 (n := 64) (by simp [hn2]) (by omega)) fun s1 e1 => ?_
    refine spec_bind (digest_spec h hX) fun a ha => ?_
    rw [array_full, bind_tc_ok, slice_ne, bind_tc_ok]
    have same : s1.val = a.to_slice.val ↔ part (bytes b.val) 5 64 = ρ.digest φ := by
      rw [← bytes_inj, e1, bytes_part, to_slice_val, ha]; rfl
    split_ifs with c2
    · rw [need_bind_neg (by rw [← same]; simpa using c2)] at ez
      exact (spec_ok _).2 (ez ▸ rfl)
    rw [need_bind_pos (by rw [← same]; simpa using c2)] at ez
    refine spec_bind (parties_spec h) fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [e5, e4] at e6
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    split_ifs with c3
    · rw [need_bind_neg (by rw [bytes_length]; scalar_tac)] at ez
      exact (spec_ok _).2 (ez ▸ rfl)
    have hl : b.val.length = 69 + 4160 * ρ.N := by scalar_tac
    rw [need_bind_pos (by rwa [bytes_length])] at ez
    refine spec_bind (parties_spec h) fun i9 e9 => spec_bind (all_enrolled_spec b ρ hl hN hX i9 e9) fun r hr => ?_
    change (ρ.parties.forM (test φ ⟨ρ, bytes b.val, false⟩) >>= fun _ => pure ⟨ρ, bytes b.val, false⟩) = z at ez
    obtain ⟨u, u', rfl, e2, -⟩ | ⟨w, rfl, e2⟩ := hr.cases
    · rw [e2, ok_bind] at ez
      subst ez
      rw [branch_ok, bind_tc_ok]
      refine spec_bind (hX.description b) fun did hd => spec_bind (to_vec_spec b) fun v hv => (spec_ok _).2 ?_
      exact ⟨h, ez', hF, hd, congrArg bytes hv⟩
    · rw [e2, error_bind] at ez
      rw [branch_err, bind_tc_ok]
      dsimp only
      rw [from_err]
      exact (spec_ok _).2 (ez ▸ rfl)
end Refine.RimeWider
