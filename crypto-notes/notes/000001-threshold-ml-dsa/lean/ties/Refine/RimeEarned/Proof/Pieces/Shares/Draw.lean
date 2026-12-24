import Refine.RimeEarned.Proof.Pieces.Shares.Grid
/-! # The draws of pieces and noises -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
open Rime.Lemmas.Sampler (bound blk)
namespace Sh
/-- The sampler takes the variances of v, and its values are at most b in size. -/
def Draws (ρ : Row) (v b : ℕ) : Prop := v * ρ.P1 < 2 ^ 64 ∧ v * ρ.P2 < 2 ^ 64 ∧ Gauss.Fits (v * ρ.P1, 256) (v * ρ.P2, 256) ρ.l ρ.k ∧
  bound (v * ρ.P1) 256 ≤ b ∧ bound (v * ρ.P2) 256 ≤ b
instance (ρ : Row) (v b : ℕ) : Decidable (Draws ρ v b) := by unfold Draws; infer_instance
omit [rime_earned.Ext] in
theorem rows_draw : ∀ ρ ∈ rows, Draws ρ ρ.gam (1024 * if ρ.nc = 0 then 32 else 256) ∧ ∀ s ∈ ρ.sizes, Draws ρ s.v (2 ^ 19) ∧ ρ.v s.k = s.v := by
  decide +kernel
abbrev Shaped (s : gauss.Shape) (ρ : Row) (v : ℕ) : Prop := Gauss.IsShape s (v * ρ.P1, 256) (v * ρ.P2, 256) ρ.l ρ.k
theorem shape_spec (h : IsRow x ρ) (v : U64) {b} (hv : Draws ρ v.val b) : shares.shape x v ⦃ (Shaped · ρ v.val) ⦄ := by
  obtain ⟨p1, p2, f, -⟩ := hv
  have e1 := h.p1
  have e2 := h.p2
  have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  unfold shares.shape
  refine spec_bind (U64.mul_spec (by rw [e1]; omega)) fun i hi => spec_bind (U64.mul_spec (by rw [e2]; omega)) fun j hj => ?_
  refine spec_bind (l1_spec h.first) fun l hl => spec_bind (k2_spec h.first) fun k hk => ?_
  unfold Shaped
  rw [← e1, ← e2, ← hi, ← hj, ← hl, ← hk]
  exact Gauss.new_spec (i, 256#u64) (j, 256#u64) l k (by rw [← e1, ← e2, ← hi, ← hj, ← hl, ← hk] at f; exact f)
theorem clone_poly {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ y, inst.clone y = ok y) (a : Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun _ _ => hc _)
  exact e
omit [rime_earned.Ext] in
theorem blocks_length (B : List (Array U8 136#usize)) : (B.flatMap (bytes ·.val)).length = 136 * B.length := by
  induction B with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, Rust.bytes_length]; simp; omega
omit [rime_earned.Ext] in
theorem blocks_get (B : List (Array U8 136#usize)) (m i : ℕ) (hm : m < B.length) (hi : i < 136) :
    (B.flatMap (bytes ·.val))[136 * m + i]? = (bytes (B[m]!).val)[i]? := by
  induction B generalizing m with
  | nil => cases hm
  | cons a l ih =>
    have la : (bytes a.val).length = 136 := by simp
    rw [List.flatMap_cons]
    cases m with
    | zero => rw [List.getElem?_append_left (by omega)]; simp
    | succ m =>
      rw [List.getElem?_append_right (by omega), la, show 136 * (m + 1) + i - 136 = 136 * m + i by omega, ih m (by simpa using hm)]
      simp
omit [rime_earned.Ext] in
theorem bit_eq {per : ℕ} (hp : per = 5 ∨ per = 7) (B : List Gauss.Block) {z : ℕ → Fin 256}
    (hB : B.flatMap (bytes ·.val) = first z (136 * (64 * per))) : Gauss.bit per B =
      fun i p => decide (i < 64 ∧ p < 1088 * per) && (z (136 * per * i + p / 8)).val.testBit (p % 8) := by
  have lB : B.length = 64 * per := by have := congrArg List.length hB; rw [blocks_length, first_length] at this; omega
  funext i p
  unfold Gauss.bit
  by_cases c : i < 64 ∧ p < 1088 * per
  · have e1 := blocks_get B (per * i + p / 1088) (p / 8 % 136) (by rcases hp with rfl | rfl <;> omega) (by omega)
    rw [hB, first, List.getElem?_map, List.getElem?_range (by rcases hp with rfl | rfl <;> omega), Option.map_some,
      show 136 * (per * i + p / 1088) + p / 8 % 136 = 136 * per * i + p / 8 by rcases hp with rfl | rfl <;> omega] at e1
    have e2 := bytes_get (B[per * i + p / 1088]!).val (p / 8 % 136)
    rw [List.getElem!_eq_getElem?_getD, ← e1, Option.getD_some] at e2
    rw [e2, byte_val]
  · simp only [c, decide_false, Bool.false_and]
theorem gaussian_spec (h : IsRow x ρ) {s v b} (hv : Draws ρ v b) (S : Shaped s ρ v) (B : Slice Gauss.Block)
    {z : ℕ → Fin 256} (hB : B.val.flatMap (bytes ·.val) = first z (136 * (64 * ((ρ.l + ρ.k) / 2)))) (out : Slice SignedPoly)
    (ho : out.val.length = ρ.l + ρ.k) :
    shares.gaussian x s B out ⦃ c w => (c = true ↔ (ρ.gaussian v z).isSome) ∧ Drew ρ w.val b (ρ.gaussian v z) ⦄ := by
  have lB : B.val.length = 64 * ((ρ.l + ρ.k) / 2) := by have := congrArg List.length hB; rw [blocks_length, first_length] at this; omega
  have e := bit_eq (by have := h.sizes.shape; omega) _ hB
  unfold shares.gaussian
  simp only [wipe.Wiped.new, alloc.vec.Vec.deref_mut, bind_tc_ok, lift]
  refine spec_bind (l1_spec h.first) fun l hl => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v1 l1 => ?_
  refine spec_bind (k2_spec h.first) fun k hk => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v2 l2 => ?_
  refine spec_bind (Gauss.sample_spec S _ _ _ lB (l1.trans hl) (l2.trans hk)) ?_
  rintro ⟨good, one, two⟩ D
  dsimp only at D ⊢
  have d1 := D.lengths.1
  have d2 := D.lengths.2
  refine spec_bind (l1_spec h.first) fun l' hl' => ?_
  step as ⟨s4, back, h4, h4', hback⟩
  step as ⟨s6, h6⟩
  · simp [h4', d1, hl']
  refine spec_bind (l1_spec h.first) fun l'' hl'' => ?_
  have lb : (back s6).val.length = ρ.l + ρ.k := by simp [hback, ho]
  step as ⟨s7, back1, h7, h7', hback1⟩
  step as ⟨s9, h9⟩
  · simp [h7', Slice.length, lb, d2, hl'']
  step as ⟨c, hc⟩
  have e8 : (back1 s9).val = one.val ++ two.val := by
    rw [hback1, hback, h9, h6]
    simp only [deref_val, vec_mk_val]
    rw [setSlice_fit out.val one.val 0 (by omega), setSlice_fit _ _ _ (by simp; omega)]
    simp [d1, d2, ho, hl'']
  have c1 (p) (hp : p < 256 * ρ.l) : (((one.val ++ two.val)[p / 256]!).val[p % 256]!).val = Gauss.coeff one.val (p / 256) (p % 256) := by
    rw [Gauss.coeff, getElem!_pos one.val _ (by omega), getElem!_pos (one.val ++ two.val) _ (by simp; omega), List.getElem_append_left]
  have c2 (p) (hp : ¬ p < 256 * ρ.l) (hp' : p < 256 * (ρ.l + ρ.k)) :
      (((one.val ++ two.val)[p / 256]!).val[p % 256]!).val = Gauss.coeff two.val (p / 256 - ρ.l) (p % 256) := by
    rw [Gauss.coeff, getElem!_pos two.val _ (by omega), getElem!_pos (one.val ++ two.val) _ (by simp; omega),
      List.getElem_append_right (by omega)]
    simp only [d1]
  have f := D.flag
  rw [hc, e8]
  unfold Row.gaussian
  dsimp only
  rw [← e]
  refine ⟨?_, fun p => (((one.val ++ two.val)[p / 256]!).val[p % 256]!).val, ⟨by simp [d1, d2], fun _ _ => rfl⟩,
    fun p hp => ?_, fun Y hY p hp => ?_⟩
  · rw [f]; split_ifs with c <;> simp [c]
  · dsimp only
    by_cases c : p < 256 * ρ.l
    · rw [c1 p c]; exact (D.one_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast hv.2.2.2.1)
    · rw [c2 p c hp]; exact (D.two_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast hv.2.2.2.2)
  · split_ifs at hY
    · cases hY
    · cases hY
      dsimp only
      split_ifs with c
      · rw [c1 p c, D.one_eq _ (by omega) _ (by omega)]
      · rw [c2 p c hp, D.two_eq _ (by omega) _ (by omega)]
theorem piece_shape_spec (h : IsRow x ρ) : shares.piece_shape x ⦃ (IsPieceShape · ρ) ⦄ := by
  unfold shares.piece_shape IsPieceShape
  rw [← h.gam]
  exact shape_spec h x.gam (h.gam ▸ (rows_draw ρ h.1).1)
theorem piece_spec (C : Computes φ) (h : IsRow x ρ) {o} (ho : IsPieceShape o ρ) (seed : Slice U8) (salt) (m : Usize) (out : Slice SignedPoly)
    (hz : out.val.length = ρ.l + ρ.k) : shares.piece x o seed salt m out ⦃ b w =>
      (b = true ↔ (piece φ ρ (bytes seed.val) (bytes salt.val) m.val).isSome) ∧
        Drew ρ w.val (1024 * units ρ) (piece φ ρ (bytes seed.val) (bytes salt.val) m.val) ⦄ := by
  have := h.sizes.k
  unfold shares.piece piece
  refine spec_bind (Gauss.blocks_spec ho) fun n hn => spec_bind (C.piece seed salt m n (by omega)) fun w hw => ?_
  exact gaussian_spec h (rows_draw ρ h.1).1 ho _ (by rw [deref_val, hw, hn]; rfl) out hz
end Sh
end Refine.RimeEarned.Pieces
