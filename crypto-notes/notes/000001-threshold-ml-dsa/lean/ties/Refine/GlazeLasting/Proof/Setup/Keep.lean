import Refine.GlazeLasting.Proof.Setup.Open
import Refine.MoulinCore.Proof.Ntt.All
/-! # The share of v -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open glaze_lasting (params.DEGREE)
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Wire (Holding)
variable {R : Prog.Run} {p : program.Program} {q : alloc.vec.Vec program.Wires} {X : ℕ × ℕ → ℕ → Val}

/-- The share of entry x of tr, from the shares of the squares. -/
def part (s : ℕ × ℕ → ℕ → Fp) (x : ℕ × ℕ) : List Fp := Ring.unslot ((List.range 256).map fun i =>
  if x.1 = x.2 then s (x.1, x.1) i else (s x i - s (x.1, x.1) i - s (x.2, x.2) i) * 2⁻¹)
theorem part_length (s x) : (part s x).length = 256 := by simp only [part, Ring.unslot, Ring.each, List.length_map, List.length_range]
theorem place_next (u : ℕ) : Ring.place 32 (u + 1) (u + 1) = Ring.place 32 u u + (32 - u) := by simp [Ring.place, sum_range_succ]
theorem place_succ {u v : ℕ} (h : u ≤ v) : Ring.place 32 u (v + 1) = Ring.place 32 u v + 1 := by unfold Ring.place; omega
theorem holding_of {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) : Holding l ((List.range n).map f) := by
  rw [Holding, List.map_map]; exact nats_of h.1 h.2
theorem holding_add {l l' : List U64} {v v' : List Fp} (h : Holding l v) (h' : Holding l' v') : Holding (l ++ l') (v ++ v') := by
  rw [Holding, List.map_append, ← show _ = _ from h, ← show _ = _ from h', nats, List.map_append]; rfl

variable [glaze_lasting.Ext] (g : Good R p) (idle : p.waiting.val = []) (len : q.val.length = 528)
  (hq : ∀ x ∈ triangle, Prog.Has R p q.val[Ring.place 32 x.1 x.2]! 256 (X x)) {k : Usize} (hk : k.val = 32)
include g idle len hq hk
theorem read_square {u v : ℕ} (uv : u ≤ v) (hv : v < 32) {i : Usize} (hi : i.val = Ring.place 32 u v) {β : Type} {F : alloc.vec.Vec U64 → Result β} {Q : β → Prop}
    (hF : ∀ s, Fps s.val 256 (fun j => X (u, v) j R.σ) → F s ⦃ Q ⦄) :
    (do let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires) q i; let s ← p.shares_of w; F s) ⦃ Q ⦄ :=
  spec_bind (vec_at _ (by rw [len, hi]; exact place_le u (by omega) v hv uv)) fun w hw =>
    spec_bind (shares_of_spec g (by rw [hw, hi]; exact hq (u, v) (mem_triangle uv hv)) fun _ _ => rdy_of_none idle _) hF
theorem diagonal_spec {d : alloc.vec.Vec (alloc.vec.Vec U64)} (hd : d.val = []) : glaze_lasting.setup.program.Made.keep_loop0 ⟨0#usize, k⟩ q p k d 0#usize ⦃ r =>
    Each (fun (s : alloc.vec.Vec U64) u => Fps s.val 256 fun j => X (u, u) j R.σ) r.val 32 id ⦄ := by
  unfold glaze_lasting.setup.program.Made.keep_loop0
  refine range_loop _ 32 (fun u (y : alloc.vec.Vec (alloc.vec.Vec U64) × Usize) => Each (fun (s : alloc.vec.Vec U64) u => Fps s.val 256 fun j => X (u, u) j R.σ) y.1.val u id ∧
    y.2.val = Ring.place 32 u u) _ _ _ hk (by simp) ⟨⟨by simp [hd], fun _ h => by simp at h⟩, rfl⟩ ?_ ?_
  · rintro u it it' ⟨d, t⟩ hu e ⟨h1, h2⟩
    have := place_le u hu u hu le_rfl; have l1 := h1.1
    dsimp only at h1 h2 l1
    simp only [glaze_lasting.setup.program.Made.keep_loop0.body, e, bind_tc_ok]
    refine read_square g idle len hq hk le_rfl hu h2 fun s hs => spec_bind (push_is _ _ (by omega)) fun d' hd' => ?_
    refine spec_bind (sub_is (n := 32 - u.val) (by omega)) fun i hi => spec_bind (add_is (n := Ring.place 32 (u + 1) (u + 1)) (by rw [place_next]; omega)
      (by rw [place_next]; omega)) fun t' ht' => spec.ret ⟨_, rfl, ⟨by simp [hd', l1], fun j hj => ?_⟩, ht'⟩
    dsimp only
    rw [hd', bang_push, l1]
    split_ifs with c
    · rw [c]; exact hs
    · exact h1.2 j (by omega)
  · rintro it ⟨d, t⟩ e h
    simp only [glaze_lasting.setup.program.Made.keep_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h.1⟩
theorem triangle_parts {d : alloc.vec.Vec (alloc.vec.Vec U64)} (hd : Each (fun (s : alloc.vec.Vec U64) u => Fps s.val 256 fun j => X (u, u) j R.σ) d.val 32 id)
    {v0 : alloc.vec.Vec U64} {V : List Fp} (h0 : Holding v0.val V) (l0 : V.length = 8192) :
    glaze_lasting.setup.program.Made.keep_loop1 ⟨0#usize, k⟩ q p k v0 d 0#usize ⦃ r => Holding r.val (V ++ triangle.flatMap (part fun x i => X x i R.σ)) ⦄ := by
  have dv : params.DEGREE.val = 256 := by simp [params.DEGREE]
  have big := usize_big
  unfold glaze_lasting.setup.program.Made.keep_loop1
  refine range_loop _ 32 (fun u (y : alloc.vec.Vec U64 × Usize) => Holding y.1.val (V ++ (upto u u).flatMap (part fun x i => X x i R.σ)) ∧ y.2.val = Ring.place 32 u u)
    _ _ _ hk (by simp) ⟨by simpa [upto] using h0, rfl⟩ ?_ ?_
  swap
  · rintro it ⟨w, t⟩ e h
    simp only [glaze_lasting.setup.program.Made.keep_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, upto_all ▸ h.1⟩
  rintro u it it' ⟨w0, t0⟩ hu e h0
  simp only [glaze_lasting.setup.program.Made.keep_loop1.body, e, bind_tc_ok]
  unfold glaze_lasting.setup.program.Made.keep_loop1_loop0
  refine spec_bind (range_loop _ 32 (fun v (y : alloc.vec.Vec U64 × Usize) => u.val ≤ v ∧ Holding y.1.val (V ++ (upto u v).flatMap (part fun x i => X x i R.σ)) ∧
    y.2.val = Ring.place 32 u v) (fun y => Holding y.1.val (V ++ (upto (u.val + 1) (u.val + 1)).flatMap (part fun x i => X x i R.σ)) ∧
    y.2.val = Ring.place 32 (u.val + 1) (u.val + 1)) _ _ hk hu.le ⟨le_rfl, h0⟩ ?_ ?_) fun y hy => spec.ret ⟨_, rfl, hy⟩
  swap
  · rintro it ⟨w, t⟩ e ⟨_, h, h'⟩
    simp only [glaze_lasting.setup.program.Made.keep_loop1_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, upto_row _ ▸ h, by rw [← upto_length, ← upto_row, upto_length]; exact h'⟩
  rintro v it it' ⟨w, t⟩ hv e ⟨uv, h1, h2⟩
  dsimp only at h1 h2
  have pl := place_le u hu v hv uv
  have lw : w.val.length = 8192 + 256 * Ring.place 32 u v := by
    have := congrArg List.length h1
    rw [nats, List.length_map, List.length_map, List.length_append, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun x _ => part_length _ x] at this
    simp [upto_length] at this; omega
  simp only [glaze_lasting.setup.program.Made.keep_loop1_loop0.body, e, bind_tc_ok]
  refine read_square g idle len hq hk uv hv h2 fun s hs => ?_
  simp only [Std.lift, bind_tc_ok]
  have cb : (UScalar.cast_fromBool .Usize (u != v)).val = if u.val = v.val then 0 else 1 := by
    by_cases c : u = v
    · simp [c]
    · rw [if_neg fun d => c (UScalar.eq_of_val_eq d)]; simp [bne_iff_ne.2 c]
  refine spec_bind (mul_is (n := if u.val = v.val then 0 else 256) (by rw [dv, cb]; split_ifs <;> rfl) (by split_ifs <;> omega)) fun n hn => ?_
  unfold glaze_lasting.setup.program.Made.keep_loop1_loop0_loop0
  refine spec_bind (range_loop _ n.val (fun j (x : alloc.vec.Vec U64) => Fps x.val 256 fun i =>
    if i < j then (X (u, v) i R.σ - X (u, u) i R.σ - X (v, v) i R.σ) * 2⁻¹ else X (u, v) i R.σ) (fun x => Fps x.val 256 fun i =>
    if u.val = v.val then X (u, u) i R.σ else (X (u, v) i R.σ - X (u, u) i R.σ - X (v, v) i R.σ) * 2⁻¹) _ _ rfl (by simp) (hs.congr fun _ _ => by simp) ?_ ?_) fun x hx => ?_
  · rintro j it it' x hj e hx
    have j6 : j.val < 256 := by split_ifs at hn <;> omega
    simp only [glaze_lasting.setup.program.Made.keep_loop1_loop0_loop0.body, e, bind_tc_ok, secret_deref, Moulin.secret_deref_mut]
    refine spec_bind (vec_at _ (by rw [hx.1]; exact j6)) fun f hf => spec_bind (vec_at _ (by rw [hd.1]; exact hu)) fun a ha => ?_
    have fa := ha ▸ hd.2 _ hu
    refine spec_bind (vec_at _ (by rw [fa.1]; exact j6)) fun f1 h1 => spec_bind (fp_sub (hf ▸ hx.2 _ j6) (h1 ▸ fa.2 _ j6)) fun f2 h2 => ?_
    refine spec_bind (vec_at _ (by rw [hd.1]; exact hv)) fun b hb => ?_
    have fb := hb ▸ hd.2 _ hv
    refine spec_bind (vec_at _ (by rw [fb.1]; exact j6)) fun f3 h3 => spec_bind (fp_sub h2 (h3 ▸ fb.2 _ j6)) fun f4 h4 => spec_bind half_spec fun f5 h5 => ?_
    refine spec_bind (fp_mul h4 h5) fun f6 h6 => spec_bind (vec_put _ (by rw [hx.1]; exact j6)) ?_
    rintro ⟨_, back⟩ hback
    refine spec.ret ⟨_, rfl, ?_⟩
    dsimp only at hback ⊢
    rw [hback]
    refine Each.set hx (by dsimp only [id] at h6; rw [if_neg (lt_irrefl _)] at h6; rw [if_pos (by omega)]; exact h6) fun i _ ne => ?_
    simp only [show i < j.val + 1 ↔ i < j.val by omega]
  · rintro it x e hx
    simp only [glaze_lasting.setup.program.Made.keep_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine spec.ret ⟨_, rfl, hx.congr fun i hi => ?_⟩
    split_ifs at hn ⊢ with a b b <;> first | omega | rfl | rw [b]
  simp only [Moulin.secret_deref_mut, secret_deref, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Moulin.Circ.inverse_spec x.slice _ ⟨hx.1, fun i hi => (hx.2 i hi).okp⟩) fun y hy => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by rw [Rust.deref_val]; have : y.val.length = 256 := hy.1; show _ + y.val.length ≤ _; omega)) fun w' hw' => ?_
  refine spec_bind (add_is (n := Ring.place 32 u (v + 1)) (by rw [place_succ uv]; simp [h2]) (by rw [place_succ uv]; omega)) fun t' ht' => spec.ret ⟨_, rfl, by omega, ?_, ht'⟩
  rw [hw', upto_succ uv, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton, Rust.deref_val]
  refine holding_add h1 ?_
  rw [part, Ring.unslot, List.length_map, List.length_range, Ring.each]
  refine holding_of ⟨hy.1, fun i hi => (Word.ofp (hy.2 i hi)).congr ?_⟩
  dsimp only
  rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  refine congrArg (Moulin.Proof.intt · _) (funext fun j => ?_)
  rw [mul_zero, zero_add, getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact j.2), List.getElem_map, List.getElem_range]
end Refine.GlazeLasting.Setup.Prg
