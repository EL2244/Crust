import Refine.Pingo.Proof.Bound.Draws
/-! # The loop of Commit -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
open ControlFlow
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
theorem cells_eq : session.bound.Pool.commit_loop0_loop0 = session.Pool.commit_loop0_loop0 := rfl
theorem first_eq : session.bound.Pool.commit_loop0_loop1 = session.Pool.commit_loop0_loop1 := rfl
theorem main_loop (c : Ctx key K O live) (pid tr : Digest) (b party n : Usize) (hp : party.val = K.party K.j) (t : pingo.key.Turn) (m : ℕ)
    (ht : key.turns.val[m]? = some (some t)) (l : List (latent.Fixed × Bytes)) (hn : n.val = l.length) (hl : l.length < 2 ^ 16)
    (fixed : alloc.vec.Vec latent.Fixed) (hf : fixed.val = l.map (·.1)) (hi : ∀ z ∈ l, ∃ f i j, O.fix f i = some (z.1, j)) (f : Flow) (d) (hd : Gives d f 48)
    (pad : ℕ → ℕ) (hpad : ∀ i, pad i < 1024) (cells) (latents) (z radii lab actives) (h0 : Cm.After K O (bytes tr.val) b.val l pad 0 cells.val [] [] latents.val []) :
    Runs (session.bound.Pool.commit_loop0 ⟨0#usize, n⟩ false key.group key.set key.place key.seeds key.pairs key.turns pid tr b z party t fixed radii d cells
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) latents lab actives)
      (l.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
        let w ← O.twist (bytes tr.val) b.val z.2 (K.party K.j)
        let x ← O.latent z.1.1 w f y.2
        let n ← O.nonce m x.1 f x.2
        pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, x.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
      fun r y => Cm.After K O (bytes tr.val) b.val l pad l.length r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val y.1 := by
  unfold session.bound.Pool.commit_loop0
  refine Runs.zip_loop l _ _ (fun k s y => Gives s.2.1 f y.2 ∧
    Cm.After K O (bytes tr.val) b.val l pad k s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.1.val s.2.2.2.2.2.val y.1) _ n hn _ _ ⟨hd, h0⟩ ?_ ?_
  · rintro k it it' ⟨z, d, cells, void, nonces, latents⟩ ⟨y, i⟩ hk e ⟨g, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    dsimp only at g a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
    simp only [session.bound.Pool.commit_loop0.body, e, bind_tc_ok, Cm.arc, Bool.false_eq_true, if_false, bind_assoc_eq, uncurry_apply_pair, cells_eq, first_eq]
    refine Runs.bind (hp ▸ c.meets.twist tr b k party) ?_
    rintro w _ hw ⟨rfl, -, s2, -⟩
    have big := @usize_big
    refine Runs.step ?_
    have lf : k.val < fixed.val.length := by simpa [hf] using hk
    step as ⟨x, ex⟩
    obtain rfl : x = l[k.val].1 := by simp [ex, hf]
    have dw : O.Drew l[k.val].1 w := ⟨hi _ (List.getElem_mem hk), _, _, _, _, hw⟩
    refine Runs.bind (c.meets.latent d f i _ w g dw) ?_
    rintro ⟨x, d1⟩ ⟨_, i1⟩ hx ⟨rfl, g1, l1, l2, l3, l4, l5⟩
    dsimp only at g1 l1 l2 l3 l4 l5 ⊢
    simp only [uncurry_apply_pair, bind_assoc_eq]
    refine Runs.step ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice I128) x.g ⟨256#usize⟩ ⦃ s => s.val = x.g.val.take 256 ⦄ := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [if_pos (by simp only [alloc.vec.Vec.length] at l1; show 256 ≤ x.g.val.length; omega)]
      simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
    refine spec_mono cut fun s es => ?_
    refine Runs.bind (c.meets.nonce d1 f i1 m t x s g1 ht es ⟨_, w, f, i, i1, dw, hx⟩) ?_
    rintro ⟨zz, d2⟩ ⟨⟨y1, y2⟩, i2⟩ - ⟨g2, n1, n2, n3, n4, n5⟩
    dsimp only at g2 n1 n2 n3 n4 n5 ⊢
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine Runs.some ?_
    step with Nm.cells_val as ⟨q, eq⟩
    have small : ∀ i < cells.val.length, (cells.val.val[i]!).val < 1024 := fun i hi => by
      rw [a8 i (a6 ▸ hi)]; split
      · exact Nat.mod_lt _ (by norm_num)
      · exact hpad i
    step with Cm.cells_loop c.words q eq cells k zz n2 (by omega) (by rw [a6]; exact Nat.mul_le_mul_right _ hk) small as ⟨cells1, z', b0, b1, b2⟩
    subst b0
    step as ⟨first, e1⟩
    step with Cm.first_loop z' n1 n3 first (by rw [e1]; rfl) as ⟨first1, e2⟩
    rw [s2, bind_tc_ok]
    have lv : void.val.length = k.val := by simp [a3, a1]
    have ll : latents.val.length = k.val := by simp [a4, a1]
    have ln : nonces.val.length = k.val := a5.length_eq.trans a1
    step as ⟨void1, v1⟩
    step as ⟨latents1, v2⟩
    step as ⟨nonces1, v3⟩
    have l6 : y2.length = 1536 := by rw [← n4, Cm.flat_length]; simp only [alloc.vec.Vec.length] at n2; omega
    refine ⟨_, rfl, g2, by simp [a1], ?_, by simp [v1, a3], by simp [v2, a4], ?_, b1.trans a6, by simp [a7, l6]; omega, fun j hj => ?_, fun j u hu => ?_⟩
    · rw [List.map_append, a2, List.take_succ_eq_append_getElem hk]; rfl
    · rw [v3]; exact List.rel_append a5 (.cons (n5 ▸ e2) .nil)
    · rw [b2 j (a6 ▸ hj), a8 j hj, List.flatMap_append, List.flatMap_singleton, n4]
      by_cases c1 : j < k.val * 1536
      · rw [if_neg (by omega), if_pos c1, if_pos (c1.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [a7]; exact c1),
          ← List.getElem!_eq_getElem?_getD]
      by_cases c2 : j < (k.val + 1) * 1536
      · rw [if_pos ⟨by omega, c2⟩, if_neg c1, if_pos c2, List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega),
          ← List.getElem!_eq_getElem?_getD, a7]
      · rw [if_neg (by omega), if_neg c1, if_neg c2]
    · by_cases c1 : j < y.length
      · exact a9 j u (by rwa [List.getElem?_append_left c1] at hu)
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
        split_ifs at hu with c2
        cases hu
        obtain rfl : j = k.val := by omega
        exact ⟨w, f, i, i1, hp ▸ hw, trivial, l2, l3, l4, rfl, l1, l5⟩
  · rintro it it' ⟨z, d, cells, void, nonces, latents⟩ y e h
    simp only [session.bound.Pool.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

end Bound
end Refine.Pingo
