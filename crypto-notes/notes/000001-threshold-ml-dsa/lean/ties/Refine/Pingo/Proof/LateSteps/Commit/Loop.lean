import Refine.Pingo.Proof.Bound.Commit.Loop
import Refine.Pingo.Proof.LateSteps.Draws
import Refine.Pingo.Proof.Late.Veil
/-! # The loop of Commit under late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open ControlFlow
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {D : Draws} {live}
theorem shell_lt (r : ℤ) : Scores.shell r < 16 := Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
theorem main_loop (c : Ctx key K O live) (dm : Meets key O D) (pid tr : Digest) (b party n : Usize) (hp : party.val = K.party K.j) (t : pingo.key.Turn) (m : ℕ)
    (ht : key.turns.val[m]? = some (some t)) (l : List (latent.Fixed × List ℤ × Bytes)) (hn : n.val = l.length) (hl : l.length < 2 ^ 16)
    (fixed : alloc.vec.Vec latent.Fixed) (hf : fixed.val = l.map (·.1)) (radii : zeroize.Zeroizing (alloc.vec.Vec (Std.Array I128 16#usize)))
    (hr : radii.val.val.map (ints ·.val) = l.map (·.2.1)) (hi : ∀ z ∈ l, InShells z.2.1 ∧ ∃ f i j, O.fix f i = some (z.1, j)) (f : Flow) (d) (hd : Gives d f 48)
    (pad : ℕ → ℕ) (hpad : ∀ i, pad i < 1024) (cells) (latents) (z : zeroize.Zeroizing (alloc.vec.Vec (Std.Array I64 16#usize))) (hz : z.val.val = []) (lab)
    (hlab : nonce.late.label = ok lab) (actives : alloc.vec.Vec Usize) (pl : List (Place Γ)) (ha : nats actives.val = pl.map (·.val))
    (h0 : Cm.After K O (bytes tr.val) b.val (l.map fun x => (x.1, x.2.2)) pad 0 cells.val [] [] latents.val []) :
    Runs (session.bound.Pool.commit_loop0 ⟨0#usize, n⟩ true key.group key.set key.place key.seeds key.pairs key.turns pid tr b z party t fixed radii d cells
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) latents lab actives)
      (l.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
        let w ← O.twist (bytes tr.val) b.val z.2 (K.party K.j)
        let x := D.latent z.1.1 z.1.2.1 w
        let v ← veilOf K pl (input (bytes pid.val) [b.val, z.2])
        let n ← D.nonce m x v f y.2
        pure (y.1 ++ [(⟨z.1.1, z.1.2.2, O.void w, x, n.1.1⟩, n.1.2)], n.2)) ([], 48))
      fun r y => Cm.After K O (bytes tr.val) b.val (l.map fun x => (x.1, x.2.2)) pad l.length r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val y.1 ∧
        r.1.val.val.map (ints ·.val) = l.map (fun x => List.ofFn (rounded x.2.1)) ∧
        ∀ (j : ℕ) u x, y.1[j]? = some u → l[j]? = some x → u.1.latent.rho.val = x.2.1[u.1.latent.shell.val]! := by
  unfold session.bound.Pool.commit_loop0
  refine Runs.zip_loop l _ _ (fun k s y => Gives s.2.1 f y.2 ∧
    Cm.After K O (bytes tr.val) b.val (l.map fun x => (x.1, x.2.2)) pad k s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.1.val s.2.2.2.2.2.val y.1 ∧
    s.1.val.val.map (ints ·.val) = (l.take k).map (fun x => List.ofFn (rounded x.2.1)) ∧
    ∀ (j : ℕ) u x, y.1[j]? = some u → l[j]? = some x → u.1.latent.rho.val = x.2.1[u.1.latent.shell.val]!) _ n hn _ _ ⟨hd, h0, by simp [hz], by simp⟩ ?_ ?_
  · rintro k it it' ⟨z, d, cells, void, nonces, latents⟩ ⟨y, i⟩ hk e ⟨g, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, r1, r2⟩
    dsimp only at g a1 a2 a3 a4 a5 a6 a7 a8 a9 r1 r2 ⊢
    rw [List.length_map] at a6 a8
    simp only [session.bound.Pool.commit_loop0.body, e, bind_tc_ok, Cm.arc, if_true, bind_assoc_eq, uncurry_apply_pair, Bound.cells_eq, Bound.first_eq,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Cm.deref_mut, lift]
    refine Runs.bind (hp ▸ c.meets.twist tr b k party) ?_
    rintro w _ hw ⟨rfl, -, s2, -⟩
    have big := @usize_big
    refine Runs.step ?_
    have lf : k.val < fixed.val.length := by simpa [hf] using hk
    have lr : radii.val.val.length = l.length := by simpa using congrArg List.length hr
    step as ⟨x, ex⟩
    obtain rfl : x = l[k.val].1 := by simp [ex, hf]
    refine Runs.step ?_; step as ⟨ρ, eρ⟩
    have er : ints ρ.val = l[k.val].2.1 := by
      have := congrArg (·[k.val]?) hr
      simp only [List.getElem?_map, List.getElem?_eq_getElem (lr ▸ hk), List.getElem?_eq_getElem hk, Option.map_some] at this
      rw [eρ]; exact Option.some.inj this
    obtain ⟨sh, fx⟩ := hi _ (List.getElem_mem hk)
    have dw : O.Drew l[k.val].1 w := ⟨fx, _, _, _, _, hw⟩
    refine Runs.step (spec_mono (dm.latent _ ρ w dw (er ▸ sh)) ?_)
    rintro x ⟨ex, l1, l2, l3, l5⟩
    rw [er] at ex l3
    refine Runs.step ?_; step as ⟨ρ', eρ'⟩
    obtain rfl : ρ' = ρ := eρ'.trans eρ.symm
    refine Runs.step (spec_mono (rounded_spec ρ' (er ▸ sh)) fun z2 hz2 => ?_)
    have lz : z.val.val.length = k.val := by simpa [Nat.min_eq_left hk.le] using congrArg List.length r1
    refine Runs.step ?_; step as ⟨v7, hv7⟩
    refine Runs.step (spec_mono (input_spec c.words pid _ (by simp)) fun nm hnm => ?_)
    have en : bytes (alloc.vec.Vec.deref nm).val = input (bytes pid.val) [b.val, k.val] := by simpa [nats] using hnm
    have vr := veil_runs c.laws c.isKey (alloc.vec.Vec.deref actives) pl (alloc.vec.Vec.deref nm) (by simpa using ha)
      (by have := congrArg List.length en; simp [input, two] at this; simp [this])
    rw [hlab, bind_tc_ok, en] at vr
    refine Runs.bind vr ?_
    rintro vl v - ⟨v1, v2, rfl⟩
    refine Runs.step ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice I128) x.g ⟨256#usize⟩ ⦃ s => s.val = x.g.val.take 256 ⦄ := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [if_pos (by simp only [alloc.vec.Vec.length] at l1; show 256 ≤ x.g.val.length; omega)]
      simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
    refine spec_mono cut fun s es => ?_
    rw [← ex]
    have nr := dm.nonce d f i m t x s (alloc.vec.Vec.deref vl.val) g ht es ⟨_, _, w, dw, sh, by rw [← er]; simp [ints], ex⟩ (by simpa using v1) (by simpa using v2)
    rw [deref_val] at nr
    refine Runs.bind nr ?_
    rintro ⟨zz, d2⟩ ⟨⟨y1, y2⟩, i2⟩ - ⟨g2, n1, n2, n3, -, n4, n5⟩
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
    step as ⟨void1, u1⟩
    step as ⟨latents1, u2⟩
    step as ⟨nonces1, u3⟩
    have l6 : y2.length = 1536 := by rw [← n4, Cm.flat_length]; simp only [alloc.vec.Vec.length] at n2; omega
    have last {j : ℕ} {u v : Attempt × List ℕ} (hu : (y ++ [v])[j]? = some u) (c1 : ¬ j < y.length) : j = k.val ∧ u = v := by
      rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
      split_ifs at hu with c2
      exact ⟨by omega, (Option.some.inj hu).symm⟩
    refine ⟨_, rfl, g2, ⟨by simp [a1], ?_, by simp [u1, a3], by simp [u2, a4], ?_, by rw [List.length_map]; exact b1.trans a6, by simp [a7, l6]; omega,
      fun j hj => ?_, fun j u hu => ?_⟩, ?_, fun j u x' hu hx => ?_⟩
    · rw [List.map_append, a2, List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    · rw [u3]; exact List.rel_append a5 (.cons (n5 ▸ e2) .nil)
    · rw [List.length_map] at hj
      rw [b2 j (a6 ▸ hj), a8 j hj, List.flatMap_append, List.flatMap_singleton, n4]
      by_cases c1 : j < k.val * 1536
      · rw [if_neg (by omega), if_pos c1, if_pos (c1.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [a7]; exact c1),
          ← List.getElem!_eq_getElem?_getD]
      by_cases c2 : j < (k.val + 1) * 1536
      · rw [if_pos ⟨by omega, c2⟩, if_neg c1, if_pos c2, List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega),
          ← List.getElem!_eq_getElem?_getD, a7]
      · rw [if_neg (by omega), if_neg c1, if_neg c2]
    · by_cases c1 : j < y.length
      · exact a9 j u (by rwa [List.getElem?_append_left c1] at hu)
      obtain ⟨rfl, rfl⟩ := last hu c1
      have := sh x.shell.val (l2 ▸ shell_lt _)
      exact ⟨w, f, i, i, hp ▸ hw, trivial, l2, l3 ▸ this.1, l3 ▸ this.2, rfl, l1, l5⟩
    · rw [hv7, List.map_append, r1, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.map_singleton, hz2, er]
      have l16 : l[k.val].2.1.length = 16 := by rw [← er]; simp [ints]
      congr 2
      refine List.ext_getElem (by simp [l16]) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn, rounded]
      rw [getElem!_pos _ _ (by simpa using h1)]
    · by_cases c1 : j < y.length
      · exact r2 j u x' (by rwa [List.getElem?_append_left c1] at hu) hx
      obtain ⟨rfl, rfl⟩ := last hu c1
      rw [List.getElem?_eq_getElem hk] at hx
      cases hx
      exact l3
  · rintro it it' ⟨z, d, cells, void, nonces, latents⟩ y e h
    simp only [session.bound.Pool.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2.1, by simpa using h.2.2.1, h.2.2.2⟩

end Late
end Refine.Pingo
