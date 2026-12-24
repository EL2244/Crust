import Refine.SeedEngine.Proof.Dot.Forms
/-! # Sums of parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- x[i] becomes op x[i] y[i], on vectors. -/
theorem zip_vec {R : Type} [Inhabited R] {G : U32 → Prop} {φ : U32 → R} {op f} (hop : Does G φ op f) (x y : alloc.vec.Vec U32)
    (hx : ∀ a ∈ x.val, G a) (hy : ∀ a ∈ y.val, G a) (h : y.val.length = x.val.length) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let a ← cell s i
        let b ← cell y i
        let c ← op a b
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s i
        ok (.cont (it', back c))) (⟨0#usize, x.len⟩, x) ⦃ r => r.val.length = x.val.length ∧ (∀ a ∈ r.val, G a) ∧
      r.val.map φ = List.zipWith f (x.val.map φ) (y.val.map φ) ⦄ := by
  refine spec_mono (write_loop (·.val) _ (fun j v => G v ∧ φ v = f (φ x.val[j]!) (φ y.val[j]!)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun a ha => ?_
    refine spec_bind (cell_spec y i (by omega)) fun b hb => ?_
    refine spec_bind (hop a b (by rw [ha, p]; exact get_all hx this) (hb ▸ get_all hy (by omega))) fun c hc => ?_
    step as ⟨_, back, _, hs⟩
    exact ⟨_, c, rfl, by simp [hs], by rwa [← p, ← ha, ← hb]⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l, all_of (by simp [l, h]) fun j hj => ?_⟩
    rw [get_zip f (by simpa [← l]) (by simp; omega), get_map (by omega), get_map (by omega)]
    exact p j (by simpa [← l])

theorem xor_vec (x y : alloc.vec.Vec U8) (h : y.val.length = x.val.length) :
    terms.Part.join_loop0 ⟨0#usize, x.len⟩ y x ⦃ r => bytes r.val = xorBytes (bytes x.val) (bytes y.val) ⦄ := by
  unfold terms.Part.join_loop0
  refine spec_mono (write_loop (·.val) _ (fun j (v : U8) => v.val = (x.val[j]!).val ^^^ (y.val[j]!).val) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [terms.Part.join_loop0.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨a, back, ha, hs⟩
    step as ⟨z, hz⟩
    refine ⟨_, z, rfl, by simp [hs], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, hz, UScalar.val_xor]
  · rintro it it' s e
    simp [terms.Part.join_loop0.body, e]
  · rintro r ⟨l, p, -⟩
    refine List.ext_getElem (by simp [xorBytes, l, h]) fun j h1 h2 => Fin.ext ?_
    have hj : j < r.val.length := by simpa using h1
    have := p j (by simpa [← l])
    rw [getElem!_pos r.val _ hj, getElem!_pos x.val _ (by omega), getElem!_pos y.val _ (by omega)] at this
    have lt := r.val[j].hBounds
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map, Fin.ofNat]
    exact this.trans (Nat.mod_eq_of_lt (this ▸ lt)).symm

theorem joinsParts_holds : JoinsParts := by
  refine ⟨?_, ?_⟩
  · rintro _ c a b x y (rfl | rfl) ha hb <;> cases a <;> cases b <;> simp only [IsPart] at ha hb
    · obtain ⟨la, rfl⟩ := ha; obtain ⟨lb, rfl⟩ := hb
      refine spec_bind (xor_vec _ _ (lb.trans la.symm)) fun r e => (spec_ok _).2 ⟨?_, ?_⟩
      · simpa [xorBytes, la, lb] using congrArg List.length e
      · rw [e, number_xor (by simp [la, lb])]
        simp only [bitsOf, Vec.add, zip_range, Nat.testBit_xor, bitK_xor]
    · obtain ⟨la, ra, rfl⟩ := ha; obtain ⟨lb, rb, rfl⟩ := hb
      refine spec_bind (zip_vec addQ _ _ ra rb (lb.trans la.symm)) fun r ⟨l, g, e⟩ => (spec_ok _).2 ?_
      rw [← (isPart_q la ra).2.2, ← (isPart_q lb rb).2.2, Vec.add, ← e]
      exact isPart_q (l.trans la) g
  · rintro _ _ _ _ l ⟨a, rfl, ra, rfl⟩ ⟨b, rfl, rb, rfl⟩
    exact spec_bind (zip_vec addS _ _ ra rb (by simpa using l.symm)) fun r ⟨_, g, e⟩ => (spec_ok _).2 ⟨r, rfl, g, e⟩

end Refine.SeedEngine.Batch.Proof.Dots
