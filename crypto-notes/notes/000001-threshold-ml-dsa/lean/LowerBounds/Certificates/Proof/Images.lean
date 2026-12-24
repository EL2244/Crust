import LowerBounds.Certificates.Proof.Curve
import LowerBounds.Certificates.Statement.Images
/-! # Images of long shares: proofs -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function Polynomial
open scoped ENNReal

variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Adding a polynomial with no constant term keeps a uniform sharing of `s`. -/
theorem deal_add [Fintype V] (d : ℕ) (s : V) (g : Curve V d) (hg : g 0 = 0) : (deal d s).map (g + ·) = deal d s := by
  unfold deal
  conv_rhs => rw [← unif_map_add (fun k : Fin d => g k.succ)]
  change (PMF.map _ _).map _ = (PMF.map _ _).map _
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (fun u => PMF.map u _) (funext fun r => funext fun k => ?_)
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg]

theorem longImages : LongImages := by
  intro F V W ι _ _ _ _ _ _ M hM x hx hx0 d s S hd hS j hj δ hδ hMδ
  refine ⟨fun p i => ?_, fun p p' hp hp' => ?_, fun judge ε h => ?_⟩
  · unfold used; split_ifs <;> simp [hM.map_add, hMδ]
  · by_contra hno
    push Not at hno
    have : p = p' := by
      refine Curve.ext_points p p' (insert 0 ((S.erase j).image x)) ?_ fun a ha => ?_
      · rw [card_insert_of_notMem (by simpa using fun i _ _ => hx0 i), card_image_of_injective _ hx,
          card_erase_of_mem hj]
        omega
      · rcases mem_insert.1 ha with rfl | ha
        · rw [Curve.val_zero, Curve.val_zero, hp, hp']
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          rw [← hno i (mem_of_mem_erase hi)]
          simp [used, ne_of_mem_erase hi]
    have h := hno j hj
    rw [← this] at h
    exact hδ (by simpa [used] using h)
  · obtain ⟨k, hk, hkj⟩ : ∃ k ∈ S, k ≠ j := exists_mem_ne (by omega) j
    obtain ⟨g, hg, hz⟩ := exists_vanishing (d := d) (insert 0 (((S.erase j).erase k).image x)) (by
      refine (card_insert_le _ _).trans ?_
      rw [card_image_of_injective _ hx, card_erase_of_mem (mem_erase.2 ⟨hkj, hk⟩), card_erase_of_mem hj]
      omega)
    have hgj : g.eval (x j) ≠ 0 := fun e => by
      rcases mem_insert.1 ((hz _).1 e) with e | e
      · exact hx0 j e
      · obtain ⟨i, hi, e⟩ := mem_image.1 e
        exact ne_of_mem_erase (mem_of_mem_erase hi) (hx e)
    let G : Curve V d := Curve.ofPoly d g ((g.eval (x j))⁻¹ • δ)
    have hG : ∀ a, G.val a = g.eval a • (g.eval (x j))⁻¹ • δ := Curve.val_ofPoly g hg _
    have hG0 : G 0 = 0 := by rw [← Curve.val_zero (F := F) G, hG, (hz _).2 (mem_insert_self _ _), zero_smul]
    have same : imageVerdict M x d s S judge j δ = imageVerdict M x d s S judge k (-G.val (x k)) := by
      unfold imageVerdict
      conv_rhs => rw [← deal_add d s G hG0]
      change _ = (PMF.map _ _).bind _
      rw [PMF.bind_map]
      refine congrArg _ (funext fun p => congrArg₂ judge (funext fun i => ?_) (funext fun i => ?_))
      · rw [Curve.val_add, hM.map_add, hG, hM.map_smul, hM.map_smul, hMδ]; simp
      · unfold used
        rw [Curve.val_add]
        by_cases h1 : (i : ι) = j
        · rw [if_pos h1, if_neg (h1 ▸ hkj.symm), h1, hG, smul_smul, mul_inv_cancel₀ hgj, one_smul]; abel
        · by_cases h2 : (i : ι) = k
          · rw [if_neg h1, if_pos h2, h2]; abel
          · rw [if_neg h1, if_neg h2, hG,
              (hz _).2 (mem_insert_of_mem (mem_image_of_mem x (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, i.2⟩⟩))), zero_smul,
              zero_add]
    refine two_worlds _ (E₁ := fun v => ∃ i ≠ j, v = some i) (E₂ := fun v => ∃ i ≠ k, v = some i) (fun v hv => ?_)
      (h j hj δ) (same ▸ h k hk _)
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    by_cases hi : i = j
    · exact .inr ⟨i, hi ▸ hkj.symm, rfl⟩
    · exact .inl ⟨i, hi, rfl⟩

theorem longImages65 : LongImages65 := by
  intro ι A x hx hx0 d s S hd hS j hj e he
  refine longImages Fq _ _ ι _ ⟨fun u v => ?_, fun c u => ?_⟩ x hx hx0 d s S hd hS j hj _
    (fun h => he (congrArg Prod.fst h)) (by simp)
  · simp only [Prod.fst_add, Prod.snd_add, app_add]; abel
  · simp only [Prod.smul_fst, Prod.smul_snd, app_smul, smul_add]

end LowerBounds.Certificates
