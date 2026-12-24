import IncrementalProofs.Updater
/-! Soundness with ONE oracle for circuits of every size; the adversary also picks n and s. -/
open Classical MeasureTheory
namespace IncrementalProofs
/-- the output (F,z0,z,t,Pi), t < L^l, is accepted and (z,Pi) ≠ (F^t z0, Pi_t) -/
def Stk.Win {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ}
    (S : Stk Fi Cf Z Qy A D Ω ε) (l : ℕ) (O : ∀ y, Ω y) : Fi × Z × Z × ℕ × Pf (Rec Cf A) → Prop
  | (φ, z0, z, t, π) => t < S.L ^ l ∧ (S.sch O φ).V z0 z t π ∧
      (z, π) ≠ ((S.f φ)^[t] z0, (S.sch O φ).Pi z0 t)
theorem Stk.ivc_unique_fam {I D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] [∀ y, Nonempty (Ω y)]
    [∀ y, MeasurableSpace (Ω y)] [∀ y, DiscreteMeasurableSpace (Ω y)] {ε : ℝ} {Fi Cf Z Qy A : I → Type}
    (S : ∀ i, Stk (Fi i) (Cf i) (Z i) (Qy i) (A i) D Ω ε) {L l κ R : ℕ} (hL : ∀ i, (S i).L = L)
    (hd : ∀ i i' y y', (S i).enc y = (S i').enc y' → i = i') (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hκ : ∀ i X, X.j < X.J → X.J < l → ((S i).prot X).CoinLe κ)
    (hR : ∀ i J j, j < J → J < l → (S i).R J j ≤ R) (q : ℕ)
    (Adv : Alg D Ω (Σ i, Fi i × Z i × Z i × ℕ × Pf (Rec (Cf i) (A i)))) (hA : Adv.Depth q) :
    (rom D Ω).real {O | (S (Adv.run O).1).Win l O (Adv.run O).2}
      ≤ (q + vB l L R κ : ℕ) * ε := by
  have hc : ∀ o : Σ i, Fi i × Z i × Z i × ℕ × Pf (Rec (Cf i) (A i)), Cov (vB l L R κ) (fun O y =>
      o.2.2.2.2.1 < L ^ l ∧ ((S o.1).sch O o.2.1).V o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 ∧
      ∃ J k x r, ((S o.1).sch O o.2.1).VRd o.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 J k x r ∧
        (S o.1).Pt o.2.1 J k x r O y) := by
    rintro ⟨i, φ, z0, z, t, σ | ⟨t', n, σ⟩⟩ <;> rw [← hL i] <;> refine Cov.cond fun ht => ?_
    · exact (rd_cov (hκ i) (hR i) φ z0 t 0 σ ht).mono le_rfl fun O y h => ⟨h.1.1.1, h.2⟩
    · exact (Cov.cond fun h : t' < t => rd_cov (hκ i) (hR i) φ z0 t' n σ (h.trans ht)).mono le_rfl
        fun O y h => ⟨h.1.1, h.1.2.2.1.1, h.2⟩
  obtain ⟨B, hB, hB'⟩ := Cov.dep ⟨Adv, hA, fun _ => rfl⟩ hc
  refine (measureReal_mono ?_).trans (hit_rom h0 (fun y w => ∃ i, (S i).fs.BadPt y w) (fun y => ?_) B _ hB)
  · intro O hw
    have hB' := hB' O
    change (S (Adv.run O).1).Win l O (Adv.run O).2 at hw
    dsimp only at hB'
    generalize Adv.run O = o at hw hB'
    obtain ⟨i, φ, z0, z, t, π⟩ := o
    obtain ⟨ht, hv, hn⟩ := hw
    rw [hL] at ht
    obtain ⟨J, k, x, r, g1, g2, g3, g4⟩ := Sch.ivc_unique_core ((S i).hon O φ) π hv hn
    obtain ⟨j, rfl, τ, g5, g6⟩ := (S i).break_of h1 g2 g3 g4
    obtain ⟨y, g7, g8⟩ := (S i).fs.break_hit g5
    refine ⟨y, hB' y ?_, i, g8⟩
    exact ⟨ht, hv, J, _, x, r, g1, j, rfl, τ, g5.1, g6, g7⟩
  · by_cases h : ∃ i x, (S i).enc x = y
    · obtain ⟨i, x, hx⟩ := h
      refine (dens_mono ?_).trans ((S i).fs.badPt_le h0 y)
      rintro w ⟨i', X, n, e, b⟩
      obtain rfl := hd i i' x ⟨X, n⟩ (hx.trans e.symm)
      exact ⟨X, n, e, b⟩
    · exact (dens_false fun w ⟨i, X, n, e, _⟩ => h ⟨i, _, e⟩).trans_le h0

namespace Par
/-- encodings for all sizes (n, s+1), with disjoint ranges and one answer length function -/
structure EncAll (P : Par) where
  len : List Bool → ℕ
  enc : ∀ i : ℕ × ℕ, (Σ X, (protG (P.lvl (n := i.1) (s := i.2+1)) X).fr.Node) ↪ List Bool
  dec : ∀ i X x, (Fin (len (enc i ⟨X, x⟩)) → Bool) ≃ (protG P.lvl X).fr.Coin x
  disj : ∀ i i' y y', enc i y = enc i' y' → i = i'
abbrev EncAll.at {P : Par} (E : P.EncAll) (i : ℕ × ℕ) : P.Enc i.1 (i.2+1) := ⟨E.enc i, E.len, E.dec i⟩
theorem encAll_exists (P : Par) : Nonempty P.EncAll := by
  have E := fun i : ℕ × ℕ => (P.enc_exists (n := i.1) (s := i.2+1)).some
  obtain ⟨e, he⟩ := exists_injective_nat ((ℕ × ℕ) × List Bool)
  have hi := (List.replicate_left_injective true).comp he
  generalize (fun x => List.replicate x true) ∘ e = g at hi
  exact ⟨⟨Function.extend g (fun x => (E x.1).len x.2) 0,
    fun i => ⟨fun y => g (i, (E i).enc y), fun _ _ h => (E i).enc.injective (Prod.mk.inj (hi h)).2⟩,
    fun i X x => (Equiv.cast (congrArg (fun b => Fin b → Bool) (hi.extend_apply _ _ _))).trans
      ((E i).dec X x), fun _ _ _ _ h => (Prod.mk.inj (hi h)).1⟩⟩
theorem ivc_unique_all {P : Par} (E : P.EncAll) (l q : ℕ)
    (Adv : Alg (List Bool) (fun y => Fin (E.len y) → Bool) (Σ i : ℕ × ℕ, Ckt i.1 (i.2+1) × (Fin i.1 → Bool) ×
      (Fin i.1 → Bool) × ℕ × Pf (Stk.Rec (Fin (i.2+1) → Bool) (∀ J, Fin 3 → P.Vl (i.2+1) J))))
    (hA : Adv.Depth q) :
    (rom (List Bool) fun y => Fin (E.len y) → Bool).real
      {O | (stk (E.at (Adv.run O).1)).Win l O (Adv.run O).2}
    ≤ (q + Stk.vB l (2 ^ P.lam) (parR P.k P.lam l l) (2 * parR P.k P.lam l l) : ℕ) * (1/2) ^ P.k :=
  by
  have h1 : ∀ i, (stk (E.at i)).L = 2 ^ P.lam := fun _ => rfl
  have h2 : ∀ i i' y y', (stk (E.at i)).enc y = (stk (E.at i')).enc y' → i = i' :=
    fun i i' y y' h => E.disj i i' y y' h
  have h3 : ∀ i J j, j < J → J < l → (stk (E.at i)).R J j ≤ parR P.k P.lam l l :=
    fun _ _ j _ h' => parR_mono P.k P.lam (j := j+1) h'.le (by omega)
  exact Stk.ivc_unique_fam (Ω := fun y => Fin (E.len y) → Bool) (fun i => stk (E.at i)) h1 h2
    (by positivity) P.eps1 (fun i => coins (E.at i) l) h3 q Adv hA
end Par
#print axioms Par.encAll_exists
#print axioms Par.ivc_unique_all
end IncrementalProofs
