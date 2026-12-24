import IncrementalProofs.FiatShamir
/-! The random oracle on an ARBITRARY domain (product measure); the Fiat–Shamir lemma there. -/
open Classical MeasureTheory ProbabilityTheory
set_option linter.deprecated false
namespace IncrementalProofs
variable {D α : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
  [∀ y, DiscreteMeasurableSpace (Ω y)]

/-- independent uniform answers at every point of D -/
noncomputable def rom (D : Type) (Ω : D → Type) [∀ y, MeasurableSpace (Ω y)] : Measure (∀ y, Ω y) :=
  Measure.infinitePi (fun _ => uniformOn Set.univ)
instance : IsProbabilityMeasure (rom D Ω) := by unfold rom; infer_instance

noncomputable def Alg.supp : Alg D Ω α → Finset D
  | .ret _ => ∅
  | .ask y k => insert y (Finset.univ.biUnion fun w => supp (k w))
noncomputable def Alg.cut (s : Finset D) : Alg D Ω α → Alg s (fun y => Ω y) Unit
  | .ret _ => .ret ()
  | .ask y k => if h : y ∈ s then .ask ⟨y, h⟩ (fun w => cut s (k w)) else .ret ()
omit [∀ y, Fintype (Ω y)] [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
  [∀ y, DiscreteMeasurableSpace (Ω y)] in
theorem Alg.cut_depth (s : Finset D) : ∀ (A : Alg D Ω α) q, A.Depth q → (A.cut s).Depth q
  | .ret _, _, _ => trivial
  | .ask _ _, 0, h => h.elim
  | .ask y k, q+1, h => by
      rw [cut]; split
      · exact fun w => cut_depth s _ q (h w)
      · trivial
omit [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
  [∀ y, DiscreteMeasurableSpace (Ω y)] in
theorem Alg.cut_trace (s : Finset D) (O : ∀ y, Ω y) : ∀ (A : Alg D Ω α), A.supp ⊆ s →
    ((A.cut s).trace (s.restrict O)).map Subtype.val = A.trace O
  | .ret _, _ => rfl
  | .ask y k, h => by
      have hy : y ∈ s := h (Finset.mem_insert_self _ _)
      rw [cut, dif_pos hy]
      simp only [trace, List.map_cons]
      congr 1
      exact cut_trace s O (k (O y)) fun z hz => h (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨O y, Finset.mem_univ _, hz⟩))

theorem rom_cyl (s : Finset D) (p : (∀ y : s, Ω y) → Prop) :
    (rom D Ω).real {O | p (s.restrict O)} = dens p := by
  have h := Measure.infinitePi_cylinder (fun y : D => (uniformOn Set.univ : Measure (Ω y))) (s := s)
    (S := {x | p x}) (Set.toFinite _).measurableSet
  have h2 : (Measure.pi fun y : s => (uniformOn Set.univ : Measure (Ω y))) = uniformOn Set.univ := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.pi_singleton]
    simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, one_div, Nat.cast_prod]
    rw [ENNReal.prod_inv_distrib]
    intro a _ b _ _; right; simp
  rw [h2, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _)] at h
  have h3 : (rom D Ω) {O | p (s.restrict O)} = _ := h
  rw [Measure.real, h3, dens]
  simp

theorem hit_rom {ε : ℝ} (hε : 0 ≤ ε) (Bad : ∀ y, Ω y → Prop) (hb : ∀ y, dens (Bad y) ≤ ε)
    (A : Alg D Ω α) (q : ℕ) (h : A.Depth q) :
    (rom D Ω).real {O | ∃ y ∈ A.trace O, Bad y (O y)} ≤ q * ε := by
  refine le_trans ?_ (hit_bound hε (fun y : A.supp => Bad y) (fun y => hb y) _ q (A.cut_depth _ q h))
  refine le_trans (measureReal_mono ?_) (le_of_eq ((rom_cyl A.supp
    (fun x => ∃ y ∈ (A.cut A.supp).trace x, Bad y (x y))).trans (by congr!)))
  rintro O ⟨y, h1, h2⟩
  rw [← A.cut_trace A.supp O (fun _ => id)] at h1
  obtain ⟨y', h3, rfl⟩ := List.mem_map.1 h1
  exact ⟨y', h3, h2⟩

/-- the Fiat–Shamir lemma, classical, any domain; v bounds the coins of the transcript that is output -/
theorem FS.fiat_shamir_sound {St : Type} {ε : ℝ} (S : FS St D Ω ε) (hε : 0 ≤ ε) (q v : ℕ)
    (A : Alg D Ω (Σ X, (S.pf X).Tr)) (hA : A.Depth q) :
    (rom D Ω).real {O | ((S.pf _).pts (A.run O).2).length ≤ v ∧ S.Break O (A.run O).1 (A.run O).2}
      ≤ (q + v : ℕ) * ε := by
  refine (measureReal_mono ?_).trans (hit_rom hε S.BadPt (S.badPt_le hε)
    (A.bind (fun x => Alg.askAll ((S.points x.1 x.2).take v))) (q+v) (Alg.Depth.bind ?_ hA))
  · rintro O ⟨hv, h⟩
    obtain ⟨y, h1, h2⟩ := S.break_hit h
    refine ⟨y, ?_, h2⟩
    rw [Alg.trace_bind, Alg.trace_askAll, List.take_of_length_le (by simpa [FS.points] using hv)]
    exact List.mem_append_right _ h1
  · intro x; exact (Alg.depth_askAll _).mono (by simp)
#print axioms hit_rom
#print axioms FS.fiat_shamir_sound
end IncrementalProofs
