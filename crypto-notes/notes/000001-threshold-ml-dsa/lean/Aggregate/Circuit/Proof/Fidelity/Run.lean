import Aggregate.Circuit.Statement.Fidelity.Run

open Finset

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Aggregate.Iop.Placement

theorem limb_words : WordStmt := by
  refine ⟨fun c l => ⟨_, (algebraMap_word _).symm⟩, fun c => emb_injective ?_,
    fun i => emb_injective ?_, fun a b => ?_, word_injOn,
    fun k => (word_bijOn.surjOn (Set.mem_univ k)).imp fun _ h => h, fun a b => ?_⟩
  · have e : ∀ x : UInt64, emb ⟨x, 0, 0, 0⟩ = algebraMap K E4 (wd x) := fun x => by simp [emb_eq]
    rw [← embAlg_apply, map_sum]
    simp only [embAlg_apply, emb_mul, limbs, ops, emb_yPow, Q.limb, e, sum_range_succ, sum_range_zero]
    rw [emb_eq c]; simp
  · rw [← embAlg_apply (_ ^ i), map_pow]
    simp only [embAlg_apply, limbs, ops, emb_yPow, pow_one]
  · refine β.ext_elem fun z => ?_
    have h : ∀ w : ℕ, β.repr (word w) z = if w.testBit z then 1 else 0 := fun w => bit_word w z
    simp only [limbs, map_add, Finsupp.add_apply, h, Nat.testBit_xor]
    cases a.testBit z <;> cases b.testBit z <;> decide
  · refine (eq_ofBits fun z => ?_).symm
    simp only [limbs, bit_word, Nat.testBit_and]
    cases a.testBit z <;> cases b.testBit z <;> simp

theorem ev_map' {R : Type} [Field R] [Algebra K R] (φ : R →ₐ[K] E4) (σ : ℕ → K) (l : Lc R) :
    ev σ (l.map φ) = φ (ev σ l) := by
  induction l with
  | nil => simp [Lc.map]
  | cons t l ih => simp only [Lc.map, List.map_cons, ev_cons, map_add, map_mul, AlgHom.commutes] at *; rw [ih]

theorem map_good : MapStmt := by
  intro R _ _ X φ σ hb hU
  have inj : Function.Injective φ := (φ : R →+* E4).injective
  refine ⟨fun l => ⟨ev_map' φ σ l, ?_⟩, fun s => ?_⟩
  · by_cases h : ∃ k, algebraMap K R k = ev σ l
    · obtain ⟨k, hk⟩ := h
      rw [vk_eq hk.symm, vk_eq (by rw [ev_map', ← hk, AlgHom.commutes])]
    · rw [vk, vk, Function.invFun_neg h, Function.invFun_neg]
      rintro ⟨k, hk⟩
      exact h ⟨k, inj (by rw [AlgHom.commutes, hk, ev_map'])⟩
  · have e0 : ∀ l : Lc R, ev σ (l.map φ) = 0 ↔ ev σ l = 0 := fun l => by
      rw [ev_map', map_eq_zero_iff φ inj]
    have e1 : ∀ a b c : Lc R, ev σ (a.map φ) * ev σ (b.map φ) = ev σ (c.map φ) ↔
        ev σ a * ev σ b = ev σ c := fun a b c => by
      rw [ev_map', ev_map', ev_map', ← map_mul, inj.eq_iff]
    have e2 : ∀ (l : List (Lc R × Lc R)) (c : Lc R),
        ((l.map fun p => (p.1.map φ, p.2.map φ)).map fun p => ev σ p.1 * ev σ p.2).sum =
          ev σ (c.map φ) ↔ (l.map fun p => ev σ p.1 * ev σ p.2).sum = ev σ c := fun l c => by
      rw [ev_map', ← inj.eq_iff, map_list_sum, List.map_map, List.map_map]
      simp only [Function.comp_def, ev_map', map_mul]
    constructor
    · intro g
      exact ⟨g.ok, g.one, fun r h => (e1 _ _ _).1 (g.plain _ (List.mem_map_of_mem h)),
        fun r h => (e2 _ _).1 (g.grp _ (List.mem_map_of_mem h)),
        fun r h => (e0 _).1 (g.lin _ (List.mem_map_of_mem h)),
        fun r h => (e0 _).1 (g.pend _ (List.mem_map_of_mem h)),
        fun u h => by have := g.ran u h; unfold UnitRel at *; rwa [hU],
        fun n h => by rw [hb]; exact g.ands n h⟩
    · intro g
      refine ⟨g.ok, g.one, fun r h => ?_, fun r h => ?_, fun r h => ?_, fun r h => ?_,
        fun u h => by have := g.ran u h; unfold UnitRel at *; rwa [← hU],
        fun n h => by rw [← hb]; exact g.ands n h⟩
      all_goals obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      · exact (e1 _ _ _).2 (g.plain x hx)
      · exact (e2 _ _).2 (g.grp x hx)
      · exact (e0 _).2 (g.lin x hx)
      · exact (e0 _).2 (g.pend x hx)

theorem meets_limbs : MeetsStmt := by
  intro S R p W s hβ h1 hp hw hW
  have m := pull_back _ _ _ S R p W hp hW
  rw [hβ] at m
  exact ((map_good Q limbs embAlg _ rfl rfl).2 s).1 (good_of_meets m hw h1)

end Aggregate.Iop.Fidelity
