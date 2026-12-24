import Sylvanite.Spec.Final.ThinLayer
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.ThinLayer
import Sylvanite.Spec.Lemmas.Eqns.Spec.QuantumThin
/-! What the steps of a query read. -/
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes}
variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (s : Kept (N := N) u)

theorem redo_congr {Φ Φ' b a} (h : ∀ q r, hashOf T b = some (.inl q) →
    Φ (only q r) (.inl q) = Φ' (only q r) (.inl q)) : redo T Φ b a = redo T Φ' b a := by
  unfold redo; split
  · rename_i e; rw [h _ _ (by rw [hashOf, e]; rfl)]
  · rfl

theorem src_none {b q} (h : hashOf T b = some q) : (carve T.β E).src b = none := by
  simp only [carve, hashOf] at h ⊢; split
  · rename_i e; rw [e] at h; cases h
  · rfl

theorem valS_reads (hT : Tags T) (n b) (η η' : ∀ x, InR E u x) (H H' : ∀ c : Out C N u, OutR N u c)
    (h : ∀ t, innerOf T E K n b = some t → η t = η' t)
    (h' : ∀ j c, outerOf T K s b j = some c → H c = H' c) :
    valS T E K G s n b η H = valS T E K G s n b η' H' := by
  have a : H (.inl b) = H' (.inl b) := h' 0 _ rfl
  have t : tagVal T (fun b => H (.inl b)) b = tagVal T (fun b => H' (.inl b)) b := by
    unfold tagVal; split
    · rename_i kid t _ _ e
      congr 2; funext i
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))
      have := hT kid t
      rw [Finset.length_toList, Finset.card_univ] at hj
      exact h' ⟨j + 2, by omega⟩ _ (by simp [outerOf, tagStr, e]; exact ⟨i, by simp [← ej], rfl⟩)
    · rfl
  have i : n ≠ 2 → ∀ p, (triOf T K b).map (·.1) = some p → η (.inr p) = η' (.inr p) := fun e p f => by
    obtain ⟨x, g, rfl⟩ := Option.map_eq_some_iff.1 f
    exact h _ (by simp [innerOf, e, g])
  have hit : n ≠ 2 → HitS T E K G s η H b = HitS T E K G s η' H' b := fun e => by
    rw [HitS, HitS, t]; exact propext (hit_congr K G (i e))
  unfold valS
  rw [a]
  by_cases e₀ : n = 0
  · rw [if_pos e₀, if_pos e₀, hit (by omega)]
    split_ifs with c; swap; · rfl
    obtain ⟨p, v, e, c, -⟩ := c
    refine congrArg _ (redo_congr T fun q r f => ?_)
    have z := h' 1 (.inr p) (by simp [outerOf, triOf, e, c])
    rw [f, Option.bind_some] at e
    cases q <;> try rfl
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [Keys.over, hi, Option.bind_some, z]
  by_cases e₁ : n = 1; swap; · simp only [if_neg e₀, if_neg e₁]
  rw [if_neg e₀, if_neg e₀, if_pos e₁, if_pos e₁, hit (by omega)]
  split_ifs; · rfl
  congr 1
  cases f : (carve T.β E).src b with
  | some t =>
    have : triOf T K b = none := by
      cases g : hashOf T b; · simp [triOf, g]
      rw [src_none T E g] at f; cases f
    exact congrArg ((carve T.β E).put b · _) (h (.inl t) (by simp [innerOf, this, f]))
  | none =>
    refine redo_congr T fun q r g => ?_
    cases q <;> try rfl
    rename_i kid t x
    cases hi : K.idx kid with
    | none => simp [Keys.join, hi]
    | some j => simpa [Keys.join, hi] using i (by omega) (j, t, x) (by simp [triOf, g, Keys.tri, hi])

theorem dom_of (n b) (hb : b ∈ M.D) : (∀ t, innerOf T E K n b = some t → t ∈ inD T u E M) ∧
    ∀ j c, outerOf T K s b j = some c → c ∈ outD T u M := by
  refine ⟨fun t h => ?_, fun j c h => ?_⟩
  · rcases t with t | p; swap; · simp
    refine Finset.inl_mem_disjSum.2 ((Carve.dom_dom _ M t).2 ⟨b, hb, ?_⟩)
    simp only [innerOf, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · split_ifs at h; simp at h
    · simpa using h
  · rcases c with c | p; swap; · simp [outD]
    simp only [outerOf] at h
    simp only [outD, Finset.inl_mem_disjSum, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    split_ifs at h
    · cases h; exact .inl hb
    · simp [Option.bind_eq_some_iff] at h
    · exact .inr ⟨b, hb, j.1 - 2, by omega, by simpa using h⟩

end Sylvanite.Final.QPrf.TS
