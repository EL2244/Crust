import GyreHelped.Engine.Proof.Carry.Key.Rest
import GyreHelped.Engine.Proof.Key.Moves
import GyreHelped.Engine.Proof.Correct
/-! # A sealed list that an honest helper accepts

A helper accepts a sealed list after its view `V` only on every honest helper's entry on `V`, and only if each column fits degree
`h`. So each column is the polynomial of degree at most `h` through the honest helpers' points at `V` (`sealed_true`): the same at
every helper that accepts (`sealed_unique`), with the value at 0 that the points of `J (h + 1)` give (`sealed_atZero`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
  {π : State p L} {r : Run p}

/-- A helper at a sealed list: the plan with no values is at one too, with as many values at the same degrees. -/
theorem keyAt_sealed_skel {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j) {V : List (Input 1)} {v : List (Fq × ℕ)} {k}
    (h : x.keyAt expandA sl ω V = .sealed v k) :
    ∃ k₀, (keySkel expandA sl p).run V = .sealed (v.map (Prod.map (0 : Fq →ₗ[Fq] PUnit) id)) k₀ := by
  rw [← keyAt_skel expandA sl ω hx V, h]
  exact ⟨_, rfl⟩
/-- Each value of a sealed list opens at degree `h`. -/
theorem keyAt_sealed_degree {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j) {V : List (Input 1)} {v : List (Fq × ℕ)} {k}
    (h : x.keyAt expandA sl ω V = .sealed v k) : ∀ y ∈ v, y.2 = p.h := by
  obtain ⟨k₀, e⟩ := keyAt_sealed_skel hx h
  exact fun y hy => (keySkel_sealed expandA sl e).1 _ (List.mem_map_of_mem hy)
/-- Two helpers at a sealed list after one view have as many values. -/
theorem keyAt_sealed_length {x y : Proc p 1} {a b : Fin p.M} (hx : x.party = .inl a) (hy : y.party = .inl b)
    {V : List (Input 1)} {v v' : List (Fq × ℕ)} {k k'} (h : x.keyAt expandA sl ω V = .sealed v k)
    (h' : y.keyAt expandA sl ω V = .sealed v' k') : v.length = v'.length := by
  obtain ⟨k₀, e⟩ := keyAt_sealed_skel hx h
  obtain ⟨k₁, e'⟩ := keyAt_sealed_skel hy h'
  have := congrArg List.length (Plan.sealed.inj (e.symm.trans e')).1
  simpa using this

/-- **A sealed list that an honest helper accepts** after the view `V`: every honest helper stood at a sealed list at `V`, a prefix
of its view, with values `w a`; and each column has degree at most `h` and takes each honest helper's value at its point. -/
theorem sealed_true (hp : p.Ok) (hr : Reached H expandA sl ω π) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : π.keyProc (.inl b) r = some y) {V : List (Input 1)} {ps : List Fq[X]} (hV : V ++ [.sealed ps] <+: y.view) :
    ∃ w : Fin p.M → List (Fq × ℕ), (∀ a, a ∉ p.Ch → ∃ z k, π.keyProc (.inl a) r = some z ∧ V <+: z.view ∧
        z.keyAt expandA sl ω V = .sealed (w a) k ∧ (w a).length = ps.length) ∧
      ∀ i < ps.length, (ps.getD i 0).natDegree ≤ p.h ∧
        ∀ a, a ∉ p.Ch → (ps.getD i 0).eval (helperPt a) = ((w a).getD i (0, 0)).1 := by
  have basic := hr.basic
  obtain ⟨v, k, Ls, hv, hO, rfl, hall⟩ := basic.keySealed r b y V _ hy hV
  have hy' := (keyProc_mem hy).2.1
  have each : ∀ a, a ∉ p.Ch → ∃ z w k, π.keyProc (.inl a) r = some z ∧ V <+: z.view ∧
      z.keyAt expandA sl ω V = .sealed w k ∧ Ls a = w.map (·.1) := by
    intro a ha
    by_cases hab : a = b
    · subst hab
      exact ⟨y, v, k, hy, (List.prefix_append _ _).trans hV, hv, hO.2.1⟩
    · obtain ⟨z, hz, hVz, w, k', e, hw⟩ := (basic.said _ _ (hall a ha hab)).2
      exact ⟨z, w, k', hz, hVz, e, hw⟩
  have hlen : (polysOf p.M v.length Ls).length = v.length := by simp [polysOf]
  haveI : Nonempty (Proc p 1) := ⟨y⟩
  haveI : Nonempty (List Fq[X] → Plan 1 Fq (KeyOut p L sl)) := ⟨k⟩
  choose! z w k' hz hVz e hw using each
  refine ⟨w, fun a ha => ⟨z a, k' a, hz a ha, hVz a ha, e a ha, ?_⟩, fun i hi => ⟨?_, fun a ha => ?_⟩⟩
  · rw [hlen]
    exact keyAt_sealed_length (keyProc_mem (hz a ha)).2.1 hy' (e a ha) hv
  · rw [hlen] at hi
    have hd : (v.getD i (0, 0)).2 = p.h := by
      rw [List.getD_eq_getElem _ _ hi]
      exact keyAt_sealed_degree hy' hv _ (List.getElem_mem hi)
    have hfit := hO.2.2 i hi
    rw [hd] at hfit
    have hM : p.h < p.M := lt_of_lt_of_le hp.h_lt_honest (by simpa using card_le_univ p.honest)
    unfold polysOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    exact throughPts_natDegree_le hp.helperPt_injective hM hfit
  · rw [hlen] at hi
    rw [polysOf_eval hp.helperPt_injective Ls hi a, hw a ha]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (w a)[i]? <;> rfl

/-- **Helpers that accept a sealed list after one view accept the same polynomials.** -/
theorem sealed_unique (hp : p.Ok) (hr : Reached H expandA sl ω π) {b b' : Fin p.M} {y y' : Proc p 1} (hb : b ∉ p.Ch)
    (hb' : b' ∉ p.Ch) (hy : π.keyProc (.inl b) r = some y) (hy' : π.keyProc (.inl b') r = some y') {V : List (Input 1)}
    {ps ps' : List Fq[X]} (hV : V ++ [.sealed ps] <+: y.view) (hV' : V ++ [.sealed ps'] <+: y'.view) : ps = ps' := by
  obtain ⟨w, h1, h2⟩ := sealed_true hp hr hb hy hV
  obtain ⟨w', h1', h2'⟩ := sealed_true hp hr hb' hy' hV'
  have hw : ∀ a, a ∉ p.Ch → w a = w' a := fun a ha => by
    obtain ⟨z, k, hz, -, e, -⟩ := h1 a ha
    obtain ⟨z', k', hz', -, e', -⟩ := h1' a ha
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact (Plan.sealed.inj (e.symm.trans e')).1
  have hl : ps.length = ps'.length := by
    obtain ⟨-, -, -, -, -, l⟩ := h1 b hb
    obtain ⟨-, -, -, -, -, l'⟩ := h1' b hb
    rw [← l, ← l', hw b hb]
  refine List.ext_getElem hl fun i hi hi' => ?_
  rw [← List.getD_eq_getElem ps 0 hi, ← List.getD_eq_getElem ps' 0 hi']
  refine eq_of_honest hp ((h2 i hi).1.trans_lt hp.h_lt_honest) ((h2' i hi').1.trans_lt hp.h_lt_honest) fun a ha => ?_
  rw [(h2 i hi).2 a ha, (h2' i hi').2 a ha, hw a ha]

/-- **The value at 0 of a sealed list's column** that an honest helper accepts after `V` is the value at 0 through `J (h + 1)` of
the points `v a` that the honest helpers' sealed lists hold at `V`. -/
theorem sealed_atZero (hp : p.Ok) (hr : Reached H expandA sl ω π) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : π.keyProc (.inl b) r = some y) {V : List (Input 1)} {ps : List Fq[X]} (hV : V ++ [.sealed ps] <+: y.view)
    (v : Fin p.M → ℕ → Fq) (hv : ∀ a z w k, a ∉ p.Ch → π.keyProc (.inl a) r = some z → V <+: z.view →
      z.keyAt expandA sl ω V = .sealed w k → ∀ i < w.length, (w.getD i (0, 0)).1 = v a i)
    {i : ℕ} (hi : i < ps.length) : (ps.getD i 0).eval 0 = through (p.J (p.h + 1)) 0 fun a => v a i := by
  obtain ⟨w, h1, h2⟩ := sealed_true hp hr hb hy hV
  have hdeg : (ps.getD i 0).degree < #(p.J (p.h + 1)) := by
    rw [Key.card_Jh p hp]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le (h2 i hi).1)
  have hM : p.M ≤ q := by have := hp.1.2.2.2; unfold q; omega
  refine (sum_helperWeight_of_fit hM hdeg (v := fun a => v a i) (fun a ha => ?_) 0).symm
  obtain ⟨z, k, hz, hVz, e, hl⟩ := h1 a (mem_J_honest ha)
  rw [(h2 i hi).2 a (mem_J_honest ha), hv a z _ k (mem_J_honest ha) hz hVz e i (hl ▸ hi)]

/-- The same for the values at 0 of a sealed list of `n` columns, as key generation reads them (`Key.atZero`). -/
theorem sealed_atZero_fin (hp : p.Ok) (hr : Reached H expandA sl ω π) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : π.keyProc (.inl b) r = some y) {V : List (Input 1)} {ps : List Fq[X]} (hV : V ++ [.sealed ps] <+: y.view) {n : ℕ}
    (v : Fin p.M → Fin n → Fq) (hv : ∀ a z w k, a ∉ p.Ch → π.keyProc (.inl a) r = some z → V <+: z.view →
      z.keyAt expandA sl ω V = .sealed w k → w.map (·.1) = List.ofFn (v a)) :
    Key.atZero n ps = fun i => through (p.J (p.h + 1)) 0 fun a => v a i := by
  obtain ⟨w, h1, -⟩ := sealed_true hp hr hb hy hV
  obtain ⟨z, k, hz, hVz, e, hl⟩ := h1 b hb
  have hn : ps.length = n := by rw [← hl, ← List.length_map (·.1), hv b z _ k hb hz hVz e, List.length_ofFn]
  funext i
  have := sealed_atZero hp hr hb hy hV (fun a j => if h : j < n then v a ⟨j, h⟩ else 0) (fun a z w k ha hz hVz e j hj => by
    have ew := hv a z w k ha hz hVz e
    have hjn : j < n := by rw [← List.length_ofFn (f := v a), ← ew, List.length_map]; exact hj
    have := congrArg (fun l => l[j]?) ew
    simp only [List.getElem?_map, List.getElem?_ofFn, hjn, dite_true] at this
    rw [dif_pos hjn, List.getD_eq_getElem _ _ hj]
    rw [List.getElem?_eq_getElem hj] at this
    simpa using this) (i := i) (by rw [hn]; exact i.2)
  simpa only [Key.atZero, i.2, dite_true] using this
end GyreHelped.Engine
