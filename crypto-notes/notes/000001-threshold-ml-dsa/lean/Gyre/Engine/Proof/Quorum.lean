import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Proof.GuardRun
/-! # Quorums and true openings -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- The program with no values of a batch with the dealers `D`. -/
def bare (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (sid : Sid p) (D : Finset (Party p)) : Plan PUnit :=
  programIn Γ H E (size sid D) 0 0 sid.1
theorem pre_bare (sid : Sid p) (D) : Pre (bare Γ H E sid D) false := pre_programIn ..
theorem skeleton_dealt (sid : Sid p) (D h) (V : View p) : skeleton Γ H E sid (.dealt D h :: V) = (bare Γ H E sid D).run V := rfl
theorem skeleton_bare (hN : Natural) (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) : skeleton Γ H E sid V =
    ((sharing Γ H E ω sid V).1.map fun _ => PUnit.unit, (sharing Γ H E ω sid V).2) := by
  cases V with
  | nil => rfl
  | cons e V =>
    cases e <;> try rfl
    rename_i D h
    obtain ⟨h₁, -, -⟩ := hN p Γ G H E (size sid D) sid.1
    have := h₁ Fq[X] PUnit (default : Fq[X] →ₐ[Fq] PUnit) (sid.1.keyPoly Γ H E ω) (tapePoly ω sid.2 D h)
    simp only [skeleton, sharing]
    rw [← Plan.run_map]
    exact congrArg (·.run V) this
theorem clear_eq (hN : Natural) (G : Γ.Good) (ω : Coins p) (sid : Sid p) (D h) (V : View p) :
    (clear Γ H E ω sid D h fun i => (sid.1.keyPoly Γ H E ω i).eval 0).run V =
    ((sharing Γ H E ω sid (.dealt D h :: V)).1.map (eval 0), (sharing Γ H E ω sid (.dealt D h :: V)).2) := by
  obtain ⟨h₁, -, -⟩ := hN p Γ G H E (size sid D) sid.1
  have := h₁ Fq[X] Fq (aeval 0) (sid.1.keyPoly Γ H E ω) (tapePoly ω sid.2 D h)
  rw [coe_aeval_eq_eval] at this
  simp only [sharing]
  rw [← Plan.run_map]
  exact congrArg (·.run V) this
theorem kind_eq (hN : Natural) (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) :
    (skeleton Γ H E sid V).1.front.1 = (sharing Γ H E ω sid V).1.front.1 := by
  rw [skeleton_bare hN G ω, Plan.front_map]
theorem ne_nil_of_kind {sid : Sid p} {V : View p} (h : (skeleton Γ H E sid V).1.front.1 ≠ 8) : ∃ D h W, V = .dealt D h :: W := by
  cases V with
  | nil => exact (h rfl).elim
  | cons e V => cases e <;> first | exact (h rfl).elim | exact ⟨_, _, _, rfl⟩
theorem head_of_prefix {V W : View p} (h : V <+: W) (h₀ : V ≠ []) : V.head? = W.head? := by
  obtain ⟨U, rfl⟩ := h
  cases V <;> simp_all

theorem Basic.listed (B : Basic Γ H E ω s) {sid j x} (hx : s.member sid j = some x) :
    #{i | (sid.2 i).isSome} ≤ p.T + p.f ∧ j ∉ p.C := by
  obtain ⟨n, -, hn, hj, -, hM⟩ := member_spec hx
  exact ⟨((B.honest n x hn).2.2.2 _ hM).2.2.2.1, hj ▸ (B.honest n x hn).1⟩

/-- Two quorums of one batch share an honest member. -/
theorem quorum (hp : p.Ok) {sid : Sid p} (hM : #{i | (sid.2 i).isSome} ≤ p.T + p.f) {y y' : Statement p}
    (h : p.T ≤ s.count sid y) (h' : p.T ≤ s.count sid y') : ∃ a, (a, sid, y) ∈ s.said ∧ (a, sid, y') ∈ s.said := by
  by_contra hc
  push Not at hc
  set A : Finset (Party p) := {j | s.valid sid y j}
  set A' : Finset (Party p) := {j | s.valid sid y' j}
  have hu : A ∪ A' ⊆ (univ.filter fun i => (sid.2 i).isSome) := fun a ha => by
    rcases mem_union.1 ha with ha | ha <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩
  have hi : A ∩ A' ⊆ p.C := fun a ha => by
    have h₁ := (mem_filter.1 (mem_inter.1 ha).1).2.2
    have h₂ := (mem_filter.1 (mem_inter.1 ha).2).2.2
    by_contra hC
    exact hc a (h₁.resolve_left hC) (h₂.resolve_left hC)
  have := card_union_add_card_inter A A'
  have := card_le_card hu
  have := card_le_card hi
  have := hp.2.1
  have := hp.2.2.2
  have e₁ : s.count sid y = #A := rfl
  have e₂ : s.count sid y' = #A' := rfl
  omega

section
variable (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include hN G hp B hL
theorem Basic.shares {j sid V v} (h : (j, sid, .shares V v) ∈ s.said) :
    v = (sharing Γ H E ω sid V).1.front.2.1.map (eval (point j)) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := by
  obtain ⟨x, hx, hV, hk, hv⟩ := B.said j sid _ h
  have h₀ : V ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
  obtain ⟨e₁, low⟩ := B.onPoly hN G hp hL hx h₀ (head_of_prefix hV h₀)
  refine ⟨by rw [hv, e₁, Plan.front_map], ?_⟩
  rw [kind_eq hN G ω] at hk
  generalize (sharing Γ H E ω sid V).1 = c at hk low
  cases c <;> simp [Plan.front] at hk <;> exact low.1

/-- A robust opening gives the true values. -/
theorem Basic.shown_true {sid j x V o} (hx : s.member sid j = some x) (h : V ++ [.shown o] <+: x.view) :
    o = (sharing Γ H E ω sid V).1.front.2.1.map (eval 0) := by
  obtain ⟨P, rfl, hc⟩ := B.shown sid j x V _ hx h
  set J : Finset (Party p) := {i | s.valid sid (.shares V (P.map (·.at i))) i}
  have hJ : p.f + 1 ≤ #(J \ p.C) := by
    have := le_card_sdiff p.C J
    have := hp.2.2.2
    omega
  have each : ∀ i ∈ J \ p.C, P.map (·.at i) = (sharing Γ H E ω sid V).1.front.2.1.map (eval (point i)) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := fun i hi =>
    B.shares hN G hp hL ((mem_filter.1 (mem_sdiff.1 hi).1).2.2.resolve_left (mem_sdiff.1 hi).2)
  obtain ⟨i₀, hi₀⟩ : (J \ p.C).Nonempty := card_pos.1 (by omega)
  generalize (sharing Γ H E ω sid V).1.front.2.1 = Q at each
  have hl : P.length = Q.length := by simpa using congrArg List.length (each i₀ hi₀).1
  refine List.ext_getElem (by simpa using hl) fun n h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  have hz : P[n].poly - Q[n] = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((J \ p.C).image point) (fun y hy => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      have := congrArg (·[n]?) (each i hi).1
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.map_some,
        Option.some.injEq] at this
      rw [eval_sub, Poly.eval_poly, this, sub_self]
    · rw [card_image_of_injective _ (point_injective hp.1)]
      have := (natDegree_sub_le P[n].poly Q[n]).trans
        (max_le (Poly.natDegree_poly _) ((each i₀ hi₀).2 _ (List.getElem_mem h₂)))
      omega
  simp only [List.getElem_map]
  rw [← sub_eq_zero.1 hz, Poly.eval_zero_poly]
end
end Gyre.Engine
