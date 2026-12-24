import Gyre.Reshare.Proof.Line
/-! # Quorums and true openings -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- Two quorums of one batch share an honest member. -/
theorem quorum {sid : Sid p} (ok : sid.1.Ok) (fit : sid.1.Fit) (hS : ∀ i, (sid.2 i).isSome → i ∈ sid.1.com.members)
    (hM : #{i | (sid.2 i).isSome} ≤ sid.1.com.T + sid.1.com.f) {y y' : Statement p}
    (h : sid.1.com.T ≤ s.count sid y) (h' : sid.1.com.T ≤ s.count sid y') : ∃ a, (a, sid, y) ∈ s.said ∧ (a, sid, y') ∈ s.said := by
  by_contra hc
  push Not at hc
  set A : Finset (Party p) := {j | s.valid sid y j}
  set A' : Finset (Party p) := {j | s.valid sid y' j}
  have hu : A ∪ A' ⊆ (univ.filter fun i => (sid.2 i).isSome) := fun a ha => by
    rcases mem_union.1 ha with ha | ha <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩
  have hi : A ∩ A' ⊆ p.C ∩ sid.1.com.members := fun a ha => by
    refine mem_inter.2 ⟨?_, hS a (mem_filter.1 (mem_inter.1 ha).1).2.1⟩
    have h₁ := (mem_filter.1 (mem_inter.1 ha).1).2.2
    have h₂ := (mem_filter.1 (mem_inter.1 ha).2).2.2
    by_contra hC
    exact hc a (h₁.resolve_left hC) (h₂.resolve_left hC)
  have := card_union_add_card_inter A A'
  have := card_le_card hu
  have := card_le_card hi
  have := ok.1.2.1
  have : #(p.C ∩ sid.1.com.members) ≤ sid.1.com.f := fit.com
  have e₁ : s.count sid y = #A := rfl
  have e₂ : s.count sid y' = #A' := rfl
  omega

section
variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
include G B hL
theorem Basic.shares {j} {sid : Sid p} {V v} (fit : sid.1.Fit) (h : (j, sid, .shares V v) ∈ s.said) :
    (if sid.1.kind matches .reshare .. then v = [] else v = (sharing Γ H E ω sid V).1.front.2.1.map (eval (sid.1.com.point j))) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ sid.1.com.f := by
  obtain ⟨x, hx, hV, hk, hv⟩ := B.said j sid _ h
  have h₀ : V ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
  obtain ⟨e₁, low⟩ := B.onPoly G hL fit hx h₀ (head_of_prefix hV h₀)
  refine ⟨by rwa [e₁, Plan.front_map] at hv, ?_⟩
  rw [kind_eq G ω] at hk
  generalize (sharing Γ H E ω sid V).1 = c at hk low
  cases c <;> simp [Plan.front] at hk <;> exact low.1

omit G hL in
theorem Basic.not_reshare {sid : Sid p} {j x V o} (hx : s.member sid j = some x) (h : V ++ [.shown o] <+: x.view) :
    ¬ (sid.1.kind matches .reshare ..) = true := by
  obtain ⟨D, hd, W, e, -⟩ := B.tested sid j x hx (by rintro e; rw [e] at h; simp at h)
  have h₀ : V ≠ [] := by rintro rfl; rw [e] at h; simp at h
  have hk := B.fits sid j x V _ hx h₀ h
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind with
  | reshare old new =>
    obtain ⟨D', hd', W', rfl⟩ := ne_nil_of_kind (V := V) (by rw [hk]; simp [Event.kind])
    obtain ⟨rfl, hn⟩ := reshare_tell (show _ ∈ ({3, 4} : Set ℕ) from .inl hk)
    have e : skeleton Γ H E (⟨.reshare old new, r⟩, M) [.dealt D' hd', .echoed, .echoed] = _ := tell_run 0 0 old hn
    rw [e] at hk; cases hk
  | _ => simp
/-- A robust opening gives the true values. -/
theorem Basic.shown_true {sid : Sid p} (fit : sid.1.Fit) {j x V o} (hx : s.member sid j = some x) (h : V ++ [.shown o] <+: x.view) :
    o = (sharing Γ H E ω sid V).1.front.2.1.map (eval 0) := by
  have nr := B.not_reshare hx h
  obtain ⟨P, rfl, hcut, hc⟩ := B.shown sid j x V _ hx h
  obtain ⟨ok, hS, -⟩ := B.listed hx
  set J : Finset (Party p) := {i | s.valid sid (.shares V (P.map (sid.1.com.at · i))) i}
  have hJm : J ⊆ sid.1.com.members := fun i hi => hS i (mem_filter.1 hi).2.1
  have hJ := honest_many fit.com (J := J) (fun i hi _ => hJm hi) hc
  have each : ∀ i ∈ J \ p.C, P.map (sid.1.com.at · i) = (sharing Γ H E ω sid V).1.front.2.1.map (eval (sid.1.com.point i)) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ sid.1.com.f := fun i hi => by
    have := B.shares G hL fit ((mem_filter.1 (mem_sdiff.1 hi).1).2.2.resolve_left (mem_sdiff.1 hi).2)
    rwa [if_neg nr] at this
  obtain ⟨i₀, hi₀⟩ : (J \ p.C).Nonempty := card_pos.1 (by omega)
  generalize (sharing Γ H E ω sid V).1.front.2.1 = Q at each
  have hl : P.length = Q.length := by simpa using congrArg List.length (each i₀ hi₀).1
  refine List.ext_getElem (by simpa using hl) fun n h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  have hz : P[n].poly = Q[n] := poly_ext ok.1 (sdiff_subset.trans hJm) hJ (n_degree (hcut _ (List.getElem_mem h₁)))
    ((each i₀ hi₀).2 _ (List.getElem_mem h₂)) fun i hi => by
      have := congrArg (·[n]?) (each i hi).1
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.map_some,
        Option.some.injEq] at this
      rw [n_eval, this]
  simp only [List.getElem_map]
  rw [← hz, Engine.Poly.eval_zero_poly]
end
end Gyre.Reshare
