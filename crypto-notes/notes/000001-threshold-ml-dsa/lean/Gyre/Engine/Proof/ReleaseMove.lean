import Gyre.Engine.Proof.ReleaseHook
import Gyre.Engine.Proof.Apart
import Gyre.Engine.Proof.Padded
/-! # Released shares under two sets of coins -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' : State p}

/-- The polynomials of the values at the node after V. -/
abbrev polys (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (sid : Sid p) (V : View p) : List Fq[X] :=
  (sharing Γ H E ω sid V).1.front.2.1
theorem Plan.Low.front {f : ℕ} {c : Plan Fq[X]} (h : c.Low f) (hk : c.front.1 = 3 ∨ c.front.1 = 4) :
    ∀ y ∈ c.front.2.1, y.natDegree ≤ f := by
  cases c <;> simp [Plan.front] at hk ⊢ <;> exact h.1
theorem polys_padded (G : Γ.Good) {c : Party p} (hc : ∀ m t, (ω₁.of m t).at c = (ω₂.of m t).at c) (sid : Sid p) (V : View p) :
    (polys Γ H E ω₁ sid V).map (eval (point c)) = (polys Γ H E ω₂ sid V).map (eval (point c)) := by
  have := congrArg (fun c : Plan Fq => c.front.2.1) (sharing_padded (H := H) (E := E) natural G hc sid V)
  simpa only [Plan.front_map] using this
theorem polys_length (G : Γ.Good) (ω₁ ω₂ : Coins p) (sid : Sid p) (V : View p) :
    (polys Γ H E ω₁ sid V).length = (polys Γ H E ω₂ sid V).length := by
  have h1 := congrArg (fun c : Plan PUnit × Bool => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) natural G ω₁ sid V)
  have h2 := congrArg (fun c : Plan PUnit × Bool => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) natural G ω₂ sid V)
  simp only [Plan.front_map, List.length_map] at h1 h2
  exact h1.symm.trans h2
theorem evals_move (hp : p.Ok) {P P' : List Fq[X]} (hl : P.length = P'.length) (h : ∀ y ∈ P, y.natDegree ≤ p.f)
    (h' : ∀ y ∈ P', y.natDegree ≤ p.f) (hc : ∀ c ∈ p.padded, P.map (eval (point c)) = P'.map (eval (point c))) (j : Party p)
    (i : ℕ) (hi : i < P.length) : P[i].eval (point j) = (P'[i]'(hl ▸ hi)).eval (point j) +
      (∏ c ∈ p.padded, (1 - point j * (point c)⁻¹)) * (P[i].eval 0 - (P'[i]'(hl ▸ hi)).eval 0) := by
  refine eval_of_padded hp (h _ (List.getElem_mem _)) (h' _ (List.getElem_mem _)) (fun c hc' => ?_) j
  have := congrArg (·[i]?) (hc c hc')
  simpa [hi, hl ▸ hi] using this
theorem evals_eq (hp : p.Ok) {P P' : List Fq[X]} (h : ∀ y ∈ P, y.natDegree ≤ p.f)
    (h' : ∀ y ∈ P', y.natDegree ≤ p.f) (hc : ∀ c ∈ p.padded, P.map (eval (point c)) = P'.map (eval (point c)))
    (h0 : P.map (eval 0) = P'.map (eval 0)) (j : Party p) : P.map (eval (point j)) = P'.map (eval (point j)) := by
  have hl : P.length = P'.length := by simpa using congrArg List.length h0
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  have hi : i < P.length := by simpa using h1
  have := congrArg (·[i]?) h0
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some,
    Option.some.injEq] at this
  simp only [List.getElem_map]
  rw [evals_move hp hl h h' hc j i hi, this]; simp
theorem sharesAt_eq (ω : Coins p) (s : State p) (sid V j)
    (hk : (node Γ H E ω s sid j V).1.front.1 = 3 ∨ (node Γ H E ω s sid j V).1.front.1 = 4) :
    sharesAt Γ H E ω s sid V j = (node Γ H E ω s sid j V).1.front.2.1 := by
  unfold sharesAt
  generalize (node Γ H E ω s sid j V).1 = c at hk
  cases c <;> simp [Plan.front] at hk ⊢

variable (G : Γ.Good) (hp : p.Ok) (hR : Reached Γ H E ω₁ s) (hL : ¬ Lucky Γ H E ω₁ s)
  (hs' : s' = { s with disk := s.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
include G hp hR hL hs'
/-- The shares of a member in the middle game, and the degrees. -/
theorem mid_front {sid j x} (hx : s.member sid j = some x) {V : View p} (hV : V.head? = x.view.head?)
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) :
    (node Γ H E ω₂ s' sid j V).1.front.2.1 = (polys Γ H E ω₂ sid V).map (eval (point j)) ∧
      ∀ y ∈ polys Γ H E ω₂ sid V, y.natDegree ≤ p.f := by
  obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by omega)
  obtain ⟨h1, h2⟩ := midOnPoly natural reaches G hp ω₂ hR hL hs' hx (V := V) (by simp [e]) hV
  rw [kind_eq natural G ω₂] at hk
  exact ⟨by rw [h1, Plan.front_map], h2.front hk⟩
omit G hR hL hs' in
theorem move_core {P P' : List Fq[X]} (hl : P.length = P'.length) (h : ∀ y ∈ P, y.natDegree ≤ p.f)
    (h' : ∀ y ∈ P', y.natDegree ≤ p.f) (hc : ∀ c ∈ p.padded, P.map (eval (point c)) = P'.map (eval (point c))) (j : Party p)
    (J : Finset (Party p)) (card : p.f < #J) (sh : Party p → List Fq) (hj : sh j = P'.map (eval (point j)))
    (hJ : ∀ a ∈ J, sh a = P'.map (eval (point a))) :
    ((sh j).mapIdx fun i x => x + (∏ c ∈ p.padded, (1 - point j * (point c)⁻¹)) *
      ((P.map (eval 0)).getD i 0 - ∑ a ∈ J, weight J a * (sh a).getD i 0)) = P.map (eval (point j)) := by
  rw [hj]
  apply List.ext_getElem (by simpa using hl.symm)
  intro i h1 h2
  have hi : i < P.length := by simpa using h2
  have hi2 : i < P'.length := hl ▸ hi
  have hsum : ∑ a ∈ J, weight J a * (sh a).getD i 0 = P'[i].eval 0 := by
    rw [← sum_weight_eval hp.1 J ((h' _ (List.getElem_mem hi2)).trans_lt card)]
    exact sum_congr rfl fun a ha => by rw [hJ a ha]; simp [hi2]
  simp only [List.getElem_mapIdx, List.getElem_map, hsum]
  rw [evals_move hp hl h h' hc j i hi]
  simp [hi]
/-- The honest members that accepted the same dealings. -/
def fellows (s : State p) (sid : Sid p) (V : View p) : Finset (Party p) :=
  {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
omit G hp hR hL hs' in
theorem fellows_member (B : Basic Γ H E ω₁ s) {sid j x} (hx : s.member sid j = some x) (V : View p) :
    ∀ a ∈ fellows s sid V, ∃ y, s.member sid a = some y ∧ V.head? = y.view.head? := by
  intro a ha
  obtain ⟨haC, n, hn, y, hy, hm, hh⟩ := (mem_filter.1 ha).2
  obtain ⟨n₀, -, hx₀, -, ht, hM⟩ := member_spec hx
  obtain ⟨y', hy', e1, e2⟩ := ((B.honest n₀ x hx₀).2.2.2 _ hM).2.2.2.2 a haC n hn
  have : y' = y := Option.some.inj ((Option.mem_def.1 hy').symm.trans hy)
  subst this
  exact ⟨y', member_iff.2 ⟨n, hn, hy, e1, e2.trans ht, hm⟩, hh.symm⟩
omit G hR hL hs' in
theorem fellows_card (B : Basic Γ H E ω₁ s) {sid j x} (hx : s.member sid j = some x)
    (hl : (skeleton Γ H E sid x.view).2 = true) : p.f < #(fellows s sid x.view) := by
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  obtain ⟨D, h, U, o, e, -⟩ := a.shape
  obtain ⟨P, -, hP⟩ := B.shown sid j x (.dealt D h :: U) o hx (by rw [e] at hLV; simpa using hLV)
  have sub : ({i | s.valid sid (.shares (.dealt D h :: U) (P.map (·.at i))) i} : Finset (Party p)) ⊆
      p.C ∪ fellows s sid x.view := by
    intro i hi
    by_cases hC : i ∈ p.C
    · exact mem_union_left _ hC
    obtain ⟨-, hi | hi⟩ := (mem_filter.1 hi).2
    · exact absurd hi hC
    obtain ⟨y, hy, hyV, -⟩ := B.said _ _ _ hi
    obtain ⟨n, hn, hy', -, -, hm⟩ := member_spec hy
    refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, hC, n, hn, y, hy', hm, ?_⟩)
    rw [← head_of_prefix hyV (by simp), ← head_of_prefix hLV (by simp [e]), e]; rfl
  have := (card_le_card sub).trans (card_union_le _ _)
  have := hp.2.2.2
  omega
/-- The moved shares are the points of the real sharing. -/
theorem moved_eq (hc : ∀ m t, ∀ c ∈ p.padded, (ω₁.of m t).at c = (ω₂.of m t).at c) {sid j x} (hx : s.member sid j = some x)
    (hl : (skeleton Γ H E sid x.view).2 = true)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4) :
    moved Γ H E ω₂ s' sid x.view j ((polys Γ H E ω₁ sid x.view).map (eval 0)) =
      (polys Γ H E ω₁ sid x.view).map (eval (point j)) := by
  have B := (reaches p Γ G H E ω₁ hp).2 s hR
  have K := skel_of_natural (p := p) (H := H) (E := E) natural G
  have hne : x.view ≠ [] := by
    obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := x.view) (by omega); simp [e]
  have d1 : ∀ y ∈ polys Γ H E ω₁ sid x.view, y.natDegree ≤ p.f :=
    (B.onPoly natural G hp hL hx hne rfl).2.front (by rw [← kind_eq natural G ω₁]; exact hk)
  have at' : ∀ a y, s.member sid a = some y → x.view.head? = y.view.head? →
      sharesAt Γ H E ω₂ s' sid x.view a = (polys Γ H E ω₂ sid x.view).map (eval (point a)) := fun a y hy hh => by
    rw [sharesAt_eq _ _ _ _ _ (by rw [← K.kind]; exact hk), (mid_front G hp hR hL hs' hy hh hk).1]
  have hf : fellows s' sid x.view = fellows s sid x.view := by rw [hs']; rfl
  refine move_core hp (polys_length G ω₁ ω₂ sid x.view) d1 (mid_front G hp hR hL hs' hx rfl hk).2
    (fun c hc' => polys_padded G (fun m t => hc m t c hc') sid x.view) j (fellows s' sid x.view)
    (hf ▸ fellows_card hp B hx hl) (sharesAt Γ H E ω₂ s' sid x.view) (at' j x hx rfl) fun a ha => ?_
  obtain ⟨y, hy, hh⟩ := fellows_member B hx _ a (hf ▸ ha)
  exact at' a y hy hh
end Gyre.Engine
