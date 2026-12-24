import Gyre.Adaptive.Proof.Said
import Gyre.Engine.Proof.Locked
/-! # True values, agreement and locks, in a run in which only parties of `F` fall -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {F : Finset (Party p)} {s : State p}

theorem Basic.passed (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) {sid j x D h V} (hx : s.member sid j = some x)
    (hV : x.view = .dealt D h :: V) : Passed sid.2 D h j := by
  obtain ⟨n, -, hn, -, -, hM⟩ := member_spec hx
  obtain ⟨D', h', V', e₁, -, -, ht⟩ := B.tested sid j x hx (by simp [hV])
  rw [hV] at e₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D = D' ∧ h = h') ∧ V = V' := by simpa using e₁
  refine ⟨((B.honest n x hn).2.2 _ hM).2.2.2.1, fun i hi => ?_⟩
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  refine ⟨k, hk, ?_⟩
  rcases hc with ⟨-, v, hv, hp⟩ | hc
  · exact .inr ⟨v, hv, hp, or_iff_not_imp_right.2 fun hf hb =>
      hL ⟨x, List.mem_of_getElem? hn, _, hM, D, h, V, hV, .inl ⟨i, k, hk, v, hv, hb, hf⟩⟩⟩
  · exact .inl (by rw [hc.2]; rfl)

/-- The polynomials of a stored key have degree at most `f`, on any coins, and the key generation's program stores them. -/
theorem Basic.keyPoly_spec (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) {j name v}
    (hd : (j, name, v) ∈ s.disk) (ω' : Coins p) : (∀ i, (keyPoly Γ H E ω' name i).natDegree ≤ p.f) ∧
      (sharing Γ H E ω' (.keygen, name.members) name.view).1 = .store name.rho name.t (keyPoly Γ H E ω' name) ∧
      (ω' = ω → v = fun i => (keyPoly Γ H E ω' name i).eval (point j)) := by
  obtain ⟨-, x, hx, hv, hn⟩ := B.stored j name v hd
  have hne : x.view ≠ [] := by
    intro h; rw [← hv, h] at hn; cases hn
  obtain ⟨D, h, V, e₁, -⟩ := B.tested _ j x hx hne
  have hj := B.passed hL hx e₁
  rw [hv] at e₁
  have c₁ := node_eq H E hN G hp.ok ω s (.keygen, name.members) hj 0 (by simp) (by funext; simp [State.shareOf]) V
  have c₂ := node_eq H E hN G hp.ok ω' s (.keygen, name.members) hj 0 (by simp) (by funext; simp [State.shareOf]) V
  obtain ⟨h₁, -, -⟩ := hN p Γ G H E (size (.keygen, name.members) D) .keygen
  let φ : Fq[X] →ₐ[Fq] PUnit := default
  have sk (ω : Coins p) : (programIn (S := PUnit) Γ H E (size (.keygen, name.members) D) 0 0 (.keygen : Task p)).run V =
      (((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).1.map φ,
        ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).2) := by
    rw [← Plan.run_map, ← h₁]; rfl
  rw [e₁, c₁.1] at hn
  have e₂ := (congrArg Prod.fst (sk ω)).symm.trans (congrArg Prod.fst (sk ω'))
  simp only [keyPoly, sharing, Task.keyPoly, e₁]
  dsimp only at hn c₁ c₂ e₂
  have low := c₂.2
  generalize hc : ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).1 = c at hn e₂
  generalize hc' : ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω' name.members D h) (.keygen : Task p)).run V).1 = c'
    at low e₂
  cases c <;> simp only [Plan.map, reduceCtorEq] at hn
  cases c' <;> simp only [Plan.map, reduceCtorEq] at e₂
  injection hn with a₁ a₂ a₃
  injection e₂ with b₁ b₂ b₃
  refine ⟨low, by rw [← b₁, ← b₂, a₁, a₂], ?_⟩
  rintro rfl
  rw [hc] at hc'
  injection hc' with _ _ d₃
  rw [← a₃, d₃]; rfl

/-- For any coins `ω'` and any state whose share for the member's task is the point of the key's polynomials on `ω'`. -/
theorem Basic.onPoly' (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) (ω' : Coins p)
    (s' : State p) {sid j x} (hx : s.member sid j = some x)
    (hs : ∀ name w b v, sid.1 = .sign name w b → s.stored j name = some v →
      s'.stored j name = some fun i => (keyPoly Γ H E ω' name i).eval (point j))
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω' s' sid j V = ((sharing Γ H E ω' sid V).1.map (eval (point j)), (sharing Γ H E ω' sid V).2) ∧
    (sharing Γ H E ω' sid V).1.Low p.f := by
  have hne : x.view ≠ [] := by
    intro h; rw [h] at hV; cases V <;> simp_all
  obtain ⟨D, h, W, e₁, -⟩ := B.tested sid j x hx hne
  obtain ⟨U, rfl⟩ := head_eq e₁ h₀ hV
  obtain ⟨n, -, hn, hj, ht, -⟩ := member_spec hx
  obtain ⟨task, M⟩ := sid
  cases task with
  | keygen => exact node_eq H E hN G hp.ok ω' s' _ (B.passed hL hx e₁) 0 (by simp) (by funext; simp [State.shareOf]) U
  | sign name w b =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (B.holds x (List.mem_of_getElem? hn) name w b ht)
    rw [hj] at hv
    exact node_eq H E hN G hp.ok ω' s' _ (B.passed hL hx e₁) (keyPoly Γ H E ω' name)
      (B.keyPoly_spec hN G hp hL (stored_mem hv) ω').1 (by simp [State.shareOf, hs name w b v rfl hv]) U

theorem Basic.onPoly (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s) {sid j x}
    (hx : s.member sid j = some x) {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω s sid j V = ((sharing Γ H E ω sid V).1.map (eval (point j)), (sharing Γ H E ω sid V).2) ∧
    (sharing Γ H E ω sid V).1.Low p.f :=
  B.onPoly' hN G hp hL ω s hx (fun _ _ _ _ _ hv => by
    rw [hv, ((B.keyPoly_spec hN G hp hL (stored_mem hv) ω).2.2 rfl)]) h₀ hV

theorem Basic.listed (B : Basic Γ H E ω F s) {sid j x} (hx : s.member sid j = some x) : #{i | (sid.2 i).isSome} ≤ p.T + p.f := by
  obtain ⟨n, -, hn, hj, -, hM⟩ := member_spec hx
  exact ((B.honest n x hn).2.2 _ hM).2.2.2.1
/-- Two quorums of one batch share an honest member. -/
theorem quorum (hp : Bound F) {sid : Sid p} (hM : #{i | (sid.2 i).isSome} ≤ p.T + p.f) {y y' : Statement p}
    (h : p.T ≤ s.count sid y) (h' : p.T ≤ s.count sid y') : ∃ a, a ∉ F ∧ (a, sid, y) ∈ s.said ∧ (a, sid, y') ∈ s.said := by
  by_contra hc
  push Not at hc
  set A : Finset (Party p) := {j | s.valid sid y j}
  set A' : Finset (Party p) := {j | s.valid sid y' j}
  have hu : A ∪ A' ⊆ (univ.filter fun i => (sid.2 i).isSome) := fun a ha => by
    rcases mem_union.1 ha with ha | ha <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩
  have hi : A ∩ A' ⊆ F := fun a ha => by
    have h₁ := hp.said (mem_filter.1 (mem_inter.1 ha).1).2
    have h₂ := hp.said (mem_filter.1 (mem_inter.1 ha).2).2
    by_contra hC
    exact hc a hC h₁ h₂
  have := card_union_add_card_inter A A'
  have := card_le_card hu
  have := card_le_card hi
  have := hp.ok.2.1
  have := hp.card
  have e₁ : s.count sid y = #A := rfl
  have e₂ : s.count sid y' = #A' := rfl
  omega

section
variable (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s)
include hN G hp B hL
theorem Basic.shares {j sid V v} (h : Says Γ H E ω s j sid (.shares V v)) :
    v = (sharing Γ H E ω sid V).1.front.2.1.map (eval (point j)) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := by
  obtain ⟨x, hx, hV, hk, hv⟩ := h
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
  have hJ : p.f + 1 ≤ #(J \ F) := by
    have := le_card_sdiff F J
    have := hp.card
    omega
  have each : ∀ i ∈ J \ F, P.map (·.at i) = (sharing Γ H E ω sid V).1.front.2.1.map (eval (point i)) ∧
      ∀ y ∈ (sharing Γ H E ω sid V).1.front.2.1, y.natDegree ≤ p.f := fun i hi =>
    B.shares hN G hp hL ((B.said _ _ _ (hp.said (mem_filter.1 (mem_sdiff.1 hi).1).2)).resolve_left (mem_sdiff.1 hi).2)
  obtain ⟨i₀, hi₀⟩ : (J \ F).Nonempty := card_pos.1 (by omega)
  generalize (sharing Γ H E ω sid V).1.front.2.1 = Q at each
  have hl : P.length = Q.length := by simpa using congrArg List.length (each i₀ hi₀).1
  refine List.ext_getElem (by simpa using hl) fun n h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  have hz : P[n].poly - Q[n] = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((J \ F).image point) (fun y hy => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      have := congrArg (·[n]?) (each i hi).1
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.map_some,
        Option.some.injEq] at this
      rw [eval_sub, Poly.eval_poly, this, sub_self]
    · rw [card_image_of_injective _ (point_injective hp.ok.1)]
      have := (natDegree_sub_le P[n].poly Q[n]).trans
        (max_le (Poly.natDegree_poly _) ((each i₀ hi₀).2 _ (List.getElem_mem h₂)))
      omega
  simp only [List.getElem_map]
  rw [← sub_eq_zero.1 hz, Poly.eval_zero_poly]
end
/-- Two echoes that passed, at any members, lie on the transcript of one honest member. -/
theorem Basic.echoes (hp : Bound F) (B : Basic Γ H E ω F s) {sid j j' x x' U U'} (hx : s.member sid j = some x)
    (hx' : s.member sid j' = some x') (h : U ++ [.echoed] <+: x.view) (h' : U' ++ [.echoed] <+: x'.view) :
    ∃ X : View p, U <+: X ∧ U' <+: X := by
  obtain ⟨a, hF, ha, ha'⟩ := quorum hp (B.listed hx) (B.echoed sid j x U hx h) (B.echoed sid j' x' U' hx' h')
  obtain ⟨y, hy, h₁, -⟩ := (B.said a sid _ ha).resolve_left hF
  obtain ⟨y', hy', h₂, -⟩ := (B.said a sid _ ha').resolve_left hF
  rw [hy] at hy'
  cases hy'
  exact ⟨y.view, h₁, h₂⟩

section
variable (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s)
include hN G hp B hL
/-- At an echo, a show or a tell, two members take the same event. -/
theorem Basic.same_event {sid j j' x x' W e e'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x')
    (h : W ++ [e] <+: x.view) (h' : W ++ [e'] <+: x'.view) (hk : (skeleton Γ H E sid W).1.front.1 ∈ ({2, 3, 4} : Set ℕ)) :
    e = e' := by
  have h₀ : W ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
  have k₁ := B.fits sid j x W e hx h₀ h
  have k₂ := B.fits sid j' x' W e' hx' h₀ h'
  rw [k₁] at hk k₂
  cases e <;> cases e' <;> simp [Event.kind] at hk k₂ <;> try rfl
  rw [B.shown_true hN G hp hL hx h, B.shown_true hN G hp hL hx' h']

theorem Basic.agree {sid j j' x x' V V'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x')
    (h : V <+: x.view) (h' : V' <+: x'.view) (hk : (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4, 7} : Set ℕ))
    (hk' : (skeleton Γ H E sid V').1.front.1 ∈ ({3, 4, 7} : Set ℕ)) : V <+: V' ∨ V' <+: V := by
  rcases prefix_or_fork V V' with a | a | ⟨W, e, e', a, a', hne⟩
  · exact .inl a
  · exact .inr a
  exfalso
  by_cases hW : (skeleton Γ H E sid W).1.front.1 ∈ ({2, 3, 4} : Set ℕ)
  · exact hne (B.same_event hN G hp hL hx hx' (a.trans h) (a'.trans h') hW)
  have find : ∀ {V : View p} {e}, W ++ [e] <+: V → (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4, 7} : Set ℕ) →
      ∃ U, W ++ [e] <+: U ∧ U ++ [.echoed] <+: V := by
    intro V e a hk
    obtain ⟨D, h, V, rfl⟩ := ne_nil_of_kind (sid := sid) (V := V) (by intro h; rw [h] at hk; simp at hk)
    rw [skeleton_dealt] at hk
    cases W with
    | nil =>
      obtain ⟨U, hU, -⟩ := echo_before (pre_bare sid D) hk
      obtain rfl : e = .dealt D h := by simpa using a
      exact ⟨_ :: U, by simp, List.cons_prefix_cons.2 ⟨rfl, hU⟩⟩
    | cons e₀ W =>
      obtain ⟨rfl, a₂⟩ := List.cons_prefix_cons.1 a
      rw [skeleton_dealt] at hW
      obtain ⟨U, h₁, h₂⟩ := echo_between (pre_bare sid D) hW a₂ hk
      exact ⟨_ :: U, List.cons_prefix_cons.2 ⟨rfl, h₁⟩, List.cons_prefix_cons.2 ⟨rfl, h₂⟩⟩
  obtain ⟨U, b, c⟩ := find a hk
  obtain ⟨U', b', c'⟩ := find a' hk'
  obtain ⟨X, d, d'⟩ := B.echoes hp hx hx' (c.trans h) (c'.trans h')
  exact hne (fork_eq b b' d d')
end

/-- All members that lock do so at one transcript. -/
theorem Basic.one_lock (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s)
    {sid j j' x x' L L'} (hx : s.member sid j = some x) (hx' : s.member sid j' = some x') (h : L <+: x.view)
    (h' : L' <+: x'.view) (a : LockedAt Γ H E sid L) (a' : LockedAt Γ H E sid L') : L = L' := by
  have half : ∀ {j j' x x' L L'}, s.member sid j = some x → s.member sid j' = some x' → L <+: x.view → L' <+: x'.view →
      LockedAt Γ H E sid L → LockedAt Γ H E sid L' → L.dropLast <+: L'.dropLast → L = L' := by
    intro j j' x x' L L' hx hx' h h' a a' hle
    obtain ⟨D, hd, V, o, rfl, -, -, hk⟩ := a.shape
    obtain ⟨D', hd', V', o', rfl, -⟩ := a'.shape
    simp only [← List.cons_append] at *
    rw [List.dropLast_concat, List.dropLast_concat] at hle
    obtain ⟨U, hU⟩ := hle.trans (List.prefix_append _ [.shown o'])
    have hlen := hle.length_le
    cases U with
    | nil => have := congrArg List.length hU; simp at this hlen; omega
    | cons e U =>
      have b : Event.dealt D hd :: V ++ [e] <+: Event.dealt D' hd' :: V' ++ [.shown o'] := ⟨U, by rw [← hU]; simp⟩
      have := B.same_event hN G hp hL hx hx' h (b.trans h') (by rw [skeleton_dealt, hk]; simp)
      subst this
      exact b.eq_of_length (le_antisymm b.length_le (a'.prefix a.1 List.prefix_rfl b).length_le)
  obtain ⟨D, hd, V, o, e₁, -, -, hk⟩ := a.shape
  obtain ⟨D', hd', V', o', e₂, -, -, hk'⟩ := a'.shape
  have d₁ : L.dropLast = .dealt D hd :: V := by rw [e₁, ← List.cons_append, List.dropLast_concat]
  have d₂ : L'.dropLast = .dealt D' hd' :: V' := by rw [e₂, ← List.cons_append, List.dropLast_concat]
  rcases B.agree hN G hp hL hx hx' ((List.dropLast_prefix L).trans h) ((List.dropLast_prefix L').trans h')
    (by rw [d₁, skeleton_dealt, hk]; simp) (by rw [d₂, skeleton_dealt, hk']; simp) with c | c
  · exact half hx hx' h h' a a' c
  · exact (half hx' hx h' h a' a c).symm
section
variable (hN : Engine.Natural) (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω F s) (hL : ¬ Lucky Γ H E ω s)
include hN G hp B hL
theorem Basic.locked (hC : CoinSound) {sid j x} (hx : s.member sid j = some x) (hl : (skeleton Γ H E sid x.view).2 = true) :
    TrueView Γ H E ω sid x.view := by
  obtain ⟨L, hLx, a⟩ := exists_lockedAt hl
  obtain ⟨D, h, V₀, o₀, rfl, a₁, a₂, -⟩ := a.shape
  obtain ⟨W, hW⟩ := hLx
  have hv : x.view = .dealt D h :: (V₀ ++ [.shown o₀] ++ W) := hW.symm
  rw [hv]
  set c := clear Γ H E ω sid D h fun i => (sid.1.keyPoly Γ H E ω i).eval 0 with hc
  show c.True _
  have e₁ := clear_eq (H := H) (E := E) hN G ω sid D h
  have e₂ := fun V => skeleton_bare (H := H) (E := E) hN G ω sid (.dealt D h :: V)
  have flag (V : View p) : (c.run V).2 = ((bare Γ H E sid D).run V).2 := by rw [hc, e₁, ← skeleton_dealt sid D h, e₂]
  have kind (V : View p) : (c.run V).1.front.1 = ((bare Γ H E sid D).run V).1.front.1 := by
    rw [hc, e₁, ← skeleton_dealt sid D h, e₂, Plan.front_map, Plan.front_map]
  have len (V : View p) : (c.run V).1.front.2.1.length = (skeleton Γ H E sid (.dealt D h :: V)).1.front.2.1.length := by
    rw [hc, e₁, e₂, Plan.front_map, Plan.front_map]; simp
  have up {U : View p} {e} (hU : U ++ [e] <+: V₀ ++ [.shown o₀] ++ W) : .dealt D h :: U ++ [e] <+: x.view := by
    rw [hv]; exact List.cons_prefix_cons.2 ⟨rfl, hU⟩
  have shown (U o) (hU : U ++ [.shown o] <+: V₀ ++ [.shown o₀] ++ W) : o = (c.run U).1.front.2.1 := by
    rw [hc, e₁, Plan.front_map]; exact B.shown_true hN G hp hL hx (up hU)
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  have pre : c.True (V₀ ++ [.shown o₀]) := by
    refine hC p Γ H E ω sid D h _ _ ⟨by rw [flag, a₂], by rw [List.dropLast_concat, flag, a₁]⟩
      (fun U o hU => ?_) (fun U r hU hb => ?_) fun U o hU => shown U o (hU ▸ List.prefix_append _ _)
    · rw [len]; exact B.sized sid j x _ o hx (up (hU.trans (List.prefix_append _ _)))
    · refine hL ⟨x, List.mem_of_getElem? hn, _, hM, D, h, _, hv, .inr ⟨U, r, hU.trans (List.prefix_append _ _), ?_, by rw [ht]; exact hl⟩⟩
      rw [ht]; exact hb
  refine (c.true_iff _).2 ⟨fun U o hU hk => ?_, fun U o hU _ => shown U o hU⟩
  rcases List.prefix_or_prefix_of_prefix hU (List.prefix_append _ W) with b | b
  · exact ((c.true_iff _).1 pre).1 U o b hk
  · rcases List.prefix_concat_iff.1 b with b | b
    · simp at b
    · rw [kind] at hk
      exact (no_sum_after (pre_bare sid D) (Plan.locked_mono _ b a₂) hk).elim

/-- If a member locked at `L`, then `L` is the batch's transcript at its lock. -/
theorem Basic.lockView_eq {sid j x L} (hx : s.member sid j = some x) (h : L <+: x.view) (a : LockedAt Γ H E sid L) :
    lockView Γ H E s sid = L := by
  unfold lockView
  cases hf : (List.finRange p.N).findSome? fun j => (s.member sid j).bind fun y =>
      y.view.inits.find? fun V => (skeleton Γ H E sid V).2 with
  | none =>
    have := List.findSome?_eq_none_iff.1 hf j (List.mem_finRange j)
    rw [hx, Option.bind_some, List.find?_eq_none] at this
    exact (this L ((List.mem_inits _ _).2 h) a.1).elim
  | some L' =>
    obtain ⟨j', -, hj'⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨x', hx', hL'⟩ := Option.bind_eq_some_iff.1 hj'
    exact B.one_lock hN G hp hL hx' hx (find_inits hL').1 h (find_inits hL').2 a

omit hN G hp B hL in
theorem count_le (hp : Bound F) {sid : Sid p} {y : Statement p} {J : Finset (Party p)}
    (h : ∀ a, (a, sid, y) ∈ s.said → a ∉ F → a ∈ J) : s.count sid y ≤ #{j ∈ F | (sid.2 j).isSome} + #J := by
  refine (card_le_card (fun a ha => ?_)).trans (card_union_le _ _)
  have h₁ := (mem_filter.1 ha).2
  by_cases hC : a ∈ F
  · exact mem_union.2 (.inl (mem_filter.2 ⟨hC, h₁.1⟩))
  · exact mem_union.2 (.inr (h a (hp.said h₁) hC))

theorem Basic.used {sid V k} (h : (sid, V, k) ∈ s.first) : lockView Γ H E s sid <+: V ∧ (∀ j, (j, sid) ∉ s.disclosed) ∧
    p.T ≤ #{j ∈ F | (sid.2 j).isSome} + #((used Γ H E s sid).lockers \ F) := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, hk, -⟩ := hs
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  have eL := B.lockView_eq hN G hp hL hx (hLV.trans hV) a
  obtain ⟨D, hd, W, rfl⟩ := ne_nil_of_kind (sid := sid) (V := V) (by intro h; rw [h] at hk; simp at hk)
  rw [skeleton_dealt] at hk hl
  obtain ⟨U, hU, hUl⟩ := echo_before (pre_bare (Γ := Γ) (H := H) (E := E) sid D) (V := W)
    (by rcases hk with h | h <;> simp_all)
  have hU' : .dealt D hd :: U ++ [.echoed] <+: x.view := (List.cons_prefix_cons.2 ⟨rfl, hU⟩).trans hV
  have lU : (skeleton Γ H E sid (.dealt D hd :: U)).2 = true := by rw [skeleton_dealt, hUl, hl]
  have hq := B.echoed sid j x _ hx hU'
  have hLU : L <+: .dealt D hd :: U := a.prefix lU (hLV.trans hV) ((List.prefix_append _ _).trans hU')
  refine ⟨eL ▸ hLV, fun i hi => ?_, hq.trans (count_le hp fun i hi hiF => ?_)⟩
  · obtain ⟨b, hF, hb, hb'⟩ := quorum hp (B.listed hx) hq (B.disclosed i sid hi)
    obtain ⟨y, hy, h₁, -⟩ := (B.said b sid _ hb).resolve_left hF
    obtain ⟨y', hy', -, h₂⟩ := (B.said b sid _ hb').resolve_left hF
    rw [hy] at hy'
    cases hy'
    rw [skeleton_mono h₁ lU] at h₂
    cases h₂
  · obtain ⟨y, hy, h₁, -⟩ := (B.said i sid _ hi).resolve_left hiF
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, y, hy, eL ▸ hLU.trans h₁⟩, hiF⟩

end
end Gyre.Adaptive
