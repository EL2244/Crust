import Gyre.Engine.Proof.Agree
/-! # A locked member holds a true transcript, and a used batch has a quorum of locked members -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

theorem Plan.true_iff (c : Plan Fq) (V : View p) : c.True V ↔
    (∀ U o, U ++ [.sums o] <+: V → (c.run U).1.front.1 = 0 → o = (c.run U).1.front.2.1) ∧
    ∀ U o, U ++ [.shown o] <+: V → (c.run U).1.front.1 = 3 → o = (c.run U).1.front.2.1 := by
  induction V generalizing c with
  | nil => simp [Plan.True]
  | cons e V ih =>
    have unf : c.True (e :: V) ↔ (match c, e with | .sum v _, .sums o => o = v | .show v .., .shown o => o = v | _, _ => _root_.True) ∧
      (c.after e).1.True V := by cases c <;> cases e <;> exact Iff.rfl
    rw [unf, ih]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      refine ⟨fun U o hU hk => ?_, fun U o hU hk => ?_⟩ <;> cases U
      · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 hU
        cases c <;> first | exact h₀ | cases hk
      · obtain ⟨rfl, hU'⟩ := List.cons_prefix_cons.1 hU
        rw [Plan.run_cons] at hk ⊢; exact h₁ _ o hU' hk
      · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 hU
        cases c <;> first | exact h₀ | cases hk
      · obtain ⟨rfl, hU'⟩ := List.cons_prefix_cons.1 hU
        rw [Plan.run_cons] at hk ⊢; exact h₂ _ o hU' hk
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, fun U o hU hk => ?_, fun U o hU hk => ?_⟩
      · cases c <;> cases e <;> first | exact _root_.True.intro | exact h₁ [] _ (by simp) rfl | exact h₂ [] _ (by simp) rfl
      · have := h₁ (e :: U) o (List.cons_prefix_cons.2 ⟨rfl, hU⟩)
        rw [Plan.run_cons] at this; exact this hk
      · have := h₂ (e :: U) o (List.cons_prefix_cons.2 ⟨rfl, hU⟩)
        rw [Plan.run_cons] at this; exact this hk

/-- What `badCoin` gives. -/
def CoinSound : Prop := ∀ (p : Setup) (Γ : Suite) H E (ω : Coins p) sid D h s1 (V : View p),
  (clear Γ H E ω sid D h s1).LocksAt V → (clear Γ H E ω sid D h s1).Sized V →
    (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ badCoin Γ H E ω sid D h V₀) →
    (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) → (clear Γ H E ω sid D h s1).True V

section
variable (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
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

omit hN G hp B hL in
theorem find_inits {sid : Sid p} {X L : View p} (h : X.inits.find? (fun V => (skeleton Γ H E sid V).2) = some L) :
    L <+: X ∧ LockedAt Γ H E sid L := by
  have h₁ : L <+: X := (List.mem_inits _ _).1 (List.mem_of_find?_eq_some h)
  have h₂ : (skeleton Γ H E sid L).2 = true := List.find?_some (p := fun V => (skeleton Γ H E sid V).2) h
  refine ⟨h₁, h₂, ?_⟩
  obtain ⟨-, i, hi, e, hlt⟩ := List.find?_eq_some_iff_getElem.1 h
  rw [List.getElem_inits] at e
  rw [List.length_inits] at hi
  have hi₀ : i ≠ 0 := by rintro rfl; subst e; cases h₂
  have := hlt (i - 1) (by omega)
  rw [List.getElem_inits] at this
  rw [← e, List.dropLast_eq_take, List.take_take, List.length_take, show min (min i X.length - 1) i = i - 1 by omega]
  simpa using this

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
theorem count_le {sid : Sid p} {y : Statement p} {J : Finset (Party p)} (h : ∀ a, (a, sid, y) ∈ s.said → a ∈ J) :
    s.count sid y ≤ #{j ∈ p.C | (sid.2 j).isSome} + #J := by
  refine (card_le_card (fun a ha => ?_)).trans (card_union_le _ _)
  obtain ⟨h₁, h₂⟩ := (mem_filter.1 ha).2
  exact mem_union.2 (h₂.imp (fun hC => mem_filter.2 ⟨hC, h₁⟩) (h a))

theorem Basic.used {sid V k} (h : (sid, V, k) ∈ s.first) : lockView Γ H E s sid <+: V ∧ (∀ j, (j, sid) ∉ s.disclosed) ∧
    p.T ≤ #{j ∈ p.C | (sid.2 j).isSome} + #(used Γ H E s sid).lockers := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, hk, -⟩ := B.said j sid _ hs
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
  refine ⟨eL ▸ hLV, fun i hi => ?_, hq.trans (count_le fun i hi => ?_)⟩
  · obtain ⟨b, hb, hb'⟩ := quorum hp (B.listed hx).1 hq (B.disclosed i sid hi)
    obtain ⟨y, hy, h₁, -⟩ := B.said b sid _ hb
    obtain ⟨y', hy', -, h₂⟩ := B.said b sid _ hb'
    rw [hy] at hy'
    cases hy'
    rw [skeleton_mono h₁ lU] at h₂
    cases h₂
  · obtain ⟨y, hy, h₁, -⟩ := B.said i sid _ hi
    exact mem_filter.2 ⟨mem_univ _, y, hy, eL ▸ hLU.trans h₁⟩

theorem Basic.inv (hC : CoinSound) : Inv Γ H E ω s where
  honest := B.honest
  tested := B.tested
  onPoly _ _ _ hx _ h₀ hV := B.onPoly hN G hp hL hx h₀ hV
  said j sid y h := by
    obtain ⟨x, hx, hy⟩ := B.said j sid y h
    refine ⟨x, hx, ?_⟩
    cases y with
    | shares V v => exact ⟨hy.1, hy.2.1, (B.shares hN G hp hL h).1⟩
    | _ => exact hy
  echoed := B.echoed
  agree _ _ _ _ _ _ _ hx hx' := B.agree hN G hp hL hx hx'
  locked _ _ _ hx := B.locked hN G hp hL hC hx
  stored j name v h := by
    obtain ⟨h₁, h₂, h₃⟩ := B.keyPoly_spec hN G hp hL h ω
    obtain ⟨h₄, x, hx, hv, -⟩ := B.stored j name v h
    refine ⟨h₃ rfl, h₁, h₄, x, hx, hv, ?_⟩
    rw [skeleton_bare hN G ω, h₂]; rfl
  holds := B.holds
  first := B.first
  released := B.released
  used _ _ _ h := B.used hN G hp hL h
  disclosed := B.disclosed
end

theorem invariant_of (hN : Natural) (hR : Reaches) (hC : CoinSound) : Invariant := fun p Γ G H E ω hp =>
  ⟨(hR p Γ G H E ω hp).1, fun s hs hL => ((hR p Γ G H E ω hp).2 s hs).inv hN G hp hL hC⟩
end Gyre.Engine
