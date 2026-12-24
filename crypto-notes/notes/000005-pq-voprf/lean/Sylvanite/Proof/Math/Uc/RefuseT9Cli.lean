import Sylvanite.Proof.Math.Uc.RefuseT9Keys
/-! The coupling for sessions. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {n m : ℕ} {α β γ δ : Type} {H : Q → A}

namespace T9
variable (hs : Static U bytes free) (ha : Apart U) (hl : Laws U bytes H) {g g' : GLow C F}
  {b b' : Books F} {s s' : Hyb C} {k k' : Low P}

/-- A session is added on both sides. -/
theorem Rel.start {k : Keys P} (h : Rel P H s k b g) {ck t xs} (hc : some ck ∈ s.cks)
    (o : Option (Bytes × C.St)) {xs' ow nn u} (hx : s.f.owner (S.cref ck) = none → xs' = xs ∧ ow = none)
    (c : Calm P g.2 u) {fl : Prop} {d} (hd : d = false) : Rel P H
      { s with
        f.sessions := s.f.sessions ++ [o.map fun r => ⟨S.cref ck, t, r.1, xs, true⟩]
        sessions := Function.update s.sessions s.f.sessions.length (o.map fun r => (ck, r.2))
        flags.reused := fl } k
      { b with
        f.sessions := b.f.sessions ++ [(o.map Prod.fst).map (⟨S.cref ck, t, ·, xs, true⟩)]
        number := b.number ++ [some b.starts], starts := b.starts + 1, dead := d }
      ({ g.1 with sessions := g.1.sessions ++ [o.map fun r => ⟨ck, t, xs', ow, r.2⟩], nonces := nn }, u) :=
  { h with
    f := by simp [h.f, strip, Function.comp_def], dead := hd, ok := h.ok
    starts := by simp [h.starts], numLen := by simp [h.numLen]
    numLt := fun j j' x => by
      rcases join_snoc x with x | ⟨-, x⟩
      exacts [(h.numLt j j' x).trans (Nat.lt_succ_self _), by cases x; exact Nat.lt_succ_self _]
    numInj := fun j₁ j₂ j' x y => by
      replace x := join_snoc x; replace y := join_snoc y
      rcases x with x | ⟨rfl, x⟩ <;> rcases y with y | ⟨rfl, y⟩
      · exact h.numInj _ _ _ x y
      · cases y; exact absurd (h.numLt _ _ x) (lt_irrefl _)
      · cases x; exact absurd (h.numLt _ _ y) (lt_irrefl _)
      · rfl
    sess := fun j e x => by
      replace x := join_snoc x
      rcases x with x | ⟨rfl, x⟩
      · obtain ⟨ge, j', a1, a2, a3, a4⟩ := h.sess j e x
        have := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 x)).1
        exact ⟨ge, j', (Function.update_of_ne this.ne ..).trans a1, join_append a2, join_append a3, a4⟩
      · obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.1 x
        exact ⟨⟨ck, t, xs', ow, r.2⟩, b.starts, Function.update_self .., h.numLen ▸ join_last ..,
          h.starts ▸ join_last .., rfl, hx, by simp, h.heldEq ▸ List.mem_map.2 ⟨_, hc, rfl⟩⟩
    late := h.calm c }

theorem plain_step {c : Comp Q (fun _ => A) α} (hc : Avoids c (P.read · ≠ none)) {u : GTrace Q F}
    {f : α → β} {f' : α × GTrace Q F → γ} {Ψ : β × Low P → γ → Prop}
    (h : ∀ o k₁ u₁, k₁.1.1 = k.1.1 → Calm P u u₁ → Ψ (f o, k₁) (f' (o, u₁))) :
    Lift Ψ 0 ((low U (f <$> plain P c) k).eval H)
      ((rtr (gplain c) u >>= fun o => Comp.pure (f' o)).eval H) := by
  rw [low_map, eval_map]
  refine (eval_map (f := f') ..).symm ▸ Lift.map_iff ((head_plain _ k u).mono_support ?_)
  rintro ⟨o, k₁⟩ x ⟨_, u⟩ y rfl
  exact h _ _ _ (may_plain (Avoids.false _) x).2.1 (calm_of (may_rtr_plain hc y).2)

include ha in
theorem start_step {j t xs} (hi : HybInv U H (s, k)) (nb : ¬ k.1.1.Bad) (h : Rel P H s k.1.1 b g) :
    Lift (Good P m H) 0
    ((low U (hybCall U bytes v lim (.cli (.start j t xs) : Call free) s) k).eval H)
    ((glow U bytes (bookCall P bytes lim n m (.cli (.start j t xs) : Call free) b) g).eval H) := by
  have hb : b.f.held[j]?.join = s.cks[j]?.join.map S.cref := by
    rw [h.f]; show s.f.held[j]?.join = _
    rw [h.heldEq, List.getElem?_map]; rcases s.cks[j]? with _ | _ | _ <;> rfl
  simp only [hybCall, bookCall, hb]
  rcases e : s.cks[j]?.join with _ | ck
  · refine Lift.pure (.inr (.inr ⟨rfl, { h with
      f := by simp [h.f, strip], numLen := by simp [h.numLen]
      numLt := fun j j' x => h.numLt j j' ((join_snoc x).resolve_right (by simp))
      numInj := fun _ _ _ x y => h.numInj _ _ _ ((join_snoc x).resolve_right (by simp))
        ((join_snoc y).resolve_right (by simp))
      sess := fun j e x => ?_ }⟩))
    obtain ⟨ge, j', a1, a2, a3⟩ := h.sess j e ((join_snoc x).resolve_right (by simp))
    exact ⟨ge, j', a1, join_append a2, a3⟩
  obtain ⟨j', e₁, e₂⟩ := h.held j ck e
  have mc : some ck ∈ s.cks := List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
  have fin : ∀ (o : Leak × Option (Bytes × C.St)) {xs' ow nn u} {k₁ : Low P}, k₁.1.1 = k.1.1 → Calm P g.2 u →
      (s.f.owner (S.cref ck) = none → xs' = xs ∧ ow = none) → Good P m H
      ((([o.1], o.2.map Prod.fst), { s with
        f.sessions := s.f.sessions ++ [o.2.map fun r => ⟨S.cref ck, t, r.1, xs, true⟩]
        sessions := Function.update s.sessions s.f.sessions.length (o.2.map fun r => (ck, r.2))
        flags.reused := s.flags.reused ∨ ∃ r ∈ o.2, ¬ s.f.fresh S.reqId (S.cref ck) t r.1 }), k₁)
      ((([o.1], o.2.map Prod.fst), { b with
        f.sessions := b.f.sessions ++ [(o.2.map Prod.fst).map (⟨S.cref ck, t, ·, xs, true⟩)]
        number := b.number ++ [some b.starts], starts := b.starts + 1
        dead := (o.2.map Prod.fst).any fun req => !b.f.fresh S.reqId (S.cref ck) t req }),
        { g.1 with sessions := g.1.sessions ++ [o.2.map fun r => ⟨ck, t, xs', ow, r.2⟩], nonces := nn },
        u) := by
    intro o xs' ow nn u k₁ e w hx
    by_cases re : ∃ r ∈ o.2, ¬ s.f.fresh S.reqId (S.cref ck) t r.1
    · exact .inl (.inl (.inr (.inl (.inr re))))
    refine .inr (.inr ⟨rfl, ?_⟩)
    dsimp only; rw [e]
    refine h.start mc _ hx w ?_
    rw [show b.f.fresh S.reqId = s.f.fresh S.reqId by rw [h.f]; rfl]
    rcases o with ⟨_, _ | r⟩
    · rfl
    · simpa using re
  have ow : b.f.owner (S.cref ck) = s.f.owner (S.cref ck) := by rw [h.f]; rfl
  simp only [Option.map_some, e₁, ow]
  rcases eo : s.f.owner (S.cref ck) with _ | i
  · simp only [Option.bind_none, glow_bind]
    erw [glow_op]
    simp only [ghost, e₂]
    erw [rtr_map, Functor.map_map, bind_map_left]
    exact plain_step (ha.start ..) fun o k₁ u e w => fin o e w fun _ => ⟨rfl, rfl⟩
  obtain ⟨pk, j₀, ck₀, a1, a2, a3, a4⟩ := h.own i (S.cref ck) (by
    obtain ⟨x, y, -⟩ := List.idxOf?_eq_some_iff.1 eo
    rw [List.getElem?_eq_getElem x, y])
  obtain rfl : ck₀ = ck := by
    by_contra c; exact nb (.inr (.inr ⟨_, a3, _, (hi.2.1.cks ck mc).1, a4, c⟩))
  simp only [Option.bind_some, a1, Option.map_some, glow_bind]
  erw [glow_op]
  simp only [ghost, a2]
  erw [rtr_bind, bind_map_left, bind_assoc, eval_bind]
  refine Lift.bind_right ?_
  rintro ⟨xs', u⟩ hu
  obtain rfl : u = g.2 := by
    split_ifs at hu
    · rw [rtr_map, rtr_coin] at hu
      obtain ⟨_, hu', e⟩ := may_map.1 hu
      obtain ⟨_, -, rfl⟩ := may_map.1 hu'
      cases e; rfl
    · cases of_pure (H := H) hu; rfl
  erw [rtr_map, bind_map_left]
  exact plain_step (ha.start ..) fun o k₁ u e w => fin o e w (by simp [eo])

end T9
end Sylvanite.Final.Uc
