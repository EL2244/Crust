import Gyre.Keyed.Quantum.Proof.KeptTest
/-! # The invariant along each move but a dealing -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}
theorem W.ite {c : Prop} [Decidable c] {x y : Code p π α} {b P} (h : c → W T z ν inlaid m x b l P) (h' : ¬ c → W T z ν inlaid m y b l P) :
    W T z ν inlaid m (if c then x else y) b l P := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem marked (s : State p π) (c : Prop) [Decidable c] (L : List (Proc p π)) (f) (t : State p π)
    (e : t = if c then { s with procs := L, first := f } else { s with procs := L }) :
    t.record = s.record ∧ t.procs = L ∧ s.disk <+: t.disk ∧ t.forged = s.forged ∧ t.approved = s.approved := by
  subst e; split <;> exact ⟨rfl, rfl, List.prefix_refl _, rfl, rfl⟩
variable (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hν : Apart p ν) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include S he hν
theorem w_step {c n x b} (hr : m.state.record = some c) (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (mv : Move p π) :
    W T z ν inlaid m (step enc mat Γ H E c n x b mv m.state) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  have F := S.procs n x hx
  have same {l' A} (af : After T l l' A) (o : Sent p π) :
      W T z ν inlaid m (pure (o, m.state)) m.book l' fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := .pure (Post.same S af)
  have r := After.refl (T := T) l
  have mv' {l' A} (af : After T l l' A) {s : State p π} {y : Proc p π} := @Post.moved p π T z ν inlaid enc m l l' S n x hx b hb A af s y
  have std {y : Proc p π} : ({ m.state with procs := m.state.procs.set n y } : State p π).record = m.state.record ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).procs = m.state.procs.set n y ∧
      m.state.disk <+: ({ m.state with procs := m.state.procs.set n y } : State p π).disk ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).forged = m.state.forged ∧
      ({ m.state with procs := m.state.procs.set n y } : State p π).approved = m.state.approved := ⟨rfl, rfl, List.prefix_refl _, rfl, rfl⟩
  have kp : ∀ V ∈ x.seen, ∃ W ∈ x.seen, W.D = V.D := fun V h => ⟨V, h, rfl⟩
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨cc, locked⟩ := pl
  dsimp only
  split
  · split
    · refine .gives (gives_signedBy enc _ _ _ _) fun l₁ a₁ => ?_
      split
      · exact same a₁ _
      · exact .gives (gives_masked _ _ _ _ _ _ _) fun l₂ a₂ => same (a₁.trans a₂) _
    · exact same r _
  · split
    · refine .map (.sign F.honest.1 _ fun σ => Post.signs S r ⟨rfl, rfl, rfl, S.forged, fun _ => id, rfl, rfl⟩ fun a ha => ?_)
      refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
      subst e; exact ⟨F.honest.1, _, _, rfl, x, List.mem_of_getElem? hx, rfl, ‹_›⟩
    · exact same r _
  · refine .gives (.hash _) fun l₁ a₁ => ?_
    split
    · exact same a₁ _
    · exact .last ((gives_tagsOn _ _ _).map _) fun l₂ a₂ => mv' (a₁.trans a₂) std rfl (.inr ⟨_, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩) (.inl rfl) (fun _ => rfl) kp
  · exact .gives (.hash _) fun l₁ a₁ => .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => same (a₁.trans a₂) _
  · split
    · exact same r _
    · exact .map (w_test S he hν mat hx hb hr (Option.not_isSome_iff_eq_none.1 (not_or.1 ‹_›).2) _ _ _ _ _)
  · split
    swap
    · exact same r _
    rename_i V _ hV
    have nx (r d) : ∀ U ∈ some (⟨V.D, r, d⟩ : Seen p), ∃ W ∈ x.seen, W.D = U.D := fun U h => by cases h; exact ⟨V, hV, rfl⟩
    have go {l' A} (af : After T l l' A) (y : Proc p π) (e : Event p) (fix : y = { x with approved := y.approved })
        (app : y.approved = x.approved ∨ y.approved = none) :
        W T z ν inlaid m ((fun y => (({} : Sent p π), ({ m.state with procs := m.state.procs.set n y } : State p π))) <$>
          (fun d => ({ y with seen := some ⟨V.D, V.rest ++ [e], d⟩ } : Proc p π)) <$> hash (.next V.V e)) m.book l'
          fun y b' l' => Post T z ν inlaid enc m y.2 b' l' :=
      .last (((Gives.hash _).map _).map _) fun l₂ a₂ => mv' (af.trans a₂) std (by rw [fix]) (.inl (by rw [fix])) app (by rw [fix]; exact id) (nx _ _)
    split
    · refine .gives (Gives.mapM _ fun k => .elim _ (.pure 0) fun G _ => .hash (.group V.V G)) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      split
      · exact same a₁ _
      rename_i g _ _ _ _ _ _ v _ _
      refine .gives (Gives.mapM (A := fun _ => ∅) (a := fun k =>
        let a := (v.take (start v.length #V.D (k + 1))).drop (start v.length #V.D k)
        match g k with
        | some G => if x.party ∈ G then partV T z ν inlaid m x b.sid
            (((List.range #V.D).map fun k => (g k).elim 0 fun G => T.hash (.group V.V G)).getD k 0) G k a else a.map fun _ => 0
        | none => a.map fun _ => 0) _ fun k => ?_) fun l₂ a₂ => same (a₁.trans a₂) _
      dsimp only
      cases g k with
      | none => exact .pure _
      | some G => dsimp only; split; exacts [gives_part _ _ _ _ _ _, .pure _]
    · split
      · split
        exacts [go r x _ rfl (.inl rfl), same r _]
      · exact same r _
    · split
      · exact .gives (.ask _) fun l₁ a₁ => go a₁ x _ rfl (.inl rfl)
      · exact same r _
    · refine .gives (gives_vouching _ _ _) fun l₁ a₁ => ?_
      split
      · exact .last ((gives_tagsOn _ _ _).map _) fun l₂ a₂ => mv' (a₁.trans a₂) std rfl (.inr ⟨_, _, _, rfl, .inl rfl, fun h => by split at h <;> cases h⟩) (.inl rfl) id kp
      · exact same a₁ _
    · refine .gives (gives_vouching _ _ _) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      refine .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => ?_
      exact .ite (fun _ => go (a₁.trans a₂) x _ rfl (.inl rfl)) fun _ => same (a₁.trans a₂) _
    · rename_i σ _ _ _ _ _
      refine .gives (gives_allowed enc _ _ _ _) fun l₁ a₁ => ?_
      split
      · exact .ite (fun _ => go a₁ { x with approved := σ.bind fun _ => x.approved } _ rfl (by cases σ; exacts [.inr rfl, .inl rfl])) fun _ => same a₁ _
      · exact same a₁ _
    · refine .gives (gives_sharing _ _ _ _ _) fun l₁ a₁ => ?_
      split
      · refine .gives (gives_tagsOn _ _ _) fun l₂ a₂ => .pure (mv' (a₁.trans a₂) (y := { x with said := _ :: x.said }) ?_ rfl
          (.inr ⟨_, _, _, rfl, .inl (.inr rfl), fun _ h => .inr (⟨_, a₂.1.subset (a₁.2.1 _ (.inl rfl)), .inl h⟩)⟩) (.inl rfl) id kp)
        exact marked _ _ _ _ _ rfl
      · refine .gives ((Gives.hash _).map _) fun l₂ a₂ => .pure (mv' (a₁.trans a₂) (y := { x with said := _ :: x.said, seen := some ⟨V.D, V.rest ++ [.told], T.hash (.next V.V .told)⟩ }) ?_ rfl
          (.inr ⟨_, _, _, rfl, .inl (.inr rfl), fun _ h => .inr (⟨_, a₂.1.subset (a₁.2.1 _ (.inl rfl)), .inl h⟩)⟩) (.inl rfl) id (nx _ _))
        exact marked _ _ _ _ _ rfl
      · exact same a₁ _
    · refine .gives (Gives.each fun i => gives_sharing _ _ _ _ _) fun l₁ a₁ => ?_
      split
      swap
      · exact same a₁ _
      refine .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => .ite (fun _ => same (a₁.trans a₂) _) fun _ => ?_
      refine .gives ((Gives.hash _).map _) fun l₃ a₃ => ?_
      split
      · exact .gives (.hash _) fun l₄ a₄ => .gives (.hash _) fun l₅ a₅ => .pure (mv' ((((a₁.trans a₂).trans a₃).trans a₄).trans a₅)
          ⟨rfl, rfl, List.prefix_append _ _, rfl, rfl⟩ rfl (.inl rfl) (.inl rfl) id (nx _ _))
      · exact .pure (mv' ((a₁.trans a₂).trans a₃) std rfl (.inl rfl) (.inl rfl) id (nx _ _))
    · exact same r _
end Gyre.Keyed.Typed.Lifted
