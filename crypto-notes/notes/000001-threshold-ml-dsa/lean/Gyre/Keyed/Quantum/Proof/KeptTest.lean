import Gyre.Keyed.Quantum.Proof.Grow
/-! # The invariant along the steps of a process -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}

theorem W.after (c : Code p π α) (b l) : W T z ν inlaid m c b l fun _ _ l' => After T l l' ∅ := by
  refine Late.leaves_serve (I := fun s : Book p.N π × Log p π => After T l s.2 ∅) (fun x s hs => ?_) c (.refl l)
  rcases x with x | x
  · exact leaves_bind_all _ fun _ => hs
  · cases x <;> first | exact hs | exact ⟨hs.1.trans (List.suffix_cons _ _), by simp, by simpa using hs.2.2⟩
theorem W.or_clash {c : Code p π α} {b} {P : α → Book p.N π → Log p π → Prop} (h : ¬ Clash l → W T z ν inlaid m c b l fun a b l => Clash l ∨ P a b l) :
    W T z ν inlaid m c b l fun a b l => Clash l ∨ P a b l := by
  by_cases hc : Clash l
  · exact (W.after c b l).mono fun _ _ _ a => .inl (hc.mono a.1.subset)
  · exact h hc
/-- Objections, signed one after the other. -/
theorem W.signs {n : ℕ} (c : Fin n → Prop) [DecidablePred c] {j : Party p} (hj : j ∉ p.C) (u) (X : Fin n → Node p π) (b l) :
    W T z ν inlaid m (each n fun i => if c i then Typed.signOn enc j u (X i) else Pure.pure none) b l fun _ b' l' => After T l l' ∅ ∧ b'.links = b.links ∧
      ∀ a ∈ b'.signed, a ∈ b.signed ∨ ∃ i, c i ∧ a = (j, enc (u, T.hash (X i))) ∧ (X i, T.hash (X i)) ∈ l' := by
  induction n generalizing b l with
  | zero => exact .pure ⟨.refl l, rfl, fun _ => .inl⟩
  | succ n ih =>
    have first : W T z ν inlaid m (if c 0 then Typed.signOn enc j u (X 0) else Pure.pure none) b l fun _ b' l' => After T l l' ∅ ∧ b'.links = b.links ∧
        ∀ a ∈ b'.signed, a ∈ b.signed ∨ c 0 ∧ a = (j, enc (u, T.hash (X 0))) ∧ (X 0, T.hash (X 0)) ∈ l' := by
      split
      · refine .signOn enc hj u _ fun σ l' af => ⟨af.mono (by simp), rfl, fun a ha => ?_⟩
        exact (List.mem_cons.1 ha).elim (fun e => .inr ⟨‹_›, e, af.2.1 _ rfl⟩) .inl
      · exact .pure ⟨.refl l, rfl, fun _ => .inl⟩
    refine first.bind fun _ b₁ l₁ ⟨a₁, e₁, s₁⟩ => (ih (fun i => c i.succ) (fun i => X i.succ) b₁ l₁).bind fun _ b₂ l₂ ⟨a₂, e₂, s₂⟩ =>
      .pure ⟨(a₁.trans a₂).mono (by simp), e₂.trans e₁, fun a ha => ?_⟩
    rcases s₂ a ha with h | ⟨i, h⟩
    · exact (s₁ a h).imp id fun h => ⟨0, h.1, h.2.1, a₂.1.subset h.2.2⟩
    · exact .inr ⟨i.succ, h⟩
variable (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hν : Apart p ν) (mat : Rho → Vec 6 Fq → List Fq)
  {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x) {b : Batch p π} (hb : x.batch = some b)
include S hx hb
/-- A process moves on, halts, or makes a statement. -/
theorem Post.moved {A} (af : After T l l' A) {s : State p π} {y : Proc p π}
    (e : s.record = m.state.record ∧ s.procs = m.state.procs.set n y ∧ m.state.disk <+: s.disk ∧ s.forged = m.state.forged ∧ s.approved = m.state.approved)
    (fix : y = { x with seen := y.seen, halted := y.halted, said := y.said, approved := y.approved })
    (said : y.said = x.said ∨ ∃ u V a, y.said = T.hash (.statement u b.sid V a) :: x.said ∧ .statement u b.sid V a ∈ A ∧
      (u = 7 → a = 0 → y.halted = true ∨ Clash l'))
    (app : y.approved = x.approved ∨ y.approved = none) (mono : x.halted = true → y.halted = true)
    (seen : ∀ V ∈ y.seen, ∃ W ∈ x.seen, W.D = V.D) : Post T z ν inlaid enc m s m.book l' := by
  have F := S.procs n x hx
  by_cases hc' : Clash l'
  · exact .inl hc'
  refine Post.touch S af hx ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1.trans S.forged, e.2.2.2.2 ▸ fun _ => id, rfl⟩ (fun _ => .inl)
    (by rw [fix]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun h => by simp [h] at hb)
    (by rw [fix]; exact F.objected) (by rw [fix]; exact F.keys) ?_ mono
    (fun V hV i hi => let ⟨W, hW, e⟩ := seen V hV; by rw [fix]; exact F.seen W hW i (e ▸ hi)) ?_
  · rcases said with h | ⟨u, V, a, h, hA, hh⟩ <;> rw [h]
    · exact ⟨fun _ => id, fun _ _ _ => .inl⟩
    · refine ⟨List.subset_cons_self _ _, fun c hc d hd => (List.mem_cons.1 hd).elim (fun e => .inr ?_) .inl⟩
      cases hb.symm.trans hc; exact ⟨u, V, a, e ▸ af.2.1 _ hA, fun a b => (hh a b).resolve_right hc'⟩
  · rcases app with h | h <;> rw [h]
    · exact fun _ => .inl
    · simp
include he hν in
theorem w_test {c} (hr : m.state.record = some c) (hs : x.seen = none) (D h w s a) : W T z ν inlaid m (test enc mat c x b D h w s a) m.book l fun y b' l' =>
    Post T z ν inlaid enc m { m.state with procs := m.state.procs.set n y.2 } b' l' := by
  have F := S.procs n x hx
  have hm := List.mem_of_getElem? hx
  unfold test
  refine .gives (gives_signed enc b.sid h s) fun l₁ a₁ => ?_
  split
  · refine .pure ?_
    rw [show m.state.procs.set n x = m.state.procs from by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; exact List.set_getElem_self h]
    exact Post.same S a₁
  rename_i h₁
  refine .gives (gives_opened _ _ b D h w) fun l₂ a₂ => ?_
  have a₂ := a₁.trans a₂
  dsimp only
  split
  · exact .pure (Post.moved S hx hb a₂ ⟨rfl, rfl, List.prefix_refl _, rfl, rfl⟩ rfl (.inl rfl) (.inl rfl) (fun _ => rfl) fun V h => ⟨V, h, rfl⟩)
  rename_i h₂
  obtain ⟨op, own⟩ := not_not.1 h₂
  refine .gives (Gives.each fun i => .elim (w i) (.pure none) fun e _ => gives_unmask F.honest.1 b i e (a i)) fun l₃ a₃ => ?_
  have a₃ := a₂.trans a₃
  generalize hk : (fun i => (w i).elim none fun e => unmaskV T z ν inlaid m x b i e (a i)) = keys
  refine W.or_clash fun hc => ?_
  have good (i) (hi : i ∉ p.C) (hw : (w i).isSome) : ∃ y, Dealer m.state b.sid i y ∧ keys i = some (y.out x.party) := by
    have ne : i ≠ x.party := by rintro rfl; rw [op.2.2.1] at hw; cases hw
    cases hh : h i with
    | none => have := op.2.2.2 i; rw [hh] at this; rw [this.2] at hw; cases hw
    | some k =>
      have := not_not.1 h₁ i; rw [hh] at this
      obtain ⟨y, hy, ho⟩ := S.head he a₃ hc hi (.inl (.inl ⟨i, k, hh, rfl⟩)) this
      obtain ⟨yb, -, e, -⟩ := S.parcel a₃ hc hm hb hy (ho.trans hh.symm) ne (.inl (.inr (.inl ⟨i, rfl⟩))) op
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
      obtain ⟨n', -, F'⟩ := S.fine hy.1
      refine ⟨y, hy, ?_⟩
      rw [← hk]; dsimp only
      rw [hv, Option.elim_some, S.unmask hm hb hi (e.symm.trans hv), ← hy.2.1, ← (F'.dealt b yb).1]
  have keysOk : ∀ b' ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ keys i, ∃ y, Dealer m.state b'.sid i y ∧ y.out x.party = k := fun b' hb' i hi k hk' => by
    cases hb.symm.trans hb'
    have : (w i).isSome := by
      rw [← hk] at hk'; cases hw : w i with
      | none => simp [hw] at hk'
      | some _ => rfl
    obtain ⟨y, hy, e⟩ := good i hi this
    exact ⟨y, hy, Option.some.inj (e.symm.trans hk')⟩
  have fin {l' A} (af : After T l l' A) (y : Proc p π) (fix : y = { x with keys, points := y.points, seen := y.seen, halted := y.halted })
      (mono : x.halted = true → y.halted = true) (seen : ∀ V ∈ y.seen, ∀ i ∈ V.D, i = y.party ∨ (y.keys i).isSome) :
      Post T z ν inlaid enc m { m.state with procs := m.state.procs.set n y } m.book l' :=
    Post.touch S af hx ⟨rfl, rfl, List.prefix_refl _, S.forged, fun _ => id, rfl⟩ (fun _ => .inl)
      (by rw [fix]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun h => by simp [h] at hb)
      (by rw [fix]; exact F.objected) (by rw [fix]; exact keysOk) (by rw [fix]; exact ⟨fun _ => id, fun _ _ _ => .inl⟩) mono seen (by rw [fix]; exact fun _ => .inl)
  split
  · refine (W.signs _ F.honest.1 _ _ _ _).bind fun σ b₄ l₄ ⟨a₄, e₄, s₄⟩ => .pure ?_
    have late (i) (hi : keys i = none ∧ (w i).isSome) : i ∈ p.C := by
      by_contra hi'; obtain ⟨y, -, e⟩ := good i hi' hi.2; rw [hi.1] at e; cases e
    refine Post.touch S (a₃.trans a₄) hx ⟨rfl, rfl, List.prefix_refl _, S.forged, fun _ => id, e₄⟩ (fun a ha => (s₄ a ha).imp id ?_)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun h => by simp [h] at hb) (union_subset F.objected fun i hi => ?_)
      F.keys ⟨fun _ => id, fun _ _ _ => .inl⟩ id F.seen fun _ => .inl
    · rintro ⟨i, hi, rfl, hl⟩
      have := (mem_filter.1 hi).2
      exact ⟨F.honest.1, _, _, rfl, c, hr, i, late i ⟨this.1, this.2.1⟩, hl⟩
    · have := (mem_filter.1 hi).2
      exact late i ⟨this.1, this.2.1⟩
  refine .gives (Gives.each (a := fun i => match keys i, w i with
    | some k, some a => spread (rows x.job b.M) (rd T z ν inlaid m (.stream k b.sid i x.party)) + embed (rows x.job b.M) a.item
    | _, _ => if i = x.party then x.mine else 0) (A := fun _ => ∅) fun i => ?_) fun l₄ a₄ => ?_
  · cases keys i <;> cases w i <;> first | exact .pure _ | exact (Gives.ask _).map _
  split
  · rename_i pass
    split
    · exact .gives (.pure _) fun l₅ a₅ => .last ((Gives.hash _).map _) fun l₆ a₆ => fin (((a₃.trans a₄).trans a₅).trans a₆) _ rfl id fun V h i hi => by
        cases h; exact (pass i hi).1.symm
    · exact .gives ((Gives.hash _).map _) fun l₅ a₅ => .last ((Gives.hash _).map _) fun l₆ a₆ => fin (((a₃.trans a₄).trans a₅).trans a₆) _ rfl id fun V h i hi => by
        cases h; exact (pass i hi).1.symm
  · exact .pure (fin (a₃.trans a₄) _ rfl (fun _ => rfl) fun V h => by rw [hs] at h; cases h)
end Gyre.Keyed.Typed.Lifted
