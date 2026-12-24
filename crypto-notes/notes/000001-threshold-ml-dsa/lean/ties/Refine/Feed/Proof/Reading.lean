import Refine.Feed.Reading
import Refine.Feed.Proof.Game
/-! # The game with named readers has one distribution on machines that are near -/
noncomputable section
namespace Refine.Feed
open Common Common.Threshold Common.Channels Classical Function
variable {τ : Types} {O₀ O X α : Type} {RO₀ : O₀ → Type} {RO : O → Type} {RX : X → Type} {E : Env O₀ RO₀}

theorem via_serve {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} (p : Prog O RO β) (f : (y : O) → Prog Q R (RO y))
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (y : O) → Prog Q' R' (RO y)) (e : ∀ y t, (f y).serve h t = (·, t) <$> g y) (t : σ) :
    (p.via f).serve h t = (·, t) <$> p.via g := by
  rw [serve_via]; simp only [e]; exact serve_still g p t
theorem Near.pr {p p' : Prog O₀ RO₀ Prop} (e : Near E (fun z => call z) Eq p p') : E.Pr p = E.Pr p' := by
  have k (q : Prog O₀ RO₀ Prop) : q.serve (fun x (s : Unit) => (·, s) <$> call x) () = (·, ()) <$> q := by
    rw [serve_still (fun x => call x)]; congr 1
    induction q with
    | ret => rfl
    | draw d k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) (congrArg E.start.bind (funext fun t => ?_))
  have := e Unit (fun x s => (·, s) <$> call x) (fun z s => serve_call _ _ _) () t Prop (fun r => .pure r.1.1) (fun r => .pure r.1.1)
    fun _ _ r => congrArg PMF.pure r.1
  rw [k, k, lawWith_map, lawWith_map, PMF.bind_map, PMF.bind_map] at this
  exact this

section
variable {S : Scheme τ O RO} {c : Code S} {M : Model S} {Rel : τ.Id → S.State → c.State → Prop} (o : (z : O₀) → Prog O RO (RO₀ z))
theorem step_near (h : ∀ i n x r s s', Rel i s s' → Near E (fun z => (o z).via fun y => oracle S y)
      (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) (S.step i n x r s) (c.step i n x r s'))
    (i n x) {g : Config S} {g' : Config c.scheme} (e : Linked Rel g g') :
    Near E o (fun r r' => r.1 = r'.1 ∧ Linked Rel r.2 r'.2) (M.answer (.step i n x) g) ((modelWith c M).answer (.step i n x) g') := by
  obtain ⟨w, st, z⟩ := g
  obtain ⟨w', st', z'⟩ := g'
  obtain ⟨rfl, hs, rfl⟩ : w = backLog w' ∧ (∀ i, Rel i (st i) (st' i)) ∧ z = z' := ⟨e.log, e.state, e.shared⟩
  simp only [Model.answer, corrupt_back, started_back]
  by_cases k : ¬ w'.Corrupt i ∧ M.allows (backLog w') i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)
  · rw [if_pos k, if_pos (by exact k), link_eq]
    refine Near.right (sample S.coins) fun r => Near.bind
      ((h i n x r _ _ (hs i)).serve (S.link w'.Corrupt i) (ora' := o) (fun y t => ?_) z) ?_
    · rw [via_serve (o y) _ _ (fun y => call y) (fun _ _ => rfl)]
      congr 1
      induction o y with
      | ret => rfl
      | draw d k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
    rintro ⟨⟨y, s⟩, u⟩ ⟨⟨_, s'⟩, _⟩ ⟨⟨rfl, a⟩, rfl⟩
    refine .pure ⟨rfl, rfl, fun j => ?_, rfl⟩
    by_cases ij : j = i
    · subst ij; simpa only [update_self] using a
    · simpa only [update_of_ne ij] using hs j
  · rw [if_neg k, if_neg (by exact k)]; exact .pure ⟨rfl, e⟩
theorem ideal_near (d x) {g : Config S} {g' : Config c.scheme} (e : Linked Rel g g') :
    Near E o (fun r r' => r.1 = r'.1 ∧ Linked Rel r.2 r'.2) (M.answer (.ideal d x) g) ((modelWith c M).answer (.ideal d x) g') := by
  obtain ⟨w, st, z⟩ := g
  obtain ⟨w', st', z'⟩ := g'
  obtain ⟨rfl, hs, rfl⟩ : w = backLog w' ∧ (∀ i, Rel i (st i) (st' i)) ∧ z = z' := ⟨e.log, e.state, e.shared⟩
  simp only [Model.answer, corrupt_back]
  split_ifs
  · exact Near.right (S.ideal w'.Corrupt d x z) fun _ => .pure ⟨rfl, rfl, hs, rfl⟩
  · exact .pure ⟨rfl, e⟩
end

variable [LinearOrder τ.Id] {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ} {State : Type} {first : τ.Id → P.State → State}
  {step : τ.Id → ℕ → Command τ ⊕ P.In → P.Coins → State →
    Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) ((P.Out × List (Note τ)) × State)}
  {Rel : τ.Id → P.State → State → Prop} (o : (z : O₀) → Prog O RO (RO₀ z))
  (h₁ : ∀ i n x r s s', Rel i s s' → Near E (fun z => (o z).via fun y => .ask (.inl (.inl y)) .ret)
    (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) (P.step i n x r s) (step i n x r s'))
include h₁
theorem unkeyed_near (i n x r) (s : (Unkeyed P Γ).State) (s' : (Code.unkeyed P Γ State first step).State) (e : Rel i s.1 s'.1 ∧ s.2 = s'.2) :
    Near E (fun z => ((o z).via fun y => .ask (.inl y) .ret).via fun y => oracle (Unkeyed P Γ) y)
      (fun y y' => y.1 = y'.1 ∧ Rel i y.2.1 y'.2.1 ∧ y.2.2 = y'.2.2) ((Unkeyed P Γ).step i n x r s)
      ((Code.unkeyed P Γ State first step).step i n x r s') := by
  obtain ⟨s, l⟩ := s; obtain ⟨s', _⟩ := s'; obtain ⟨e, rfl⟩ := e
  have same (ok e) : Protocol.inStep (RO' := Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream)
      { P with State := State, setup := (fun r => (r.1, fun i => first i (r.2.1 i), r.2.2)) <$> P.setup, step := step } Γ
      (fun x => .ask (.inl x) .ret) ok e = P.inStep Γ (fun x => .ask (.inl x) .ret) ok e := by
    funext y t; rcases y with (y | y) | y <;> rfl
  refine Near.right _ fun ⟨ok, l⟩ => ?_
  dsimp only
  rw [same]
  refine ((h₁ i n _ r s s' e).serve (P.inStep (RO' := Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream) Γ (fun x => .ask (.inl x) .ret) ok _)
    (fun z t => ?_) []).bind ?_
  · rw [via_via]; exact via_serve _ _ _ _ (fun _ _ => rfl) t
  rintro ⟨⟨y, s⟩, acts⟩ ⟨⟨_, s'⟩, _⟩ ⟨⟨rfl, e⟩, rfl⟩
  exact Near.right _ fun _ => .pure ⟨rfl, e, rfl⟩
/-- **The two games are near.** -/
theorem readGame_near (h₀ : ∀ i s, Rel i s (first i s)) (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Beside P Γ RX α) :
    Near E (fun z => (o z).via fun y => .ask (.inl (.inl y)) .ret) Eq (readGame M C win A)
      ((Code.unkeyed P Γ State first step).readGame (modelWith _ (wired M)) C win A) := by
  let c := Code.unkeyed P Γ State first step
  let R (i : τ.Id) (s : (Unkeyed P Γ).State) (s' : c.State) : Prop := Rel i s.1 s'.1 ∧ s.2 = s'.2
  have named (i z) : ((o z).via fun y => (.ask (.inl y) .ret : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) _)).via
      (naming (RX := RX) i) = (o z).via fun y => .ask (.inl (.inl y)) .ret := by rw [via_via]; rfl
  have one (x : Move (Real P Γ) ⊕ X) (g g') (e : Linked (c := c) R g g') : Near E (fun z => (o z).via fun y => .ask (.inl (.inl y)) .ret)
      (fun r r' => r.1 = r'.1 ∧ Linked (c := c) R r.2 r'.2) (reading (RX := RX) M x g) (c.reading (modelWith c (wired M)) x g') := by
    rcases x with (z | ⟨i, n, x⟩ | i | ⟨d, x⟩) | y
    · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
    · have := (step_near (E := E) (M := wired M) (Rel := R) (fun z => (o z).via fun y => .ask (.inl y) .ret)
        (fun i n x r s s' e => unkeyed_near o h₁ i n x r s s' e) i n x e).via (naming (RX := RX) (some i)) (named _)
      refine Near.of_left (.of_eq (Eq.symm ?_)) this
      show _ = ((call (Move.step (S := Unkeyed P Γ) i n x)).serve _ g).via _
      rw [serve_call]; congr 1
    · exact .pure ⟨rfl, e⟩
    · have := (ideal_near (E := E) (M := wired M) (Rel := R) (fun z => (o z).via fun y => .ask (.inl y) .ret) d x e).via
        (naming (RX := RX) none) (named _)
      refine Near.of_left (.of_eq (Eq.symm ?_)) this
      show _ = ((call (Move.ideal (S := Unkeyed P Γ) d x)).serve _ g).via _
      rw [serve_call]; congr 1
    · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
  have all (p : Prog (Move (Real P Γ) ⊕ X) (Two Move.Reply RX) α) (g g') (e : Linked (c := c) R g g') :
      Near E (fun z => (o z).via fun y => .ask (.inl (.inl y)) .ret) (fun r r' => r.1 = r'.1 ∧ Linked (c := c) R r.2 r'.2)
        (p.serve (reading M) g) (p.serve (c.reading (modelWith c (wired M))) g') := by
    induction p using Prog.induction_do generalizing g g' with
    | hp a => exact .pure ⟨rfl, e⟩
    | hs β l k ih => exact Near.right (sample l) fun b => ih b _ _ e
    | hc x k ih =>
      rw [serve_seq, serve_seq, serve_call, serve_call]
      refine (one x _ _ e).bind ?_
      rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
      exact ih a _ _ e
  refine Near.right _ ?_
  rintro ⟨pub, st, z⟩
  refine (all _ _ _ ⟨congrArg (Log.mk pub) (List.map_map (g := backEvent) (f := .corrupt)).symm, fun i => ⟨h₀ i _, rfl⟩, rfl⟩).bind ?_
  rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
  have : plain g.log = c.plain g'.log := by
    rw [e.log]; simp only [plain, Code.plain, backLog, List.map_map]; congr 2; funext x; cases x <;> rfl
  show Near E _ Eq ((win a (plain g.log)).via _) ((win a (c.plain g'.log)).via _)
  rw [this]; exact .refl _
end Refine.Feed
