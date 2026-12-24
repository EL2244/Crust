import Refine.MoulinUnaided.Strict.Proof.Same
/-! # Two sets of machines that take the same steps while an invariant holds -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels Refine.Feed Classical Function

/-- The program makes no call that c marks. -/
structure Never {Q α : Type} {R : Q → Type} (c : Q → Bool) (p : Prog Q R α) : Prop where (calls : p.Calls c 0)
namespace Never
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}
theorem pure (a : α) : Never (R := R) c (pure a) := ⟨trivial⟩
theorem ask {x} {k : R x → Prog Q R α} (h : c x = false) (e : ∀ r, Never c (k r)) : Never c (.ask x k) :=
  ⟨by rw [Prog.Calls, h]; exact ⟨le_rfl, fun r => (e r).1⟩⟩
theorem of_ask {x} {k : R x → Prog Q R α} (h : Never c (.ask x k)) : c x = false ∧ ∀ r, Never c (k r) :=
  ⟨by have := h.1.1; revert this; cases c x <;> simp, fun r => ⟨Nat.zero_sub _ ▸ h.1.2 r⟩⟩
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (e : Never c p) (e' : ∀ a, Never c (f a)) : Never c (p >>= f) := by
  induction p with
  | ret a => exact e' a
  | draw _ _ ih => exact ⟨fun b => (ih b ⟨e.1 b⟩).1⟩
  | ask _ _ ih => exact .ask e.of_ask.1 fun r => ih r (e.of_ask.2 r)
theorem map {p : Prog Q R α} (f : α → β) (e : Never c p) : Never c (f <$> p) := e.bind fun _ => .pure _
theorem via {p : Prog Q R α} {v : (x : Q) → Prog Q' R' (R x)} (e : Never c p) (hv : ∀ x, c x = false → Never c' (v x)) : Never c' (p.via v) := by
  induction p with
  | ret a => exact .pure a
  | draw _ _ ih => exact ⟨fun b => (ih b ⟨e.1 b⟩).1⟩
  | ask x _ ih => exact (hv x e.of_ask.1).bind fun r => ih r (e.of_ask.2 r)
theorem none (p : Prog Q R α) : Never (fun _ => false) p := by
  induction p with
  | ret a => exact .pure a
  | draw _ _ ih => exact ⟨fun b => (ih b).1⟩
  | ask _ _ ih => exact .ask rfl ih
theorem near {O σ σ' : Type} {RO : O → Type} {E : Env O RO} {ora : (z : O) → Prog Q' R' (RO z)} {L : σ → σ' → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')}
    (hh : ∀ x g g', c x = false → L g g' → Near E ora (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (h x g) (h' x g')) {p : Prog Q R α} (e : Never c p)
    {g g'} (l : L g g') : Near E ora (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (p.serve h g) (p.serve h' g') := by
  induction p generalizing g g' with
  | ret a => exact .pure ⟨rfl, l⟩
  | draw d _ ih => exact .draw d fun b => ih b ⟨e.1 b⟩ l
  | ask x _ ih =>
    refine (hh x _ _ e.of_ask.1 l).bind ?_
    rintro ⟨r, _⟩ ⟨_, _⟩ ⟨rfl, l⟩
    exact ih r (e.of_ask.2 r) l
end Never
theorem Same.near' {Q O α : Type} {R : Q → Type} {RO : O → Type} {E : Env O RO} {ora : (z : O) → Prog Q R (RO z)} {P : α → Unit → Prop} {p p' : Prog Q R α} {g}
    (e : Same .free P p p' g) : Near E ora (fun a a' => a = a' ∧ P a ()) p p' := by
  induction e with
  | ret h => exact .pure ⟨rfl, h⟩
  | ask _ _ ih => exact .ask _ fun r => ih r _ rfl
  | @draw β d k k' g _ ih =>
    intro σ h hk s t γ f f' hf
    show ((d.bind _).bind f) = (d.bind _).bind f'
    rw [PMF.bind_bind, PMF.bind_bind]
    exact bind_congr_support _ fun b hb => ih b hb σ h hk s t γ f f' hf

variable {τ : Types} {O₀ O X α : Type} {RO₀ : O₀ → Type} {RO : O → Type} {RX : X → Type} {E : Env O₀ RO₀}
section
variable {S : Scheme τ O RO} {St : Type} {first : τ.Id → S.State → St}
  {f f' : τ.Id → ℕ → Command τ ⊕ S.In → S.Coins → St → Prog (O ⊕ S.Ask) (Two RO S.Ans) ((S.Out × List (Note τ)) × St)}
  (W : S.Shared → Prop) (I : τ.Id → St → S.Shared → Prop)
structure Joint (g : Config (Code.scheme ⟨St, first, f⟩)) (g' : Config (Code.scheme ⟨St, first, f'⟩)) : Prop where
  log : backLog g.log = backLog g'.log
  state : g.state = g'.state
  shared : g.shared = g'.shared
  whole : W g.shared
  sound : ∀ i, I i (g.state i) g.shared
variable {W I} (M : Model S) {g : Config (Code.scheme ⟨St, first, f⟩)} {g' : Config (Code.scheme ⟨St, first, f'⟩)} (e : Joint W I g g')
  {ora : (z : O₀) → Prog O RO (RO₀ z)}
include e
theorem Joint.corrupt : g'.log.Corrupt = g.log.Corrupt := by rw [← corrupt_back, ← e.log, corrupt_back]
theorem Joint.step (i k x) (h : ∀ bad r s z, W z → I i s z → Same .free (fun y _ => W y.2 ∧ I i y.1.2 y.2 ∧ ∀ j s, I j s z → I j s y.2)
      ((f i k x r s).serve (S.link bad i) z) ((f' i k x r s).serve (S.link bad i) z) ()) :
    Near E ora (fun r r' => r.1 = r'.1 ∧ Joint W I r.2 r'.2) ((modelWith _ M).answer (.step i k x) g) ((modelWith ⟨St, first, f'⟩ M).answer (.step i k x) g') := by
  have hs : g'.log.Started = g.log.Started := by rw [← started_back, ← e.log, started_back]
  have ha : (modelWith _ M).allows g'.log = (modelWith _ M).allows g.log := congrArg M.allows e.log.symm
  simp only [Model.answer, e.corrupt, hs, ha]
  refine Near.ite (fun _ => ?_) fun _ => .pure ⟨rfl, e⟩
  rw [link_eq, link_eq, ← e.state, ← e.shared]
  refine Near.right _ fun r => Near.bind (Same.near' (h _ r _ _ e.whole (e.sound i))) ?_
  rintro ⟨⟨y, s⟩, z⟩ _ ⟨rfl, w, snd, sub⟩
  refine .pure ⟨rfl, congrArg (·.add (.step i k x y.1 y.2)) e.log, rfl, rfl, w, fun j => ?_⟩
  by_cases ij : j = i
  · subst ij; simpa only [update_self] using snd
  · simpa only [update_of_ne ij] using sub j _ (e.sound j)
theorem Joint.ideal (d x) (h : ∀ bad z, W z → Sure .free (fun y _ => W y.2 ∧ ∀ j s, I j s z → I j s y.2) (S.ideal bad d x z) ()) :
    Near E ora (fun r r' => r.1 = r'.1 ∧ Joint W I r.2 r'.2) ((modelWith _ M).answer (.ideal d x) g) ((modelWith ⟨St, first, f'⟩ M).answer (.ideal d x) g') := by
  simp only [Model.answer, e.corrupt]
  refine Near.ite (fun _ => ?_) fun _ => .pure ⟨rfl, e⟩
  rw [← e.shared]
  refine Near.bind (Same.near' (h g.log.Corrupt g.shared e.whole)) ?_
  rintro r _ ⟨rfl, w, k⟩
  exact .pure ⟨rfl, e.log, e.state, rfl, w, fun j => k j _ (e.sound j)⟩
end

variable [LinearOrder τ.Id] {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
theorem plain_back (c : Code (Unkeyed P Γ)) (w : Log c.scheme) : c.plain w = plain (backLog w) := by
  simp only [plain, Code.plain, backLog, List.map_map]; congr 2; funext x; cases x <;> rfl
def marked (ok : Command τ ⊕ P.In × Γ.Proof → Prop) : Move (Real P Γ) ⊕ X → Bool | .inl (.step _ _ x) => decide ¬ ok x | _ => false
theorem readGame_same {St first f f'} {W : (Unkeyed P Γ).Shared → Prop} {I : τ.Id → St → (Unkeyed P Γ).Shared → Prop} {ok} (M : Model (Unkeyed P Γ))
    (o : (z : O₀) → Prog O RO (RO₀ z)) (C) (win : LogGoal P α) (A : Beside P Γ RX α) (brief : ∀ w, Never (marked ok) (A w))
    (h₀ : Sure .free (fun r _ => W (r.2.2, .init Γ, ()) ∧ ∀ i, I i (first i (r.2.1 i, .init Γ)) (r.2.2, .init Γ, ())) P.setup ())
    (h₁ : ∀ i k x, ok x → ∀ bad r s z, W z → I i s z → Same .free (fun y _ => W y.2 ∧ I i y.1.2 y.2 ∧ ∀ j s, I j s z → I j s y.2)
      ((f i k x r s).serve ((Unkeyed P Γ).link bad i) z) ((f' i k x r s).serve ((Unkeyed P Γ).link bad i) z) ())
    (h₂ : ∀ d x bad z, W z → Sure .free (fun y _ => W y.2 ∧ ∀ j s, I j s z → I j s y.2) ((Unkeyed P Γ).ideal bad d x z) ()) :
    Near E (fun z => (o z).via fun y => .ask (.inl (.inl y)) .ret) Eq (Code.readGame ⟨St, first, f⟩ (modelWith _ M) C win A)
      (Code.readGame ⟨St, first, f'⟩ (modelWith _ M) C win A) := by
  have named (i z) : ((o z).via fun y => (.ask (.inl y) .ret : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) _)).via
      (naming (RX := RX) i) = (o z).via fun y => .ask (.inl (.inl y)) .ret := by rw [via_via]; rfl
  refine Near.bind (Same.near' (h₀.via fun x _ _ => Same.free _)) ?_
  rintro ⟨pub, st, z⟩ _ ⟨rfl, k₁, k₂⟩
  refine Near.bind ((brief _).near (L := Joint W I) ?_ ?_) ?_
  · rintro ((z | ⟨i, k, x⟩ | i | ⟨d, x⟩) | y) g g' hx e
    · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
    · exact (e.step M i k x (h₁ i k x (not_not.1 (of_decide_eq_false hx)))).via (naming (RX := RX) (some i)) (named _)
    · exact .pure ⟨rfl, e⟩
    · exact (e.ideal M d x (h₂ d x)).via (naming (RX := RX) none) (named _)
    · exact Near.ask _ fun _ => .pure ⟨rfl, e⟩
  · exact ⟨by simp only [backLog, List.map_map]; rfl, rfl, rfl, k₁, k₂⟩
  rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
  show Near E _ Eq ((win a (Code.plain _ g.log)).via _) ((win a (Code.plain _ g'.log)).via _)
  rw [plain_back, plain_back, e.log]; exact .refl _
end Refine.MoulinUnaided.Strict
