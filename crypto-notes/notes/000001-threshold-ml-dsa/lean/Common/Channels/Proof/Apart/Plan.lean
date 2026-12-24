import Common.Channels.Statement.Apart
import Common.Channels.Proof.Core
/-! # The plan of the proof for cut sides

The program around the channels also cuts sides. The parties' code on split streams is compared with their code on common
streams behind a layer `wrap`, which drops the replies that a cut side would test and remakes its messages. -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

abbrev Call (Γ : Suite ρ) := Core Γ ⊕ Cut Γ
abbrev Call.Ans : Call Γ → Type := Two Core.Ans fun _ => Unit
abbrev Around (O : Type) (RO : O → Type) (Γ : Suite ρ) := Prog (O ⊕ Call Γ) (Two RO Call.Ans)
abbrev Points (Γ : Suite ρ) := Point Γ → Option Γ.Stream
variable (bad : τ.Id → Prop)

/-! ## The parties' code on split streams -/
/-- The streams as the caller `c` reads them. -/
def sided (cut : Cut Γ) (c : Option τ.Id) : Γ.Source Empty fun _ => Unit :=
  ⟨Points Γ, fun _ => none, fun h x T => lookup T (c.filter (cut · h), h, x)⟩
structure SplitSt (Γ : Suite ρ) where
  (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (net : Γ.Net) (tab : Points Γ) (cut : Cut Γ)
def SplitSt.init : SplitSt Γ := ⟨fun _ => .init Γ, fun _ => none, .init Γ, fun _ => none, ⊥⟩
def SplitSt.run {β : Type} (s : SplitSt Γ) (c : Option τ.Id) (p : Γ.Code β) : Draws (β × SplitSt Γ) :=
  (fun r => (r.1, { s with net := r.2.1, tab := r.2.2 })) <$> p.serve (serve (sided s.cut c) bad c) (s.net, s.tab)
/-- `realCore` on split streams. With `stop`, a reply that a cut side would test is dropped. -/
def splitCore (stop : Bool) : (x : Call Γ) → SplitSt Γ → Draws (x.Ans × SplitSt Γ)
  | .inr p, s => pure ((), { s with cut := s.cut ⊔ p })
  | .inl (.hear i e), s => if bad i then pure (False, s) else let e := if stop then screen bad s.cut i e else e
      (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$>
        s.run bad i (hear i (s.loc i) e)
  | .inl (.emit i n x), s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> s.run bad i (Suite.emit i n ((s.cur i).getD .none) (s.loc i) x)
  | .inl (.prim c y), s => if ∀ i ∈ c, bad i then s.run bad c (.ask y .ret) else pure (y.idle, s)

/-! ## The layer that hides the cuts -/
/-- With `fresh`, a cut party commits to a uniform value. -/
def veil {Q : Type} {R : Q → Type} (fresh : Bool) (c : Cut Γ) (i : τ.Id) : Act ρ ρ.V ρ.D → Prog Q R (Act ρ ρ.V ρ.D)
  | .commit a δ => if fresh ∧ Lonely bad c i a then .commit a <$> sample (unif ρ.D) else pure (.commit a δ)
  | x => pure x
abbrev Wrap (Γ : Suite ρ) := Extra Γ × (τ.Id → Option Γ.Proof)
def Wrap.init : Wrap Γ := (⟨⊥, fun _ => none⟩, fun _ => none)
def wrap (fresh : Bool) : (x : O ⊕ Call Γ) → Wrap Γ → Channels.Around O RO Γ (Two RO Call.Ans x × Wrap Γ)
  | .inl y, w => .ask (.inl y) fun r => .ret (r, w)
  | .inr (.inr p), w => pure ((), { w.1 with cut := w.1.cut ⊔ p }, w.2)
  | .inr (.inl (.hear i e)), w => let e := screen bad w.1.cut i e
      .ask (.inr (.hear i e)) fun ok => .ret (ok, w.1, update w.2 i (if ok then some e else none))
  | .inr (.inl (.emit i n x)), w => do
      let m ← (.ask (.inr (.emit i n (← veil bad fresh w.1.cut i x))) .ret : Channels.Around O RO Γ Γ.Msg)
      (fun r => (r.1, r.2, w.2)) <$> remake bad i ((w.2 i).getD .none) w.1 x.head m
  | .inr (.inl (.prim c y)), w => .ask (.inr (.prim c y)) fun r => .ret (r, w)
def wrapped (fresh : Bool) (Z : Around O RO Γ Prop) : Channels.Around O RO Γ Prop := Prod.fst <$> Z.serve (wrap bad fresh) .init

/-! ## The program around the channels -/
variable {P : Protocol τ O RO ρ} (M : Model P.onBoard)
def raise {β : Type} (p : Channels.Around O RO Γ β) : Around O RO Γ β :=
  p.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (.inl y)) .ret
def outer : (x : Move (Real P Γ) ⊕ Cut Γ) → Outer P → Around O RO Γ (Two Move.Reply (fun _ => Unit) x × Outer P)
  | .inl x, g => raise (Channels.outer bad M x g)
  | .inr p, g => .ask (.inr (.inr p)) fun r => .ret (r, g)
def around (C : Finset τ.Id) (win : LogGoal P α) (A : Cutter P Γ α) : Around O RO Γ Prop := do
  let (pub, state, shared) ← raise (lift P.setup)
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i, .init Γ) else none)).serve (outer (· ∈ C) M)
    ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩
  raise (lift (win a g.log))
def hears : O ⊕ Call Γ → Bool | .inr (.inl (.hear ..)) => true | _ => false

/-! ## The steps -/
variable (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Cutter P Γ α)
def GlueSplit : Prop := E.law (aside (fun _ => unif Γ.Stream) (game M C win A)) True ≤
  chance E (splitCore (· ∈ C) false) .init (around M C win A)
def Stops (E : Env O RO) (Γ : Suite ρ) : Prop := ∀ (bad : τ.Id → Prop) (Z : Around O RO Γ Prop) (n : ℕ), Z.Calls hears n →
  chance E (splitCore bad false) .init Z ≤ chance E (splitCore bad true) .init Z + n / Fintype.card Γ.Tag
def Remade (E : Env O RO) (Γ : Suite ρ) : Prop := ∀ (bad : τ.Id → Prop) (Z : Around O RO Γ Prop),
  chance E (splitCore bad true) .init Z ≤ chance E (realCore bad) .init (wrapped bad true Z)
def Unseen (E : Env O RO) (Γ : Suite ρ) : Prop := ∀ (bad : τ.Id → Prop) (Z : Around O RO Γ Prop),
  chance E (idealCore bad) .init (wrapped bad true Z) ≤ chance E (idealCore bad) .init (wrapped bad false Z)
def GlueIdeal : Prop := ∀ b, (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) →
  chance E (idealCore (· ∈ C)) .init (wrapped (· ∈ C) false (around M C win A)) ≤ E.law (M.game C win.onBoard (simulator b A)) True
def GlueBudget : Prop := ∀ n q b, Budget A n q b → (around M C win A).Calls hears n ∧
  (wrapped (· ∈ C) true (around M C win A)).Spent weight (q + n * (b + ρ.N)) ∧ (wrapped (· ∈ C) true (around M C win A)).Calls isHear n
end Common.Channels.Apart
