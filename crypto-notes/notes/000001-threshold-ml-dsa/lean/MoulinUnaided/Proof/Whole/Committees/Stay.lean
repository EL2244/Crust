import MoulinUnaided.Whole.Digest.Lines
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ σ₀ I Q α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable (B : Stack G It Pad Share Long σ₀ R)

variable (A : P → Codes G It Pad Share Long) (nb : ℕ) (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
structure All (G : Setup) (It : Type) (Λ : Many n R α) where (born : List ℕ) (lines : St G It Λ)
def Admits (p : P) (s : All G It Λ) (x : Fin (n + 1)) : Turn G It B.Other → Prop
  | .start _ t name => match t.kind with
    | .make ρ => route (s.born.idxOf ρ) ρ = some x
    | _ => ∀ x' ≠ x, ¬ Holds B A p (s.lines x').1 name.1
  | _ => True
def births {T : Kinds} (l : List ℕ) : Turn G It B.Other → Done T → List ℕ
  | .start _ ⟨.make ρ⟩ _, .started => if ρ ∈ l then l else l ++ [ρ]
  | _, _ => l
def host {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) :
    (y : Call n B) → All G It Λ → Prog Q' R' (y.Reply × All G It Λ) :=
  let line (x : Fin (n + 1)) (y : DigestLayer.Call B) (s : All G It Λ) : Prog Q' R' (y.Reply × All G It Λ) :=
    (fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
      (ofCoins (layer (A p) B nb y (s.lines x).1)).serve (serve x) (s.lines x).2
  fun | .pass x y off, s => if Admits B A route Λ p s x y then
          (fun r => ((r.1.1, widen x r.1.2), { r.2 with born := births B s.born y r.1.2 })) <$> line x (.pass y off) s
        else pure (((none, (s.lines x).1), .nothing), s)
      | .book x, s => line x .book s
      | .free y, s => line 0 (.free y) s
abbrev atop (last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) :
    Layer (P × Unit) (Call.Reply (n := n) B) α P Nothing Bool where
  σ := P × All G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first p := pure ((p, ()), p, ⟨[], start Λ⟩)
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A nb route Λ Λ.host s.1 y s.2
  last a s := last s.1 a s.2
abbrev game := atop B A nb route Λ fun p a s =>
  (· || decide (Cross B A p (s.lines · |>.1) ∨ ∃ x, (s.lines x).1.Lost (A p) B)) <$>
    (List.finRange (n + 1)).anyM fun x => Λ.last x a (s.lines x).2
def sight : Sight (net (n := n) B A) (P × All G It Λ) :=
  let one := Lines.sight B A Λ S
  { logged := fun z => one.logged (z.1, z.2.1, z.2.2.lines)
    sealed := fun z => one.sealed (z.1, z.2.lines)
    refit := fun y t k π r => let o := one.refit y t k π (r.1, r.2.1, r.2.2.lines); (o.1, r.2.1, { r.2.2 with lines := o.2.2 }) }

variable (μ : PMF κ) (par : κ → P)
def drawn (L : Layer (P × Unit) (Call.Reply (n := n) B) α P Nothing Bool) :
    Game ((P × Unit) × κ) (Call.Reply (n := n) B) α := { L with
  first := fun _ => do let k ← sample μ; let y ← L.first (par k); pure ((y.1, k), y.2) }
def finds (X : (P × Unit) × κ → Prog (Call n B) (Call.Reply (n := n) B) α) : ℝ :=
  (drawn B μ par (atop B A nb route Λ fun p _ s => pure (decide ((A p).Collides
    ((A p).found ((List.finRange (n + 1)).flatMap fun x => (s.lines x).1.hashed (A p) B)))))).chance X
def others (ask : (z : Λ.Z) → Prog Q R (Λ.V z)) (x : Fin (n + 1)) :
    Layer ((P × Unit) × κ) (Call.Reply (n := n) B) α Unit R α where
  σ := P × All G It Λ
  Z := Empty
  V := Nothing
  ν z := z.elim
  first _ := (fun k => (((par k, ()), k), par k, ⟨[], start Λ⟩)) <$> sample μ
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A nb route Λ (fun x' q t =>
    if x' = x ∨ B.free q then (·, t) <$> call (Sum.inl q) else (Λ.host x' q t).via fun
      | .inl e => e.elim
      | .inr z => (ask z).via fun q => call (Sum.inl q)) s.1 y s.2
  last a _ := pure a

def Each (p : ∀ {G It Pad Share Long P Q α σ₀ n} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
    [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R), (P → Codes G It Pad Share Long) → ℕ → (ℕ → ℕ → Option (Fin (n + 1))) →
    (Λ : Many n R α) → (∀ x, Reach B (Λ.σ x)) → Prop) : Prop :=
  ∀ (G : Setup) (It Pad Share Long P Q α σ₀ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
    [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long) nb route
    (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x)), G.Ok → (∀ p, (A p).Ok ∧ Splits (A p) B) →
    (∀ x, ∃ Good view Has, (on B (S x)).Lawful (Λ.at x) Good view Has) → p B A nb route Λ S
def Netted : Prop := Each fun B A nb route Λ S => ∀ p,
  let Γ : Game _ _ _ := { game B A nb route Λ with first := fun _ => (game B A nb route Λ).first p }
  ∃ g : Ghost (sight B A Λ S).tabled, Lawful (Pairwise.below Γ) 0 g ∧ ∀ a z, g.lost z → Γ.fin a z = 1
def Parts : Prop := Each fun {_ _ _ _ _ _ _ _ _ n} {_} _ _ _ _ _ _ B A nb route Λ _ => ∀ (κ : Type) (μ : PMF κ) par ask X, Shares B Λ ask →
  (drawn B μ par (game B A nb route Λ)).chance X ≤ finds B A nb route Λ μ par X + (n + 1) * nb ^ 2 / 2 ^ 512 +
    ∑ x, (Λ.at x).chance ((others B A nb route Λ μ par ask x).run X)
def Passing : Prop := ∀ (G : Setup) (It Pad Share Long P Q α σ₀ κ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long)
  nb route (Λ : Many n R α) (μ : PMF κ) par ask x m c,
  (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) → B.look.Calls B.free 0 → B.look.Calls (!B.free ·) m →
  (∀ x q s, ¬ B.free q → Law.Calls (fun _ => true) (Λ.host x q s) c) → (∀ z, Law.Calls B.free (ask z) 1 ∧ Law.Calls (!B.free ·) (ask z) 0) →
  let L := others B A nb route Λ μ par ask x
  (∃ ans, L.Reads (Call.isOra B) B.free (fun _ => ()) ans id) ∧
  L.Steps (Call.isOra B) (Sum.elim B.free fun _ => true) (fun _ => True) (3 * m * c) ∧
  L.Steps (Call.isOra B) (onBelow (!B.free ·)) (fun _ => True) (3 * m) ∧ (net (n := n) B A).Costs 0 1
end MoulinUnaided.Whole.DigestLayer.Lines.Stay
