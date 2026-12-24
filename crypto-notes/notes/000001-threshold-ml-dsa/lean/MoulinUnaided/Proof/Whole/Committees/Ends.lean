import MoulinUnaided.Whole.Digest.Lines
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ σ₀ I Q α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable (B : Stack G It Pad Share Long σ₀ R)

variable (A : P → Codes G It Pad Share Long) (nb : ℕ) (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
inductive Call (B : Stack G It Pad Share Long σ₀ R) (Λ : Many n R α)
  | pass (x : Fin (n + 1)) (y : Turn G It B.Other) (off : Dealt) | book (x : Fin (n + 1)) | free (y : Q)
  | drop (x : Fin (n + 1))
abbrev Call.Reply : Call B Λ → Type
  | .pass .. => (Option B.Out × Book G It) × Done (chained G It Pad Share Long) | .book _ => Book G It × View G It
  | .free y => Option (R y) | .drop x => Λ.σ x
def Call.isOra : Call B Λ → Bool | .free y => B.free y | _ => false
structure All (G : Setup) (It : Type) (Λ : Many n R α) where (born : List ℕ) (ended : Finset (Fin (n + 1))) (lines : St G It Λ)
def Admits (p : P) (s : All G It Λ) (x : Fin (n + 1)) (y : Turn G It B.Other) : Prop := x ∉ s.ended ∧ match y with
  | .start _ t name => match t.kind with
    | .make ρ => route (s.born.idxOf ρ) ρ = some x
    | _ => ∀ x' ≠ x, ¬ Holds B A p (s.lines x').1 name.1
  | _ => True
def births {T : Kinds} (l : List ℕ) : Turn G It B.Other → Done T → List ℕ
  | .start _ ⟨.make ρ⟩ _, .started => if ρ ∈ l then l else l ++ [ρ]
  | _, _ => l
def host {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Common.Prog Q' R' (R y × Λ.σ x)) (p : P) :
    (y : Call B Λ) → All G It Λ → Common.Prog Q' R' (y.Reply × All G It Λ) :=
  let line (x : Fin (n + 1)) (y : DigestLayer.Call B) (s : All G It Λ) : Common.Prog Q' R' (y.Reply × All G It Λ) :=
    (fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
      (ofCoins (layer (A p) B nb y (s.lines x).1)).serve (serve x) (s.lines x).2
  fun | .pass x y off, s => if Admits B A route Λ p s x y then
          (fun r => ((r.1.1, widen x r.1.2), { r.2 with born := births B s.born y r.1.2 })) <$> line x (.pass y off) s
        else pure (((none, (s.lines x).1), .nothing), s)
      | .book x, s => if x ∈ s.ended then pure (((s.lines x).1, ⟨[], fun _ _ => [], []⟩), s) else line x .book s
      | .free y, s => line 0 (.free y) s
      | .drop x, s => pure ((s.lines x).2, { s with ended := insert x s.ended })
abbrev atop (last : P → α → All G It Λ → Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) :
    Layer (P × Unit) (Call.Reply B Λ) α P Nothing Bool where
  σ := P × All G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first p := pure ((p, ()), p, ⟨[], ∅, start Λ⟩)
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A nb route Λ Λ.host s.1 y s.2
  last a s := last s.1 a s.2
abbrev game (keep : Bool) := atop B A nb route Λ fun p a s =>
  (· || decide (Cross B A p (s.lines · |>.1) ∨ ∃ x, (s.lines x).1.Lost (A p) B)) <$>
    ((List.finRange (n + 1)).filter (keep ∨ · ∉ s.ended)).anyM fun x => Λ.last x a (s.lines x).2

abbrev net : Net G (chained G It Pad Share Long) (P × Unit) (Call.Reply B Λ) where
  Q := Fin (n + 1) × Option (Turn G It B.Other)
  μ := P
  R y := y.2.elim (Λ.σ y.1) fun _ => Option B.Out × Book G It
  free := Call.isOra B Λ
  notes i := i.1
  ring no := wide (.ofNat (n + 1) no) (B.ring (no / (n + 1)))
  aim | (x, some y), p => (fun z : Book G It × View G It => (z.1.aim (A p) B z.2 y).map fun a =>
          ⟨wide x a.run, a.seat, apart x a.task, a.step⟩) <$> Coin.call (Call.book x)
      | (_, none), _ => pure none
  go | (x, some y), off, p => (·, p) <$> Coin.call (Call.pass x y off)
     | (x, none), _, p => (fun s => ((s, .nothing), p)) <$> Coin.call (Call.drop x)
def sight : Sight (net B A Λ) (P × All G It Λ) :=
  let one := Lines.sight B A Λ S
  { logged := fun z => one.logged (z.1, z.2.1, z.2.2.lines)
    sealed := fun z => one.sealed (z.1, z.2.lines)
    refit := fun | (x, some y), t, k, π, r => let o := one.refit (x, y) t k π (r.1, r.2.1, r.2.2.lines)
                   (o.1, r.2.1, { r.2.2 with lines := o.2.2 })
                 | (_, none), _, _, _, r => r }

variable (μ : PMF κ) (par : κ → P)
def others (ask : (z : Λ.Z) → Common.Prog Q R (Λ.V z)) (x : Fin (n + 1)) :
    Layer ((P × Unit) × κ) (Call.Reply B Λ) α Unit R α where
  σ := P × All G It Λ
  Z := Empty
  V := Nothing
  ν z := z.elim
  first _ := (fun k => (((par k, ()), k), par k, ⟨[], ∅, start Λ⟩)) <$> sample μ
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A nb route Λ (fun x' q t =>
    if x' = x ∨ B.free q then (·, t) <$> Common.call (Sum.inl q) else (Λ.host x' q t).via fun
      | .inl e => e.elim
      | .inr z => (ask z).via fun q => Common.call (Sum.inl q)) s.1 y s.2
  last a _ := pure a

def Passing : Prop := ∀ (G : Setup) (It Pad Share Long P Q α σ₀ κ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long)
  nb route (Λ : Many n R α) (μ : PMF κ) par ask x m c,
  (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) → B.look.Calls B.free 0 → B.look.Calls (!B.free ·) m →
  (∀ x q s, ¬ B.free q → Law.Calls (fun _ => true) (Λ.host x q s) c) → (∀ z, Law.Calls B.free (ask z) 1 ∧ Law.Calls (!B.free ·) (ask z) 0) →
  let L := others B A nb route Λ μ par ask x
  (∃ ans, L.Reads (Call.isOra B Λ) B.free (fun _ => ()) ans id) ∧
  L.Steps (Call.isOra B Λ) (Sum.elim B.free fun _ => true) (fun _ => True) (3 * m * c) ∧
  L.Steps (Call.isOra B Λ) (onBelow (!B.free ·)) (fun _ => True) (3 * m) ∧ (net B A Λ).Costs 0 1
end MoulinUnaided.Whole.DigestLayer.Lines.Ends
