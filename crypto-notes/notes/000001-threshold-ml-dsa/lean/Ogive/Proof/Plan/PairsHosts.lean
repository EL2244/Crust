import Ogive.Proof.Plan.PairsMoves
/-! # Two pairs: hosts for the calls on names, and the front with named draws -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open Ogive.Front (Shadow Inner AllListed failLaw)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (s : Pair)

/-! ## Without books -/
/-- The value of a handle in the late world. -/
def worthOf (h : Hd slots Γ) : (terms slots Γ A s).Code h.V := Terms.worth (𝒯 := terms slots Γ A s) Terms.pub
  (fun h => if true ∧ (terms slots Γ A s).own h then some (Terms.cell h) else none) (h.rank + 1) h
def bareHost : (x : Op slots Γ) → Tab (terms slots Γ A s).W → (terms slots Γ A s).Code (x.Reply × Tab (terms slots Γ A s).W)
  | .pub z, T => (·, T) <$> (T z).elim (Terms.pub (𝒯 := terms slots Γ A s) z) pure
  | .get h, T | .once h, T => (·, T) <$> worthOf A s h
  | .look b, T => (fun v => (b.view A s v, T)) <$> Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) b.reads
  | .test t, T => (fun v => (decide (t.Holds v), T)) <$> Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) t.uses
  | .unlock l, T => (fun v => ((), Terms.write (𝒯 := terms slots Γ A s) v T l)) <$>
      Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) (l.flatMap fun h => h :: h.needs)
  | .make _, T | .note _, T | .check _, T | .mark _, T => pure ((), T)
def bare : Game Unit (Op.Reply (slots := slots) (Γ := Γ)) Bool :=
  box (Common.laws (terms slots Γ A s).ν (terms slots Γ A s).μ) (fun _ => none) (bareHost A s) fun _ => True

/-! ## Cells for what the front and the core draw -/
/-- first holds the digest and the padded parts of a block and rest its unused pads. fail says whether a draw fails, and nonce holds the nonce if not. -/
inductive Cell (slots : Bool) (Γ : Setting)
  | base (z : Ora slots Γ) | own (h : Hd slots Γ) | first (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ)
  | rest (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ) | fail (pid : Hash) (S : Seats slots Γ) (j : ℕ) | nonce (pid : Hash) (S : Seats slots Γ) (j : ℕ)
abbrev Cell.Ans : Cell slots Γ → Type | base z => z.Ans | own h => h.V | first .. | rest .. => Hash × Pads Γ | fail .. => Bool | nonce .. => Pair
def Cell.law : (c : Cell slots Γ) → PMF c.Ans
  | base z => z.law | own h => h.law | first .. | rest .. => commitLaw Γ | fail .. => failLaw (.pairs slots) Γ A | nonce .. => Γ.D.nonceLaw A
abbrev OnCells (slots : Bool) (Γ : Setting) := Prog (Cell slots Γ) Cell.Ans
def cell (c : Cell slots Γ) : OnCells slots Γ c.Ans := Common.call c
def nonceOf (pid : Hash) (S : Seats slots Γ) (j : ℕ) : OnCells slots Γ (Option Pair) := do
  if ← cell (.fail pid S j) then pure none else some <$> cell (.nonce pid S j)
/-- The cell of a commitment, from the padded parts. -/
def comOf (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ) : OnCells slots Γ (Hash × Pads Γ) := do
  let x ← cell (.first pid S p a K); let r ← cell (.rest pid S p a K)
  let y ← each 64 fun t => if t.val < K then nonceOf pid S (a + t) else pure none
  pure (x.1, fun t => if t.val < K then (x.2 t).map (· - partFrom (slots := slots) A (y t) p) else r.2 t)
def mine : (h : Hd slots Γ) → Option (OnCells slots Γ h.V)
  | .com pid S p a K => some (comOf A pid S p a K) | h => if h.own then some (cell (.own h)) else none
def valueOf (h : Hd slots Γ) : OnCells slots Γ h.V := Terms.worth (𝒯 := terms slots Γ A s) (fun z => cell (.base z)) (mine A) (h.rank + 1) h
def viewOf : (b : Look slots Γ) → OnCells slots Γ b.Y
  | .sent pid S p a K => (fun x => (x.1, padsOf K x.2)) <$> cell (.first pid S p a K) | .fails pid S j => cell (.fail pid S j)
  | .value pid S j => (fun y => Γ.ρ.value (image A (y.getD 0))) <$> nonceOf pid S j
  | .flag pid S j c => do pure (Γ.ρ.accept s c ((← nonceOf pid S j).getD 0) (← cell (.own (.str pid S (.accept j)))))
  | .resp pid S j c => (fun y => (y.getD 0).1 + scale c s.1) <$> nonceOf pid S j
  | b => b.view A s <$> Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) b.reads
/-- If fresh holds, a value that is read once is a draw. -/
def cellHost (fresh : Bool) : (x : Op slots Γ) → Tab (terms slots Γ A s).W → OnCells slots Γ (x.Reply × Tab (terms slots Γ A s).W)
  | .pub z, T => (·, T) <$> (T z).elim (cell (.base z)) pure
  | .get h, T => (·, T) <$> valueOf A s h
  | .once h, T => (·, T) <$> if fresh then sample h.law else valueOf A s h
  | .look b, T => (·, T) <$> viewOf A s b
  | .test t, T => (fun v => (decide (t.Holds v), T)) <$> Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) t.uses
  | .unlock l, T => (fun v => ((), Terms.write (𝒯 := terms slots Γ A s) v T l)) <$>
      Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) (l.flatMap fun h => h :: h.needs)
  | .make _, T | .note _, T | .check _, T | .mark _, T => pure ((), T)
def cells (fresh : Bool) : Game Unit (Op.Reply (slots := slots) (Γ := Γ)) Bool := box (Cell.law A) (fun _ => none) (cellHost A s fresh) fun _ => True

/-! ## The core with named draws -/
namespace Named
/-- The calls of the core, with the names of the cells for their draws, and named draws of the front. -/
inductive Low (slots : Bool) (Γ : Setting)
  | hash (y : Bytes) | deal (r : Pair) | toss | complete (pid : Hash) (S : Seats slots Γ) (j n : ℕ) (off : Γ.ρ.Wrap)
  | place (pid : Hash) (S : Seats slots Γ) (j : ℕ) (pid' d₁ : Hash) (κ : Key) (k n : ℕ) (mu : Bytes) | release (n : ℕ) | cell (c : Cell slots Γ)
abbrev Low.Reply : Low slots Γ → Type
  | hash _ => Out | deal _ => Option (Vec 6 Fq) | toss => Option Unit | complete .. => Option (Fin 3 → Γ.ρ.Value)
  | place .. => Option (Option (Vec 5 ℤ) × Option Pick × Bool) | release _ => Option (Vec 5 ℤ) | cell c => c.Ans
/-- Forgets the names. -/
def erase : (x : Low slots Γ) → Ogive.Front.Below (model slots Γ) x.Reply
  | .hash y => Common.call (Core.Call.hash y) | .deal r => Common.call (Core.Call.deal (M := model slots Γ) r)
  | .toss => Common.call (Core.Call.toss (M := model slots Γ) ()) | .complete _ _ _ n off => Common.call (Core.Call.complete n off)
  | .place _ _ _ _ _ _ _ n mu => Common.call (Core.Call.place n mu) | .release n => Common.call (Core.Call.release n) | .cell c => sample (c.law A)
/-- The state of the core, and the cells that stood for draws. -/
abbrev Deep (slots : Bool) (Γ : Setting) := Core.State (model slots Γ) × List (Cell slots Γ)
def host : (x : Low slots Γ) → Deep slots Γ → OnCells slots Γ (x.Reply × Deep slots Γ)
  | .hash y, σ => (·, σ) <$> cell (.base (.inl y))
  | .deal r, (σ, l) => pure (if σ.key.isSome then (none, σ, l) else (some (image A s), { σ with key := some r }, l))
  | .toss, (σ, l) => pure (if σ.key.isSome ∧ σ.attempts.length < Γ.Qa then (some (), { σ with attempts := List.append σ.attempts [((), (), .tossed)] }, l) else (none, σ, l))
  | .complete pid S j n off, (σ, l) => match σ.attempts[n]? with
    | some (_, _, .tossed) => (fun y => let v : Fin 3 → Γ.ρ.Value := update 0 0 (Γ.ρ.value (image A y))
        (some v, { σ with attempts := σ.attempts.set n ((), (), .complete (update 0 0 y) ((model slots Γ).sum A () () off v)) }, .nonce pid S j :: l)) <$>
        cell (.nonce pid S j)
    | _ => pure (none, σ, l)
  | .place pid S j pid' d₁ κ k n mu, (σ, l) => match σ.key, σ.attempts[n]? with
    | some r, some (_, _, .complete y w) => if mu.length = 64 then do
        let u ← cell (.own (.shf pid' S d₁ κ k))
        let p ← Option.elim u (pure none) (Γ.ρ.steer (.pairs slots) (fun y => cell (.base (.inl y))) A (image A s + image A r) mu w)
        let b ← p.elim (pure false) fun p => Γ.ρ.accept s p.c (y 0) <$> cell (.own (.str pid S (.accept j)))
        let next : Core.Stage := match p, b with | some p, true => .passed ((y 0).1 + scale p.c s.1) | _, _ => .done
        pure (some (u, p, b), { σ with attempts := σ.attempts.set n ((), (), next), placed := mu :: σ.placed },
          .own (.str pid S (.accept j)) :: .own (.shf pid' S d₁ κ k) :: l)
      else pure (none, σ, l)
    | _, _ => pure (none, σ, l)
  | .release n, (σ, l) => pure (match σ.attempts[n]? with | some (_, _, .passed z) => some z | _ => none, σ, l)
  | .cell c, (σ, l) => (·, σ, c :: l) <$> cell c
end Named
end Ogive.Pairs.Sym
