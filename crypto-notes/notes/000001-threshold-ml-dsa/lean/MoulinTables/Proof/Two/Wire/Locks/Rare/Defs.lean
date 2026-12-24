import MoulinTables.Proof.Two.Wire.Locks.Defs

/-! # Guesses at shut keys: cells for each value, offsets and masks

A *base* cell holds `ξ`, `K` or `β`, and its *slope* holds `λ`, `Δ` or `Δ'`. What shows of a base is the base plus a public map of its slope. -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p)

inductive Slope (p : Profile) | blind (n : Name) (l : p.Party) | delta (n : ℕ) (g : p.Party) | tilt (a : Name) (g : p.Party)
abbrev Slope.Val : Slope p → Type | blind .. => R.K × R.K | delta .. => Labels R | tilt .. => Exit R
inductive Base (p : Profile) | gate (n : Name) (l : p.Party) | lab (a : Name) (g : p.Party) | beta (a : Name) (g : p.Party)
abbrev Base.Val : Base p → Type | gate .. => R.K | lab .. => Labels R | beta .. => Fin 5 → Exit R
instance (b : Base p) : AddCommGroup (b.Val R) := match b with | .gate .. | .lab .. | .beta .. => inferInstance
instance (b : Base p) : Fintype (b.Val R) := match b with | .gate .. | .lab .. | .beta .. => inferInstance
def Base.slope : Base p → Slope p | gate n l => .blind n l | lab a g => .delta (R.batch a) g | beta a g => .tilt a g
def Base.owner : Base p → p.Party | gate _ l | lab _ l | beta _ l => l
def Slope.owner : Slope p → p.Party | blind _ l | delta _ l | tilt _ l => l
/-- The cells of the field `K` that need no slope. -/
inductive Lone (p : Profile)
  | seed (a : Name) (g : p.Party) (b : Bool) | pair (a : Name) (g l : p.Party) (b : Bool) | turn (a : Name) (g : p.Party) (t : Cell p)
inductive Fine | slot (c : Slot R) | table (z : Table R) | base (b : Base p) | slope (s : Slope p) | lone (c : Lone p)
variable {R} in
abbrev Fine.Val : Fine R → Type | slot c => c.Val | table z => z.Val | base b => b.Val R | slope s => s.Val R | lone _ => R.K
variable {R} in
def Fine.law : (c : Fine R) → PMF c.Val
  | slot c => c.law | table z => z.law | base b => unif (b.Val R) | slope (.blind ..) | slope (.delta ..) | slope (.tilt ..) | lone _ => unif _
abbrev Deep := Prog (Fine R) Fine.Val
abbrev Cells' := Tab (Fine.Val (R := R))
/-- What has shown: for an attempt the value and the bit of its answer, and for a key `ξ` the error of the coin. -/
structure Offs where
  xs : Name → Option (Residues p × Bool) := fun _ => none
  es : Name → p.Party → Option (R.K × R.K) := fun _ _ => none
variable {R}
def get (c : Fine R) : Deep R c.Val := call (R := Fine.Val) c
def every' {ι β : Type} [Fintype ι] (f : ι → Deep R β) : Deep R (ι → β) :=
  (fun y x => y (Fintype.equivFin ι x)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)
namespace Offs
variable (O : Offs R)
/-- The map of the slope that was added to a base, if it has shown. -/
def move : (b : Base p) → Option ((b.slope R).Val R → b.Val R)
  | .gate n l => (O.es n l).map fun e (y : R.K × R.K) => y.1 * e.1 + y.2 * e.2
  | .lab a _ => (O.xs a).map fun x (y : Labels R) i e => x.1 i * y i e
  | .beta a _ => (O.xs a).map fun x (y : Exit R) i e => stride R i (x.1 i) * y e
def add (b : Base p) (y : (b.slope R).Val R) : b.Val R := (O.move b).elim 0 (· y)
/-- The keys that are open. -/
def Opens (c : Key p) : Prop := (∃ n l, c = .gate n l ∧ O.es n l = some 0) ∨ ∃ a, ∃ x ∈ O.xs a, c.Shown (R := R) a x.1 x.2
end Offs

variable (C C' : Finset p.Party)
/-- A cell with no slope may be read. -/
def Lone.Free (O : Offs R) : Lone p → Prop
  | seed a g b => g ∈ C' ∨ ∃ x ∈ O.xs a, x.2 = b
  | pair a g l b => ¬ Apart C' (R.garblers a) g ∨ l ∈ C' ∨ ∃ x ∈ O.xs a, x.2 = b
  | turn a g t => ¬ Apart C' (R.garblers a) g ∨ ∃ x ∈ O.xs a, t = cellAt R (∑ n, stride R n (x.1 n))
/-- The kept tables from three ways to read cells. -/
def build {M : Type → Type 1} [Monad M] (all : {ι β : Type} → [Fintype ι] → (ι → M β) → M (ι → β)) (base : (b : Base p) → M (b.Val R))
    (slope : (s : Slope p) → M (s.Val R)) (lone : Lone p → M R.K) (rest : (z : Table R) → M z.Val) : (z : Table R) → M z.Val
  | .coinKeys n => all fun l => do pure (← base (.gate n l), ← slope (.blind n l))
  | .keys a => all fun g => do
    let s₀ ← lone (.seed a g false); let s₁ ← lone (.seed a g true); let k ← base (.lab a g)
    let ρ ← all fun l => all fun b => lone (.pair a g l b)
    let β ← base (.beta a g); let δ ← slope (.tilt a g); let t ← all fun t => lone (.turn a g t)
    pure ((s₀, s₁ - s₀), k, ρ, β, δ, t)
  | .deltas n => all fun g => slope (.delta n g)
  | z => rest z
/-- The true tables. -/
def split : (z : Table R) → Deep R z.Val :=
  build every' (fun b => get (.base b)) (fun s => get (.slope s)) (fun c => get (.lone c)) fun z => get (.table z)
def Slope.zero : (s : Slope p) → s.Val R | blind .. | delta .. | tilt .. => 0
/-- How a base that has shown is read: with its slope, beside its slope, or alone. -/
inductive Mode | read | touch | free
def shown (O : Offs R) (b : Base p) : Mode → Deep R (b.Val R)
  | .read => do let y ← get (.slope (b.slope R)); (· + O.add b y) <$> get (.base b)
  | .touch => do let _ ← get (.slope (b.slope R)); get (.base b)
  | .free => get (.base b)
/-- The tables with zeros in place of all that is shut. -/
def masked (m : Mode) (O : Offs R) : (z : Table R) → Deep R z.Val := build every'
  (fun b => if b.owner ∈ C' then get (.base b) else if O.move b = none then pure 0 else shown O b m)
  (fun s => if s.owner ∈ C' then get (.slope s) else pure s.zero) (fun c => if c.Free C' O then get (.lone c) else pure 0) fun z => get (.table z)
/-- The same as a map on functions. -/
def mask (O : Offs R) (ω : Kept R) : Kept R
  | .coinKeys n => fun l => let s := ω (.coinKeys n) l
    if l ∈ C' then s else (if O.es n l = none then 0 else s.1 + O.add (.gate n l) s.2, 0)
  | .keys a => fun g => let s := ω (.keys a) g; let keep (c : Lone p) (x : R.K) := if c.Free C' O then x else 0
    let s₀ := keep (.seed a g false) s.1.1; let s₁ := keep (.seed a g true) (s.1.1 + s.1.2)
    ((s₀, s₁ - s₀), if g ∈ C' then s.2.1 else if O.xs a = none then 0 else s.2.1 + O.add (.lab a g) (ω (.deltas (R.batch a)) g),
      fun l b => keep (.pair a g l b) (s.2.2.1 l b),
      if g ∈ C' then s.2.2.2.1 else if O.xs a = none then 0 else s.2.2.2.1 + O.add (.beta a g) s.2.2.2.2.1,
      if g ∈ C' then s.2.2.2.2.1 else 0, fun t => keep (.turn a g t) (s.2.2.2.2.2 t))
  | .deltas n => fun g => if g ∈ C' then ω (.deltas n) g else 0
  | z => ω z
/-- Code on cells and kept tables, with a way to read the tables. -/
def deep (f : (z : Table R) → Deep R z.Val) {α : Type} (x : Wide R α) : Deep R α := x.via fun | .inl c => get (.slot c) | .inr z => f z
/-- The slope and the true value of a base, when the offsets `O` stand in the cells. -/
def both (O : Offs R) (b : Base p) : Deep R ((b.slope R).Val R × b.Val R) := do
  let y ← get (.slope (b.slope R)); (fun x => (y, x - O.add b y)) <$> get (.base b)
/-- The true value of a key. -/
def truth (O : Offs R) : (c : Key p) → Deep R (c.Val R)
  | .gate n j => Prod.snd <$> both O (.gate n j)
  | .seed a g b => get (.lone (.seed a g b))
  | .tie a j b => get (.lone (.pair a (star R C' a j) j b))
  | .label a g i x => (fun r : Labels R × Labels R => fun e => r.2 i e + x * r.1 i e) <$> both O (.lab a g)
  | .exit a g d => (fun r : Exit R × (Fin 5 → Exit R) => fun e => ∑ i, r.2 i e + (d : R.Digit) * r.1 e) <$> both O (.beta a g)
  | .turn a g t => get (.lone (.turn a g t))
def someTrue (O : Offs R) : List (Guess R) → Deep R Prop
  | [] => pure False
  | g :: l => do let a ← (· = g.2) <$> truth C' O g.1; let b ← someTrue O l; pure (a ∨ b)

/-! ## The last board with its host -/
/-- The board of the last stage around the second host. -/
def full (x : Post R) (t : Board R × Side R) : Wide R (x.Reply × Board R × Side R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (mix C C' ⟨true, true, true⟩ x t.1).serve (host C C' true) t.2
/-- The message is allowed, and is the last honest one on its view. -/
def Ends (B : Board R) (j : p.Party) (v : View p) (J : Job R) : Prop :=
  (B.Allows C (.send j (.step v) J) ∧ ¬ B.broken) ∧ (v.list.signers \ C).erase j ⊆ B.who (.step v)
/-- What has shown after a call. -/
def after (O : Offs R) (B : Board R) : Post R → Offs R
  | .send j (.step v) J => if Ends C B j v J then
      { xs := fun a => if h : ∃ i : Fin 16, J.Opens C B.toNotes j v i ∧ attemptAt v i = a then
          some (residues (J.number v h.choose), (J.answer v h.choose).isSome) else O.xs a
        es := fun n l => if v.steps.length = 1 ∧ n = v.list.coin ∧ l ∈ v.list.signers then some (R.enc J.coin - R.enc v.toss) else O.es n l }
    else O
  | _ => O
/-- A key that a guess can name. -/
def Named' : Key p → Prop
  | .gate _ j => j ∉ C' | .seed _ g _ | .label _ g .. | .exit _ g _ => g ∉ C'
  | .tie a j _ => j ∉ C' ∧ ¬ Apart C' (R.garblers a) j | .turn a g _ => Apart C' (R.garblers a) g

/-- An invariant of the run, with all that the steps read of it. -/
structure Keeps (I : Board R × Side R → Offs R → Prop) : Prop where
  start : I ({}, {}) {}
  step : ∀ x t O, I t O → Leaves (fun r => I r.2 (after C O t.1 x) ∧ (r.2.2.log = t.2.log ∨
    counted x ∧ after C O t.1 x = O ∧ ∃ g, r.2.2.log = g :: t.2.log ∧ ¬ O.Opens g.1 ∧ Named' (R := R) C' g.1)) (full C C' x t)
  /-- What has shown stays. -/
  stays : ∀ x t O, I t O → ∀ b : Base p, b.owner ∉ C' → O.move b ≠ none → (after C O t.1 x).move b = O.move b
  grows : ∀ x t O, I t O → ∀ c : Lone p, c.Free C' O → c.Free C' (after C O t.1 x)
  /-- A call reads nothing that is shut after it. -/
  blind : ∀ x t O, I t O → ∀ ω, fix ω (full C C' x t) = fix (mask C' (after C O t.1 x) ω) (full C C' x t)
/-- Such an invariant exists. -/
def Kept' : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ), Locks.Fine (R := R) C C' ε → ∃ I, Keeps (R := R) C C' I

end MoulinTables.Two.Wire.Locks.Rare
