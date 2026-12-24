import MoulinTables.Statement.Engine.Opened
import Common.Tools.Coupled

/-! # Known streams under an oracle: one program over two hosts, and the steps -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

variable (S P) in
/-- The calls that the two worlds answer in their own ways. -/
inductive Core
  | hash (z : G.Hash) | salt (i : G.H) | admit (x : P.Dg) (κ : G.Sets → S.Key) | seed (c : Cell S P) | page (y : G.Dg × Y.No)
  | values (Q : G.Program) (rid : G.Dg) | keys
@[reducible] def Core.Ans : Core S P → Type
  | hash z => Hash.Ans G z | salt _ => G.Dg | admit .. => Unit | seed c => S.short.Ans c.label | page _ => Y.Page | values .. => G.Sets → Seeded G
  | keys => P.Dg × (G.Sets → S.Key)
variable (S P) in
abbrev Inside := Prog (Core S P) Core.Ans
def core (c : Core S P) : Inside S P c.Ans := call (R := Core.Ans) c

section Program
variable (X : G.Profile) (M : G.Program → G.Matching)
/-- The functionality, which holds known streams only under names on which a party has started. -/
def office : (c : Ask S P) → G.Func → Inside S P (c.Ans × G.Func)
  | .func (.inl (.draw i)), s => if i ∉ G.corrupt ∧ s.known.isSome then (fun a : G.Dg => (some a, { s with
      count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })) <$> core (.salt i)
    else pure (none, s)
  | .func (.inl u), s => (user X u s).via fun z => core (.hash z)
  | .func (.inr z), s => (adversary M z s).via fun z => core (.hash z)
  | .admit x κ, s => (·, { s with known := some (s.known.getD (Classical.arbitrary _)) }) <$> core (.admit x κ)
  | .seed c, s => (·, s) <$> core (.seed c)
  | .page y, s => (·, s) <$> core (.page y)
  | .values p rid, s => (fun a : G.Sets → Seeded G =>
      (a, { s with known := s.known.map fun k => update k p (update (k p) rid fun U => (a U).1) })) <$> core (.values p rid)
  | .keys, s => (·, s) <$> core .keys
/-- Its first state. -/
def opening (t : G.Dg → G.Stream) : G.Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (I : Intake G) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
/-- Clerk and functionality, for one call of the environment. -/
def both (F : P.Dg → S.short.Fn) (g : S.long.Streams) (c : Outer S P B) (s : (Gate G P × Clerk S Z) × G.Func) :
    Prog (Core S P ⊕ Own Y P) (Two Core.Ans Own.Ans) (c.Ans RB × (Gate G P × Clerk S Z) × G.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (counter T X I M opens Z F g c s.1).serve (σ := G.Func) (fun
    | .inl a, f => (office X M a f).via fun l => call (R := Two Core.Ans Own.Ans) (.inl l)
    | .inr z, f => (·, f) <$> call (R := Two Core.Ans Own.Ans) (.inr z)) s.2
/-- The environment with clerk and functionality. -/
def whole (A : Caller S P B RB α) : Inside S P α := do
  let u ← sample (first S Z); let t ← sample (unif (G.Dg → G.Stream))
  aside Own.law (Prod.fst <$> A.serve (both X M T I opens Z u.1 u.2.1) (u.2.2.1, opening t))
end Program

/-! ## The two hosts -/
/-- The answers from `F` and the pages. The state holds the admitted set-up with its seeds. -/
def trueCode (f : (c : Cell S P) → S.short.Ans c.label) (τ : Y.Book) :
    (c : Core S P) → Option (P.Dg × (G.Sets → S.Key)) → Prog G.Hash (Hash.Ans G) (c.Ans × Option (P.Dg × (G.Sets → S.Key)))
  | .hash z, k => (·, k) <$> call z
  | .salt _, k => (·, k) <$> sample (unif G.Dg)
  | .admit x κ, _ => pure ((), some (x, κ))
  | .seed c, k => pure (f c, k)
  | .page y, k => pure (τ y, k)
  | .values p rid, k => let κ := k.getD (Classical.arbitrary _)
    pure (fun U => if U = G.plus then Classical.arbitrary (G.Sets → Seeded G) U else
      S.read p (.seed rid U) (S.lengthened τ (.inl (.seed rid U)) (f (κ.1, κ.2 U, rid, U))), k)
  | .keys, k => pure (k.getD (Classical.arbitrary _), k)
/-- The answers of the binder, with the table `k`. -/
def lateCode (X : G.Profile) (k : G.Dg → G.Sets → G.Stream) : (c : Core S P) → Notes S P → Prog G.Hash (Hash.Ans G) (c.Ans × Notes S P)
  | .hash (.name x), n => (fun rid : G.Dg => (rid, { n with noted := update n.noted rid ((X.parse x).map (·.prog)) })) <$> call (Hash.name x)
  | .hash z, n => (·, n) <$> call z
  | .salt _, n => (·, { n with salted := True }) <$> sample (unif G.Dg)
  | .admit x κ, n => pure ((), { n with keys := some (x, κ) })
  | .seed c, n => if n.salted ∧ (n.noted c.2.2.1).isSome ∧ n.Open c then do (← n.lay c (k c.2.2.1 c.2.2.2)).cell c else n.cell c
  | .page y, n => n.leaf y
  | .values p rid, n => if n.salted then Notes.gather p rid (k rid) (univ.erase G.plus).toList n else pure (Classical.arbitrary _, n)
  | .keys, n => pure (n.keys.getD (Classical.arbitrary _), n)
def trueChance (D : Inside S P Prop) : ℝ≥0∞ := mean (unif ((c : Cell S P) → S.short.Ans c.label)) fun f => mean (unif Y.Book) fun τ =>
  G.oracle.law (Prod.fst <$> D.serve (trueCode f τ) none) True
def lateChance (X : G.Profile) (D : Inside S P Prop) : ℝ≥0∞ := mean (unif (G.Dg → G.Sets → G.Stream)) fun k =>
  G.oracle.law (Prod.fst <$> D.serve (lateCode X k) {}) True

/-! ## Order and counts -/
variable (G) in
/-- Whether a set-up was admitted, the salts, and the names with their inputs. -/
structure Memo where (admitted : Prop := False) (salts : Set (G.H × G.Dg) := ∅) (names : Set (G.Name × G.Dg) := ∅)
def Memo.Allows (X : G.Profile) (m : Memo G) : Core S P → Prop
  | .admit .. => ¬ m.admitted
  | .salt _ => m.admitted
  | .values p rid => ∃ x y i, (x, rid) ∈ m.names ∧ X.parse x = some y ∧ y.prog = p ∧ (i, y.salt i) ∈ m.salts
  | _ => True
def Memo.after (m : Memo G) : (c : Core S P) → c.Ans → Memo G
  | .admit .., _ => { m with admitted := True }
  | .salt i, a => { m with salts := insert (i, a) m.salts }
  | .hash (.name x), rid => { m with names := insert (x, rid) m.names }
  | _, _ => m
/-- One admission comes before all salts, and values are read under names whose request holds a salt that was drawn. -/
def Orderly (X : G.Profile) : Inside S P α → Memo G → Prop
  | .ret _, _ => True
  | .draw _ k, m => ∀ b, Orderly X (k b) m
  | .ask c k, m => m.Allows X c ∧ ∀ r, Orderly X (k r) (m.after c r)
/-- The digests that a call may bring. -/
def Core.weight (most b : ℕ) : Core S P → ℕ
  | .hash (.name _) | .salt _ | .page _ => 1
  | .seed _ => 1 + (most + b)
  | .values .. => (most + b) * Fintype.card G.Sets
  | _ => 0
/-- The streams that a call may lay out. -/
def Core.lays : Core S P → ℕ | .seed _ => 1 | .values .. => Fintype.card G.Sets | _ => 0

/-! ## The steps -/
/-- The ideal world of the engine as specified is the program over the first host. -/
def TrueForm : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (M) (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Caller S P B RB Prop),
  overF S P (fun F => goal T X I F opens Z {G.plus} M (A.at F)) ≤ (trueChance (whole X M T I opens Z A)).toReal
/-- The late world is the program over the second host. -/
def LateForm : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (M) (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Caller S P B RB Prop),
  (lateChance X (whole X M T I opens Z A)).toReal ≤ late X M (opened T X I M opens Z A)
/-- The two hosts are near for each orderly program. -/
def HostsNear : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (X : G.Profile) (δ : ℝ) (most b : ℕ),
  0 ≤ δ → S.long.Near X δ → (∀ l, (S.reach l).keys ≤ most) → Paged S b → ∀ (D : Inside S P Prop) (t l : ℕ), Orderly X D {} →
  D.Spent (Core.weight most b) t → D.Spent Core.lays l →
  (trueChance D).toReal ≤ (lateChance X D).toReal + (t : ℝ) ^ 2 / Fintype.card G.Dg + l * δ
/-- The program is orderly. -/
def InOrder : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (M) (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (α : Type)
  (A : Caller S P B RB α), Orderly X (whole X M T I opens Z A) {}
/-- It keeps to the counts. -/
def InCounts : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (M) (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (α : Type)
  (A : Caller S P B RB α) (most b : ℕ) (N : Counts) (p m n : ℕ), Paged S b → Tallied A N p m → A.Calls Sum.isRight n →
  let l := n + m + Fintype.card G.Sets * N.steps
  (whole X M T I opens Z A).Spent (Core.weight most b) ((1 + b) * (N.hashes + p + 2 * N.steps + m) + N.salts + n + (most + b) * l) ∧
    (whole X M T I opens Z A).Spent Core.lays l

end MoulinTables.Opened
