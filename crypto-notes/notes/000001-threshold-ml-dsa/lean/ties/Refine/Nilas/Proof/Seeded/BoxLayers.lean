import Refine.Nilas.Proof.Seeded.Plan
import Rime.Proof.KeyGeneration.LateGen
/-! # The two steps of the box: the layers into the box of hidden names

The first step hides the hidden inputs of the shares, the second the hedges. Each is the box `Hop.Keyed` with handles `Fin K`,
which may each read every rest. `L1` runs the real box on it; after the first step `L2` runs what is left on the second. -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tableHost tabled late_le)
variable (weak : Bool) (K : ℕ)

/-- The hidden part of an input at place `o`, and the rest. -/
def split (o : ℕ) (z : Bytes) : Dig × Bytes := (fix 64 (z.drop o), z.take o ++ z.drop (o + 64))
abbrev Y1 : Bytes → Type := fun _ => Fresh
abbrev KC1 := Keyed.Call Dig (any (H := Fin K) (X := Bytes))
abbrev KR1 : KC1 K → Type := Keyed.Call.Reply (N := Dig) Y1 any
abbrev Y2 : Option Bytes → Type := fun _ => Fresh
abbrev KC2 := Keyed.Call Dig (any (H := Fin K) (X := Option Bytes))
abbrev KR2 : KC2 K → Type := Keyed.Call.Reply (N := Dig) Y2 any
def law1 : (x : Bytes) → PMF (Y1 x) := fun _ => unif Fresh
def law2 : (x : Option Bytes) → PMF (Y2 x) := fun _ => unif Fresh

/-! ## The first layer -/
abbrev Over1 := Prog (KC1 K ⊕ Cell) (Two (KR1 K) Cell.Ans)
def k1 (c : KC1 K) : Over1 K (KR1 K c) := .ask (.inl c) .ret
def p1 (z : Cell) : Over1 K z.Ans := .ask (.inr z) .ret
def ask1 (n : Dig) (x : Bytes) : Over1 K Fresh := .ask (.inl (.ask n x)) fun y => .ret y
def eval1 (h : Fin K) (x : Bytes) : Over1 K Fresh := .ask (.inl (.eval h x trivial)) fun y => .ret y
def show1 (h : Fin K) : Over1 K Dig := .ask (.inl (.show h)) fun y => .ret y
def spot1 (z : Spot) : Over1 K Fresh := .ask (.inr (.inl z)) fun y => .ret y
/-- A call of the share stream with room for a hidden part goes to the box. -/
def Long (o : ℕ) (z : Bytes) : Prop := o + 64 ≤ z.length
def host1 : (x : Ask) → Desk → Over1 K (x.Reply × Desk)
  | .ask (b, z), d => (·, d) <$> if ¬ b ∧ Long (place weak false) z then
      ask1 K (split (place weak false) z).1 (split (place weak false) z).2 else spot1 K (b, z)
  | .share h r, d => if hv : d.Share weak K h r then eval1 K ⟨h, hv.2.1⟩ r >>= fun D =>
      sample (unif Dig) >>= fun hedge => pure (patch D hedge, { d with shares := d.shares ++ [(h, r, D)] }) else pure (0, d)
  | .nonce ℓ r, d => if d.Nonce ℓ r then spot1 K (true, put 64 (hedgeOf (d.bytes ℓ)) r) >>= fun D =>
      pure (D, { d with nonces := (ℓ, r, D) :: d.nonces }) else pure (0, d)
  | .show h, d => if hh : h < K then show1 K ⟨h, hh⟩ >>= fun n =>
      pure ((n, fun ℓ => if d.Under h ℓ then hedgeOf (d.bytes ℓ) else 0), { d with shown := h :: d.shown }) else pure (0, d)
def L1 : Layer Unit Ask.Reply Bool Unit (KR1 K) Bool :=
  ⟨Desk, Cell, Cell.Ans, Cell.law, fun _ => pure ((), ⟨[], [], []⟩), host1 weak K, fun b _ => pure b⟩

/-! ## The second layer -/
/-- The private cells of the second layer: the first step's table, its private cells and names, the share's bytes but its hedge,
and all other calls of the streams. -/
inductive Cell2 | base1 (n : Dig) (r : Bytes) | own1 (h : ℕ) (r : Bytes) | name1 (h : ℕ) | body (h : ℕ) (r : Bytes) | spot (z : Spot)
abbrev Cell2.Ans : Cell2 → Type | .name1 _ => Dig | _ => Fresh
def Cell2.law : (c : Cell2) → PMF c.Ans | .name1 _ => unif Dig | .base1 .. | .own1 .. | .body .. | .spot _ => unif Fresh
/-- The desk, the first step's shown names in order, and the hedges that the second step showed. -/
structure Desk2 where (desk : Desk) (names : List (Fin K × Dig)) (hedges : List (ℕ × Dig))
abbrev Over2 := Prog (KC2 K ⊕ Cell2) (Two (KR2 K) Cell2.Ans)
def k2 (c : KC2 K) : Over2 K (KR2 K c) := .ask (.inl c) .ret
def p2 (z : Cell2) : Over2 K z.Ans := .ask (.inr z) .ret
def ask2 (n : Dig) (x : Option Bytes) : Over2 K Fresh := .ask (.inl (.ask n x)) fun y => .ret y
def eval2 (ℓ : Fin K) (x : Option Bytes) : Over2 K Fresh := .ask (.inl (.eval ℓ x trivial)) fun y => .ret y
def show2 (ℓ : Fin K) : Over2 K Dig := .ask (.inl (.show ℓ)) fun y => .ret y
def cell2 (c : Cell2) (h : c.Ans = Fresh) : Over2 K Fresh := .ask (.inr c) fun y => .ret (cast h y)
def name2 (h : ℕ) : Over2 K Dig := .ask (.inr (.name1 h)) fun y => .ret y
/-- The run at a place of a share. -/
def Desk.runAt (d : Desk) (h : ℕ) (r : Bytes) : Option (ℕ × Fresh) :=
  (d.shares.zipIdx.find? fun e => e.1.1 = h ∧ e.1.2.1 = r).map fun e => (e.2, e.1.2.2)
/-- The hedges of the runs under `h`, in order, shown by the second step. -/
def showAll : List ℕ → List (ℕ × Dig) → Over2 K (List (ℕ × Dig))
  | [], l => pure l
  | ℓ :: ls, l => if hℓ : ℓ < K then show2 K ⟨ℓ, hℓ⟩ >>= fun n => showAll ls (l ++ [(ℓ, n)]) else showAll ls l
def host2 : (x : Ask) → Desk2 K → Over2 K (x.Reply × Desk2 K)
  | .ask (false, z), s => (·, s) <$> let o := place weak false; let c := split o z
    if Long o z then match s.names.find? (·.2 = c.1) with
      | some e => match s.desk.runAt e.1.val c.2 with
        | some (ℓ, body) => pure (patch body (nameOf s.hedges ℓ))
        | none => cell2 K (.own1 e.1.val c.2) rfl
      | none => cell2 K (.base1 c.1 c.2) rfl
    else cell2 K (.spot (false, z)) rfl
  | .ask (true, z), s => (·, s) <$> if Long 64 z then ask2 K (split 64 z).1 (some (split 64 z).2) else cell2 K (.spot (true, z)) rfl
  | .share h r, s => if s.desk.Share weak K h r then cell2 K (.body h r) rfl >>= fun body =>
      (if hℓ : s.desk.shares.length < K then (fun _ => ()) <$> eval2 K ⟨s.desk.shares.length, hℓ⟩ none
        else pure ()) >>= fun _ => sample (unif Dig) >>= fun hedge =>
      pure (patch body hedge, { s with desk := { s.desk with shares := s.desk.shares ++ [(h, r, body)] } }) else pure (0, s)
  | .nonce ℓ r, s => if s.desk.Nonce ℓ r then (if hℓ : ℓ < K then eval2 K ⟨ℓ, hℓ⟩ (some r) else pure 0) >>= fun D =>
      pure (D, { s with desk := { s.desk with nonces := (ℓ, r, D) :: s.desk.nonces } }) else pure (0, s)
  | .show h, s => if hh : h < K then name2 K h >>= fun n =>
      showAll K ((List.range s.desk.shares.length).filter (s.desk.Under h ·)) s.hedges >>= fun l =>
      pure ((n, fun ℓ => if s.desk.Under h ℓ then nameOf l ℓ else 0), ⟨{ s.desk with shown := h :: s.desk.shown },
        if (⟨h, hh⟩ : Fin K) ∈ s.names.map (·.1) then s.names else s.names ++ [(⟨h, hh⟩, n)], l⟩) else pure (0, s)
def L2 : Layer Unit Ask.Reply Bool Unit (KR2 K) Bool :=
  ⟨Desk2 K, Cell2, Cell2.Ans, Cell2.law, fun _ => pure ((), ⟨⟨[], [], []⟩, [], []⟩), host2 weak K, fun b _ => pure b⟩

/-! ## The steps between the games -/
/-- The real box is the first step's early world. -/
def EarlyEq : Prop := ∀ (weak : Bool) (K : ℕ) (B : Caller Ask.Reply),
  (real weak K).chance B = (Keyed.early any law1).chance ((L1 weak K).run B)
/-- The first step's late world, with its names read from cells, is at most the second step's early world. -/
def MidLe : Prop := ∀ (weak : Bool) (K : ℕ) (B : Caller Ask.Reply),
  (tabled (N := Dig) (H := Fin K) law1).chance ((L1 weak K).run B) ≤ (Keyed.early any law2).chance ((L2 weak K).run B)
/-- The second step's late world, with its names read from cells, is at most the ideal box. -/
def EndLe : Prop := ∀ (weak : Bool) (K : ℕ) (B : Caller Ask.Reply),
  (tabled (N := Dig) (H := Fin K) law2).chance ((L2 weak K).run B) ≤ (ideal weak K).chance B
end Refine.Nilas.Seeded
