import Common.Hops.Statement.Boxes
import Graupel.Proof.Gauss.Hard
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops
open Classical Function Common
open scoped ENNReal
variable {I Q α Z σ β : Type} {V : Z → Type}

section Many
variable (ι : Type) [Fintype ι]
def rank (i : ι) : ℕ := Fintype.equivFin ι i
def prfs (F : Prf) : Bool → Game Unit (fun c : ι × Use => c.2.Ans) Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (ι → Key)))
      (fun c K => pure (F.use (K c.1) c.2, K)) fun b _ => pure b
  | false => Hop.box (V := fun c : ι × Use => c.2.Ans) (fun c => c.2.law) () (fun c u => (·, u) <$> call c) fun _ => True
variable {ι}
def toKey (F : Prf) (i : ι) : Layer Unit (fun c : ι × Use => c.2.Ans) Bool Unit Use.Ans Bool where
  σ := ι → Key
  Z := ι × Use
  V c := c.2.Ans
  ν c := c.2.law
  first _ := ((), ·) <$> sample (unif (ι → Key))
  host c K := if c.1 = i then .ask (.inl c.2) fun y => .ret (y, K)
    else if rank ι c.1 < rank ι i then .ask (.inr c) fun y => .ret (y, K) else .ret (F.use (K c.1) c.2, K)
  last b _ := pure b
def streaming (F : Prf) (real : Bool) : Game Unit (fun _ : Unit => Strings) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure ((), ())) (fun _ u => (·, u) <$>
    if real then (fun x : Key × Dig => F.use x.1 (.nonce x.2)) <$> sample (unif _) else sample (unif Strings)) fun b _ => pure b
def Prfs : Prop := ∀ F : Prf,
  (∀ (ι : Type) [Fintype ι] (B : Caller fun c : ι × Use => c.2.Ans),
    |(prfs ι F true).chance B - (prfs ι F false).chance B| ≤ ∑ i : ι, prf F ((toKey F i).run B ())) ∧
  ∀ B, |(streaming F true).chance B - (streaming F false).chance B| = streams F (B ())
variable (L : Scheme)
abbrev Signing (ι : Type) : ι × Signed × Key → Type := fun _ => Option L.Sig
variable (ι) in
def forging : Game (ι → L.VK) (Signing L ι) (Option (ι × Signed × L.Sig)) :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun x => (fun i => (L.gen (x i)).1, x, ([] : List (ι × Signed)))) <$> sample (unif (ι → Key)))
    (fun c s => let y := L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
      pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2))
    fun a s => pure (decide (∃ y ∈ a, L.verify (L.gen (s.1 y.1)).1 y.2.1.1 y.2.1.2 y.2.2 ∧ (y.1, y.2.1) ∉ s.2))
def toSigner (i : ι) : Layer (ι → L.VK) (Signing L ι) (Option (ι × Signed × L.Sig)) L.VK
    (fun _ : Signed × Key => Option L.Sig) (Option (Signed × L.Sig)) where
  σ := ι → Key
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := (fun x => (update (fun j => (L.gen (x j)).1) i vk, x)) <$> sample (unif (ι → Key))
  host c x := if c.1 = i then .ask (.inl c.2) fun y => .ret (y, x) else .ret (L.sign (L.gen (x c.1)).2 c.2.1.1 c.2.1.2 c.2.2, x)
  last a _ := pure (a.bind fun y => if y.1 = i then some y.2 else none)
def Forges : Prop := ∀ (L : Scheme) (ι : Type) [Fintype ι] B,
  (forging ι L).chance B ≤ ∑ i : ι, euf L ((toSigner L i).run B)
variable (K : Kem)
inductive Pairing (ι : Type) | key (i : ι) | enc (i : ι) | dec (i : ι) (ct : K.CT)
abbrev Pairing.Reply : Pairing K ι → Type | .key _ => K.EK | .enc _ => Option (K.CT × Key) | .dec .. => Option Key
variable (ι) in
def pairing (c : ℕ) (real : ℕ → Bool) : Game Unit (Pairing.Reply K (ι := ι)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun x => ((), x, ([] : List (ι × K.CT)), ([] : List ι))) <$> sample (unif (ι → Dig))) (fun
    | .key i, s => pure ((K.gen (s.1 i)).1, s)
    | .enc i, s => if s.2.1.length < c ∧ i ∉ s.2.2 then .draw (unif (Key × Key)) fun m => let y := K.enc (K.gen (s.1 i)).1 m.1
        .ret (some (y.1, if real s.2.1.length then y.2 else m.2), s.1, (i, y.1) :: s.2.1, s.2.2) else pure (none, s)
    | .dec i ct, s => pure (if (i, ct) ∈ s.2.1 then none else some (K.dec (K.gen (s.1 i)).2 ct), s.1, s.2.1, i :: s.2.2))
    fun b _ => pure b
def toPair (c j : ℕ) (i : ι) : Layer Unit (Pairing.Reply K (ι := ι)) Bool (K.EK × K.CT × Key) (fun _ : K.CT => Option Key) Bool where
  σ := (K.EK × K.CT × Key) × (ι → Dig) × List (ι × K.CT) × List ι × Bool
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun x => ((), y, x, [], [], false)) <$> sample (unif (ι → Dig))
  host
    | .key n, (y, x, l, u, b) => pure (if n = i then y.1 else (K.gen (x n)).1, y, x, l, u, b)
    | .enc n, (y, x, l, u, b) => if l.length < c ∧ n ∉ u then
        if l.length = j ∧ n = i then pure (some y.2, y, x, (n, y.2.1) :: l, u, true)
        else .draw (unif (Key × Key)) fun m => let e := K.enc (if n = i then y.1 else (K.gen (x n)).1) m.1
          .ret (some (e.1, if l.length < j then m.2 else e.2), y, x, (n, e.1) :: l, u, b)
      else pure (none, y, x, l, u, b)
    | .dec n ct, (y, x, l, u, b) => if (n, ct) ∈ l then pure (none, y, x, l, n :: u, b)
        else if n = i then .ask (.inl ct) fun r => .ret (r, y, x, l, n :: u, b)
        else pure (some (K.dec (K.gen (x n)).2 ct), y, x, l, n :: u, b)
  last r s := pure (r && s.2.2.2.2)
def Pairs : Prop := ∀ (K : Kem) (ι : Type) [Fintype ι] (c : ℕ) B, (pairing ι K c fun _ => true).chance B ≤
  (pairing ι K c fun _ => false).chance B + ∑ j ∈ Finset.range c, ∑ i : ι, cca K ((toPair K c j i).run B)
end Many

structure Tools : Prop where
  (composes : Composes) (plays : Plays) (owns : Owns) (passes : Passes) (meets : Meets) (hides : Hides) (valued : Hop.Valued)
  (simulates : Simulates) (fixes : Fixes) (renyi : Renyi) (tables : Tables) (keyed : Keys) (redraws : Redraws)
  (factors : Factors) (collides : Collides) (splits : Splits) (renames : Renames) (birthdays : Birthdays) (prfs : Prfs)
  (forges : Forges) (pairs : Pairs) (solves : Solves) (steps : StepsCompose)
end Graupel.Proof.Hops
