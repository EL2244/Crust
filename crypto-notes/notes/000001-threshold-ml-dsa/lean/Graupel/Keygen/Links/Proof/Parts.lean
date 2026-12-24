import MoulinUnaided.Statement.EchoTags
import Common.Channels.Proof.Par
/-! # The parts of the key store, each with a real and an ideal host -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common
open Common.Channels (win)
open MoulinUnaided.EngineWire (value)
open scoped ENNReal

/-- A host that answers by a distribution. -/
abbrev Hosting {Q : Type} (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
/-- Two hosts side by side. -/
def both {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : Hosting R σ) (h' : Hosting R' σ') : Hosting (Two R R') (σ × σ')
  | .inl x, s => (h x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => (h' x s.2).map fun r => (r.1, s.1, r.2)

/-! ## Pads under named keys -/
namespace Named
variable {Id Nm M : Type} [LinearOrder Id] [AddCommGroup M] [Fintype M] (H : Finset Id)
/-- In round ι party i fixes the value x, with the name n j of the stream that it shares with j, and later it shows its message. -/
inductive Call (Id Nm M : Type) | fix (ι : ℕ) (i : Id) (n : Id → Nm) (x : M) | reveal (ι : ℕ) (i : Id)
/-- The signed sum of the streams that i reads with the parties of the list. -/
def share (ι : ℕ) (i : Id) (n : Id → Nm) : List Id → (ℕ × Id × Id × Nm → Option M) → PMF (M × (ℕ × Id × Id × Nm → Option M))
  | [], t => .pure (0, t)
  | j :: l, t => (value (unif M) t (ι, min i j, max i j, n j)).bind fun y =>
    (share ι i n l y.2).map (Prod.map ((if i < j then y.1 else -y.1) + ·) id)
/-- The streams and the padded messages. -/
abbrev Real (Id Nm M : Type) := (ℕ × Id × Id × Nm → Option M) × (ℕ → Id → Option M)
def real : Hosting (fun _ : Call Id Nm M => M) (Real Id Nm M)
  | .fix ι i n x, s => if i ∈ H ∧ s.2 ι i = none then (share ι i n ((H.erase i).sort (· ≤ ·)) s.1).map fun r =>
      (0, r.2, update s.2 ι (update (s.2 ι) i (some (x + r.1)))) else .pure (0, s)
  | .reveal ι i, s => .pure ((s.2 ι i).getD 0, s)
/-- The names and values that are fixed, a uniform value for a party whose name differs from that of an earlier peer, and the messages
without this value. -/
structure Ideal (Id Nm M : Type) where
  (said : ℕ → Id → Option (Id → Nm)) (fixed : ℕ → Id → Option M) (more : ℕ → Id → M) (shown : ℕ → Id → Option M)
def Ideal.init : Ideal Id Nm M := ⟨fun _ _ => none, fun _ _ => none, 0, fun _ _ => none⟩
def Ideal.Split (s : Ideal Id Nm M) (ι : ℕ) (i : Id) (n : Id → Nm) : Prop := ∃ j ∈ H.erase i, ∃ n' ∈ s.said ι j, n' i ≠ n j
def ideal : Hosting (fun _ : Call Id Nm M => M) (Ideal Id Nm M)
  | .fix ι i n x, s => if i ∈ H ∧ s.fixed ι i = none then (if s.Split H ι i n then unif M else .pure 0).map fun u =>
      (0, { s with said := update s.said ι (update (s.said ι) i n), fixed := update s.fixed ι (update (s.fixed ι) i x)
                   more := update s.more ι (update (s.more ι) i u) }) else .pure (0, s)
  | .reveal ι i, s => if s.fixed ι i = none then .pure (0, s) else match s.shown ι i with
    | some m => .pure (m + s.more ι i, s)
    | none => (if ∀ j ∈ H.erase i, (s.shown ι j).isSome then
        PMF.pure (∑ j ∈ H, (s.fixed ι j).getD 0 - ∑ j ∈ H.erase i, (s.shown ι j).getD 0) else unif M).map fun m =>
        (m + s.more ι i, { s with shown := update s.shown ι (update (s.shown ι) i m) })
def Claim : Prop := ∀ (Id Nm M : Type) [LinearOrder Id] [AddCommGroup M] [Fintype M] (H : Finset Id)
  (A : Prog (Call Id Nm M) (fun _ => M) Prop), win (real H) A (fun _ => none, fun _ _ => none) ≤ win (ideal H) A .init
end Named

/-! ## Commitments of honest parties -/
namespace Vows
variable {Cx Id Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
/-- A call of G, the one commitment of party i, with its value if it is known, and its opening, with a value for the case that none
was. -/
inductive Call (Cx Id Rnd W : Type) | G (x : Cx × Id × Rnd) | vow (c : Cx) (i : Id) (x : Option W) | reveal (i : Id) (x : W)
abbrev Call.Ans (Fp : Type) : Call Cx Id Rnd W → Type | .reveal .. => Rnd | _ => Fp × W
/-- The table of G, and each commitment with its context, its value and its opening as far as they are fixed. -/
abbrev State (Cx Id Rnd Fp W : Type) := (Cx × Id × Rnd → Option (Fp × W)) × (Id → Option (Cx × (Fp × W) × Option W × Option Rnd))
def host (real : Bool) : Hosting (Call.Ans (Cx := Cx) (Id := Id) (Rnd := Rnd) (W := W) Fp) (State Cx Id Rnd Fp W)
  | .G x, s => (value (unif _) s.1 x).map fun y => (y.1, y.2, s.2)
  | .vow c i x, s => match s.2 i, real, x with
    | some y, _, _ => .pure (y.2.1, s)
    | none, true, some x => (unif Rnd).bind fun r => (value (unif _) s.1 (c, i, r)).map fun y =>
        ((y.1.1, y.1.2 + x), y.2, update s.2 i (some (c, (y.1.1, y.1.2 + x), some x, some r)))
    | none, _, x => (unif (Fp × W)).map fun y => (y, s.1, update s.2 i (some (c, y, x, none)))
  | .reveal i x, s => match s.2 i with
    | none => .pure (default, s)
    | some (_, _, _, some r) => .pure (r, s)
    | some (c, y, x', none) => (unif Rnd).map fun r =>
        (r, update s.1 (c, i, r) (some (y.1, y.2 - x'.getD x)), update s.2 i (some (c, y, x', some r)))
def Claim : Prop := ∀ (Cx Id Rnd Fp W : Type) [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]
  (A : Prog (Call Cx Id Rnd W) (Call.Ans Fp) Prop) (t : ℕ), A.Calls (fun _ => true) t →
  win (host true) A (fun _ => none, fun _ => none) ≤ win (host false) A (fun _ => none, fun _ => none) + 2 * t ^ 2 / Fintype.card Rnd
end Vows

/-! ## G at corrupt parties -/
namespace Prints
variable {X Rnd Fp W : Type} [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W]
/-- A call of G, a call that fixes the pad of a fingerprint and shows nothing, and the question whether two fingerprints met. -/
inductive Call (X Id Rnd Fp : Type) | G (x : X × Id × Rnd) | peek (x : X × Id × Fp) | lost
variable {Id : Type}
abbrev Call.Ans (W : Type) : Call X Id Rnd Fp → Type | .G _ => Fp × W | .peek _ => Unit | .lost => Prop
def real : Hosting (Call.Ans (X := X) (Id := Id) (Rnd := Rnd) (Fp := Fp) W) (X × Id × Rnd → Option (Fp × W))
  | .G x, t => value (unif _) t x | .peek _, t => .pure ((), t) | .lost, t => .pure (False, t)
structure Ideal (X Id Rnd Fp W : Type) where (prints : X × Id × Rnd → Option Fp) (pads : X × Id × Fp → Option W) (lost : Prop)
def ideal : Hosting (Call.Ans (X := X) (Id := Id) (Rnd := Rnd) (Fp := Fp) W) (Ideal X Id Rnd Fp W)
  | .G x, s => (value (unif Fp) s.prints x).bind fun a => (value (unif W) s.pads (x.1, x.2.1, a.1)).map fun b =>
      ((a.1, b.1), ⟨a.2, b.2, s.lost ∨ s.prints x = none ∧ ∃ r, s.prints (x.1, x.2.1, r) = some a.1⟩)
  | .peek x, s => (value (unif W) s.pads x).map fun b => ((), { s with pads := b.2 })
  | .lost, s => .pure (s.lost, s)
def Claim : Prop := ∀ (X Id Rnd Fp W : Type) [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W]
  (A : Prog (Call X Id Rnd Fp) (Call.Ans W) Prop) (t : ℕ), A.Calls (· matches .G _) t →
  win real A (fun _ => none) ≤ win ideal A ⟨fun _ => none, fun _ => none, False⟩ + t ^ 2 / Fintype.card Fp
end Prints

/-! ## Values that are drawn before the run -/
namespace Plant
variable {X I : Type} {V : X → Type} {W : I → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
/-- A read of a random function at x. It may name a class, with a way to read the value from that of the class. -/
structure Call (V : X → Type) (W : I → Type) where (x : X) (o : Option ((n : I) × (W n ≃ V x)))
def real : Hosting (fun c : Call V W => V c.x) (Tab V) := fun c t => (Env.random fun x => unif (V x)).answer c.x t
/-- The first new point that names a class takes its value from v. -/
def planted (v : (n : I) → W n) : Hosting (fun c : Call V W => V c.x) (Tab V × (I → Prop)) := fun c s => match s.1 c.x, c.o with
  | some y, _ => .pure (y, s)
  | none, some n => if s.2 n.1 then (unif _).map fun y => (y, update s.1 c.x (some y), s.2)
      else .pure (n.2 (v n.1), update s.1 c.x (some (n.2 (v n.1))), update s.2 n.1 True)
  | none, none => (unif _).map fun y => (y, update s.1 c.x (some y), s.2)
def Claim : Prop := ∀ (X I : Type) (V : X → Type) (W : I → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] [Fintype I]
  [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] (A : Prog (Call V W) (fun c => V c.x) Prop),
  win real A (fun _ => none) = mean (unif ((n : I) → W n)) fun v => win (planted v) A (fun _ => none, fun _ => False)
end Plant
end Graupel.Keygen.Links
