import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.DataWide
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.World
import MoulinMajority.Proof.ManyKeys.Hop
import Common.Hops.Statement.Back
/-! # The games between the scheme with the KEM and the private tables, and the steps -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} (K : MoulinMajority.Kem) {W : Wire G}

/-- The public keys, and the seeds of corrupt machines. -/
abbrev View (G : Setup) := (Party G → Bytes) × (Party G → Dig)
def masked (x : Party G → Dig) : Party G → Dig := fun i => if i ∈ G.corrupt then x i else 0
def view (x : Party G → Dig) : View G := (publicKeys K x, masked x)
/-- The adversary of the scheme with the KEM, as one of the scheme with the ideal KEM. It never calls that KEM. -/
def undress (W : Wire G) (α : Type) (y : View G) :
    Common.Layer (Start' K W) (Threshold.Move.Reply (S := real K W)) α (Start W) (Threshold.Move.Reply (S := layered W)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first s := pure (dressed K y.1 y.2 s, ())
  host
    | .oracle z, s => .ask (.inl (.oracle z)) fun r => .ret (r, s)
    | .step i run x, s => .ask (.inl (.step i run x)) fun r => .ret (r, s)
    | .corrupt _, s => pure (none, s)
    | .ideal c j, s => pure (if ∀ i ∈ c, i ∈ G.corrupt then some (y.1 j) else none, s)
  last a _ := pure a
/-- The machines around the adversary, and the same as plain calls. -/
def served (fin : α → Seats W → X Bool) (A : Threshold.Adversary (real K W) α) (y : View G) : Served G Bool := (worldBy W fin).run ((undress K W α y).run A) ()
def thinned (B : View G → Served G Bool) (y : View G) : Prims G Bool := (thin G).run (fun _ => B y) ()
/-- The last step fin is the goal. -/
def Judges (win : Goal (layered W) α) (fin : α → Seats W → X Bool) : Prop := ∀ (g : (z : Oracle G) → Oracle.Ans G z) a (c : Config (layered W)) (s : Seats W),
  c.log = s.log → (∀ i, (c.state i).2 = s.desk i) → fixed g ((fun b => decide b) <$> win a c) = fixed g (lifted (fin a s))

def withPurses : (x : Svc G) → Keys G × (Party G → Purse G) → Prog (Oracle G) (Oracle.Ans G) (x.Ans × Keys G × (Party G → Purse G))
  | .ora z, s | .side z, s => .ask (.inl (.inl z)) fun y => .ret (y, s)
  | .ask x, s => .ask (.inl (.inr x)) fun y => .ret (y, s)
  | .more x, s => .ask (.inr x) fun y => .ret (y, s)
  | .key p, s => pure (if Shut p then 0 else s.1.1 p, s)
  | .hedge i, s => pure (if i ∈ G.corrupt then s.1.2 i else 0, s)
  | .kem _ (.encaps ..), s => pure (0, s)
  | .kem _ (.secret ..), s => pure (0, s)
  | .wish i x, s => (fun y => (y.1, s.1, update s.2 i y.2)) <$> (x.real i (fun j => s.1.1 (pairOf i j)) (s.1.2 i)).serve (Purse.use K i) (s.2 i)
/-- Some honest machine made one ciphertext with two secrets. -/
def Doubled (u : Party G → Purse G) : Prop := ∃ i ∉ G.corrupt, ∃ x ∈ (u i).made, ∃ y ∈ (u i).made, x.1 = y.1 ∧ x.2 ≠ y.2
def keyed (G : Setup) : Game (View G) (Svc.Ans (G := G)) Bool :=
  .on (Oracle.law G) (do let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig)); pure (view K x, k, fun i => { seed := x i, pk := publicKeys K x }))
    (withPurses K) fun b s => pure (b || decide (Doubled s.2))
/-- A call of send gives the coins. -/
@[reducible] def padData : Data := ⟨fun _ m => .pure (pad m), fun _ => unif _, fun _ _ => none⟩
/-- Ciphertexts under the keys of the seeds x, whose secrets are known. -/
@[reducible] def keyData (x : Party G → Dig) : Data := ⟨fun _ _ => unif _,
  fun j => if h : j < G.n then (unif Short).map fun m => if ⟨j, h⟩ ∈ G.corrupt then pad m else (encaps K (publicKeys K x ⟨j, h⟩) m).1 else unif _,
  fun j c => if h : j < G.n then some (decaps K (x ⟨j, h⟩) c) else none⟩
def halfBy (x : Party G → Dig) (a b : Party G) (h : Handle G) : Prims G Dig := prim (.more (.half (decaps K (x b) (h.from a b)) a b h))
/-- All secrets come by decapsulation. The mark says that one differs from the secret of its honest maker. -/
def opening'' : (z : Prim G) → (Party G → Dig) × Bool → Prims G (z.Ans × (Party G → Dig) × Bool)
  | .send i u t j, s => .ask (.send i u t j) fun c => let y := encaps K (publicKeys K s.1 j) (head c)
      .ret (if j ∈ G.corrupt then (pad (head c), s) else (y.1, s.1, s.2 || decide (decaps K (s.1 j) y.1 ≠ y.2)))
  | .half a b h, s => (·, s) <$> halfBy K s.1 a b h
  | .eval (some h) u R, s => do
    let a ← halfBy K s.1 u.pair.1 u.pair.2 h; let b ← halfBy K s.1 u.pair.2 u.pair.1 h
    (·, s) <$> primAt (fun n => a n ^^^ b n) (some h) R u
  | z, s => .ask z fun y => .ret (y, s)
def opener (G : Setup) : Common.Layer (View G) (Prim.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := (Party G → Dig) × Bool
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .draw (unif (Party G → Dig)) fun x => .ret (view K x, x, false)
  host z s := alone (opening'' K z s)
  last b s := pure (b || s.2)
def oracleAt (k : Dig) (h : Option (Handle G)) (R : Finset (Party G)) (u : Locked G) : Solving G u.Ans :=
  u.read (fun x => oracle (.inl (.inr x))) (fun x => oracle (.inr x)) k h R
/-- The secret of a ciphertext to any party. -/
def Held.secret (s : Held G) (j : Party G) (c : Ct) : Solving G Short := if j ∈ G.corrupt then pure (decaps K (s.seed j) c) else secretBy j c
def Held.both (s : Held G) (i j : Party G) (h : Handle G) : Solving G Dig := do
  let a ← oracle (.inr (.half (← s.secret K j (h.from i j)) i j h)); let b ← oracle (.inr (.half (← s.secret K i (h.from j i)) j i h))
  pure fun k => a k ^^^ b k
def servingHost (named : Bool) : (z : Prim G) → Held G → Solving G (z.Ans × Held G)
  | .ora z, s | .side z, s => (·, s) <$> oracle (.inl (.inl z))
  | .ask x, s => (·, s) <$> oracle (.inl (.inr x))
  | .more x, s => (·, s) <$> oracle (.inr x)
  | .nonce i u, s => (·, s) <$> mine (.nonce i u)
  | .seeds i u th, s => (·, s) <$> mine (.seeds i u th)
  | .send i u t j, s => Held.serve named i (.send u t j) s
  | .encaps .., s => pure (0, s)
  | .reveal .., s => pure (0, s)
  | .half a b h, s => do (·, s) <$> oracle (.inr (.half (← s.secret K b (h.from a b)) a b h))
  | .eval none u R, s => do (·, s) <$> oracleAt (← mine (.key none u.pair)) none R u
  | .eval (some h) u R, s => do
    let k ← if named then mine (.key (some h) u.pair) else s.both K u.pair.1 u.pair.2 h
    (·, s) <$> oracleAt k (some h) R u
/-- The solver, under plain calls. -/
def serving (G : Setup) (named : Bool) : Common.Layer (View G) (Prim.Ans (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := Held G
  Z := Oracle G ⊕ Own G
  V := Two (Oracle.Ans G) Own.Ans
  ν := laws (Oracle.law G) Own.law
  first pk := .draw (unif (Party G → Dig)) fun x => .ret ((fun j => if j ∈ G.corrupt then publicKeys K x j else pk j, masked x), { spare := 0, seed := x })
  host := servingHost K named
  last b _ := pure b
/-- The KEM at all machines, where decapsulation reads the list of challenges first. Their keys are true (own) or uniform. -/
abbrev ring (G : Setup) (m : ℕ) (own : Bool) := KemHyb.hybrid (kit K G m) fun _ => own
/-- The mean of a real function with values in [0, ∞). -/
def meanR {β : Type} (p : PMF β) (f : β → ℝ) : ℝ := (avg p fun b => .ofReal (f b)).toReal
def Prim.kems : Prim G → Bool | .encaps .. | .reveal .. => true | .half _ b _ => b ∈ G.corrupt | _ => false
/-- The counts of a caller: m ciphertexts, e values under keys of honest pairs and f halves. -/
structure Plain (C : View G → Prims G Bool) (m e f : ℕ) : Prop where
  (sends : ∀ y, Law.Calls Prim.sends (C y) m) (evals : ∀ y, Law.Calls Prim.evals (C y) e) (halves : ∀ y, Law.Calls Prim.halves (C y) f)
  (kems : ∀ y, Law.Calls Prim.kems (C y) 0) (safe : ∀ y, ChosenMoves.Safe (C y) [] [])

/-! ## The steps -/
def Opens : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (win : Goal (layered W) α) fin A, Judges win fin →
  reach K W win A ≤ (keyed K G).chance (served K fin A)
def Thinned : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (B : View G → Served G Bool), (∀ y, Law.Calls Svc.bad (B y) 0) → (∀ y, Owned (B y) []) →
  (∀ y, Law.Calls (· matches .kem ..) (B y) 0) → (keyed K G).chance B ≤ (@primed padData G 0).chance ((opener K G).run (thinned B))
def ToRing : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (C : View G → Prims G Bool) m e f, Sized K → Plain C m e f →
  (@primed padData G 3).chance ((opener K G).run C) ≤ (ring K G m true).chance ((serving K G false).run C) + m * G.n * K.fail
def Solved : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (win : Goal (layered W) α) fin A named m own, G.Ok → Judges win fin →
  (ring K G m own).chance ((solver K named W win).run A) = (ring K G m own).chance ((serving K G named).run (thinned (served K fin A)))
def KeysNamed : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (C : View G → Prims G Bool) (v : Gains) m e f, Sized K → Mono v → Plain C m e f →
  v.Bounds Prim.marked C → v.Back Prim.marked C →
  Near ((ring K G m false).chance ((serving K G false).run C)) ((ring K G m false).chance ((serving K G true).run C))
    (2 * v.hideX 1 (3 * e + f) (1 / 2 ^ 256)) (2 * v.hideE 1 (3 * e + f) (1 / 2 ^ 256) + m * (2 * e) * G.n * spread K)
def FromRing : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (C : View G → Prims G Bool) m e f, Sized K → Plain C m e f →
  (ring K G m true).chance ((serving K G true).run C) ≤ meanR (unif (Party G → Dig)) (fun x =>
    (@primed (keyData K x) G 6).chance ((@learner (keyData K x) G).run fun _ => C (view K x))) + m * G.n * K.fail
def Reduced : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) (α : Type) (pick : Pick G α) (ver : Win → State G → X Bool) A,
  meanR (unif (Party G → Dig)) (fun x => (gameLate ver).chance ((@unlayerBy G α (keyData K x) W pick).run ((undress K W α (view K x)).run A))) ≤
    (gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
