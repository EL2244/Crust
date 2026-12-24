import Block.Statement.Simulator
import Block.Sets.Statement.Scheme
/-! # The core and its simulator

The core of `Block.Statement.Core` and the simulator of `Block.Statement.Simulator`, with the set and the file of each session. Calls,
states and notes are those of these files. The simulator calls the ideal signer of `Block/Signer`, where the block of the session `sid` has
the name `(sid, set)`. -/
noncomputable section
namespace Block.Sets.Core
open Common Moulin MoulinUnaided Finset Classical Function Block.Core
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
attribute [local instance] lines18
variable [U : Rules]

def Tosses (p : Public) (sid : ℕ) : Prop := p.key.isSome ∧ p.coins.lookup sid = none ∧ Allowed p.coins sid
/-- The pick on the returned `W`, for any way to call the oracles. -/
def pickOn {M : Type → Type 1} [Monad M] (sid : ℕ) (ask : (z : Oracle) → M z.Answer) (key : Key) (msg : Bytes) (w : Digits) : M (Option Pick) := do
  let A ← ask (.expandA key.1)
  pick sid (ask <| .hash ·) A (← digest (ask <| .hash ·) ⟨key.1, A, key.2⟩ msg) w
variable (Q : Caps)
def answer : (x : Call) → Public × Secrets → Prog Oracle Oracle.Answer (x.Reply × Public × Secrets)
  | .oracle z, σ => (·, σ) <$> call z
  | .keying sid old, (p, u) => if p.Starts Q sid old then do
      let x ← sample (Keying.law (if old.isNone then authOf u.s <$> unif F else unif Auth))
      let sh := x.total u.s
      pure (some (sh.first old.isNone x.wide (old.elim 0 fun o => (u.keying o).M) + sh.seed), p.start sid old, { u with keying := update u.keying sid x })
    else pure (none, p, u)
  | .seed sid D sd τ, (p, u) => match p.keying sid with
    | some (gen, .started) => do
      let x := u.keying sid; let δ := (x.total u.s).seedCheck gen sd D
      if Cancels Q τ δ then
        let g ← call (Oracle.weights (label sid) sd)
        pure (some (δ, some ((x.total u.s).opened gen g (← call (Oracle.expandA sd.rho)),
          listing g (modq x.wide.1, fun l => x.wide.2 l))),
          p.stage sid gen (.seeded sd), u)
      else pure (some (δ, none), p.stage sid gen .ended, u)
    | _ => pure (none, p, u)
  | .opened sid X b t τ, (p, u) => match p.keying sid with
    | some (gen, .seeded sd) => do
      let δ := ((u.keying sid).total u.s).openedCheck gen (← call (Oracle.weights (label sid) sd)) (← call (Oracle.expandA sd.rho)) X b t
      pure (some δ, p.finish sid gen (Cancels Q τ δ) sd b t, u)
    | _ => pure (none, p, u)
  | .coin sid, (p, u) => if Tosses p sid then (fun k => (some k, p.toss sid k, u)) <$> sample (unif lines18.Pub) else pure (none, p, u)
  | .batch sid old k a pub, (p, u) => if p.Batches Q sid old k then do
      let x ← sample (batchLaw sid k); let A ← call (Oracle.expandA (p.key.getD default).1)
      let y (j : Slot) := ((setOf sid).attempt (x.tries j).x 0 0 (a j) (x.tries j).e).y
      pure (some ((x.total (row sid)).first (u.keying old).M fun j => packed A (y j)),
        { p.setBatch sid (old, k, pub, .started) with count := p.count + (0, 1) },
        { u with batch := update u.batch sid x, y := update u.y sid y })
    else pure (none, p, u)
  | .loaded sid D dw τ, (p, u) => pure <| match p.batch sid with
    | some (old, k, pub, .started) => let δ := ((u.batch sid).total (row sid)).check D
      (some δ, p.setBatch sid (old, k, pub, if Cancels Q τ δ then .ready D.1 dw else .ended), u)
    | _ => (none, p, u)
  | .commit sid a msg, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready ..), .fresh => if p.signed.length < Q.attempts then
        (some (Field.W.of ((u.batch sid).tries a).mw), { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, u)
      else (none, p, u)
    | _, _ => (none, p, u)
  | .test sid a W, (p, u) => match p.batch sid, p.tries sid a with
    | some (_, _, pub, .ready d _), .opened msg => do
      match ← pickOn sid call (p.key.getD default) msg (unpack W + pub a) with
      | some c =>
        let x := ((u.batch sid).tries a).test (row sid) (u.batch sid).M.1
        pure (some (Field.v.of (∑ j, vCoef (row sid) c.c d j * x j)), p.setTry sid a (.tested W c.c), u)
      | none => pure (none, p.setTry sid a .done, u)
    | _, _ => pure (none, p, u)
  | .mask sid a v, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready d dw), .tested W c =>
      let x := (((u.batch sid).total (row sid)).2.2 a).1
      (some (Field.masked.of (x.masked (attemptClaims (row sid) d c (W - dw a) v))), p.setTry sid a (.masked c), u)
    | _, _ => (none, p, u)
  | .respond sid a σ known, (p, u) => pure <| match p.batch sid, p.tries sid a with
    | some (old, _, _, .ready ..), .masked c =>
      let x := (((u.batch sid).total (row sid)).2.2 a).1
      (some (Field.z.of (embed ((u.y sid a).1 + scale c (modq (u.keying old).wide.1) + known) + x.cover σ)), p.setTry sid a .done, u)
    | _, _ => (none, p, u)
def game : Game Unit Call.Reply (Bytes × Sig) :=
  Game.on Oracle.law ((fun s => ((), .init, ⟨s, default, default, 0⟩)) <$> sample Stock.key) (answer Q) fun o σ => wins o σ.1

/-! ## The simulator -/
abbrev Boxed := Prog BlockSigner.Call BlockSigner.Call.Reply
def viaBox (z : Oracle) : Boxed z.Answer := call (BlockSigner.Call.oracle z)
/-- The name of the block of a session. -/
def named (sid : ℕ) : BlockSigner.Name := (sid, setOf sid)
/-- The check value: 0 on true values, and uniform on false ones. -/
def checkValue (ok : Prop) : Boxed F := if ok then pure 0 else sample (unif F)
def simulate : (x : Call) → Public × Notes → Boxed (x.Reply × Public × Notes)
  | .oracle z, σ => (·, σ) <$> viaBox z
  | .keying sid old, (p, n) => if p.Starts Q sid old then do
      let run := if old.isNone then 0 else sid + 1
      let D ← call (BlockSigner.Call.mask run (label sid)); let sd ← call (BlockSigner.Call.seed run)
      let Xi ← call (BlockSigner.Call.sums run)
      let bt ← if old.isNone then call BlockSigner.Call.publish else pure none
      let ref ← if old.isNone then pure 0 else sample (unif Auth)
      let x : KeyingNote := ⟨ref, ← sample (unif _), D.getD 0, sd.getD 0, Xi.getD 0, (bt.getD default).1, (bt.getD default).2⟩
      pure (some (old.elim 0 (fun o => Field.load.of (ref - (n.keying o).ref)) + Field.conv.of (fun k => x.D k - ref.1.s1 k, x.u) +
        Field.seed.of fun ι => group x.sd ι), p.start sid old, { n with keying := update n.keying sid x })
    else pure (none, p, n)
  | .seed sid D sd τ, (p, n) => match p.keying sid with
    | some (gen, .started) => do
      let x := n.keying sid; let ok := sd = x.sd ∧ (gen ∨ D = x.ref); let n := if gen then n else n.guess (D - x.ref)
      let δ ← checkValue ok
      if ok ∧ Cancels Q τ 0 then
        let g ← viaBox (.weights (label sid) sd)
        let rest := if gen then (bitsOf x.b, slotsAt x.t) else 0
        pure (some (δ, some (Field.opened.of (fun ι => group (x.X g) ι, rest),
          fun l => x.Xi l - ∑ k, (cw g l k : Fq) * x.D k)), p.stage sid gen (.seeded sd), n)
      else pure (some (δ, none), p.stage sid gen .ended, n)
    | _ => pure (none, p, n)
  | .opened sid X b t τ, (p, n) => match p.keying sid with
    | some (gen, .seeded sd) => do
      let x := n.keying sid; let ok := X = x.X (← viaBox (.weights (label sid) sd)) ∧ (gen → b = bitsOf x.b ∧ t = x.t)
      pure (some (← checkValue ok), p.finish sid gen (ok ∧ Cancels Q τ 0) sd b t, n)
    | _ => pure (none, p, n)
  | .coin sid, (p, n) => if Tosses p sid then do
      let k := (← call (BlockSigner.Call.coin (named sid))).getD (Classical.arbitrary _)
      pure (some k, p.toss sid k, n)
    else pure (none, p, n)
  | .batch sid old k a pub, (p, n) => if p.Batches Q sid old k then do
      let _ ← call (BlockSigner.Call.block (named sid) (fileOf sid) a)
      let (ref, dw) ← sample (unif (Auth × (Slot → Fin 768 → Fp)))
      pure (some (Field.load.of (ref - (n.keying old).ref) + Field.dw.of dw),
        { p.setBatch sid (old, k, pub, .started) with count := p.count + (0, 1) },
        { n with ref := update n.ref sid ref, tries := update n.tries sid fun j => ⟨dw j, 0, 0, 0, True⟩ })
    else pure (none, p, n)
  | .loaded sid D dw τ, (p, n) => match p.batch sid with
    | some (old, k, pub, .started) => do
      let ok := D = n.ref sid
      pure (some (← checkValue ok), p.setBatch sid (old, k, pub, if ok ∧ Cancels Q τ 0 then .ready D.1 dw else .ended),
        n.guess (D - n.ref sid))
    | _ => pure (none, p, n)
  | .commit sid a msg, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, _, pub, .ready _ dw), .fresh => if p.signed.length < Q.attempts then do
        let x := n.tries sid a
        let w ← call (BlockSigner.Call.commit (named sid) a msg (dw a - x.dw) (pub a))
        let mw := pack (phase (w.getD 0)) - x.dw
        pure (some (Field.W.of mw), { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, n.setTry sid a { x with mw := mw })
      else pure (none, p, n)
    | _, _ => pure (none, p, n)
  | .test sid a W, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, _, pub, .ready d dw), .opened msg => do
      match ← pickOn sid viaBox (p.key.getD default) msg (unpack W + pub a) with
      | some c =>
        let x := n.tries sid a; let v := (← call (BlockSigner.Call.test (named sid) a c.c)).getD 0
        pure (some (Field.v.of (v - vConst (row sid) c.c d)), p.setTry sid a (.tested W c.c),
          n.setTry sid a { x with v := v, ok := W = dw a + x.mw })
      | none => pure (none, p.setTry sid a .done, n)
    | _, _ => pure (none, p, n)
  | .mask sid a v, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready ..), .tested _ c => do
      let x := n.tries sid a; let y ← sample (unif F)
      pure (some (Field.masked.of y), p.setTry sid a (.masked c), n.setTry sid a { x with sum := y, ok := x.ok ∧ v = x.v })
    | _, _ => pure (none, p, n)
  | .respond sid a σ known, (p, n) => match p.batch sid, p.tries sid a with
    | some (old, _, _, .ready ..), .masked c => do
      let x := n.tries sid a
      let z ← if x.ok ∧ σ = x.sum then Option.join <$> call (BlockSigner.Call.release (named sid) a) else pure none
      let y ← z.elim (sample (unif _)) fun z => pure (embed (z - scale c (modq (n.keying old).D) + known))
      pure (some (Field.z.of y), p.setTry sid a .done, n)
    | _, _ => pure (none, p, n)
/-- The caller of the ideal signer that the simulator makes of `A`. It hands in the forgery and its guesses. -/
def simulator (A : Adversary) : BlockSigner.Adversary := fun _ =>
  (fun r => ⟨some r.1, r.2.2.guesses⟩) <$> (A ()).serve (simulate Q)
    (.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
end Block.Sets.Core
