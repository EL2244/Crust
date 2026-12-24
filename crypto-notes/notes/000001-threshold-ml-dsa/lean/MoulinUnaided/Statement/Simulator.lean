import MoulinUnaided.Statement.Core
/-! # The simulator of the core, on the ideal signer

The simulator keeps the public state of the core and never sees the key. It takes what depends on the key from the ideal
signer, and draws the rest. For a session with masks `M` it draws `ref`, which stands for `K - M`, the one sum that loads the
true key. A check shows 0 if the returned values that it tests are true. If not, it shows a uniform value and the session ends. A load
that shifts the MAC key and the tags alone can pass only if the shifts give the key, so the simulator notes their ratio
as a guess. -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function

abbrev Boxed := Prog IdealSigner.Call IdealSigner.Call.Reply
/-- A call to the signer's oracles. -/
def viaBox (z : IdealSigner.Oracle) : Boxed z.Answer := call (IdealSigner.Call.oracle z)
/-- Notes on a key generation or resharing: `ref`, `u = mb - wb` and the signer's `D = s₁ - wm`, seed, sums `Ξ`, bits and `t~`. -/
structure KeyingNote where
  (ref : Auth) (u : Fin 21 → Fp) (D : Vec 5 ℤ) (sd : LateSeed) (Xi : Fin 21 → ℤ) (b : Bool × Bool) (t : Vec 6 Fp)
/-- Notes on an attempt: the values shown in the batch and in rounds 1 to 3, and whether the replies of rounds 1 and 2 so far were true for the returned `dw`, which no check covers. -/
structure TryNote where (dw mw : Fin 768 → Fp) (v : Fp) (sum : F) (ok : Prop)
structure Notes where (keying : ℕ → KeyingNote) (ref : ℕ → Auth) (tries : ℕ → Slot → TryNote) (guesses : List Pair)
def Notes.setTry (n : Notes) (sid : ℕ) (a : Slot) (x : TryNote) : Notes := { n with tries := update n.tries sid (update (n.tries sid) a x) }
/-- Notes the key that a shift `x` of the loaded sums names. -/
def Notes.guess (n : Notes) (x : Auth) : Notes := { n with guesses := KeyVec.pair (fun j => x.2.2 j / x.2.1) :: n.guesses }
/-- The true values `⟨cw_l, s₁(m)⟩ + mb_l` of the conversion rows. -/
def KeyingNote.X (x : KeyingNote) (g : Weights) (l : Fin 21) : Fp := x.Xi l + x.u l - ∑ k, cw g l k * x.ref.1.s1 k
/-- The check value: 0 on true values, and uniform on false ones. -/
def checkValue (ok : Prop) : Boxed F := if ok then pure 0 else sample (unif F)
/-- The signer's name of the block of attempt `a`. -/
def block (sid : ℕ) (k : Size) (b : Fin 8) : IdealSigner.BlockId := (8 * sid + b, k)

variable (Q : Caps)
def simulate : (x : Call) → Public × Notes → Boxed (x.Reply × Public × Notes)
  | .oracle z, σ => (·, σ) <$> viaBox z
  | .keying sid old, (p, n) => if p.Starts Q sid old then do
      let run := if old.isNone then 0 else sid + 1
      let D ← call (IdealSigner.Call.mask run (label sid)); let sd ← call (IdealSigner.Call.seed run)
      let Xi ← call (IdealSigner.Call.sums run)
      let bt ← if old.isNone then call IdealSigner.Call.publish else pure none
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
  | .batch sid old k a pub, (p, n) => if p.Batches Q sid old then do
      let _ ← each 8 fun b => call (IdealSigner.Call.block (block sid k b) fun j => a (b, j))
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
    | some (_, k, pub, .ready _ dw), .fresh => if p.signed.length < Q.attempts then do
        let x := n.tries sid a
        let w ← call (IdealSigner.Call.commit (block sid k a.1) a.2 msg (dw a - x.dw) (pub a))
        let mw := pack (phase (w.getD 0)) - x.dw
        pure (some (Field.W.of mw), { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, n.setTry sid a { x with mw := mw })
      else pure (none, p, n)
    | _, _ => pure (none, p, n)
  | .test sid a W, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, k, pub, .ready d dw), .opened msg => do
      match ← pickOn viaBox (p.key.getD default) msg (unpack W + pub a) with
      | some c =>
        let x := n.tries sid a; let v := (← call (IdealSigner.Call.test (block sid k a.1) a.2 c.c)).getD 0
        pure (some (Field.v.of (v - vConst k.row c.c d)), p.setTry sid a (.tested W c.c),
          n.setTry sid a { x with v := v, ok := W = dw a + x.mw })
      | none => pure (none, p.setTry sid a .done, n)
    | _, _ => pure (none, p, n)
  | .mask sid a v, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, _, _, .ready ..), .tested _ c => do
      let x := n.tries sid a; let y ← sample (unif F)
      pure (some (Field.masked.of y), p.setTry sid a (.masked c), n.setTry sid a { x with sum := y, ok := x.ok ∧ v = x.v })
    | _, _ => pure (none, p, n)
  | .respond sid a σ known, (p, n) => match p.batch sid, p.tries sid a with
    | some (old, k, _, .ready ..), .masked c => do
      let x := n.tries sid a
      let z ← if x.ok ∧ σ = x.sum then Option.join <$> call (IdealSigner.Call.release (block sid k a.1) a.2) else pure none
      let y ← z.elim (sample (unif _)) fun z => pure (embed (z - scale c (modq (n.keying old).D) + known))
      pure (some (Field.z.of y), p.setTry sid a .done, n)
    | _, _ => pure (none, p, n)
/-- The caller of the ideal signer that the simulator makes of `A`. It hands in the forgery and its guesses. -/
def simulator (A : Adversary) : IdealSigner.Adversary := fun _ =>
  (fun r => ⟨some r.1, r.2.2.guesses⟩) <$> (A ()).serve (simulate Q)
    (.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
/-- The signer's caps: eight blocks for each batch. -/
def _root_.MoulinUnaided.Caps.signer : IdealSigner.Caps := ⟨Q.resharings, 8 * Q.batches, Q.attempts⟩
/-- `P^-3` for each value named in a check (two checks in key generation and in a resharing, one in a batch), for each load and
for each cover. -/
def _root_.MoulinUnaided.Caps.checks : ℝ :=
  (Q.names * (2 + 2 * Q.resharings + Q.batches) + Q.resharings + Q.batches + Q.attempts) / (Moulin.P : ℝ) ^ 3
/-- **The core shows no more than the ideal signer.** -/
def Simulated : Prop := ∀ (Q : Caps) (A : Adversary),
  (game Q).chance A ≤ (IdealSigner.game Q.signer .message).chance (simulator Q A) + Q.checks
end MoulinUnaided.Core
