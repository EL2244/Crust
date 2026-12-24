import Block.Statement.Core
/-! # The simulator of the core, on the ideal signer of the kit

The simulator keeps the public state of the core and never sees the key. It takes what depends on the key from the ideal
signer of `MoulinTracked.Signer`, and draws the rest. The block of the session `sid` has the number `sid` at the signer, and its coin is
the public part that the signer draws. For a session with masks `M` it draws `ref`, which stands for `K - M`, the one sum that loads the
true key. A check shows 0 if the returned values that it tests are true. If not, it shows a uniform value and the session ends. A load
that shifts the MAC key and the tags alone can pass only if the shifts give the key, so the simulator notes their ratio
as a guess. -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit Slot row)
variable [kit : Kit]

abbrev Boxed := Prog MoulinTracked.Signer.Call MoulinTracked.Signer.Call.Reply
/-- A call to the signer's oracles. -/
def viaBox (z : IdealSigner.Oracle) : Boxed z.Answer := call (MoulinTracked.Signer.Call.oracle z)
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

variable (Q : Caps)
def simulate : (x : Call) → Public × Notes → Boxed (x.Reply × Public × Notes)
  | .oracle z, σ => (·, σ) <$> viaBox z
  | .keying sid old, (p, n) => if p.Starts Q sid old then do
      let run := if old.isNone then 0 else sid + 1
      let D ← call (MoulinTracked.Signer.Call.mask run (label sid)); let sd ← call (MoulinTracked.Signer.Call.seed run)
      let Xi ← call (MoulinTracked.Signer.Call.sums run)
      let bt ← if old.isNone then call MoulinTracked.Signer.Call.publish else pure none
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
  | .coin sid, (p, n) => if p.Tosses Q sid then do
      let k := (← call (MoulinTracked.Signer.Call.draw sid)).getD (Classical.arbitrary _)
      pure (some k, p.toss sid k, n)
    else pure (none, p, n)
  | .batch sid old k a pub, (p, n) => if p.Batches Q sid old k then do
      let _ ← call (MoulinTracked.Signer.Call.block sid a)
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
        let w ← call (MoulinTracked.Signer.Call.commit sid a msg (dw a - x.dw) (pub a))
        let mw := pack (phase (w.getD 0)) - x.dw
        pure (some (Field.W.of mw), { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, n.setTry sid a { x with mw := mw })
      else pure (none, p, n)
    | _, _ => pure (none, p, n)
  | .test sid a W, (p, n) => match p.batch sid, p.tries sid a with
    | some (_, _, pub, .ready d dw), .opened msg => do
      match ← pickOn viaBox (p.key.getD default) msg (unpack W + pub a) with
      | some c =>
        let x := n.tries sid a; let v := (← call (MoulinTracked.Signer.Call.test sid a c.c)).getD 0
        pure (some (Field.v.of (v - vConst row c.c d)), p.setTry sid a (.tested W c.c),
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
      let z ← if x.ok ∧ σ = x.sum then Option.join <$> call (MoulinTracked.Signer.Call.release sid a) else pure none
      let y ← z.elim (sample (unif _)) fun z => pure (embed (z - scale c (modq (n.keying old).D) + known))
      pure (some (Field.z.of y), p.setTry sid a .done, n)
    | _, _ => pure (none, p, n)
/-- The caller of the ideal signer that the simulator makes of `A`. It hands in the forgery and its guesses. -/
def simulator (A : Adversary) : MoulinTracked.Signer.Adversary := fun _ =>
  (fun r => ⟨some r.1, r.2.2.guesses⟩) <$> (A ()).serve (simulate Q)
    (.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
/-- The signer's caps are those of the scheme. -/
def _root_.Block.Caps.signer : IdealSigner.Caps := ⟨Q.resharings, Q.blocks, Q.attempts⟩
/-- `P^-3` for each value named in a check (two checks in key generation and in a resharing, one in a block), for each load and
for each cover. A block has one load and one check for all its attempts, and each attempt has one cover. -/
def _root_.Block.Caps.checks : ℝ :=
  (Q.names * (2 + 2 * Q.resharings + Q.blocks) + Q.resharings + Q.blocks + Q.attempts) / (Moulin.P : ℝ) ^ 3
/-- **The core shows no more than the ideal signer.** -/
def Simulated : Prop := ∀ [Kit] (Q : Caps) (A : Adversary),
  (game Q).chance A ≤ (MoulinTracked.Signer.game Q.signer .message).chance (simulator Q A) + Q.checks
end Block.Core
