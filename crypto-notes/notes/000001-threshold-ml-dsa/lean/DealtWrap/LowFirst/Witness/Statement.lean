import DealtWrap.LowFirst.Statement
import DealtWrap.Protocol.Witness.Statement
/-! # The low part first: the form can be played, and what fails without a rule

The coordinator here serves one set of the second form, of three among five parties, with `T = 3` and two corrupt parties, in the setting of
`Protocol/Witness/Statement`. The honest members 2 and 3 answer. The claims on runs hold for every function in place of `G` (with answers in
range where they say so), and at every end of the run. A claim that some end exists gives one point and no rate. Each control drops one
rule in a variant of `answer`, and its last clause fails for the variant and holds for the protocol as it stands. No control drops the flag of the form. The rules that both forms
share have their controls in `Protocol/Witness/Statement`, and `DealtWrap.Witness.Wraps` gives what `V` beside `ψ'` shows, with no control at a usual matrix. -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot)
set_option synthInstance.maxSize 4096

/-- No change; no test (a) in step 3; no test of the digest, or no public test, in step 4; the mask under `κ_V` alone, or under `κ` alone. -/
inductive Change | none | inside | digest | test | locks | free deriving DecidableEq
/-- The function `G` as a variant reads it. -/
def Change.move (ch : Change) (G : (z : Oracle five) → z.Answer) : (z : Oracle five) → z.Answer
  | .mask a κV κ => match ch with | locks => G (.mask a κV 0) | free => G (.mask a 0 κ) | _ => G (.mask a κV κ)
  | z => G z
variable (ch : Change) (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair) (points : Party five → Vec 5 Fq)
/-- The answers of `answer`, with the change in steps 3 and 4. -/
def changed : (x : Call five) → State five → Prog (Oracle five) Oracle.Answer (x.Reply × State five)
  | .thirdLow i a psi, σ => pure <| match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨r, rq, .picked _ _ _ c⟩ => if g.lowFirst ∧ (ch = .inside ∨ Inside psi) then
        (some (lock (σ.log.vector a.1 i) rq r.dg c psi (g.share i) (e.share i)), { σ with log := σ.log.put a i ⟨r, rq, .locked c psi⟩ })
      else (none, σ)
    | _, _, _ => (none, σ)
  | .fourth i a κV ctV, σ => match σ.sets a.1, σ.entries a, σ.log.records a i with
    | some g, some e, some ⟨_, _, .locked c psi⟩ => do
      let d ← call (Oracle.digL a κV ctV); let p ← call (Oracle.padL a κV)
      pure (if (ch = .digest ∨ d = (σ.log.kept a i).1) ∧
        (ch = .test ∨ Test a₀.2 (image a₀.2 s) c (σ.log.kept a i).2 psi (ctV - p).vals) ∧ g.lowFirst then some (e.more i).2 else none, σ)
    | _, _, _ => pure (none, σ)
  | x, σ => answer H a₀ s points x σ
/-- With no change this is the protocol. -/
def Unchanged : Prop := (∀ H a₀ s points, changed .none H a₀ s points = answer H a₀ s points) ∧ ∀ G, Change.move .none G = G

/-! ## The coordinator -/
abbrev Caller := Prog (Call five) Call.Reply
def ask (z : Oracle five) : Caller z.Answer := call (Call.oracle z)
/-- What the coordinator plays itself: the corrupt member's shares for the set and for the attempt, and the message. -/
structure Side where (forSet : SetShare) (forLow : Vec 6 Fq) (forTry : TryShare) (forMore : More) (msg : Bytes)
/-- How it runs. The default values are those of an honest run. -/
structure Plan where
  /-- Texts for `w₁` and `⌊V/16⌋` that it seals itself under the keys 0, and names in place of the dealer's from step 1 on. -/
  own : Option (Text 1536 4 × Text 1536 19) := none
  /-- A text for `⌊V/16⌋` that it seals under the sum of the locks, and shows in step 4 alone. -/
  fake : Option (Text 1536 19) := none
variable (t : Vec 6 Fq) (point : Vec 5 Fq) (o : Side) (p : Plan)
/-- The set: the corrupt member's shares with the corrections, and the vector. -/
def setup : Caller (SetShare × Vec 6 Fq × Vec 5 Fq) := do
  let y := (← call (Call.set 0 members false true o.forSet o.forLow)).getD 0; let outside := o.forSet + (0, y.1)
  let x ← call (Call.point 2 0); let x' ← call (Call.point 3 0)
  let D := 4 + x.getD 0 + x'.getD 0 + weight members 1 • point + o.forSet.1.2.2.1
  let x ← call (Call.check 2 0 D); let x' ← call (Call.check 3 0 D)
  let κ := x.getD 0 + x'.getD 0 + check a₀.2 t D outside
  let _ ← call (Call.ready 2 0 κ); let _ ← call (Call.ready 3 0 κ)
  pure (outside, o.forLow + y.2.2, D)
/-- The entry in the store, or texts of its own: its parts of the attempt, `ct_w`, `ct_V`, `dg_V` and `dg`. -/
def entry : Caller ((TryShare × More) × Text 1536 4 × Text 1536 19 × Dig × Dig) := do
  let ((ctW, ctV, dg, cor), y) := (← call (Call.store slot o.forTry o.forMore)).getD (0, none)
  let mine := (o.forTry + (0, cor), o.forMore + ((y.getD 0).2, 0))
  match p.own with
  | none => pure (mine, ctW, ctV, (y.getD 0).1, dg)
  | some (w, v) =>
    let ctW := w + (← ask (.padW slot 0)); let ctV := v + (← ask (.padL slot 0)); let dgV ← ask (.digL slot 0 ctV)
    pure (mine, ctW, ctV, dgV, ← ask (.dig slot 0 ctW dgV))
/-- What it holds at the end: the vector, its parts of the attempt, the digest, `c`, the two sums of step 2, whether both members sent a
lock, the sum of the locks, the text that it opens under this sum, the pair that it shows in step 4, whether both members answered, the
sum of step 4, the stream of both sums and the assembled signature. -/
structure View where
  (vector : Vec 5 Fq) (mine : TryShare × More) (dg : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M)) (low : Vec 6 Fq) (locked : Bool) (key : K)
  (top : Text 1536 19) (shown : K × Text 1536 19) (freed : Bool) (free : K) (mask : Vec 5 ℤ) (sig : Sig)
/-- Steps 1 to 4. -/
def steps (y : SetShare × Vec 6 Fq × Vec 5 Fq) (e : (TryShare × More) × Text 1536 4 × Text 1536 19 × Dig × Dig) : Caller View := do
  let (mine, ctW, ctV, dgV, dg) := e
  let x ← call (Call.first 2 ⟨o.msg, slot, dg⟩); let x' ← call (Call.first 3 ⟨o.msg, slot, dg⟩)
  let k := if p.own.isSome then 0 else mine.1.1.1 + x.getD 0 + x'.getD 0
  let z := (← call (Call.second 2 slot k ctW dgV)).getD 0; let z' := (← call (Call.second 3 slot k ctW dgV)).getD 0
  let w := ctW - (← ask (.padW slot k)); let w1 : Vec 6 (ZMod 16) := fun j => w.vals j; let c := cOf H (muOf H a₀ t o.msg) w1
  let psi := z.1 + z'.1 + response (some y.2.2) c y.1 mine.1 + scale c (lowered y.2.2)
  let low := z.2 + z'.2 + lowShare c y.2.1 mine.2.1 - 16 • scale c (t - a₀.2.app (y.2.2 - 4))
  let l ← call (Call.thirdLow 2 slot psi); let l' ← call (Call.thirdLow 3 slot psi)
  let rq ← ask (.request ⟨o.msg, slot, dg⟩)
  let κV := l.getD 0 + l'.getD 0 + lock (some y.2.2) rq dg c psi y.1 mine.1
  let pad ← ask (.padL slot κV)
  let shown := if p.own.isSome then (0, ctV) else (κV, p.fake.elim ctV (· + pad))
  let f ← call (Call.fourth 2 slot shown.1 shown.2); let f' ← call (Call.fourth 3 slot shown.1 shown.2)
  let κ := mine.2.2 + f.getD 0 + f'.getD 0
  let mask ← ask (.mask slot κV κ)
  pure ⟨y.2.2, mine, dg, c, psi, low, l.isSome && l'.isSome, κV, ctV - pad, shown, f.isSome && f'.isSome, κ, mask,
    signature a₀.2 t (ctOf H (muOf H a₀ t o.msg) w1) c (w1, psi, 0) mask⟩
/-- One whole run. -/
def run : Caller View := do steps H a₀ t o p (← setup a₀ t point o) (← entry o p)

/-! ## Ends of runs -/
/-- The values that stay fixed in a run: `G`, `H`, the seed with its matrix, a short key and points of its sharing. -/
structure World where
  (G : (z : Oracle five) → z.Answer) (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair)
  (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (points : Party five → Vec 5 Fq) (shared : points ∈ (sharing five s).support)
/-- The answers of `G` lie in range, as those of the random oracle do. -/
def World.Ranged (W : World) : Prop := ∀ z, W.G z ∈ z.law.support
/-- The ends of a caller against a variant. -/
def World.ends (W : World) (ch : Change) {α : Type} (B : Caller α) : Set (α × State five) :=
  (fixed (ch.move W.G) (B.serve (changed ch W.H W.a₀ W.s W.points) ⟨fun _ => none, fun _ => none, .empty⟩)).support
/-- An end of a whole run, with the set and the entry of its state. -/
structure End (W : World) (ch : Change) (o : Side) (p : Plan) where
  (v : View) (σ : State five) (g : Signers five) (e : Entry five)
  (reached : (v, σ) ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p)) (set : σ.sets 0 = some g) (entry : σ.entries slot = some e)
namespace End
variable {ch o p} {W : World} (x : End W ch o p)
/-- The set can sign: all values of `D = s₁ + 4 + r` are at least 8. -/
def Fit : Prop := ∀ j, 8 ≤ ((modq W.s.1 + 4 + x.g.keys.2.2.1) j).val
/-- The two keys, read from the shares. -/
def κV : K := x.v.mine.1.2 + (x.e.share 2).2 + (x.e.share 3).2 - onVec x.g.keys.1 x.e.d.xi - onDig x.g.keys.2.1 x.e.dg
def κ : K := x.v.mine.2.2 + (x.e.more 2).2 + (x.e.more 3).2
/-- The true view at the coordinator's `c`. -/
def view : DealtWrap.View := x.e.d.view .L W.s x.v.c
def Passes : Prop := DealtWrap.Passes .L W.a₀.2 (image W.a₀.2 W.s) x.v.c x.view
/-- The coordinator has opened the true `⌊V/16⌋`. -/
def Opened : Prop := x.v.top.vals = fun j => (x.e.d.V j).val / 16
def Accepted : Prop := accepts (LowerBounds.Exact.fixedHash W.H) 55 (.of W.a₀ (image W.a₀.2 W.s)) o.msg x.v.sig = pure True
end End
/-- Each end of a run has a set and an entry. -/
def Ends : Prop := ∀ (W : World) ch o p, (∃ y, y ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p)) ∧
  ∀ y ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p), ∃ x : End W ch o p, (x.v, x.σ) = y

/-! ## An honest run -/
/-- **The messages add up.** If the set can sign, the message counts as signed, `c` is the challenge of the dealer's `w₁`, and the shares of
step 2 add up to `ψ` and `ψ'`. Both members lock exactly if (a) holds, and then the locks add up to `κ_V` and `V` opens. Both answer step 4 exactly
if the true view passes. Then the mask opens, and the signature is accepted and counts as given. Otherwise no member takes step 1. -/
def Honest : Prop := ∀ W o (x : End W .none o {}), W.Ranged → let t := image W.a₀.2 W.s
  (¬ x.Fit → ∀ i, x.σ.log.records slot i = none) ∧
  (x.Fit → x.σ.Signed o.msg ∧ x.v.c = cOf W.H (muOf W.H W.a₀ t o.msg) x.e.d.w1 ∧ (x.v.psi, x.v.low) = x.view.2 ∧
    (x.v.locked ↔ Inside x.view.2.1) ∧ (x.v.locked → x.v.key = x.κV ∧ x.Opened) ∧ (x.v.freed ↔ x.Passes) ∧
    (x.Passes → x.v.free = x.κ ∧ x.v.mask = x.e.m ∧ x.Accepted ∧ x.σ.Given W.H W.a₀ W.s o.msg x.v.sig))
/-- **The output.** With `G` as a random oracle, the assembled signature is accepted and counts as given at least 0.998 times as often as Sign
of kind L passes, whose rate `DealtWrap.Witness.Often` bounds. -/
def Output : Prop := ∀ (W : World) o, let t := image W.a₀.2 W.s
  998 / 1000 * Env.closed.Pr ((·.2 ≠ none) <$> sign (LowerBounds.Exact.fixedHash W.H) W.a₀.2 W.s .L (muOf W.H W.a₀ t o.msg)) ≤
    (Env.random Oracle.law).Pr ((fun y => accepts (LowerBounds.Exact.fixedHash W.H) 55 (.of W.a₀ t) o.msg y.1.sig = pure True ∧
      y.2.Given W.H W.a₀ W.s o.msg y.1.sig) <$> (run W.H W.a₀ t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points)
      ⟨fun _ => none, fun _ => none, .empty⟩)
/-- The honest coordinator makes at most 4 calls of `G` and 16 others, so it meets the premise of the theorems. -/
def Meets : Prop := ∀ H o, Within (S := five) (fun i => (fun v => (o.msg, v.sig)) <$> run H i.1.1 i.1.2 ((i.2 1).getD 0) o {}) 4 16
/-- In each setting a forger with no bound on its work and no call wins both games for sure, which tests the condition for a win alone.
No clause is on the honest coordinator. -/
def Wins : Prop := ∀ (S : Setting) H expandA, ∃ B : Adversary S, Within B 0 0 ∧ ∀ strong, chance H expandA strong B = 1
/-- The forms are kept apart: the dealer serves the second form only with a load, and on each set the steps of the other form give no answer.
No control drops this rule. -/
def Apart : Prop := ∀ (S : Setting) H a₀ s points (σ : State S) (G : (z : Oracle S) → z.Answer),
  (∀ n members (holds : Bool) known more, holds ∨ ¬ S.loads → answer H a₀ s points (.set n members holds true known more) σ = pure (none, σ)) ∧
  ∀ i a, ∀ g ∈ σ.sets a.1, (g.lowFirst → ∀ psi ct, ∀ y ∈ (fixed G (answer H a₀ s points (.third i a psi ct) σ)).support, y.1 = none) ∧
    (¬ g.lowFirst → (∀ psi, answer H a₀ s points (.thirdLow i a psi) σ = pure (none, σ)) ∧
      ∀ κV ct, ∀ y ∈ (fixed G (answer H a₀ s points (.fourth i a κV ct) σ)).support, y.1 = none)

/-! ## Controls -/
/-- **Without (a) in step 3, both members lock and `V` opens on each attempt of a set that can sign.** At some point (a) fails, for each short
key. With the rule a lock implies (a), and `V` stays shut at such a point. -/
def NeedsInside : Prop := (∀ W o (x : End W .inside o {}), x.Fit → x.v.locked ∧ x.Opened) ∧
  (∀ W : World, ∃ G o, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .inside o {}, x.Fit ∧ ¬ Inside x.view.2.1) ∧
  (∀ W o p (x : End W .none o p), x.v.locked → Inside x.v.psi) ∧
  ∀ W : World, ∃ G o, World.Ranged { W with G := G } ∧
    ∃ x : End { W with G := G } .none o {}, x.Fit ∧ ¬ Inside x.view.2.1 ∧ ¬ x.Opened
/-- **Without the public test in step 4, or with the mask under `κ_V` alone, the mask opens on each attempt that meets (a).** At some point
such an attempt fails the test. With both rules the mask stays shut at such a point. Both points are at a planted hash, matrix and key. -/
def NeedsTest : Prop := (∀ W o, ∀ ch ∈ [Change.test, .locks], ∀ x : End W ch o {}, x.v.locked → x.v.mask = x.e.m) ∧
  (∀ ch ∈ [Change.test, .locks], ∃ W o, World.Ranged W ∧ ∃ x : End W ch o {}, x.v.locked ∧ ¬ x.Passes) ∧
  ∃ W o, World.Ranged W ∧ ∃ x : End W .none o {}, x.v.locked ∧ ¬ x.Passes ∧ x.v.mask ≠ x.e.m
/-- **Without the digest in step 4, the mask opens on each text of the coordinator that passes the test,** once both members have locked.
At some point both answer and the true view fails. With the rule both members answer only if the digest fits, and the mask stays shut at
a point with such a text. No clause says that the mask opens at the first point, or that the true view fails at the second. Both points are at a planted hash, matrix and key. -/
def NeedsDigest : Prop := (∀ W o v (x : End W .digest o { fake := some v }), x.v.locked →
    Test W.a₀.2 (image W.a₀.2 W.s) x.v.c x.e.d.w1 x.v.psi v.vals → x.v.freed ∧ x.v.mask = x.e.m) ∧
  (∃ W o v, World.Ranged W ∧ ∃ x : End W .digest o { fake := some v }, x.v.freed ∧ ¬ x.Passes) ∧
  (∀ W o p (x : End W .none o p), x.v.freed → W.G (.digL slot x.v.shown.1 x.v.shown.2) = (x.σ.log.kept slot 2).1) ∧
  ∃ W o v, World.Ranged W ∧ ∃ x : End W .none o { fake := some v }, x.v.locked ∧ x.v.mask ≠ x.e.m ∧
    Test W.a₀.2 (image W.a₀.2 W.s) x.v.c x.e.d.w1 x.v.psi v.vals
/-- **With the mask under `κ` alone, it opens on texts that the coordinator sealed itself.** At some point the digest is false. In the protocol as
it stands all shares of `κ` leave at such a point too, and `κ_V` alone keeps the mask shut. -/
def NeedsLocks : Prop := (∀ W o w (x : End W .free o { own := some w }), x.v.freed → x.v.mask = x.e.m) ∧
  (∀ W : World, ∃ G o w, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .free o { own := some w }, x.v.freed ∧ x.v.dg ≠ x.e.dg) ∧
  ∀ W : World, ∃ G o w, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none o { own := some w },
    x.v.freed ∧ x.v.free = x.κ ∧ x.v.dg ≠ x.e.dg ∧ x.v.mask ≠ x.e.m
/-- Each key that ML-DSA-65 draws, with each hash and matrix, is in a `World` of each form. So the claims for each `World` with no further premise reach it. -/
def StockKeys : Prop := ∀ s ∈ Stock.key.support, ∀ H a₀,
  (∃ W : Protocol.Witness.World, W.H = H ∧ W.a₀ = a₀ ∧ W.s = s) ∧ ∃ W : World, W.H = H ∧ W.a₀ = a₀ ∧ W.s = s
end DealtWrap.LowFirst.Witness
