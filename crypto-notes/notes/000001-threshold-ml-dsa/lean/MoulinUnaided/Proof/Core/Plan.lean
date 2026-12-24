import MoulinUnaided.Statement.Simulator
import Common.Tools.Mean
/-! # The plan of the proof that the core shows no more than the ideal signer

The oracles are fixed to a table `O`. A state `J` of the simulator and the ideal signer, with uniform noise for the MAC key
and the one-time keys, gives a state of the core (`plus`). Each call keeps this link of distributions, but for `P^-3` times
its cost, or else a guess of the simulator is a valid key. One-time keys that have served are never read again, so tests
on states are taken up to them (`Agree`). -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal

abbrev Table := (z : Oracle) → z.Answer
/-- The simulator's state, the key and the signer's state. -/
structure Joint where (p : Public) (n : Notes) (s : Pair) (box : IdealSigner.State)
variable (O : Table) (Q : Caps)
/-- A call of the core, and the same call of the simulator on the signer. -/
def real (x : Call) (σ : Public × Secrets) : PMF (x.Reply × Public × Secrets) := fixed O (answer Q x σ)
def both (x : Call) (J : Joint) : PMF (x.Reply × Joint) :=
  (fixed O ((simulate Q x (J.p, J.n)).serve (IdealSigner.answer Q.signer J.s) J.box)).map fun r =>
    (r.1.1, ⟨r.1.2.1, r.1.2.2, J.s, r.2⟩)

/-! ## From the simulator's state to the core's -/
/-- The one-time keys under one session name: for a key generation or resharing, for the key rows of a batch and for its
attempts. -/
abbrev Noise := KeyingKeys × (Fin 982 → F) × (Slot → Keys AttemptRow)
instance : Fintype KeyingKeys := inferInstance
instance : Fintype (Keys AttemptRow) := inferInstance
instance : Fintype Noise := inferInstance
/-- The quotient mask that gives `t`. -/
def maskOf (A : Mat) (s : Pair) (t : Vec 6 Fp) : QuotientMask := if h : ∃ κ, maskedImage A s κ = t then h.choose else 0
/-- The matrix of the kept key. -/
def Joint.A (J : Joint) : Mat := O (.expandA (J.p.key.getD default).1)
def Joint.size (J : Joint) (sid : ℕ) : Size := ((J.p.batch sid).map (·.2.1)).getD .small
/-- The signer's attempt for slot `a` of the batch `sid`. -/
def Joint.held (J : Joint) (sid : ℕ) (a : Slot) : IdealSigner.Attempt :=
  (J.box.attempt (block sid (J.size sid) a.1) a.2).getD ⟨0, 0, 0, 0, 0, 0, .spent⟩
/-- All claims of round 3 were true. -/
def Joint.Clean (J : Joint) (sid : ℕ) (a : Slot) : Prop :=
  (J.n.tries sid a).ok ∧ Accepts (J.size sid).row (J.n.tries sid a).v (J.held sid a).r
/-- The keys of an attempt. Once round 3 has shown, `φ` is the check value less the shown value. -/
def Joint.keys (J : Joint) (sid : ℕ) (a : Slot) (K : Keys AttemptRow) : Keys AttemptRow := match J.p.tries sid a with
  | .masked _ => (K.1, (if J.Clean sid a then 0 else K.2.1) - (J.n.tries sid a).sum, K.2.2)
  | _ => K
def Joint.keying (J : Joint) (χ : F) (sid : ℕ) (Δ : KeyingKeys) : Keying :=
  let x := J.n.keying sid; let wb := x.Xi - weigh (O (.weights (label sid) x.sd)) J.s.1
  ⟨authOf J.s χ - x.ref, x.u + fun l => (wb l : Fp), x.sd, maskOf (O (.expandA x.sd.rho)) J.s x.t, Δ, J.s.1 - x.D, wb⟩
def Joint.batch (J : Joint) (χ : F) (sid : ℕ) (Δ : (Fin 982 → F) × (Slot → Keys AttemptRow)) : Batch :=
  ⟨authOf J.s χ - J.n.ref sid, Δ.1, fun a => let τ := J.held sid a
    ⟨τ.x, τ.E, τ.r, 0, packed (J.A O) τ.y - (J.n.tries sid a).dw, J.keys sid a (Δ.2 a)⟩⟩
/-- The secrets of the core. -/
def Joint.plus (J : Joint) (χ : F) (ν : ℕ → Noise) : Secrets :=
  ⟨J.s, fun sid => J.keying O χ sid (ν sid).1, fun sid => J.batch O χ sid (ν sid).2, fun sid a => (J.held sid a).y⟩

/-! ## What later calls can read -/
def _root_.MoulinUnaided.Keying.Same (g : Bool × KeyingStage) (x y : Keying) : Prop :=
  x.M = y.M ∧ x.mb = y.mb ∧ x.sd = y.sd ∧ x.wide = y.wide ∧ (g.1 → x.κ = y.κ) ∧ match g.2 with
    | .started => x.Δ = y.Δ
    | .seeded _ => x.Δ.2.1 = y.Δ.2.1 ∧ x.Δ.2.2.2 = y.Δ.2.2.2
    | _ => True
def _root_.MoulinUnaided.Try.Same (g : TryStage) (x y : Try) : Prop :=
  x.x = y.x ∧ x.E = y.E ∧ x.r = y.r ∧ x.mw = y.mw ∧ match g with
    | .masked _ => x.Δ.2 = y.Δ.2
    | .done => True
    | _ => x.Δ = y.Δ
structure Agree (p : Public) (u u' : Secrets) : Prop where
  s : u.s = u'.s
  keying : ∀ sid, ∀ g ∈ p.keying sid, (u.keying sid).Same g (u'.keying sid)
  batch : ∀ sid, ∀ g ∈ p.batch sid, (u.batch sid).M = (u'.batch sid).M ∧ (g.2.2.2 = .started → (u.batch sid).Δ = (u'.batch sid).Δ) ∧
    u.y sid = u'.y sid ∧ ∀ a, ((u.batch sid).tries a).Same (p.tries sid a) ((u'.batch sid).tries a)
  wide : ∀ sid, ∀ g ∈ p.batch sid, (u.keying g.1).wide = (u'.keying g.1).wide
/-- A test on a reply and a state, with values in `[0, 1]`, that reads no dead key. -/
structure Fair {α : Type} (G : α × Public × Secrets → ℝ≥0∞) : Prop where
  le : ∀ r, G r ≤ 1
  agree : ∀ a p u u', Agree p u u' → G (a, p, u) = G (a, p, u')

/-! ## The invariant -/
/-- The pick at the fixed table. -/
def pickAt (key : Key) (msg : Bytes) (w : Digits) : Option Pick :=
  let A := O (.expandA key.1); let mu := take 64 (O (.hash (take 64 (O (.hash (PK.encode ⟨key.1, A, key.2⟩))) ++ msg)))
  let ct (j : Fin 16) := take 48 (O (.hash (hashPoint A mu w j))); let c (j : Fin 16) := sampleInBall (O (.hash (ct j)))
  (firstPassing c).map fun j => ⟨ranked A w j, ct j, c j⟩
/-- The true value of `v`. -/
def Joint.trueV (J : Joint) (sid : ℕ) (a : Slot) (c : Poly) : Fp :=
  let τ := J.held sid a; let ρ := (J.size sid).row
  (linearForm c (cross ρ τ.x J.s) (gram ρ J.s) : ℤ) + τ.E + τ.r
/-- The signer's attempt fits the stage of the core's attempt, for the loaded `dw` and the public digits. -/
def Joint.Fits (J : Joint) (sid : ℕ) (a : Slot) (dw : Fin 768 → Fp) (pub : Digits) : Prop :=
  let τ := J.held sid a; let x := J.n.tries sid a
  match J.p.tries sid a with
  | .fresh => τ.stage = .made
  | .opened msg => x.mw = packed (J.A O) τ.y - x.dw ∧ τ.stage = .opened (pickAt O (J.p.key.getD default) msg (unpack (dw + x.mw) + pub))
  | .tested W c => x.mw = packed (J.A O) τ.y - x.dw ∧ x.v = J.trueV sid a c ∧ (x.ok ↔ W = dw + x.mw) ∧
      ∃ pk, τ.stage = .tested pk c x.v ∧ (x.ok → ∃ y ∈ pk, y.c = c)
  | .masked c => ∃ pk, τ.stage = .tested pk c x.v ∧ (x.ok → ∃ y ∈ pk, y.c = c)
  | .done => True
/-- The attempts of started batches that are not yet opened. -/
def Public.unopened (p : Public) : ℝ≥0∞ := ∑' sid, if (p.batch sid).isSome then (#{a | p.tries sid a = .fresh} : ℝ≥0∞) else 0
structure Joint.Facts (J : Joint) : Prop where
  short : Common.size J.s.1 ≤ 4 ∧ Common.size J.s.2 ≤ 4
  caps : J.p.count.1 ≤ Q.resharings ∧ J.p.count.2 ≤ Q.batches
  blank : J.p.made = false → J.box.runs = [] ∧ J.box.published = false ∧ J.box.key = none ∧ J.p.key = none ∧ J.p.count = 0 ∧
    ∀ sid, J.p.keying sid = none
  published : J.p.made = true → J.box.published = true
  runs : J.box.runs.length = J.p.made.toNat + J.p.count.1 ∧
    ∀ x ∈ J.box.runs, x.1 = 0 ∨ ∃ sid, x.1 = sid + 1 ∧ (J.p.keying sid).isSome
  gen : ∀ sid st, J.p.keying sid = some (true, st) → let x := J.n.keying sid; let A := O (.expandA x.sd.rho)
    x.ref = 0 ∧ x.b = testBits J.s ∧ (∃ κ, maskedImage A J.s κ = x.t) ∧
      J.box.key = (if Moulin.Kept x.b x.t then some (.of (x.sd.rho, A) (reduceQ x.t), reduceQ x.t) else none) ∧
      (st ≠ .kept → J.p.key = none)
  single : ∀ j st j' st', J.p.keying j = some (true, st) → J.p.keying j' = some (true, st') → j = j'
  seeded : ∀ sid g sd, J.p.keying sid = some (g, .seeded sd) → sd = (J.n.keying sid).sd
  kept : ∀ sid g st, J.p.keying sid = some (g, st) → (g = false ∨ st = .kept) → J.p.key.isSome
  key : ∀ k ∈ J.p.key, J.box.key = some (⟨k.1, O (.expandA k.1), k.2⟩, image (O (.expandA k.1)) J.s)
  blocks : J.box.blocks.length = 8 * J.p.count.2 ∧ ∀ x ∈ J.box.blocks, ∃ sid b, x.1.1 = 8 * sid + (b : Fin 8) ∧ (J.p.batch sid).isSome
  idle : ∀ sid, (∀ old k pub d dw, J.p.batch sid ≠ some (old, k, pub, .ready d dw)) → ∀ a, J.p.tries sid a = .fresh
  batch : ∀ sid old k pub st, J.p.batch sid = some (old, k, pub, st) → J.p.Kept old ∧
    (∀ a : Slot, (J.box.attempt (block sid k a.1) a.2).isSome) ∧ (st = .started → ∀ a, (J.held sid a).stage = .made) ∧
    ∀ d dw, st = .ready d dw → d = (J.n.ref sid).1 ∧ ∀ a, J.Fits O sid a (dw a) (pub a)
  log : J.box.log.map Prod.fst = J.p.signed ∧ (J.box.log.length : ℝ≥0∞) + J.p.unopened ≤ 32 * J.p.count.2
/-- A guess is a valid key. -/
def Joint.Found (J : Joint) : Prop := ∃ x ∈ J.box.key, ∃ g ∈ J.n.guesses, IdealSigner.ValidKey x.1.A x.2 g

/-! ## Costs -/
/-- `P^-3`. -/
def unit : ℝ≥0∞ := ((P : ℝ≥0∞) ^ 3)⁻¹
def Call.sid : Call → ℕ
  | oracle _ => 0
  | keying sid _ | seed sid .. | opened sid .. | batch sid .. | loaded sid .. | commit sid .. | test sid .. | mask sid ..
  | respond sid .. => sid
def cost (p : Public) : Call → ℝ≥0∞
  | .seed sid .. => match p.keying sid with | some (true, .started) => Q.names | some (false, .started) => Q.names + 1 | _ => 0
  | .opened sid .. => match p.keying sid with | some (_, .seeded _) => Q.names | _ => 0
  | .loaded sid .. => match p.batch sid with | some (_, _, _, .started) => Q.names + 1 | _ => 0
  | .respond sid a .. => match p.batch sid, p.tries sid a with | some (_, _, _, .ready ..), .masked _ => 1 | _, _ => 0
  | _ => 0
def keyingCredit : Option (Bool × KeyingStage) → ℝ≥0∞
  | some (true, .started) => 2 * Q.names | some (false, .started) => 2 * Q.names + 1 | some (_, .seeded _) => Q.names | _ => 0
def batchCredit (p : Public) (sid : ℕ) : ℝ≥0∞ := match p.batch sid with
  | none => 0
  | some x => (if x.2.2.2 = .started then (Q.names : ℝ≥0∞) + 1 else 0) + (#{a | p.tries sid a ≠ .done ∧ p.tries sid a ≠ .fresh} : ℝ≥0∞)
/-- The checks that are still to come, at most. -/
def budget (p : Public) : ℝ≥0∞ := (if p.made then 0 else 2 * Q.names) + (2 * Q.names + 1) * (Q.resharings - p.count.1 : ℕ) +
  (Q.names + 1) * (Q.batches - p.count.2 : ℕ) + (Q.attempts - p.signed.length : ℕ) + ∑' sid, keyingCredit Q (p.keying sid) + ∑' sid, batchCredit Q p sid

/-! ## One proposition for each call -/
/-- The value of a test after a call of the simulator: 1 if a key is found, and else its mean over `χ` and the keys under
the name `sid`. -/
def after {α : Type} (G : α × Public × Secrets → ℝ≥0∞) (ν : ℕ → Noise) (sid : ℕ) (r : α × Joint) : ℝ≥0∞ :=
  if r.2.Found then 1 else mean (unif (F × Noise)) fun e => G (r.1, r.2.p, r.2.plus O e.1 (update ν sid e.2))
/-- The call keeps the link of distributions. -/
def Couples (x : Call) : Prop := ∀ J : Joint, J.Facts O Q → ∀ (ν : ℕ → Noise) (G : x.Reply × Public × Secrets → ℝ≥0∞), Fair G →
  mean (unif (F × Noise)) (fun e => mean (real O Q x (J.p, J.plus O e.1 (update ν x.sid e.2))) G) ≤
    mean (both O Q x J) (after O G ν x.sid) + cost Q J.p x * unit
/-- The call keeps the invariant, and the budget pays for it. -/
def Keeps (x : Call) : Prop := ∀ J : Joint, J.Facts O Q → ∀ r ∈ (both O Q x J).support,
  r.2.Facts O Q ∧ budget Q r.2.p + cost Q J.p x ≤ budget Q J.p
/-- The call reads no dead key. -/
def Steady (x : Call) : Prop := ∀ p u u', Agree p u u' → ∀ G : x.Reply × Public × Secrets → ℝ≥0∞, Fair G →
  mean (real O Q x (p, u)) G = mean (real O Q x (p, u')) G
/-- All three, for each table and cap. -/
def Step (x : Call) : Prop := ∀ O Q, Couples O Q x ∧ Keeps O Q x ∧ Steady O Q x
end MoulinUnaided.Core
