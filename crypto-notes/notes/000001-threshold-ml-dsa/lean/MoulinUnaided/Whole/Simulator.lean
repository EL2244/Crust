import MoulinUnaided.Statement.ProgramsGive
import MoulinUnaided.Whole.Steps
/-! # The simulator over the ideal signer F_sign, and the main claim

This module defines a simulator that runs the adversary once against the ideal signer F_sign and plays the honest
parties by the steps of the game. The simulator never draws a share of the first honest party i_0 that depends on the
key. Instead, it gives i_0 the negated sum of the other parties' shares. At the final check it calls F_sign and shifts
the masks of i_0 so that the rows open the values of F_sign. Before a message of i_0 shows in a signing request, it
adds a value from F_sign or a uniform element, and at each entry it notes a guess of the key. The main claim bounds
the adversary's chance of winning in the game with the ideal preprocessing F_prep by its chance of winning against
F_sign plus a term for the checks. -/
open Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Common (Game Layer)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α ι : Type}

/-- Programs that call the ideal signer F_sign. -/
abbrev Boxed := Prog Moulin.Proof.Box.Call Moulin.Proof.Box.Call.Reply
/-- Turns a program `p` that calls the oracles into a program that calls F_sign. Each oracle call passes on to F_sign. -/
def boxed (p : X α) : Boxed α := p.via fun z => call (Moulin.Proof.Box.Call.ora z)
/-- Asks F_sign for the step `x` under key number `of`. The result is the default `d` if F_sign refuses the step. -/
def under (of : ℕ) (x : Step) (d : x.Value) : Boxed x.Value := (·.getD d) <$> call (Call.under of x)
/-- The number that F_sign gives to the block of attempt `i` in run `r`. It is eight times `r` plus the block index of
`i`. -/
def blockNo (r : ℕ) (i : Tn) : ℕ := 8 * r + i.1

/-- The true values of a run. These are the true entry sums `d`, the late seed, each Yq_l + db_l, the element of the two
bits, and `Tz`. -/
structure Told where (d : Auth Moulin.Fp) (ω : Omega) (yq : Fin 21 → Moulin.Fp) (bits : Moulin.F) (Tz : Vec 6 Moulin.Fp)
/-- The notes for one attempt. They hold `mw` less the packed digits of w at i_0, the opened differences of the test row,
and the true sums of online rounds 1, 2 and 3 once those rounds have shown. -/
structure Note where (mw : Fin 768 → Moulin.Fp) (tie : TestMask → Moulin.Fp) (W : Fin 768 → Moulin.Fp) (gv : Moulin.Fp) (sm : Moulin.F)
/-- The state of the simulator. It holds the game state `s`, the true values `told` of each run, the `notes` of each
attempt, and the key guesses `found`, each with its key number. -/
structure Sim (G : Setup) where (s : State G) (told : ℕ → Told) (notes : ℕ → Tn → Note) (found : List (ℕ × Pair))
/-- The initial simulator. It has the initial game state, zero values and notes, and no guesses. -/
def Sim.init : Sim G := ⟨.init, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ _ => ⟨0, 0, 0, 0, 0⟩, []⟩
/-- States that the values a call of Reveal or Zero vouches for are true for the run and for what the party has seen. The
predicate `ok` judges the sums of an entry. The other cases compare the late seed, the opened differences, the bits
and `Tz` with `t`. -/
def Told.Holds (t : Told) (ok : Auth Moulin.Fp → Prop) : Run G → Seen G → Prop
  | .batch .., [.sums d ..] => ok d
  | .keygen .., [.opened y _, _] => omegaOf y = t.ω
  | .reshare .., [.opened y _, .sums d ..] => omegaOf y = t.ω ∧ ok d
  | .keygen .., [.opened y _, _, _, _, .sums _ _ a] => tieOf y = t.yq - a.2 ∧ y (.inr (.inr (.inl ()))) = t.bits ∧ teeOf y = t.Tz
  | .reshare .., [.opened y _, _, _, _, .sums _ _ a] => tieOf y = t.yq - a.2
  | _, _ => True

/-- Adds `a` to the mask of the row `x`. -/
def Row.add (x : Row ι Moulin.Fp) (a : ι → Moulin.Fp) : Row ι Moulin.Fp := { x with mask := x.mask + a }
/-- What share conversion shows of one run: D, the late seed and Xi, together with the weights `g`. -/
structure Moved where (D : Vec 5 ℤ) (ω : Omega) (Xi : Fin 21 → ℤ) (g : Weights)
/-- The three calls of share conversion to F_sign under key number `of`, for run `no` of F_sign. This is 0 in key
generation, and the run's number plus 1 in resharing. The program then asks the oracle for the weights of the session
identifier and the late seed. -/
def moveIn (of no : ℕ) (sid : Dig) : Boxed Moved := do
  let D ← under of (.mask no sid) 0; let ω ← under of (.seed no) 0; let Xi ← under of (.sums no) 0
  pure ⟨D, ω, Xi, ← boxed (call (Ora.tie sid ω))⟩
/-- The rows of share conversion at i_0, where `u` is the share of i_0 of mb less wb and `d1` is s1 less the base. The
masks are set so that the rows open the values of `v`. -/
def Conversion.aim (z : Conversion Moulin.Fp) (v : Moved) (d1 : Vec 5 Moulin.Fp) (u : Fin 21 → Moulin.Fp) : Conversion Moulin.Fp :=
  let mb (i : Fin 7) (l : Fin 21) : Moulin.Fp := u l + v.Xi l - weighed v.g (d1 + fun k => (z.tie i).tie (.inl k)) l
  ⟨fun i => { z.tie i with mask := Sum.elim (fun k => (z.tie i).mask (.inl k)) fun a => mb i (third i a) },
    fun i => (z.ω i).add fun a => v.ω (finProdFinEquiv (i, a)) - (z.ω i).tie a⟩
/-- The message of share conversion that i_0 sends first after the final check, the opening of the base s1 - d1 less wm. It is built from the
values `v`, the difference `d1` and the share `u`. -/
def Conversion.first (z : Conversion Moulin.Fp) (least : Prop) (v : Moved) (d1 : Vec 5 Moulin.Fp) (u : Fin 21 → Moulin.Fp) : Mv Moulin.Fp :=
  (fun k => (z.sent least 0).1 k + v.D k - d1 k - (z.tie 0).tie (.inl k), u)
/-- Each Yq_l + db_l of the run, computed from the values `v`, the share `u` and the rows `z`. -/
def Conversion.told (z : Conversion Moulin.Fp) (v : Moved) (u : Fin 21 → Moulin.Fp) : Fin 21 → Moulin.Fp := fun l =>
  let x := z.tie (Fin.divNat (m := 7) (n := 3) l); let a := Sum.inr (Fin.modNat (m := 7) l); v.Xi l + u l - x.mask a + x.tie a
/-- What party `i` holds modulo q. The polynomials of the first honest party pass through -D and Xi at 0. -/
def Named.simQ (N : Named G) (P : Finset (Party G)) (h : Party G) (v : Moved) (ψ : Fin 127 → Fin 21 → Fq) (i : Party G) : Mv Fq :=
  N.heldQ P N.loose i + curve Fq N.ρ (Mv.modq (-v.D, v.Xi) - (N.loose.wide h).modq) (fun e => (0, ψ e)) i
/-- The rows of i_0 for the bits and for `Tz`, set so that they open `b` and `Tz`. -/
def Image.aim (z : Image Moulin.Fp) (A : Mat) (b : Bool × Bool) (Tz : Vec 6 Moulin.Fp) : Image Moulin.Fp :=
  ⟨z.bits.add (bitVals b - z.bits.tie), fun x => (z.tz x).add (Sum.elim 0 fun a =>
    ntt (poly Tz (finProdFinEquiv (x.2, a))) x.1 - Moulin.coords ((z.tz x).line (teeCo A x) 0).base a)⟩
variable (m : Sim G)
/-- Key generation under the simulator. It asks F_sign for a key of the parameter row for `N`, and it runs the calls of
share conversion and of the opening. It gives i_0 the negated sum of the other shares, with rows set to open the
values of F_sign. It keeps the true values of the run. -/
def Sim.make (N : Named G) : Boxed (Firsts G × Sim G) := do
  let some (h, o) := m.s.canKeygen N | pure (none, m)
  let P := G.on N.ρ; let r := m.s.runs.length; let of := m.s.made
  let _ ← call (Call.key (G.cls N.ρ))
  let v ← moveIn of 0 N.rid
  let (b, Tz) ← under of .publish ((false, false), 0)
  let A ← boxed (call (Ora.a (rhoOf v.ω)))
  let (u, ψ) ← sample (unif ((Fin 21 → Moulin.Fp) × (Fin 127 → Fin 21 → Fq)))
  let z := o.move.map (stand P h); let w (x : Option (Party G)) : Auth Moulin.Fp := fun p => o.deal.holds P N.off x (.inl p) + o.Δ p
  let out := m.s.addKeygen N.ρ N.rid (m.s.Fair N (o.deal.holds P N.off))
    (fun j => (w (some j) + curve Moulin.Fp N.ρ (-w none) 0 j, N.simQ P h v ψ j))
    (fun j => if j = h then (z.aim v 0 u, (o.tee.map (stand P h)).aim A b Tz)
      else (o.move.map (share P j), o.tee.map (share P j)))
    fun j => if j = h then z.first (Least P h) v 0 u else (o.move.map (share P j)).sent (Least P j) (N.loose.wide j)
  pure (out.1, { m with
    s := out.2, told := update m.told r ⟨0, v.ω, z.told v u, elem ![bitVals b 0, bitVals b 1, 0], Tz⟩ })
/-- A batch under the simulator. For each block below `nb`, it asks F_sign for a new block, with the part of each nonce that i_0 does not hold, read from the
test rows at i_0. It masks the digits of i_0 with uniform values and shifts its entry by a uniform `d`. It keeps `d`
and the notes of each attempt. -/
def Sim.batch (P : Finset (Party G)) (key : StoredShare) (nb : ℕ) (x : Script G) : Boxed (Firsts G × Sim G) := do
  let some (h, o) := m.s.canBatch P key nb x | pure (none, m)
  let row := (G.cls key.home).row; let r := m.s.runs.length; let z := o.map (stand P h)
  let e ← each 8 fun b => if b.val < nb then under key.of (.use (.block (blockNo r (b, 0)) fun i =>
    (z.attempts (b, i)).elim 0 fun y => nonce (y.test.tie - y.test.mask))) 0 else pure 0
  let A ← boxed (call (Ora.a key.rho))
  let (π, π') ← sample (unif _); let dth ← sample (dithers G row)
  let (d, u) ← sample (unif (Auth Moulin.Fp × (Tn → Fin 256 → Fin 3 → Moulin.Fp)))
  let out := m.s.addBatch P key A π π'
    (fun j => if j = h then ⟨⟨z.entry.k - d, z.entry.key⟩,
        fun i => (z.attempts i).map fun (y : Attempt Moulin.Fp) => { y with digit := fun g => { y.digit g with mask := -u i g } }⟩
      else o.map (share P j))
    fun j i y => if j = h then ⟨flat (u i), e i.1 i.2, 0⟩ else y.third row A (dth j i)
  pure (out.1, { m with
    s := out.2, told := update m.told r ⟨d, 0, 0, 0, 0⟩
    notes := update m.notes r fun i => (z.attempts i).elim ⟨0, 0, 0, 0, 0⟩ fun y =>
      ⟨flat fun g => (y.digit g).tie - u i g - (y.digit g).mask, y.test.tie, 0, 0, 0⟩ })
/-- Resharing under the simulator of the stored share `key` from the set `P` of old parties. It runs the calls of share
conversion to F_sign and shifts the entry of i_0 by a uniform `d`. It keeps the true values of the run. -/
def Sim.reshare (P : Finset (Party G)) (key : StoredShare) (N : Named G) : Boxed (Firsts G × Sim G) := do
  let some (h, o) := m.s.canReshare P key N | pure (none, m)
  let r := m.s.runs.length
  let v ← moveIn key.of (r + 1) N.rid
  let π ← sample (unif _)
  let (d, u, ψ) ← sample (unif (Auth Moulin.Fp × (Fin 21 → Moulin.Fp) × (Fin 127 → Fin 21 → Fq)))
  let z := o.move.map (stand P h); let e := o.entry.map (stand P h)
  let w (x : Option (Party G)) : Auth Moulin.Fp := fun p => o.deal.holds P N.off x (.inl p)
  let out := m.s.addReshare P key N.ρ N.rid (m.s.Fair N (o.deal.holds P N.off)) π
    (fun j => (w (some j) + curve Moulin.Fp N.ρ (-d - w none) 0 j, N.simQ P h v ψ j))
    (fun j => if j = h then (⟨e.k - d, e.key⟩, z.aim v d.v.s.1 u) else (o.entry.map (share P j), o.move.map (share P j)))
    fun j => if j = h then z.first (Least P h) v d.v.s.1 u else (o.move.map (share P j)).sent (Least P j) (N.loose.wide j)
  pure (out.1, { m with s := out.2, told := update m.told r ⟨d, v.ω, z.told v u, 0, 0⟩ })

/-- The reply and the new state of the game's own step, with each oracle call passed on to F_sign. -/
def Sim.play (x : Call G) : Boxed (x.Reply × Sim G) := (fun o => (o.1, { m with s := o.2 })) <$> boxed (Box.answer x m.s)
/-- The key that the ratio η/ε of the shifts `x` names, in centered form. -/
def guess (x : Auth Moulin.Fp) : Pair := (fun i => (x.ratio.s.1 i).valMinAbs, fun i => (x.ratio.s.2 i).valMinAbs)
/-- What the simulator does before the step of party `j` in run `r` on the reply `x`, if `j` is the first honest party. At
an entry it notes a guess of the key from the shift of the sums. Before i_0 opens its check share, it adds a uniform
element if the values vouched for are not true and the seen messages are tagged. -/
def Sim.before (ok : ℕ → Auth Moulin.Fp → Prop) (r : ℕ) (j : Party G) (x : Item G) : Boxed (Sim G) := m.s.runs[r]?.elim (pure m) fun u =>
  let a := m.s.place r j
  if lead u.parties = some j then match x, a.stage with
    | .sums d .., .entered .. | .sums d .., .resharing .. => pure { m with found := (u.of, guess (d - (m.told r).d)) :: m.found }
    | .coms _, .coms y σ k => if (m.told r).Holds (ok r) u a.seen ∨ ¬ m.s.Tagged u.parties r a.seen then pure m else
      (fun ν => { m with s := m.s.put r j ⟨a.seen, .coms y (σ + ν) k⟩ }) <$> sample (unif Moulin.F)
    | _, _ => pure m
  else pure m
/-- Runs `f` on each attempt that `x` holds, in the order of their numbers. -/
def onAttempts {β : Type} (x : Tn → Option α) (f : Tn → α → Boxed β) : Boxed (Tn → Option β) :=
  uncurry <$> each 8 fun b => each 4 fun i => (x (b, i)).elim (pure none) fun y => some <$> f (b, i) y
/-- Stores the signing request `a` at number `c`, and the notes `o` in the table of the simulator. -/
def Sim.note (c : ℕ) (a : Request G) (o : Tn → Option Note) : Sim G :=
  { m with s := m.s.request c a, notes := update m.notes a.run fun i => (o i).getD (m.notes a.run i) }
/-- What the simulator does before the oldest message of i_0 in signing request `c` shows. In online rounds 1 and 2 it
adds a value from F_sign, and in online round 3 it adds a uniform element. It notes the true sums in each case. -/
def Sim.aim (u : Run G) (c : ℕ) (a : Request G) : Boxed (Sim G) := let n := m.notes a.run
  match a.out2, a.out3, a.out4 with
  | some v, _, _ => (fun o => m.note c { a with out2 := some fun i => (o i).map (·.1) } fun i => (o i).map (·.2)) <$>
    onAttempts v fun i x => (fun w => let p := pack (enc' 14 w)
      (fun g => x g + elem fun b => p (finProdFinEquiv (g, b)), { n i with W := a.dw i + (n i).mw + p })) <$>
      under u.of (.use (.commit (blockNo a.run i) i.2 a.m (a.dw i + (n i).mw) (shown u.row a.A (n i).tie))) 0
  | none, some (L, v), _ => (fun o => m.note c { a with out3 := (L, fun i => (o i).map (·.1)) } fun i => (o i).map (·.2)) <$>
    onAttempts v fun i x => let ch := (a.picks i).getD 0
      (fun testVal => (x + inF3 testVal - (testLine ⟨(n i).tie, 0, 0, 0⟩ u.row ch a.d.v).base, { n i with gv := testVal })) <$>
      under u.of (.use (.test (blockNo a.run i) i.2 ch)) 0
  | none, none, some (L, v) => (fun sm : Tn → Moulin.F => m.note c { a with out4 := (L, fun i => (v i).map (· + sm i)) }
      fun i => (v i).map fun _ => { n i with sm := sm i }) <$> sample (unif _)
  | none, none, none => pure m
/-- States that the reply `sm` to online round 3 is a use of attempt `i`. Online rounds 1 to 3 have shown, and each sum
that i_0 got is true. -/
def Request.Uses (a : Request G) (n : Note) (i : Tn) (sm : Moulin.F) : Prop :=
  a.out2 = none ∧ a.out3 = none ∧ a.out4 = none ∧ flat (fun g => Moulin.coords (a.W i g)) = n.W ∧ a.testVal i = inF3 n.gv ∧ sm = n.sm
/-- The message of i_0 in online round 4. For each attempt, it takes the response from F_sign if the reply is a use of
that attempt and F_sign gives a response. Otherwise it sends a uniform value. It then marks the request as done. -/
def Sim.cover (u : Run G) (c : ℕ) (a : Request G) (y : Tn → Moulin.F) (ts : Tn → Option Covered) : Boxed (Option Msg × Sim G) :=
  (fun o => (some (.cover o), { m with s := m.s.request c { a with seen := .four y :: a.seen, attempts := .done } })) <$>
    onAttempts (fun i => (ts i).bind fun t => (a.picks i).map (t, ·)) fun i (t, ch) => do
      let z ← if a.Uses (m.notes a.run i) i (y i) then under u.of (.use (.release (blockNo a.run i) i.2)) none else pure none
      z.elim (sample (unif _)) fun z => pure (answered (t.y1 + z) a.ks ch + coverOn t.cover (y i))
/-- The signing request number `c` together with its run, if the party of the request is the first honest party of the
run. -/
def State.led (s : State G) (c : ℕ) : Option (Run G × Request G) :=
  s.requests[c]?.bind fun a => s.runs[a.run]?.bind fun u => if lead u.parties = some a.party then some (u, a) else none
/-- The answers of the simulator to each call, where `ok` judges the sums of an entry in each run. The simulator handles
key generation, batches and resharing itself. Before a step on the network, it may act for i_0, and then it runs the
game's own step. It plays online round 4 of i_0 itself. Before a message of i_0 shows in a signing request, it acts,
and then it runs the game's own step. It answers all other calls by the game's own step. -/
def Sim.judged (ok : ℕ → Auth Moulin.Fp → Prop) : (x : Call G) → Sim G → Boxed (x.Reply × Sim G)
  | .keygen N, m => m.make N
  | .batch P key nb x, m => m.batch P key nb x
  | .reshare P key N, m => m.reshare P key N
  | .net r j x, m => do (← m.before ok r j x).play (.net r j x)
  | .turn c x, m => match m.s.led c, x with
    | some (u, a@{ attempts := .four ts, .. }), .four y => m.cover u c a y ts
    | _, _ => m.play (.turn c x)
  | .unpad c, m => match m.s.led c with
    | some (u, a) => if (m.s.unpad u c a).isSome then do (← m.aim u c a).play (.unpad c) else pure (none, m)
    | none => m.play (.unpad c)
  | x, m => m.play x
/-- The answers of the simulator. They take the sums of an entry as true only if those sums equal the true sums of the
run. -/
def Sim.answer (x : Call G) (m : Sim G) : Boxed (x.Reply × Sim G) := Sim.judged (fun r d => d = (m.told r).d) x m
/-- The claim of the adversary under the key number of the stored share, beside the guesses from entries. -/
def Sim.last : Claim → Sim G → Output
  | .forged no msg σ, m => ⟨m.s.stored[no]?.map fun x => (x.2.of, msg, σ), m.found⟩
  | .found no k, m => ⟨none, (m.s.stored[no]?.map fun x => (x.2.of, k)).toList ++ m.found⟩
def below (p : Boxed α) : Prog (Moulin.Proof.Box.Call ⊕ Empty) (Two Moulin.Proof.Box.Call.Reply Nothing) α := p.via fun y => call (Sum.inl y)
def sim (G : Setup) : Layer Unit (Call.Reply (G := G)) Claim Unit Moulin.Proof.Box.Call.Reply Output where
  σ := Sim G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init)
  host x m := below (Sim.answer x m)
  last o m := pure (Sim.last o m)

/-- The caps of F_sign for the setup `G`. A batch has eight blocks at most. -/
def Setup.caps (G : Setup) : Caps := ⟨G.R, G.Rh, 8 * G.B, G.N⟩
def checks (G : Setup) : ℝ := (G.N + 2 * G.B + 2 * G.R + 3 * G.Rh) / Moulin.P ^ 3
def Simulated : Prop := ∀ (G : Setup) (A : Attacker G Claim), G.Ok →
  (game (verdict Unmet)).chance A ≤ (Moulin.Proof.Box.signs G.caps).chance ((sim G).run A) + checks G
end MoulinUnaided.Box
