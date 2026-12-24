import MoulinCores.Proof.Plan
import MoulinCores.Proof.Redraw

/-! # Hop 8: the hosts between the late signer and the simulator

The *lazy* host draws each value when it shows. It has one distribution with the late signer on fresh values of the hash, and with the
*early* host, which draws all values of an attempt at its rounding and the response on its coset. The simulator differs from the early
host in this draw alone. -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (N : Counts) (ball : Seed → Out) (k : Public)

/-- The challenge of a value of the hash. -/
def chalOf (o : Out) : Chal := sampleInBall (ball fun i => o (i.castLE (by norm_num)))
/-- The image that an arc, a low part and a challenge fix. -/
def target (e : Vec 6 Fq) (υ w : High) (ψ : Vec 6 Fq) (c : Chal) : Vec 6 Fq :=
  e + (fun i => (ψ i - (ditherOf w υ ψ).modq i) * 16⁻¹) + scale c k.2
/-- The response on a coset. -/
def onCoset (π : Plan p) (u : Vec 5 ℝ) (t : Vec 6 Fq) : PMF (Vec 5 Fq) := (modq ·.1) <$> given (π.response u) (image k.1.2 · = t)
/-- The response that a view asks for. -/
def asked (s : Seen p) (a : Name) (v : View) : PMF (Vec 5 Fq) := onCoset k (s.plan a) (s.moves a) (s.coset k.2 a v)

variable (p) in
structure Lazy where
  valid : Prop := False
  seen : Seen p := {}
  arc : Name → High := 0
  value : Name → Out := 0
  z : Name → Option (Vec 5 Fq) := fun _ => none
  count : ℕ := 0
/-- The arc on the places that have shown, and `w` elsewhere. -/
def Lazy.fill (u : Lazy p) (a : Name) (w : High) : High := fun i => if a ∈ u.seen.settled ∨ p.slot i ∈ u.seen.tops a then u.arc a i else w i
def Lazy.chal (u : Lazy p) (a : Name) : Option Chal := if a ∈ u.seen.settled then some (chalOf ball (u.value a)) else none
/-- A call whose reply comes from the record. -/
def Lazy.plain (u : Lazy p) (x : Ask p) : PMF ((x.Reply × Writes) × Lazy p) :=
  (u.seen.reply k u.arc (asked k u.seen) x).map fun r => ((r, []), { u with seen := u.seen.note x r })
def lazy (x : Ask p) (u : Lazy p) : PMF ((x.Reply × Writes) × Lazy p) :=
  if u.seen.Allows N x then match x with
    | .key => .pure ((some k, []), { u with valid := True })
    | .top a slots => (unif High).map fun w => ((onSlots slots (u.fill a w), []),
        { u with seen := u.seen.note (.top a slots) (onSlots slots (u.fill a w)), arc := update u.arc a (u.fill a w) })
    | .settle a msg => (unif High).bind fun w => (unif Out).map fun o => ((u.fill a w, [(msg, [(u.fill a w, o)])]),
        { u with seen := u.seen.note (.settle a msg) (u.fill a w), arc := update u.arc a (u.fill a w), value := update u.value a o
                 count := u.count + 1 })
    | .verdict a v => if u.chal ball a = some v.chal then (u.seen.reply k u.arc (asked k u.seen) (.verdict a v)).map fun r => ((r, []),
        { u with seen := u.seen.note (.verdict a v) r, z := update u.z a r }) else .pure ((none, []), u)
    | x => u.plain k x
  else .pure ((x.refuse, []), u)

/-- The simulator with the draw `draw` at a rounding. -/
def simWith (draw : Plan p → Vec 5 ℝ → Vec 6 Fq → High → PMF Ahead) (x : Ask p) (s : Seen p × (Name → Ahead)) :
    PMF ((x.Reply × Writes) × Seen p × (Name → Ahead)) :=
  let plain (x : Ask p) := s.1.reply k (fun a => (s.2 a).arc) (fun a _ => pure (s.2 a).z) x
  if s.1.Allows N x then match x with
    | .round a J υ v => (draw (s.1.plan a) (s.1.moves a) (s.1.error a - p.moved J) υ).map fun h =>
        (((), []), s.1.note (.round a J υ v) (), update s.2 a h)
    | .settle a msg => .pure (((s.2 a).arc, [(msg, [((s.2 a).arc, (s.2 a).value)])]), s.1.note (.settle a msg) (s.2 a).arc, s.2)
    | .low a slots c => (if c = (s.2 a).chal then .pure (onSlots slots (s.2 a).low) else plain (.low a slots c)).map fun r =>
        ((r, []), s.1.note (.low a slots c) r, s.2)
    | .verdict a v => if v.chal = (s.2 a).chal then (plain (.verdict a v)).map fun r => ((r, []), s.1.note (.verdict a v) r, s.2)
        else .pure ((none, []), s)
    | x => (plain x).map fun r => ((r, []), s.1.note x r, s.2)
  else .pure ((x.refuse, []), s)
/-- All values of an attempt, uniform, and the response on their coset. -/
def early (π : Plan p) (u : Vec 5 ℝ) (e : Vec 6 Fq) (υ : High) : PMF Ahead :=
  (unif High).bind fun w => (unif Out).bind fun o => (unif (Vec 6 Fq)).bind fun ψ =>
    (onCoset k π u (target k e υ w ψ (chalOf ball o))).map fun z => ⟨o, chalOf ball o, w, ψ, z⟩

/-- What each allowed call keeps of the record, under all replies. -/
structure Counted (s : Seen p) : Prop where
  finite : {a | s.plans a ≠ none}.Finite
  card : {a | s.plans a ≠ none}.ncard = s.tries
  cap : s.tries ≤ N.tries
  wide : ∀ a π, s.plans a = some π → p.sure ≤ #π.honest
  rounded : ∀ a, s.turn a ≠ none → s.plans a ≠ none ∧ s.entered a = (s.plan a).honest
  fresh : ∀ a, s.turn a = none → s.tops a = ∅ ∧ a ∉ s.settled ∧ ∀ b c, s.reader b ≠ some (some (a, c))
/-- What the lazy host keeps. -/
structure Sound (u : Lazy p) : Prop where
  counted : Counted N u.seen
  count : u.count = u.seen.settled.ncard
  agreed : ∀ a v, u.seen.agreed a = some v → u.seen.ReadAll a v.chal ∧ v.top = u.arc a ∧ v.low = u.seen.lows a
  shown : ∀ a, u.z a ≠ none → u.seen.turn a ≠ none ∧ (u.seen.plan a).nonce ∈ u.seen.tested

/-- The late signer on fresh values of the hash and the lazy host show the same. -/
def LateLazy : Prop := ∀ (p : Profile) (N : Counts) (ball : Seed → Out) (key : Key) (D : Prog (Ask p) (fun x => x.Reply × Writes) Prop),
  GoodKey key → (lawWith (detached (late p N) (lateCaps N) ball key) D ({}, 0)).map (·.1) = (lawWith (lazy N ball key.pub) D {}).map (·.1)
/-- The early host and the lazy host show the same. -/
def EarlyLazy : Prop := ∀ (p : Profile) (N : Counts) (ball : Seed → Out) (k : Public) (D : Prog (Ask p) (fun x => x.Reply × Writes) Prop),
  (lawWith (simWith N k (early ball k)) D ({}, fun _ => {})).map (·.1) = (lawWith (lazy N ball k) D {}).map (·.1)
/-- The response first. -/
def EarlySim : Prop := ∀ (p : Profile) (N : Counts) (ball : Seed → Out) (k : Public) (D : Prog (Ask p) (fun x => x.Reply × Writes) Prop),
  p.Ok → Good k.1.2 → mean (lawWith (simWith N k (early ball k)) D ({}, fun _ => {})) (fun r => ind r.1) ≤
    .ofReal (smoothFactor ^ N.tries) * mean (lawWith (fun x s => fixed ball (simulate N k x s)) D ({}, fun _ => {})) fun r => ind r.1

end MoulinCores.Close
