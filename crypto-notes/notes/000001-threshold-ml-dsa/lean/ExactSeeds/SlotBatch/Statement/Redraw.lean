import ExactSeeds.SlotBatch.Statement.Values
import ExactSeeds.Statement.Redraw
/-! # The draw of the coins of a batch, as a program, for any route

The rule of `Statement.Values` draws the residues of all lines uniformly, given what has opened and the parts of the functionality. Here the
same draw is a program that goes line by line, as in the file `Statement.Redraw` for one order. Each line follows from values that are known,
or it takes one uniform draw on an interval. The place that a line serves is found by a search over the places of the request, which
runs the route once for each place. As written each line searches afresh, and one table for each spoil gives the same answers. The two draws agree on openings and parts that can occur, and may differ elsewhere.

**Limits.** The claim is on distributions and counts no steps. The loops run over the lines, places and gates of a request, and the routes
are free rules. So a reading of the program as cheap is for requests of bounded size, cheap routes, one table of the route, and lazy draws
of the rest of a stream, which holds a mask for each place. `Witness.Pooled` shows openings where a line serves a place of another use. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Batch
open Classical Finset Lines
open Common hiding law
open LowerBounds.Exact (law)
open scoped BigOperators

export ExactSeeds.Batch (eachLine eachUse withTop withShown)

variable {Q : Type} {R : Q → Type}
/-- The coefficient at a place of a new part, if the part is filled. -/
def filled (v : Parts) : Part × ℕ × ℕ → Option ℤ
  | (.kept, i, t) => if h : t < 3 * 256 then (v.1 i).map (· ⟨t, h⟩) else none
  | (.fresh, i, t) => if h : t < 2 * 256 then (v.2.1 i).map (· ⟨t, h⟩) else none
  | (.low, _) => none

variable {N : ℕ} {G : Program N} (s : Start G) (o : Opened) (v : Parts)
/-- The place that nonce line `l` serves, and the place that the digit line `x` serves. -/
def placeOf (l : ℕ) : Option (Part × ℕ × ℕ) := (coefficients s.r).find? fun z => lineAt G s.r o.top z.1 z.2.1 z.2.2 = some l
def seatOf (x : Use × ℕ) : Option (Use × ℕ × ℕ) :=
  (seats s.r fun P => (G.lay P).slots).find? fun z => digitAt G s.r o.digit z.1 z.2.1 z.2.2 = some x
/-- **A nonce line** at a place of a filled part follows from the coefficient and the top. Each other line is uniform among the
residues with its top. -/
def nonceLine (l : ℕ) : Prog Q R Fq :=
  match (placeOf s o l).bind (filled v) with
  | some y => pure (y + 524287 - G.k + 2 ^ 20 * o.top l)
  | none => withTop G.k (o.top l)
/-- The coefficient at place `t` of new part `i`, from the residues `y` of nonce lines. -/
def coeffAt (y : ℕ → Fq) (P : Part) (i t : ℕ) : ℤ := (lineAt G s.r o.top P i t).elim 0 fun l => nonceOf G.k (y l)
/-- The nonce of attempt `a`, from new and carried parts. -/
def nonceAt (y : ℕ → Fq) (a : ℕ) : Vec 5 ℤ := fun t =>
  let p := s.r.attempts.getD a default
  if t.val < 768 then (if p.1.1 = s.b then coeffAt s o y .kept p.1.2 t else s.old a t)
  else if p.2.1 = s.b then coeffAt s o y .fresh p.2.2 (t - 768) else s.old a t
/-- Place `t` of part `i` is near. -/
def NearAt (y : ℕ → Fq) : Part → ℕ → ℕ → Prop
  | .low, a, t => ∃ h : t < 6 * 256, kindW (s.A.app (modq (nonceAt s o y a)) ⟨t, h⟩) ≠ .far
  | P, i, t => kindY (coeffAt s o y P i t) ≠ .far
/-- The bits of the place of test slot `j` that the digit covers, as a number. The sorting gives them from the near places. -/
def placeAt (y : ℕ → Fq) (u : Use) (i j : ℕ) : ℕ :=
  num u.bits fun e => (G.lay u.1).place (fun t => if NearAt s o y u.1 i t then 1 else 0) j (u.shift + e)
/-- **A digit line** that serves a place follows from its top, the sum `ϑ` and the bits of the place. Each other line is uniform among the
residues that show what it showed. -/
def digitLine (y : ℕ → Fq) (u : Use) (l : ℕ) : Prog Q R Fp :=
  match seatOf s o (u, l), o.digit u l with
  | some z, some h => pure (2 ^ z.1.bits * h + ((o.theta z.1 z.2.1 z.2.2).getD 0 ^^^ placeAt s o y z.1 z.2.1 z.2.2 : ℕ) - 3)
  | _, t => withShown 6 t
/-- **The draw.** Rounding lines and drawn residues of gates follow by subtraction, and masks are uniform. -/
def drawAtSpoil : Prog Q R Residues := do
  let y ← eachLine (G.lines s.r) (nonceLine s o v)
  let d ← eachUse fun u => eachLine (G.digits s.r u) (digitLine s o y u)
  let ζ ← masks G.slots s.r
  let summand (g : ℕ) (k : Fin (6 * 256)) := Function.update (s.known.summand g k) (s.known.lacks g k) (v.2.2 g k)
  pure { nonce := y, digit := d, mask := ζ, hidden := v.2.2
         round a := if a < s.r.attempts.length then
           fun k => 4190208 - 16 * s.A.app (modq (nonceAt s o y a)) k - o.diff a k else 0
         drawn g := if g < s.r.gates then fun k => ∑ e, ((summand g k (some e)).val : Fq) - o.sum g k else 0 }

/-- The rule of `Statement.Values`, with the program in place of the conditional draw. As there, parts and masks that the rule does not read are
drawn and dropped. -/
def Dealing.written (Δ : Dealing G) : Rule := { Δ.rule with
  coins := fun (z, o) m => do
    let (k, f, _) ← ideal G z.r
    let ξ ← law (drawAtSpoil (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates))
    pure (z, m, { ξ with mask := 0 }, ← Δ.rest z.r) }

/-- **The draw is written out.** For a sound program, openings that the simulator can show, and parts and summands that the
functionality can draw, the program has the distribution `redraw`. -/
def Written : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G), G.Sound →
  ∀ o ∈ (openings G s.r).support, ∀ k f g ζ, (k, f, g, ζ) ∈ (ideal G s.r).support →
    law (drawAtSpoil s o (o.parts G s.r k f g)) = redraw G s o (o.parts G s.r k f g)
end ExactSeeds.SlotBatch.Batch
