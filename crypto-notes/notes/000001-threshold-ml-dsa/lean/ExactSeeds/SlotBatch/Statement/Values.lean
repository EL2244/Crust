import ExactSeeds.Statement.Rounds
/-! # One batch on values, with drops by slot

In `Statement.Batch` kept lines fill all places in one order. On slots a line fills a place of its own slot only, so a part may stay
short while later parts are full. This file repeats the run of that file and the rule of `Statement.Rounds` with one change: a
*route* says which kept line serves a place. It may be any rule that reads which lines are kept and uses a line once. One route
serves all six uses of digits, so they may share a stock. A kept line then opens as many digits as its place asks for. What does
not read the route is taken from there. `opensOn` and `Forward` follow `Prep.Statement.Forward`. The claims `Opens` and `Spoil` and the game of
`Statement.Rounds` have no counterpart here, since `Statement.Ideal` takes batches to the engine. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Batch
open Classical Finset Function Common Lines
open Sorter (Layout Row)
open scoped BigOperators

export ExactSeeds.Batch (Circuit folded rounded Draws Rounds Use Use.bits Use.shift Use.length made Residues Known
  Known.named pick Family Parts carried heldParts)

/-! ## Routes -/

/-- A rule that gives places `J` their lines, from the number of lines and the set of kept ones. -/
structure Route (J : Type) where
  get : ℕ → (ℕ → Prop) → J → Option ℕ
  kept : ∀ n keep j l, get n keep j = some l → l < n ∧ keep l
  once : ∀ n keep j j' l, get n keep j = some l → get n keep j' = some l → j = j'
/-- Each line lies in a *stock*, and each place wants one. The places of the list take the kept lines of their stock in order. -/
def byStock {J C : Type} (order : List J) (want : J → C) (stock : ℕ → C) (n : ℕ) (keep : ℕ → Prop) (j : J) : Option ℕ :=
  if j ∈ order then pick n (fun l => keep l ∧ stock l = want j) ((order.filter fun i => want i = want j).idxOf j) else none
variable {N : ℕ}
/-- The places of new parts of nonces, kept parts first, and the places of digits: a use, a part and a test slot. -/
def coefficients (r : BatchReq N) : List (Part × ℕ × ℕ) :=
  [Part.kept] ×ˢ List.range r.kept ×ˢ List.range 768 ++ [Part.fresh] ×ˢ List.range r.fresh ×ˢ List.range 512
def seats (r : BatchReq N) (J : Part → ℕ) : List (Use × ℕ × ℕ) :=
  ([Part.low, .kept, .fresh] ×ˢ [false, true]).flatMap fun u => [u] ×ˢ List.range (made r u.1) ×ˢ List.range (J u.1)
/-- The lines of the six stocks of digits, numbered together. A design may put all lines in one stock. -/
def joint : ℕ ≃ Use × ℕ :=
  (Nat.divModEquiv 6).trans ((Equiv.prodComm ..).trans ((Fintype.equivFinOfCardEq (by decide)).symm.prodCongr (.refl ℕ)))
/-- The program of `Statement.Batch` with a route for nonces and one for digits. -/
structure Program (N : ℕ) extends ExactSeeds.Batch.Program N where
  fill : BatchReq N → Route (Part × ℕ × ℕ)
  seat : BatchReq N → Route (Use × ℕ × ℕ)
variable (G : Program N)
abbrev Entries := ExactSeeds.Batch.Entries G.toProgram
abbrev Start := ExactSeeds.Batch.Start G.toProgram
abbrev draw := ExactSeeds.Batch.draw G.toProgram
abbrev ideal := ExactSeeds.Batch.ideal G.toProgram
abbrev places (P : Part) {m : ℕ} := ExactSeeds.Batch.places G.toProgram P (m := m)

/-! ## The batch -/

structure Run extends ExactSeeds.Batch.Start G.toProgram where (ξ : Residues) (T : Entries G)
/-- All that opens: tops of nonce lines, differences, tops of digits, the sums `ϑ` by part and test slot, and sums of gates. -/
structure Opened where
  (top : ℕ → ℕ) (diff : ℕ → Vec 6 Fq) (digit : Use → ℕ → Option ℕ) (theta : Use → ℕ → ℕ → Option ℕ) (sum : ℕ → Vec 6 Fq)
def Opened.blank : Opened := ⟨0, 0, fun _ _ => none, fun _ _ _ => none, 0⟩
/-- The line at place `t` of new part `i` of a nonce, from the tops. -/
def lineAt (r : BatchReq N) (top : ℕ → ℕ) (P : Part) (i t : ℕ) : Option ℕ :=
  if i < made r P ∧ t < P.width * P.height then (G.fill r).get (G.lines r) (top · ≠ 0) (P, i, t) else none
/-- The stock and line of the digit for test slot `j` of part `i`, from the tops of digits. -/
def digitAt (r : BatchReq N) (shown : Use → ℕ → Option ℕ) (u : Use) (i j : ℕ) : Option (Use × ℕ) :=
  if i < made r u.1 ∧ j < (G.lay u.1).slots then ((G.seat r).get (6 * ∑ v, G.digits r v)
    (fun m => (joint m).2 < G.digits r (joint m).1 ∧ shown (joint m).1 (joint m).2 ≠ none) (u, i, j)).map joint else none
/-- The number of low digits that stay hidden: those of the use that takes the line, and six if no place takes it. It takes a
search over the public places of the request, and the place is unique. -/
def hiddenBits (r : BatchReq N) (high : Use → ℕ → Option ℕ) (x : Use × ℕ) : ℕ :=
  if h : ∃ y : Use × ℕ × ℕ, digitAt G r high y.1 y.2.1 y.2.2 = some x then h.choose.1.bits else 6
/-- What opens of lines of digits with the numbers `n`. The top four digits open first, and they decide the places. -/
def digitTops (r : BatchReq N) (n : Use → ℕ → ℕ) (u : Use) (l : ℕ) : Option ℕ :=
  if l < G.digits r u then
    Lines.shown (hiddenBits G r (fun u l => if l < G.digits r u then Lines.shown 6 (n u l) else none) (u, l)) (n u l) else none

namespace Run
variable {G} (x : Run G)
def top (l : ℕ) : ℕ := if l < G.lines x.r then (G.nonce.run (x.T.nonce l)).1 else 0
def digits (l : ℕ) : Row := (G.nonce.run (x.T.nonce l)).2
def wire (l : ℕ) : Fq := x.ξ.nonce l + G.k - 2 ^ 20 * x.top l - 524288 + 1
def value (l : ℕ) : ℤ := num 20 (x.digits l) - 524288 + 1
def part {α : Type} [Zero α] (v : ℕ → α) (P : Part) (i t : ℕ) : α := (lineAt G x.r x.top P i t).elim 0 v
def kept (i : ℕ) : Vec 3 ℤ := fun t => x.part x.value .kept i t
def fresh (i : ℕ) : Vec 2 ℤ := fun t => x.part x.value .fresh i t
def whole {α : Type} [Zero α] (v : ℕ → α) (old : Vec 5 α) (a : ℕ) : Vec 5 α := fun t =>
  let p := x.r.attempts.getD a default
  if t.val < 768 then (if p.1.1 = x.b then x.part v .kept p.1.2 t else old t)
  else if p.2.1 = x.b then x.part v .fresh p.2.2 (t - 768) else old t
def nonce (a : ℕ) : Vec 5 ℤ := x.whole x.value (x.old a) a
def wires (a : ℕ) : Vec 5 Fq := x.whole x.wire (modq (x.old a)) a
def diff (a : ℕ) : Vec 6 Fq :=
  if a < x.r.attempts.length then fun k => 4190208 - 16 * x.A.app (x.wires a) k - x.ξ.round a k else 0
def mid (a : ℕ) (k : Fin (6 * 256)) : Mid := G.round.run (x.T.round a k)
def w1 (a : ℕ) : Tops := fun k => num 4 ((x.mid a k).w1 (x.mid a k).z)
def flag : Part → ℕ → Row
  | .low, a => fun t => if h : t < 6 * 256 then (x.mid a ⟨t, h⟩).flag else 0
  | P, i => x.part (fun l => agree (x.digits l) 9 19) P i
def pay : Part → ℕ → ℕ → Row
  | .low, a => fun t => if h : t < 6 * 256 then (x.mid a ⟨t, h⟩).pay (x.mid a ⟨t, h⟩).z else 0
  | P, i => x.part (fun l => noncePay (x.digits l)) P i
def ten (u : Use) (l : ℕ) : ℕ := fold 10 3 (x.T.digit u l) % 2 ^ 10
def shown : Use → ℕ → Option ℕ := digitTops G x.r x.ten
def link (u : Use) (i j : ℕ) (l : Use × ℕ) : ℕ :=
  num u.bits fun e => (G.lay u.1).place (x.flag u.1 i) j (u.shift + e) + bit (x.ten l.1 l.2) e
def vector (u : Use) (i j k : ℕ) : Fp := if k < u.length then (digitAt G x.r x.shown u i j).elim 0 fun l =>
  oneHot u.bits (x.ξ.digit l.1 l.2 + 3 - 2 ^ u.bits * (x.ten l.1 l.2 / 2 ^ u.bits : ℕ)) (k ^^^ x.link u i j l) else 0
def number (P : Part) (i j : ℕ) : ℕ :=
  let y := (G.lay P).got (x.flag P i) (x.pay P i) j
  fold 10 3 (x.T.mask i P j + payNumber y + if P = .low then (1 + y 9).val else 0)
def slot (P : Part) (i j : ℕ) : Slot where
  a := x.vector (P, true) i j
  b := x.vector (P, false) i j
  zeta := x.ξ.mask i P j
  A h := if h < 34 then tableA ((G.lay P).live (x.flag P i) (x.pay P i) j) (bit (x.number P i j)) h else 0
  B l := if l < 32 then tableB (bit (x.number P i j)) l else 0
  lam := (G.lay P).mark (x.flag P i) (x.pay P i) j
def summand (g : ℕ) (k : Fin (6 * 256)) : Option (Fin G.f) → Fin 1024 :=
  Function.update (x.known.summand g k) (x.known.lacks g k) (x.ξ.hidden g k)
def sum (g : ℕ) : Vec 6 Fq :=
  if g < x.r.gates then fun k => ∑ d, ((x.summand g k (some d)).val : Fq) - x.ξ.drawn g k else 0
def gate (g : ℕ) : Vec 6 Fq := fun k => x.ξ.drawn g k + x.sum g k + (x.summand g k none).val
def opened : Opened :=
  ⟨x.top, x.diff, x.shown, fun u i j => (digitAt G x.r x.shown u i j).map (x.link u i j), x.sum⟩
/-- The ties of a family hold. -/
protected def True : Family → Prop := x.T.True x.r x.ξ x.diff
end Run

/-- What has opened once the families in `has` are entered. -/
def Opened.upTo (o : Opened) (has : Family → Prop) : Opened :=
  ⟨if has .nonce then o.top else 0, if has .nonce then o.diff else 0, if has .digit then o.digit else fun _ _ => none,
    if has .nonce ∧ has .round ∧ has .digit then o.theta else fun _ _ _ => none, o.sum⟩
/-- Part `i` has a digit for each use in each test slot, and a new part of a nonce is full. -/
def Opened.Fills (o : Opened) (r : BatchReq N) (P : Part) (i : ℕ) : Prop := i < made r P ∧
  (∀ s, ∀ j < (G.lay P).slots, digitAt G r o.digit (P, s) i j ≠ none) ∧
  (P ≠ .low → ∀ t < P.width * P.height, lineAt G r o.top P i t ≠ none)
/-- The parts and attempts that give output. An attempt needs its new parts. -/
def Opened.Gives (o : Opened) (b : ℕ) (r : BatchReq N) (P : Part) (i : ℕ) : Prop := o.Fills G r P i ∧ (P = .low →
  let p := r.attempts.getD i default
  (p.1.1 = b → o.Fills G r .kept p.1.2) ∧ (p.2.1 = b → o.Fills G r .fresh p.2.2))
def Opened.parts (o : Opened) (r : BatchReq N) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) : Parts :=
  (fun i => if o.Fills G r .kept i then some (k i) else none, fun i => if o.Fills G r .fresh i then some (f i) else none, g)
def Run.parts {G : Program N} (x : Run G) : Parts := x.opened.parts G x.r x.kept x.fresh x.ξ.hidden
/-- The test slots of part `i` are those that the functionality gives for the kinds and distances `y`. -/
def Run.Slots {G : Program N} (x : Run G) (P : Part) (i : ℕ) {n : ℕ} (y : Vec n (Kind × ℤ)) : Prop :=
  ∀ j < (G.lay P).slots, x.number P i j < 1088 ∧ x.slot P i j = slotOf ((G.lay P).sorting n) P.width y j (x.ξ.mask i P j)
    (places G P {t | (y t).1 ≠ .far} j, .ofNat _ (x.number P i j))

/-! ## Distributions, and the rule of the simulation -/

/-- The openings of a simulator: tops of uniform residues, and uniform differences, sums `ϑ` and sums of gates. -/
def openings (r : BatchReq N) : PMF Opened := do
  let ξ ← draw G r
  let θ ← unif ((u : Use) → Fin (made r u.1) → Fin (G.lay u.1).slots → Fin (2 ^ u.bits))
  let shown := digitTops G r fun u l => (ξ.digit u l).val + 3
  pure ⟨fun l => if l < G.lines r then window G.k (ξ.nonce l) else 0, ξ.round, shown, fun u i j =>
    (digitAt G r shown u i j).map fun _ => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then θ u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, ξ.drawn⟩
/-- Uniform residues, given that a run with true ties opens `o` and makes the parts `v`. -/
def redraw (s : Start G) (o : Opened) (v : Parts) : PMF Residues :=
  given (draw G s.r) fun ξ => ∃ T, let x : Run G := ⟨s, ξ, T⟩; (∀ F, x.True F) ∧ x.opened = o ∧ x.parts = v
def Picks (s : Start G) (rule : Residues → PMF (Entries G)) : Prop :=
  ∀ ξ, ∀ T ∈ (rule ξ).support, ∀ F, Run.True ⟨s, ξ, T⟩ F
variable {G}
/-- What opens on the residues `ξ`, as a function with no draw. It searches the places of digits only. -/
def opensOn (s : Start G) (ξ : Residues) : Opened :=
  let top (l : ℕ) := if l < G.lines s.r then window G.k (ξ.nonce l) else 0
  let digit := digitTops G s.r fun u l => (ξ.digit u l).val + 3
  let coeff (P : Part) (i t : ℕ) : ℤ := (lineAt G s.r top P i t).elim 0 fun l => nonceOf G.k (ξ.nonce l)
  let nonce (a : ℕ) : Vec 5 ℤ := fun t =>
    let p := s.r.attempts.getD a default
    if t.val < 768 then (if p.1.1 = s.b then coeff .kept p.1.2 t else s.old a t)
    else if p.2.1 = s.b then coeff .fresh p.2.2 (t - 768) else s.old a t
  let near (P : Part) (i t : ℕ) : Prop :=
    if P = .low then ∃ h : t < 6 * 256, kindW (s.A.app (modq (nonce i)) ⟨t, h⟩) ≠ .far else kindY (coeff P i t) ≠ .far
  let summand (g : ℕ) (k : Fin (6 * 256)) := update (s.known.summand g k) (s.known.lacks g k) (ξ.hidden g k)
  { top := top, digit := digit
    diff a := if a < s.r.attempts.length then fun k => 4190208 - 16 * s.A.app (modq (nonce a)) k - ξ.round a k else 0
    theta u i j := (digitAt G s.r digit u i j).map fun l => (num u.bits fun e =>
      (G.lay u.1).place (fun t => if near u.1 i t then 1 else 0) j (u.shift + e)) ^^^ ((ξ.digit l.1 l.2).val + 3) % 2 ^ u.bits
    sum g := if g < s.r.gates then fun k => ∑ d, ((summand g k (some d)).val : Fq) - ξ.drawn g k else 0 }
/-- How the entries of lines come from dealers, as in `Statement.Rounds`. -/
structure Dealing (G : Program N) extends ExactSeeds.Batch.Dealing G.toProgram
/-- What the adversary knows of a batch: matrix, index, request, known pieces, named numbers, and what has opened. -/
structure Note (Δ : Dealing G) where
  (A : Mat) (b : ℕ) (r : BatchReq N) (pieces : Δ.Pieces) (named : Family → Option Δ.Named) (seen : Opened)
variable {Δ : Dealing G}
def Note.Has (z : Note Δ) (F : Family) : Prop := z.named F ≠ none
def Note.start (z : Note Δ) (y : ℕ → Vec 5 ℤ) : Start G := ⟨z.A, z.b, z.r, carried z.b z.r y, Δ.known z.pieces⟩
def Note.run (z : Note Δ) (y : ℕ → Vec 5 ℤ) (ξ : Residues) (κ : Δ.Rest) : Run G :=
  ⟨z.start y, ξ, Δ.entries z.r z.pieces κ ξ z.named z.seen.diff⟩
def Note.Gives (z : Note Δ) (P : Part) (i : ℕ) : Prop := (∀ F, z.Has F) ∧ z.seen.Gives G z.b z.r P i
/-- The rule of the simulation. Its coins are a conditional draw, which `Statement.Redraw` of this folder writes out line by line. -/
def Dealing.rule (Δ : Dealing G) : Rule where
  Z := Note Δ × Opened
  Coins := Note Δ × Made × Residues × Δ.Rest
  coins := fun (z, o) m => do
    let (k, f, _) ← ideal G z.r
    let ξ ← redraw G (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates)
    pure (z, m, { ξ with mask := 0 }, ← Δ.rest z.r)
  place := fun (z, m, _) i => fun
    | .low => places G .low {t | kindW (z.A.app (modq (m.nonces i)) t) ≠ .far}
    | .kept => places G .kept {t | kindY (m.kept i t) ≠ .far}
    | .fresh => places G .fresh {t | kindY (m.fresh i t) ≠ .far}
  number := fun (z, m, ξ, κ) ζ i P j => .ofNat _ ((z.run m.nonces { ξ with mask := ζ } κ).number P i j)

/-! ## The claims -/

/-- **Drops by stock are a route.** -/
def Routes : Prop := ∀ (J C : Type) (order : List J) (want : J → C) (stock : ℕ → C), ∃ ρ : Route J, ρ.get = byStock order want stock
/-- **The wires.** With true ties, each part and attempt that gives output has the test slots of the functionality. The residues are
the nonce, the bits of `w₁` are the high bits, and a gate is its hidden summand plus known numbers in range. -/
def Hands : Prop := ∀ (N : ℕ) (G : Program N) (x : Run G), G.Sound → (∀ F, x.True F) →
  (∀ i, x.opened.Gives G x.b x.r .kept i → x.Slots .kept i (spotsY (x.kept i)) ∧
    ∀ t, x.part x.wire .kept i t.val = x.kept i t ∧ -524287 ≤ x.kept i t ∧ x.kept i t ≤ 524288) ∧
  (∀ i, x.opened.Gives G x.b x.r .fresh i → x.Slots .fresh i (spotsY (x.fresh i)) ∧
    ∀ t, x.part x.wire .fresh i t.val = x.fresh i t ∧ -524287 ≤ x.fresh i t ∧ x.fresh i t ≤ 524288) ∧
  (∀ a, x.opened.Gives G x.b x.r .low a → x.Slots .low a (spotsW (x.A.app (modq (x.nonce a)))) ∧
    x.wires a = modq (x.nonce a) ∧ x.w1 a = tops (x.A.app (modq (x.nonce a)))) ∧
  ∀ g < x.r.gates, ∀ k, x.gate g k = ((x.ξ.hidden g k).val + x.known.named g k : ℤ) ∧
    0 ≤ x.known.named g k ∧ x.known.named g k ≤ G.f * 1023
/-- **A drop reads opened values only.** Under each route, what opens has the distribution `openings`, which reads no carried part. The new
parts, hidden summands and masks are uniform and independent of it, and what opens says which parts are filled. -/
def BatchLaw : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (rule : Residues → PMF (Entries G)), G.Sound → Picks G s rule →
  (do let ξ ← draw G s.r; let T ← rule ξ
      let x : Run G := ⟨s, ξ, T⟩
      pure (x.opened, x.parts, ξ.mask)) = do
    let o ← openings G s.r; let (k, f, g, ζ) ← ideal G s.r
    pure (o, o.parts G s.r k f g, ζ)
/-- **The function gives the openings** of each run with true ties. -/
def Forward : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G), G.Sound →
  (∀ ξ T, (∀ F, Run.True ⟨s, ξ, T⟩ F) → Run.opened ⟨s, ξ, T⟩ = opensOn s ξ) ∧ (draw G s.r).map (opensOn s) = openings G s.r
end ExactSeeds.SlotBatch.Batch
