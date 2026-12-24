import ExactSeeds.Statement.Wires
import ExactSeeds.Statement.Circuits
import ExactSeeds.Statement.Sorting
/-! # One batch on values

The circuits of a batch are put together here. A batch is a function of the residues of its lines, of the parts that it carries,
and of the numbers that dealers enter. Any numbers with true ties are allowed, so corrupt dealers may enter any bits on lines after
they have seen what has opened. The claims say that the wires are those that the functionality of `Statement.Wires` hands over, and
that what opens on the way shows nothing of them.

**Model.** Gates and replies are true. A part that stays short is filled with zeros and runs on, and each attempt opens its
difference, so more opens than the design asks for. Each of the six uses of digits has a stock of lines of its own. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Common Lines
open Sorter (Layout Row)
open LowerBounds.Exact (law)
open scoped BigOperators

/-! ## The program -/

/-- A circuit on one line modulo `q`: what dealers enter, what the circuit gives, and when the entry is true for a residue. -/
structure Circuit (α : Type) where (In : Type) (run : In → α) (Tie : In → Fq → Prop)
/-- The nonce from the fold of `T`: the top that opens, and the digits. -/
def folded : Circuit (ℕ × Row) where
  In := ℕ
  run T := (topDigits (bit T) (bit T 20 + carry (below 23 (bit T)) (summandQ (bit T)) 0 20), foldQ (bit T))
  Tie T s := T / 2 ^ 23 ≤ 126 ∧ (T : Fq) = s
/-- The nonce by one ripple, from `f + 1` operands with the sum `R` and the carries `x` of their columns from `c` up. -/
def rippled (f c : ℕ) : Circuit (ℕ × Row) where
  In := (Fin (f + 1) → ℕ) × ℕ × (Fin f → Bit)
  run := fun (V, R, x) =>
    let M := ∑ d, V d % 2 ^ c + 2 ^ c * R + ∑ j, (2 ^ 13 * (x j).val + (1 + x j).val) + 2 ^ 13
    (topDigits (bit (2 ^ c * R)) (bit M 20), bit M)
  Tie := fun (V, R, x) s =>
    R < 2 ^ (23 - c) ∧ ∑ d, V d / 2 ^ c = R + 2 ^ (23 - c) * ∑ j, (x j).val ∧ ((∑ d, V d : ℕ) : Fq) = s
/-- The rounding of a line whose `Q` has `k` digits. -/
def rounded (k : ℕ) : Circuit Mid := ⟨ℕ, fun T => firstSteps k (bit T), fun T x => T / 2 ^ 23 < 2 ^ k ∧ (T : Fq) = x⟩
/-- The rounding for one corrupt party. -/
def roundedOne : Circuit Mid := ⟨ℕ × ℕ, fun V => firstStepsOne (bit (V.1 + (V.2 + 8191))),
  fun V x => V.1 < 2 ^ 23 ∧ V.2 < q ∧ (V.1 + V.2 : Fq) = x⟩
/-- Each residue has a true entry, and each true entry gives the top of `s + k` and, if the top is not zero, the low 20 digits of `s + k`. -/
def Draws (k : ℕ) (c : Circuit (ℕ × Row)) : Prop := 8191 ≤ k ∧ k ≤ 2 ^ 20 ∧ (∀ s, ∃ y, c.Tie y s) ∧
  ∀ y s, c.Tie y s → NonceFits k s (c.run y).1 (c.run y).2
/-- Each residue has a true entry, and each true entry rounds exactly. -/
def Rounds (c : Circuit Mid) : Prop := (∀ x, ∃ y, c.Tie y x) ∧
  ∀ y w, c.Tie y (4190208 - 16 * w) → (c.run y).Fits (c.run y).z w

instance : Fintype Part := ⟨{.low, .kept, .fresh}, fun x => by cases x <;> simp⟩
/-- A slot takes one digit for `ι` (`false`) and one for `h` (`true`). -/
abbrev Use := Part × Bool
def Use.bits : Use → ℕ | (.low, false) => 6 | (.fresh, true) => 4 | _ => 5
/-- The first bit of the place that the digit covers, and the length of the vector that it gives. -/
def Use.shift (u : Use) : ℕ := if u.2 then Use.bits (u.1, false) else 0
def Use.length (u : Use) : ℕ := if u.2 then u.1.height else u.1.width
/-- The number of parts of a kind that a batch makes, and the position of part `i` among the kept coefficients. -/
def made {N : ℕ} (r : BatchReq N) : Part → ℕ | .low => r.attempts.length | .kept => r.kept | .fresh => r.fresh
def first {N : ℕ} (r : BatchReq N) (P : Part) (i : ℕ) : ℕ := if P = .kept then 768 * i else 768 * r.kept + 512 * i
/-- What the profile fixes: the circuits with the constant `k` of the fold, the sortings, the number of leaders of a gate, and
the numbers of lines for nonces and digits. -/
structure Program (N : ℕ) where
  (k : ℕ) (nonce : Circuit (ℕ × Row)) (round : Circuit Mid) (lay : Part → Layout) (f : ℕ)
  (lines : BatchReq N → ℕ) (digits : BatchReq N → Use → ℕ)
variable {N : ℕ} (G : Program N)
def Program.Sound : Prop := Draws G.k G.nonce ∧ Rounds G.round ∧ ∀ P : Part, P.width * P.height = 8 * (G.lay P).size
def Program.slots : Slots := ⟨(G.lay .low).sorting 6, (G.lay .kept).sorting 3, (G.lay .fresh).sorting 2⟩

/-! ## The batch -/

/-- The hidden residues of lines for nonces, rounding, digits and masks, the drawn `μ` and the hidden summand of each gate. -/
structure Residues where
  (nonce : ℕ → Fq) (round : ℕ → Vec 6 Fq) (digit : Use → ℕ → Fp) (mask : ℕ → PerSlot Fp) (drawn : ℕ → Vec 6 Fq) (hidden : ℕ → Gate)
/-- What the dealers' numbers add up to on each line. -/
structure Entries where
  (nonce : ℕ → G.nonce.In) (round : ℕ → Vec 6 G.round.In) (digit : Use → ℕ → ℕ) (mask : ℕ → PerSlot ℕ)
/-- The summands of each place of a gate are those of `f` leaders and of their set (`none`). The corrupt parties know all but one. -/
structure Known (f : ℕ) where (lacks : ℕ → Vec 6 (Option (Fin f))) (summand : ℕ → Vec 6 (Option (Fin f) → Fin 1024))
/-- The sum of the known summands. -/
def Known.named {f : ℕ} (K : Known f) (g : ℕ) : Vec 6 ℤ := fun k => ∑ d ∈ univ.erase (K.lacks g k), (K.summand g k d).val
/-- The matrix, the index and request of the batch, the carried coefficients of each attempt, and the known summands. Entries
of `old` on new parts are not read. -/
structure Start where (A : Mat) (b : ℕ) (r : BatchReq N) (old : ℕ → Vec 5 ℤ) (known : Known G.f)
structure Run extends Start G where (ξ : Residues) (T : Entries G)
/-- All that opens: tops of nonce lines, differences, tops of digits, the sums `ϑ` by part and slot, and sums of gates. -/
structure Opened where
  (top : ℕ → ℕ) (diff : ℕ → Vec 6 Fq) (digit : Use → ℕ → Option ℕ) (theta : Use → ℕ → ℕ → Option ℕ) (sum : ℕ → Vec 6 Fq)
/-- The kept line of rank `t` among `n` lines. -/
def pick (n : ℕ) (keep : ℕ → Prop) (t : ℕ) : Option ℕ := ((List.range n).filter fun l => keep l)[t]?
/-- The line at place `t` of new part `i` of a nonce, from the tops. -/
def lineAt (r : BatchReq N) (top : ℕ → ℕ) (P : Part) (i t : ℕ) : Option ℕ :=
  if i < made r P ∧ t < P.width * P.height then pick (G.lines r) (top · ≠ 0) (first r P i + t) else none
/-- The line of the digit for slot `j` of part `i`, from the tops of digits. -/
def digitAt (r : BatchReq N) (shown : Use → ℕ → Option ℕ) (u : Use) (i j : ℕ) : Option ℕ :=
  if i < made r u.1 ∧ j < (G.lay u.1).slots then pick (G.digits r u) (shown u · ≠ none) ((G.lay u.1).slots * i + j) else none

namespace Run
variable {G} (x : Run G)
def top (l : ℕ) : ℕ := if l < G.lines x.r then (G.nonce.run (x.T.nonce l)).1 else 0
def digits (l : ℕ) : Row := (G.nonce.run (x.T.nonce l)).2
/-- The wire of a kept line, and the integer that its digits give. -/
def wire (l : ℕ) : Fq := x.ξ.nonce l + G.k - 2 ^ 20 * x.top l - 524288 + 1
def value (l : ℕ) : ℤ := num 20 (x.digits l) - 524288 + 1
/-- A value for each place of a new part, from a value for each line. -/
def part {α : Type} [Zero α] (v : ℕ → α) (P : Part) (i t : ℕ) : α := (lineAt G x.r x.top P i t).elim 0 v
def kept (i : ℕ) : Vec 3 ℤ := fun t => x.part x.value .kept i t
def fresh (i : ℕ) : Vec 2 ℤ := fun t => x.part x.value .fresh i t
/-- The same for the two parts of attempt `a`, new or carried. -/
def whole {α : Type} [Zero α] (v : ℕ → α) (old : Vec 5 α) (a : ℕ) : Vec 5 α := fun t =>
  let p := x.r.attempts.getD a default
  if t.val < 768 then (if p.1.1 = x.b then x.part v .kept p.1.2 t else old t)
  else if p.2.1 = x.b then x.part v .fresh p.2.2 (t - 768) else old t
def nonce (a : ℕ) : Vec 5 ℤ := x.whole x.value (x.old a) a
/-- The residues of the nonce. A batch reads carried parts here alone. -/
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
/-- The ten digits of the fold of a digit line, and what opens of them. -/
def ten (u : Use) (l : ℕ) : ℕ := fold 10 3 (x.T.digit u l) % 2 ^ 10
def shown (u : Use) (l : ℕ) : Option ℕ := if l < G.digits x.r u then Lines.shown u.bits (x.ten u l) else none
/-- The sum of the bits of a place and of the digit on line `l`. -/
def link (u : Use) (i j l : ℕ) : ℕ :=
  num u.bits fun e => (G.lay u.1).place (x.flag u.1 i) j (u.shift + e) + bit (x.ten u l) e
/-- The vector modulo `p`, from the powers of the wire of the digit. -/
def vector (u : Use) (i j k : ℕ) : Fp := if k < u.length then (digitAt G x.r x.shown u i j).elim 0 fun l =>
  oneHot u.bits (x.ξ.digit u l + 3 - 2 ^ u.bits * (x.ten u l / 2 ^ u.bits : ℕ)) (k ^^^ x.link u i j l) else 0
/-- The fold of the mask line with the payload. -/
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
end Run

/-- The four families of lines. -/
inductive Family | nonce | round | digit | mask
  deriving DecidableEq
/-- The ties of a family hold, and its lines are within their bounds for all payloads. Lines of the rounding absorb `D`. -/
def Entries.True {G : Program N} (T : Entries G) (r : BatchReq N) (ξ : Residues) (D : ℕ → Vec 6 Fq) : Family → Prop
  | .nonce => ∀ l < G.lines r, G.nonce.Tie (T.nonce l) (ξ.nonce l)
  | .round => ∀ a < r.attempts.length, ∀ k, G.round.Tie (T.round a k) (ξ.round a k + D a k)
  | .digit => ∀ u, ∀ l < G.digits r u, T.digit u l / 2 ^ 10 ≤ 19 ∧ (T.digit u l : Fp) = ξ.digit u l
  | .mask => ∀ P, ∀ i < made r P, ∀ j < (G.lay P).slots, (T.mask i P j + 1024) / 2 ^ 10 ≤ 19 ∧
      (T.mask i P j : Fp) = -ξ.mask i P j - if P = .low then 516 else 514
def Run.True {G : Program N} (x : Run G) : Family → Prop := x.T.True x.r x.ξ x.diff
/-- What has opened once the families in `has` are entered. -/
def Opened.upTo (o : Opened) (has : Family → Prop) : Opened :=
  ⟨if has .nonce then o.top else 0, if has .nonce then o.diff else 0, if has .digit then o.digit else fun _ _ => none,
    if has .nonce ∧ has .round ∧ has .digit then o.theta else fun _ _ _ => none, o.sum⟩
/-- Part `i` has a digit for each use in each slot, and a new part of a nonce is full. -/
def Opened.Fills (o : Opened) (r : BatchReq N) (P : Part) (i : ℕ) : Prop := i < made r P ∧
  (∀ s, ∀ j < (G.lay P).slots, digitAt G r o.digit (P, s) i j ≠ none) ∧
  (P ≠ .low → ∀ t < P.width * P.height, lineAt G r o.top P i t ≠ none)
/-- The parts and attempts that give output. An attempt needs its new parts. -/
def Opened.Gives (o : Opened) (b : ℕ) (r : BatchReq N) (P : Part) (i : ℕ) : Prop := o.Fills G r P i ∧ (P = .low →
  let p := r.attempts.getD i default
  (p.1.1 = b → o.Fills G r .kept p.1.2) ∧ (p.2.1 = b → o.Fills G r .fresh p.2.2))
/-- New parts of nonces where they are filled, and hidden summands. -/
abbrev Parts := (ℕ → Option (Vec 3 ℤ)) × (ℕ → Option (Vec 2 ℤ)) × (ℕ → Gate)
def Opened.parts (o : Opened) (r : BatchReq N) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) : Parts :=
  (fun i => if o.Fills G r .kept i then some (k i) else none, fun i => if o.Fills G r .fresh i then some (f i) else none, g)
def Run.parts {G : Program N} (x : Run G) : Parts := x.opened.parts G x.r x.kept x.fresh x.ξ.hidden
/-- Where the two vectors of slot `j` have their 1, from the set `S` of flagged places. -/
def places (P : Part) {m : ℕ} (S : Finset (Fin m)) (j : ℕ) : Option ℕ × Option ℕ :=
  let bits := (G.lay P).place (fun t => if ∃ i ∈ S, i.val = t then 1 else 0) j
  let one (u : Use) := (some (num u.bits fun e => bits (u.shift + e))).filter (· < u.length)
  (one (P, true), one (P, false))
/-- The slots of part `i` are those that the functionality gives for the kinds and distances `y`. -/
def Run.Slots {G : Program N} (x : Run G) (P : Part) (i : ℕ) {n : ℕ} (y : Vec n (Kind × ℤ)) : Prop :=
  ∀ j < (G.lay P).slots, x.number P i j < 1088 ∧ x.slot P i j = slotOf ((G.lay P).sorting n) P.width y j (x.ξ.mask i P j)
    (places G P {t | (y t).1 ≠ .far} j, .ofNat _ (x.number P i j))

/-! ## Distributions -/

/-- Uniform and independent residues. -/
def draw (r : BatchReq N) : PMF Residues := law do
  let y ← several (G.lines r) (unif Fq) 0
  let x ← several r.attempts.length (unif (Vec 6 Fq)) 0
  let d ← sample (unif ((u : Use) → Fin (G.digits r u) → Fp))
  let ζ ← masks G.slots r
  let μ ← several r.gates (unif (Vec 6 Fq)) 0
  pure ⟨y, x, fun u l => if h : l < G.digits r u then d u ⟨l, h⟩ else 0, ζ, μ, ← several r.gates (unif Gate) 0⟩
/-- The openings of a simulator: tops of uniform residues, and uniform differences, sums `ϑ` and sums of gates. -/
def openings (r : BatchReq N) : PMF Opened := do
  let ξ ← draw G r
  let θ ← unif ((u : Use) → Fin (made r u.1) → Fin (G.lay u.1).slots → Fin (2 ^ u.bits))
  let shown (u : Use) (l : ℕ) := if l < G.digits r u then Lines.shown u.bits ((ξ.digit u l).val + 3) else none
  pure ⟨fun l => if l < G.lines r then window G.k (ξ.nonce l) else 0, ξ.round, shown, fun u i j =>
    (digitAt G r shown u i j).map fun _ => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then θ u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, ξ.drawn⟩
/-- The draws of the functionality: new parts, hidden summands and masks. -/
def ideal (r : BatchReq N) : PMF ((ℕ → Vec 3 ℤ) × (ℕ → Vec 2 ℤ) × (ℕ → Gate) × (ℕ → PerSlot Fp)) := law do
  pure (← several r.kept (nonce 3) 0, ← several r.fresh (nonce 2) 0, ← several r.gates (unif Gate) 0, ← masks G.slots r)
/-- Uniform residues, given that a run with true ties opens `o` and makes the parts `v`. -/
def redraw (s : Start G) (o : Opened) (v : Parts) : PMF Residues :=
  given (draw G s.r) fun ξ => ∃ T, let x : Run G := ⟨s, ξ, T⟩; (∀ F, x.True F) ∧ x.opened = o ∧ x.parts = v
/-- A rule that picks entries with true ties. It may read all residues. -/
def Picks (s : Start G) (rule : Residues → PMF (Entries G)) : Prop :=
  ∀ ξ, ∀ T ∈ (rule ξ).support, ∀ F, Run.True ⟨s, ξ, T⟩ F

/-! ## The claims -/

/-- The circuits of the design are sound. -/
def Forms : Prop := Draws 8191 folded ∧ Rounds roundedOne ∧ (∀ k, 2 ≤ k → k ≤ 6 → Rounds (rounded k)) ∧
  ∀ f c, c ≤ 20 → (f + 1) * 2 ^ c + 8191 * (f + 1) + (8192 + f) ≤ 2 ^ 20 → Draws (8192 + f) (rippled f c)
/-- **The wires.** With true ties, each part and attempt that gives output has the slots of the functionality, where the two
places follow from the near places of this part alone. The residues are the nonce, the bits of `w₁` are the high bits, and a
gate is its hidden summand plus known numbers in range. -/
def Hands : Prop := ∀ (N : ℕ) (G : Program N) (x : Run G), G.Sound → (∀ F, x.True F) →
  (∀ i, x.opened.Gives G x.b x.r .kept i → x.Slots .kept i (spotsY (x.kept i)) ∧
    ∀ t, x.part x.wire .kept i t.val = x.kept i t ∧ -524287 ≤ x.kept i t ∧ x.kept i t ≤ 524288) ∧
  (∀ i, x.opened.Gives G x.b x.r .fresh i → x.Slots .fresh i (spotsY (x.fresh i)) ∧
    ∀ t, x.part x.wire .fresh i t.val = x.fresh i t ∧ -524287 ≤ x.fresh i t ∧ x.fresh i t ≤ 524288) ∧
  (∀ a, x.opened.Gives G x.b x.r .low a → x.Slots .low a (spotsW (x.A.app (modq (x.nonce a)))) ∧
    x.wires a = modq (x.nonce a) ∧ x.w1 a = tops (x.A.app (modq (x.nonce a)))) ∧
  ∀ g < x.r.gates, ∀ k, x.gate g k = ((x.ξ.hidden g k).val + x.known.named g k : ℤ) ∧
    0 ≤ x.known.named g k ∧ x.known.named g k ≤ G.f * 1023
/-- **All names open the same.** What has opened reads the residues alone, if the ties of the families entered so far hold. The
same goes for the new parts. -/
def Opens : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (ξ : Residues) (T T' : Entries G) (has : Family → Prop), G.Sound →
  let x : Run G := ⟨s, ξ, T⟩; let x' : Run G := ⟨s, ξ, T'⟩
  (∀ F, has F → x.True F ∧ x'.True F) → x.opened.upTo has = x'.opened.upTo has ∧
    (has .nonce → has .digit → x.parts = x'.parts)
/-- **The distribution of a batch.** For each matrix, all carried parts and known summands, and each rule for the entries, what
opens has the distribution `openings`, which reads none of these. The new parts, hidden summands and masks are uniform and
independent of it, and what opens says which parts are filled. -/
def BatchLaw : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (rule : Residues → PMF (Entries G)), G.Sound → Picks G s rule →
  (do let ξ ← draw G s.r; let T ← rule ξ
      let x : Run G := ⟨s, ξ, T⟩
      pure (x.opened, x.parts, ξ.mask)) = do
    let o ← openings G s.r; let (k, f, g, ζ) ← ideal G s.r
    pure (o, o.parts G s.r k f g, ζ)
/-- **A spoil.** A simulator that has shown such openings, and then gets the parts, summands and masks of the functionality with
the carried parts, draws the residues of all lines and all entries with their true joint distribution. Its draw does not
read the masks. -/
def Spoil : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (rule : Residues → PMF (Entries G)), G.Sound → Picks G s rule →
  (do let ξ ← draw G s.r; let T ← rule ξ
      let x : Run G := ⟨s, ξ, T⟩
      pure (x.opened, x.parts, ξ, T)) = do
    let o ← openings G s.r; let (k, f, g, ζ) ← ideal G s.r
    let ξ' ← redraw G s o (o.parts G s.r k f g)
    let ξ := { ξ' with mask := ζ }
    pure (o, o.parts G s.r k f g, ξ, ← rule ξ)
end ExactSeeds.Batch
