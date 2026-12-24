import Graupel.Adaptive.Keygen.Statement.Network
import Graupel.Adaptive.Keygen.Statement.Pads
/-! # Key generation on the lattice engine under adaptive corruption: one cell, and the claims

The win is split by the least party h that never falls. The layer below plays all other parties, in the engine and after
it. What is left is the static game of Keygen.Program.Statement.Joined, in which all parties but h count as corrupt, the
engine's threshold is N, and the later protocol is the game with one party. So the static theorem on the engine serves in
each cell, and no adaptive form of it is needed.

*Differences from part (a) of Theorem B in proofs/adaptive-graupel.md.* Each cell pays for the trapdoors, so there are 32 N T terms of module-LWE
with 6 samples, where that theorem has 2 ^ 12 + 32 T for one run: 13,600 against 4,640 at 17 of 25, and 524,288 against 8,192 at 128
of 128 (computed). A cell has 8 n hiding terms, where that theorem has 4. The number n counts starts in rounds 0 to 22 alone, since
one session goes on. Each of these solvers runs the engine's code of N - 1 parties, the later rounds, signing and the verdict.
Starts, replies, looks and tapes count in neither qH nor M, and no claim bounds this work. The limits of Joined and Costs hold. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Got Coins Body Relation Part Field Column soundnessError)
open Graupel.Keygen.Whole (Names checks price)
open Graupel.Keygen.Program (layout rules single reduce rest draw Attacker)

/-! ## The same names in two setups -/
section
variable {N : ℕ} {C C' : Finset Party}
def relation : Relation (setup N C) → Relation (setup N C')
  | .ua j i => .ua j i | .ub g => .ub g | .ca => .ca | .cb g => .cb g | .ko r => .ko r | .cl c => .cl c
def part : Part (setup N C) → Part (setup N C')
  | .sk => .sk | .uk => .uk | .ck => .ck | .rk j i => .rk j i | .cn g => .cn g | .lk r => .lk r
def field : Field (setup N C) → Field (setup N C')
  | .line l => .line (relation l) | .ct k => .ct k | .ka r => .ka r | .kb r => .kb r | .cm g => .cm g | .x p => .x p
  | .tau l => .tau (relation l) | .z x => .z (part x)
def column : Column (setup N C) → Column (setup N C')
  | .ph k => .ph k | .sk => .sk | .uk => .uk | .e0 r => .e0 r | .e1 r => .e1 r | .rk j i => .rk j i | .e2 j i => .e2 j i | .e3 g => .e3 g
def body (b : Body (setup N C)) : Body (setup N C') := ⟨b.ring ∘ field, b.pr, b.cells, b.vals, b.y⟩
def coins (x : Coins (setup N C)) : Coins (setup N C') := (fun r k => x.1 r (column k), x.2)
def string (s : Crs (setup N C)) : Crs (setup N C') := ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, s.W⟩
set_option exponentiation.threshold 512 in
/-- A reply as h hears it in the static game, where the nonces of all others count as foreign. -/
def heard (h : Seat N) (r : Heard N) : Moulin.Engine.Common (setup N C) :=
  ⟨body r.body, fun j => if j = h then r.nonces j else .inr ((r.nonces j).elim (2 * ·) (2 * · + 1)), r.aux, r.handle⟩
end

/-! ## The layer -/
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N)
/-- The later protocol and the corrupt set of the static game. -/
abbrev alone := single (solo T N h.party F c)
abbrev rivals : Finset Party := others N h.party
abbrev Static := Moulin.Engine.Move (rest (alone T N F c h) N N (rivals N h) 0).face
abbrev Caller := Prog (Static T N F c h) Moulin.Engine.Move.Reply
def static (x : Static T N F c h) : Caller T N F c h x.Reply := call x
def named (d : Digest N) : Moulin.Engine.Digest (setup N (rivals N h)) := (task _, d.map (heard h))
/-- A reply that is never read, since the static game answers each call of the later protocol. -/
def unread : (x : Solo.Call T N F) → x.Ans
  | .move x => refusal T N F x | .stream (.projection _) | .stream (.claims _) | .stream (.forms _) => 0
  | .reply _ | .list _ | .point _ => none | .change _ => ()
/-- The calls of the game with one party pass through the static game. -/
def onward : (x : Solo.Call T N F ⊕ Names) → Caller T N F c h (Tamper.Named (Solo.Call.Ans T N F) Names x)
  | .inl x => (fun r : Option x.Ans => r.getD (unread T N F x)) <$> static T N F c h (.base (.inl x))
  | .inr _ => pure ()
/-- A toss on a digest that h has tagged is the value that h drew. -/
def toss (e : Echo) (d : Digest N) : Caller T N F c h (Coins (Base N)) :=
  (·.elim (0, 0, 1, 0) (coins ·.1)) <$> static T N F c h (.coin e (named N h d))
/-- The tosses that the layer drew itself. -/
abbrev Spare := Echo × Digest N → Option (Coins (Base N))
/-- A look at a toss. If h has tagged no digest with this first reply, it never will, and the layer draws the value. -/
def look (w : World N) (p : Spare N) (e : Echo) (d : Digest N) : Caller T N F c h (Coins (Base N) × Spare N) :=
  (w.tags.find? fun x => x.1 = h ∧ x.2.1 = e ∧ root x.2.2 = root d).elim
    ((p (e, root d)).elim ((fun y => (y, update p (e, root d) y)) <$> sample (unif _)) fun y => pure (y, p))
    fun x => (·, p) <$> toss T N F c h e x.2.2
/-- After a step of h on the digest d, the layer reads which echo h has tagged. It keeps no secret of h. -/
def watch (i : ℕ) (d : Digest N) (w : World N) (m : Moulin.Engine.Seen (setup N (rivals N h))) :
    Caller T N F c h (Option (Body (Base N)) × World N) := do
  let e := (← static T N F c h .look)[i]?.bind (·.2.2); let ended ← static T N F c h (.coin .final (named N h d))
  pure (m.elim (none, w.put h i ⟨d, none, none⟩ none) fun m => (some (body m.1),
    if ended.isSome then w.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
    else w.put h i ⟨d, some (e, fun _ => failure), none⟩ e))
def serving (s : Crs (Base N)) : (x : Move T N F) → World N × Desk D × Spare N →
    Caller T N F c h (x.Ans T N D F × World N × Desk D × Spare N) := fun x (w, k, p) =>
  let go y := (fun r => (r.1, r.2, k, p)) <$> engine N n k.fallen (toss T N F c h)
    (fun j i w => if j ≠ h then sample (begin N s j i w) else static T N F c h (.start h (task _)) >>= watch T N F c h i [] w)
    (fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else
      static T N F c h (.reply i (heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w) y w
  match x with
  | .base x => (fun r => (r.1, w, r.2, p)) <$> (playing T N h.party F loads D x k).via (onward T N F c h)
  | .start j => go (.inl j)
  | .reply j i r held => go (.inr (j, i, r, held))
  | .coin e d => if Opens e ∧ w.Opened k.fallen e d then (fun x => (some x.1, w, k, x.2)) <$> look T N F c h w p e d
      else pure (none, w, k, p)
  | .pass d => if ¬ w.passed ∧ w.Tagged k.fallen .final d then
      (fun _ => ((), { w with passed := true }, { k with run := { k.run with held := w.rows s d, round := fun _ => 22 } }, p)) <$>
        static T N F c h (.pass ((w.runs h).findIdx (·.dg = d)) ()) else pure ((), w, k, p)
  | .tape j => pure (if j.party ∈ k.fallen then w.tape j else [], w, k, p)
/-- The adversary in the static game. -/
def cell (A : Adversary T N D F) : Attacker (alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := string y.2
  let r ← (A s).serve (serving T N loads D F c n h s) (⟨fun _ => [], [], fun _ => [], false⟩, ← sample (Desk.law h.party D), fun _ => none)
  pure (kept N h.party r.2.2.1.fallen r.1)
/-- The adversary in the game with one party over the ideal engine: the engine's simulator around the cell. -/
def soloist (A : Adversary T N D F) : (solo T N h.party F c).Adversary :=
  reduce (alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)

/-! ## The claims -/
/-- Marks the calls of oracles and of streams, and the other calls of the later game with the moves that ask for a pass. -/
def isOracle : Move T N F → Bool | .base x => Keygen.isOracle T N F (.inl x) | _ => false
def isLate : Move T N F → Bool | .base x => !Keygen.isOracle T N F (.inl x) | .pass _ => true | _ => false
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop :=
  ∀ s, Law.Calls (isOracle T N F) (A s) qH ∧ Law.Calls (isLate T N F) (A s) M
/-- **The split.** A win is a win in one of T static games. -/
def Splits : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F), 1 ≤ T → T ≤ N → N ≤ 128 →
  forge T N loads D F c n A ≤ ∑ h : Seat N with h.val < T, (((rest (alone T N F c h) N N (rivals N h) 0).after layout).real
    (rules N N (rivals N h) 0 n)).chance (cell T N loads D F c n h A)
/-- A bound for forgers after the ideal key generation, by the count, the evaluator's error, the calls and the other moves. -/
abbrev Bound := ∀ T N {E : Evaluator} (F : Primitives E), Count → ℝ → After.Adversary After.ideal F T N → ℕ → ℕ → ℝ
/-- **On the lattice engine**, for n starts of each party, qH calls of oracles and streams, and M other calls of the later
game and moves that ask for a pass. -/
def OnNetwork (b : Bound) : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) ε qH M,
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N D F A qH M →
  forge T N loads D F c n A ≤ ∑ h : Seat N with h.val < T,
    let ρ := rules N N (rivals N h) 0 n; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let B := cell T N loads D F c n h A
    P.trapdoorTerms ρ B + soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + checks (qH + 6 * M) +
      price (b T N F c ε (Solo.forger T N F c h.party (soloist T N loads D F c n h A)) (qH + 6 * M) (M + 1)))
/-- The bound of Adaptive.Keys.Statement.Claim. -/
def plain : Bound := fun T N _ F c ε B qH M => After.limit F T N B After.drawn After.Ideal.table c.late ε qH M
/-- The same, with x in place of the generator's term and y in place of the chance of the key-only forger. -/
def replaced (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Bound := fun T N _ F c ε B qH M =>
  let S := After.central F T N B; let n := calls qH M
  bound n ε (After.advCollision F T N B + n / 2 ^ 256)
    (After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S)
    ((if c.late then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N c.late).run B))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, OnNetwork (replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → OnNetwork (replaced x (advStock passes pre S))
/-- The forgers after the ideal key generation keep these counts. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) qH M h, Counted T N D F A qH M →
  After.Bounded F T N (Solo.forger T N F c h.party (soloist T N loads D F c n h A)) (qH + 6 * M) (M + 1)

/-! ## With the pads of rounds 23 to 31 -/
namespace Padded
open Graupel.Keygen.Whole (Padded)
/-- The adversary makes the moves of Network, and it looks at pads. -/
abbrev Adversary := Crs (Base N) → Prog (Move T N F ⊕ Pads.Edge) (Two (Move.Ans T N D F) fun _ => Option Padded) (Forgery types)
abbrev Under := Prog (Move T N F ⊕ Pads.Edge) (Two (Move.Ans T N D F) fun _ => Padded)
/-- The calls of the layer of Pads, as moves and calls of the private oracle. It names no shares here. -/
def lifted {α : Type} (p : Pads.Under T N D F α) : Under T N D F α := p.via fun
  | .inl (.inl x) => call (Sum.inl (Move.base x)) | .inl (.inr _) => pure () | .inr z => call (Sum.inr z)
/-- The layer of Pads answers the calls of the later game and the looks at pads. The moves of the engine pass. -/
def answer : (x : Move T N F ⊕ Pads.Edge) → Pads.Cover →
    Under T N D F (Two (Move.Ans T N D F) (fun _ => Option Padded) x × Pads.Cover)
  | .inl (.base x), k => lifted T N D F (Pads.answer T N D F Pads.Cover.fell (.inl (.inl x)) k)
  | .inl x, k => (·, k) <$> call (Sum.inl x)
  | .inr z, k => lifted T N D F (Pads.answer T N D F Pads.Cover.fell (.inr z) k)
def padding (A : Adversary T N D F) : Net.Adversary T N D F := fun s =>
  aside (fun _ => unif Padded) (Prod.fst <$> (A s).serve (answer T N D F) (.start 0))
/-- The chance that A forges against the protocol with these pads. The claims above bound it, since it is a chance in Network. -/
def forge (A : Adversary T N D F) : ℝ := Net.forge T N loads D F c n (padding T N D F A)
/-- A look at a pad counts as a call of an oracle. -/
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop := ∀ s,
  Law.Calls (Sum.elim (isOracle T N F) fun _ => true) (A s) qH ∧ Law.Calls (Sum.elim (isLate T N F) fun _ => false) (A s) M
/-- The adversary of Network keeps these counts, so the claims above apply with qH + 3 M calls. -/
def Costs : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) (A : Adversary T N D F) qH M, Counted T N D F A qH M →
  Net.Counted T N D F (padding T N D F A) (qH + 3 * M) M
end Padded
end Graupel.Adaptive.Keygen.Net
