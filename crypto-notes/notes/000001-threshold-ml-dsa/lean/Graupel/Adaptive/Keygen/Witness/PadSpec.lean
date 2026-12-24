import Graupel.Adaptive.Keygen.Statement.Back
import Graupel.Adaptive.Keygen.Statement.Costs
import Graupel.Adaptive.Keygen.Witness.Spec
/-! # The game with pads can end well and can be won, and the pads can carry an offset

The coordinator of Spec now sums padded messages. For each fallen party it reads the pads that the fall shows, and it adds them to
the messages and to the check share that it plays. No test on loading is run, and the schedule of falls is fixed ahead.

An idle adversary meets the premise of Keygen.Reads, and those of Back.WayBack with small terms. For part (b), three claims read single states: a fall
changes no party's padded value, the values of round 23 add up to the offset, and the offset gives the vector t of the challenge.

DummySpec plays runs on dummy secrets. No claim shows that the stored key signs. The
two controls show false sums, and no forgery. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Keygen.Whole (Names Made Draw View Reply Padded Public TrueShares honest lead pairOf)
open Graupel.Keygen.Whole.Control (rate)
variable (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) {α : Type}

/-! ## The coordinator -/
abbrev Actor := Prog (Pads.Call T N F) (Pads.Call.Ans T N D F)
def up (p : Player T N D F α) : Actor T N D F α := p.via fun x => call (Sum.inl x)
def look (z : Pads.Edge) : Actor T N D F (Option Padded) := call (Sum.inr z)
/-- The sum of the signed pads of the fallen party j. -/
def shown (j : Party) (ι : ℕ) (v : View) : Actor T N D F Padded := (∑ i, · i) <$> each 128 fun i =>
  if i.val < N ∧ i ≠ j then (fun u => if j < i then u.getD 0 else -u.getD 0) <$> look T N D F ((min j i, max j i), ι, v) else pure 0
variable (when : Party → ℕ)
/-- The falls of round ι, the pads u of all fallen parties, the replies, and the messages of the next round. -/
def turn (ι : ℕ) (b : Board D E) (r : Board D E → (Party → Padded) → Party → Reply) : Actor T N D F (Board D E) := do
  let y ← up T N D F (fall T N D F when ι b)
  let u ← each 128 fun j => if (y.seen j).isSome then shown T N D F j ι b.view else pure 0
  let y := { y with said := fun j => { y.said j with padded := (y.said j).padded + if (b.seen j).isSome then u j else 0 } }
  let m ← each 128 fun i => up T N D F (ask T N D F (.reply i (r y u i) (y.standing N) 0))
  let v ← up T N D F (asks T N D F ((y.view.take ι (r y u 0)).getD (pure y.view)))
  pure ⟨v, fun i => (y.seen i).elim ((m i).getD ⟨0, 0, 0, 0, 0⟩) fun x => played T N x.1 (y.gathered T N i x.1) i (ι + 1) v, y.seen⟩
def relay : Actor T N D F (Board D E) := do
  let go := turn T N D F when
  let b ← up T N D F (fall T N D F when 21 ⟨.start, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ => none⟩)
  let _ ← call (Sum.inl (Sum.inr 0))
  let b ← go 22 b fun _ _ _ => .begin
  let b ← go 23 b fun b _ i => .opened b.total.1 b.total.2.1 fun j => (b.seen j).elim 0 (·.1.gets i)
  let b ← go 24 (b.noted T N) fun b _ i => .sums (∑ j, (b.said j).rows.1) (∑ j, (b.said j).rows.2)
    (∑ j with j.val < T, (b.seen j).elim 0 fun x => dealing T N x.1 j i - x.1.deals i)
  let b ← go 25 b fun b _ _ => .coin b.total.2.1
  let b ← go 26 b fun b _ _ => .lengths (∑ j, (b.said j).shown) (fun r => b.total.2.2.1 (.second r)) fun r => b.total.2.2.1 (.third r)
  let b ← go 27 b fun b _ _ => .coin b.total.2.1
  let b ← go 28 b fun b _ _ => .digits fun d => b.total.2.2.1 (.digit d)
  let b ← go 29 b fun b _ _ => .lists b.total.2.1 fun j => (b.said j).list
  let b ← go 30 b fun b u _ => .commits fun j => (b.seen j).elim 0 fun x => b.view.check x.1.held + (u j).2.2.2
  let b ← go 31 b fun _ _ _ => .store 0 0
  up T N D F (fall T N D F when 32 b)
/-- The run, and then a signature under a vector that a search with unbounded time finds. -/
def signer (msg : Bytes) : Pads.Adversary T N D F := fun _ => do
  let b ← relay T N D F when; let pk := b.view.table.pk
  up T N D F ((⟨⟨pk, committee T N⟩, msg, ·⟩) <$>
    asks T N D F (Keygen.Whole.onOracle (Reuse.signZero pk msg (epsilon (Graupel.Control.Opens pk)))))
/-- The program p under the layer of pads, as in Pads.padding. -/
def padded (p : Actor T N D F α) : Player T N D F α :=
  aside (fun _ => unif Padded) (Prod.fst <$> p.serve (Pads.answer T N D F Pads.Cover.fell) (.start 0))

/-! ## Runs with pads -/
/-- With fewer than T falls, all other parties store the true t and true shares. -/
def Ends : Prop := Each fun T N D _ F when => #(falling N when) < T → rate T N ∅ (·.bit = 1) ≤
  trial T N D F (own T N) (model F T N) (padded T N D F (relay T N D F when)) fun κ b (_, s, g, _) => pure (fallen T N F g = falling N when ∧
    (∀ i : Party, i.val < N → (s.round i = 32 ↔ i ∉ falling N when ∨ when i = 32)) ∧ g.log.pub.t = image g.log.pub.A κ.s ∧
    TrueShares T κ {i | i.val < N} fun i => if s.round i = 32 then (g.state i).1.secrets.share else b.share T N i)
/-- The forger with unbounded time then wins at each count. -/
def Won : Prop := Each fun T N D _ F when => #(falling N when) < T → ∀ c msg, let A := signer T N D F when msg
  Pads.Counted T N D F A 163850 2817 ∧ rate T N ∅ (·.bit = 1) ≤ Pads.forge T N (fun _ => True) D F c A
/-- A pad is refused while both of its pair are honest, and it shows after a fall. -/
def Hidden : Prop := Each fun T N D _ F _ => ∀ (i j : Party) ι v, 2 ≤ T → i.val < N →
  trial T N D F (own T N) (model F T N) (padded T N D F do
    let a ← look T N D F ((i, j), ι, v); let _ ← up T N D F (ask T N D F (.fall i)); let b ← look T N D F ((i, j), ι, v)
    pure (a = none ∧ b.isSome)) (fun _ r _ => pure r) = 1

/-! ## Sums of pads -/
/-- The value that party i adds in round ι on the view v, for the table U of pads and the sign σ of the greater party of a pair. -/
def value (σ : ℤ) (U : Pads.Edge → Padded) (k : Pads.Cover) (ι : ℕ) (v : View) (i : Party) : Padded :=
  ∑ j with j.val < N ∧ j ≠ i, (if i < j then 1 else σ) • (U ((min i j, max i j), ι, v) + if ι = 23 then k.moved (min i j, max i j) else 0) +
    if ι = 23 then k.adds k.fallen i else 0
/-- The pads are read from the table U. -/
def table (U : Pads.Edge → Padded) : (x : (Call T N F ⊕ Names) ⊕ Pads.Edge) →
    Player T N D F (Two (Tamper.Named (Call.Ans T N D F) Names) (fun _ => Padded) x)
  | .inl x => call x | .inr z => pure (U z)
/-- The value is what the layer adds to a padded message. -/
def Reads : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) U k i ι v m, ι ≠ 24 → ι ≠ 30 → ι ≠ 31 →
  ((fun u => (Pads.covered k i ι u m).padded) <$> Pads.total T N D F k i ι v).via (table T N D F U) =
    pure (m.padded + value N (-1) U k ι v i)
/-- In the protocol the pads cancel. With the sign dropped, a change of one pad moves the sum by twice this change. -/
def Cancels : Prop := ∀ N U ι v, ∑ i : Party with i.val < N, value N (-1) U (.start 0) ι v i = 0
def Unsigned : Prop := ∀ N U ι v y, 2 ≤ N → let e : Pads.Edge := ((0, 1), ι, v)
  ∑ i : Party with i.val < N, value N 1 (update U e (U e + y)) (.start 0) ι v i =
    ∑ i : Party with i.val < N, value N 1 U (.start 0) ι v i + 2 • y
/-- The state after the falls of the list L, under the rule fell. -/
def after (fell : Party → Pads.Cover → Pads.Cover) (o : Padded) (L : List Party) : Pads.Cover :=
  L.foldl (fun k i => fell i k) (.start (Back.carrier N o))
/-- While one party stays honest, the values of round 23 add up to the offset, a fallen party adds its pads alone, and a further
fall changes the value of no party. -/
def Carries : Prop := ∀ N o U v (L : List Party) (i : Party), N ≤ 128 → i.val < N → i ∉ L → (honest N (insert i L.toFinset)).Nonempty →
  let k := after N (Back.carry N o) o L; let k' := Back.carry N o i k
  ∑ j : Party with j.val < N, value N (-1) U k 23 v j = o ∧ (∀ j ∈ k'.fallen, k'.adds k'.fallen j = 0) ∧
    ∀ j : Party, j.val < N → value N (-1) U k' 23 v j = value N (-1) U k 23 v j
/-- If the pads do not take the offset, the fall of the first carrier shows pads that miss it. -/
def Uncarried : Prop := ∀ N o U v, 2 ≤ N → N ≤ 128 → let k := Pads.Cover.start (Back.carrier N o)
  value N (-1) U k 23 v 0 = value N (-1) U (k.fell 0) 23 v 0 + o
/-- The sums of round 23 hold the secrets plus δ less the masks. If they are read as these integers, true sums in round 24 give t. -/
def Targets : Prop := ∀ T (P : Public) (d : Keygen.Whole.Drawn) (f : Party → Draw) t (v : View),
  let δ := Back.moved P.A t d.made.s; let x := d.made.value + δ - ∑ j with j.val < T, (f j).mask
  (∀ p, (d.whole.1 + (Back.offset P δ).1) (.secret p) - ∑ j with j.val < T, ((f j).own (.secret p) : ℤ) = x p) ∧
  (v.table.A = P.A → v.opened = x → ∀ y z, ∃ v' : View, v.take 24 (.sums y (∑ j with j.val < T, ((f j).rows v.table).2) z) =
    some (pure v') ∧ v'.table.t = t)

/-! ## An idle adversary -/
/-- It meets the premise of Keygen.Reads, and those of Back.WayBack with the terms 0, 0 and 2 ^ (-196). -/
def Idle : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) (c : Count) (f : Forgery types) h,
  (let B := forger T N loads D F c h fun _ => pure f; let S := After.central F T N B
    After.advCollision F T N B = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) ∧
  let B := Back.forger T N loads D F c h fun _ => pure f; let S := After.central F T N B
  After.advCollision F T N B = 0 ∧
    After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S = 0 ∧
    advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
      (Back.longRate + 2 ^ (-20 : ℝ)) * Back.core c (Back.toLong c.late S) ≤ 2 ^ (-196 : ℝ)
def Witnesses : Prop := Ends ∧ Won ∧ Hidden ∧ Reads ∧ Cancels ∧ Carries ∧ Targets ∧ Idle
def Controls : Prop := Unsigned ∧ Uncarried
end Graupel.Adaptive.Keygen.Control.Padding
