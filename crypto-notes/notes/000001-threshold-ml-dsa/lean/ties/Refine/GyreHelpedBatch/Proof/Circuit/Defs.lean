import Refine.GyreHelpedBatch.Statement.Circuit
import Refine.GyreHelpedBatch.Proof.Shows
import GyreHelped.Engine.Proof.Circuit.Rounds
import GyreHelped.Engine.Proof.Circuit.Places
/-! # The state of the circuit's program, round by round

Rounds are counted from 0, as in the crate. Each show has a name, and each name a place in the program's state. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

/-! ## A program on a tape of its own -/

/-- The fresh values from the next one on are the first `F` places of `τ`. -/
def Feeds (f : shows.Fresh) (τ : ℕ → Fq) (F : ℕ) : Prop :=
  ∃ l, Holds f.values.val l ∧ f.next.val < 2 ^ 50 ∧ ∀ u < F, l.getD (f.next.val + u) 0 = τ u
/-- As `Runs`, with the kept shows and the shows of each round listed, and with all fresh values taken at the first call. -/
def Local {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) {P α : Type} (I : shows.Program P) (F : ℕ) (Y : P → α → Prop) (τ : ℕ → Fq) :
    Circ κ Fq α → List (ℕ × ℕ) → P → Bool → ℕ → Prop
  | .ret a, l, p, first, _ => l = [] ∧ first = false ∧ ∀ f, I.ask p f ⦃ v p' f' => v.val = [] ∧ f' = f ∧ Y p' a ⦄
  | .ask _ _, [], _, _, _ => False
  | .ask x k, n :: l, p, first, i => x.length = n.2 ∧ n.2 ≠ 0 ∧ ∀ f, (first = true → Feeds f τ F) → I.ask p f ⦃ v p' f' =>
      f'.values = f.values ∧ f'.next.val = f.next.val + (if first then F else 0) ∧ keptIn v.val = n.1 ∧ Asks τ i v.val x ∧
      ∀ o (outs : Slice shows.Out), o.length = x.length → Answers pub τ i v.val o outs.val →
        I.take p' outs ⦃ p'' => Local pub I F Y τ (k o) l p'' false (i + n.1) ⦄ ⦄

/-! ## Names and places -/

/-- The opened shows. -/
inductive Opn | square (p : BitPlace) | cube (p : TritPlace) | range (c : Cand) | d (k : NK) | test (j : Fin 3) (k : NK)
abbrev Nm := Kept ⊕ Opn
/-- The numbers of candidates, bits, trits and tests. -/
def ci : Cand → ℕ | .inl i => i | .inr k => 1292 + k
def bi : BitPlace → ℕ
  | .xi i b => 23 * i + b | .r k b => 23 * (1292 + k) + b | .m i b => 65366 + 6 * i + b | .u k b => 73046 + 4 * k + b
  | .m' k => 79190 + k | .test k j => 80726 + 3 * k + j
def ti : TritPlace → ℕ | .m i j => 2 * i + (1 - j) | .m' k j => 2560 + 2 * k + (1 - j)
def gi (t : TestPlace) : ℕ := 3 * t.1 + t.2
/-- The lists that keep points. -/
inductive Fld | tritSq | testSq | testA | sum | times | xi | r | short | form | e
def Fld.size : Fld → ℕ
  | .tritSq => 5632 | .testSq => 4608 | .testA => 4608 | .sum => 5684 | .times => 5684 | .xi => 1280 | .r => 1536
  | .short => 1280 | .form => 1536 | .e => 1536
def fld (x : circuit.Attempts) : Fld → List U32
  | .tritSq => x.trit_square.val | .testSq => x.test_square.val | .testA => x.test_a.val | .sum => x.sums.val
  | .times => x.times.val | .xi => x.xi.val | .r => x.r.val | .short => x.short.val | .form => x.form.val | .e => x.e.val
def cell (x : circuit.Attempts) (c : Fld × ℕ) : U32 := (fld x c.1)[c.2]!
/-- Where a kept point goes. -/
def slot : Kept → Fld × ℕ
  | .tritSq p => (.tritSq, ti p) | .testSq t => (.testSq, gi t) | .sum c h => (.sum, 2 * ci c + h) | .testA t => (.testA, gi t)
  | .times c h => (.times, 2 * ci c + h) | .xi i => (.xi, i) | .r k => (.r, k) | .short i => (.short, i)
  | .form _ k => (.form, k) | .e k => (.e, k)
/-- The number of an opened show in its round. -/
def oi : Opn → ℕ | .square p => bi p | .cube p => ti p | .range c => ci c | .d k => k | .test _ k => k
def place' : Nm → (Fld × ℕ) ⊕ ℕ := Sum.map slot oi
def code : circuit.Dest → (Fld × ℕ) ⊕ ℕ
  | .Square i | .Cube i | .Range i | .D i | .Test i => .inr i.val
  | .TritSquare i => .inl (.tritSq, i.val) | .TestSquare i => .inl (.testSq, i.val) | .TestA i => .inl (.testA, i.val)
  | .Sum i => .inl (.sum, i.val) | .Times i => .inl (.times, i.val) | .Xi i => .inl (.xi, i.val) | .R i => .inl (.r, i.val)
  | .Short i => .inl (.short, i.val) | .Form i => .inl (.form, i.val) | .E i => .inl (.e, i.val)
/-- The round of a show. -/
def rndK : Kept → ℕ
  | .tritSq _ | .testSq _ => 0 | .sum .. | .testA _ => 1 | .times .. => 2 | .xi _ | .r _ | .short _ => 4
  | .form j _ => 6 + 2 * j | .e _ => 12
def rndO : Opn → ℕ | .square _ => 0 | .cube _ => 1 | .range _ => 3 | .d _ => 5 | .test j _ => 7 + 2 * j
/-- The opened shows of a round. -/
def nOpen : ℕ → ℕ | 0 => 85334 | 1 => 5632 | 3 => 2842 | 5 | 7 | 9 | 11 => 1536 | _ => 0
/-- A sum, which one lane takes with no show. -/
def isSum : Nm → Bool
  | .inl (.tritSq _) | .inl (.testSq _) | .inl (.testA _) | .inl (.times ..) | .inr _ => false
  | _ => true
/-- The names of a round, in the order of the crate. -/
def names : ℕ → List Nm
  | 0 => bitList.map (.inr <| .square ·) ++ tritList.map (.inl <| .tritSq ·) ++ testList.map (.inl <| .testSq ·)
  | 1 => tritList.map (.inr <| .cube ·) ++ cands.flatMap (fun c => [.inl (.sum c 0), .inl (.sum c 1)]) ++
      testList.map (.inl <| .testA ·)
  | 2 => cands.flatMap fun c => [.inl (.times c 0), .inl (.times c 1)]
  | 3 => cands.map (.inr <| .range ·)
  | 4 => (List.finRange (5 * 256)).map (.inl <| .xi ·) ++ lK.map (.inl <| .r ·) ++ (List.finRange (5 * 256)).map (.inl <| .short ·)
  | 5 => lK.map (.inr <| .d ·)
  | 6 => lK.map (.inl <| .form 0 ·) | 7 => lK.map (.inr <| .test 0 ·)
  | 8 => lK.map (.inl <| .form 1 ·) | 9 => lK.map (.inr <| .test 1 ·)
  | 10 => lK.map (.inl <| .form 2 ·) | 11 => lK.map (.inr <| .test 2 ·)
  | 12 => lK.map (.inl <| .e ·)
  | _ => []
/-- The names that are shown. -/
def shownOf (κ : ℕ) (l : List Nm) : List Nm := l.filter fun n => !(decide (κ = 1) && isSum n)
def shown (κ r : ℕ) : List Nm := shownOf κ (names r)
def keptCount (κ r : ℕ) : ℕ := (shown κ r).countP (·.isLeft)
/-- The first mask of round `r` on a group's tape. -/
def off (κ : ℕ) : ℕ → ℕ | 0 => 98416 | r + 1 => off κ r + keptCount κ r
/-- The counts of the rounds that show anything, `n` rounds from `r` on. -/
def sched (κ : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, r => if shown κ r = [] then sched κ n (r + 1) else (keptCount κ r, (shown κ r).length) :: sched κ n (r + 1)

/-! ## The model's values by name -/

section Values
variable {κ : ℕ} (t : Fq) (A : Mat) (τ : ℕ → Fq) (an : Ans κ)
abbrev step : Fin 3 → Fq → Fq → Fq → Fq := fun _ => charStep
/-- The opened lanes of a show. -/
def ans : Nm → Fin κ → Fq
  | .inl (.tritSq p) => an.o1 (.inr (.inl p)) | .inl (.testSq g) => an.o1 (.inr (.inr g)) | .inr (.square p) => an.o1 (.inl p)
  | .inr (.cube p) => an.o2 (.inl p) | .inl (.sum c h) => an.o2 (.inr (.inl (c, h))) | .inl (.testA g) => an.o2 (.inr (.inr g))
  | .inl (.times c h) => an.o3 (c, h) | .inr (.range c) => an.o4 c
  | .inl (.xi i) => an.o5 (.inl i) | .inl (.r k) => an.o5 (.inr (.inl k)) | .inl (.short i) => an.o5 (.inr (.inr i))
  | .inr (.d k) => an.o6 k
  | .inl (.form j k) => ![an.o7, an.o9, an.o11] j k | .inr (.test j k) => ![an.o8, an.o10, an.o12] j k
  | .inl (.e k) => an.o13 k
def formL (j : Fin 3) (k : NK) : Lin κ Fq := ![form0 τ an k, form1 τ an step k, form2 τ an step k] j
/-- The sum that a name stands for (zero for other names). -/
def lin : Kept → Lin κ Fq
  | .sum c h => sums τ an c h | .xi i => vals (At κ t) τ an (.inl i) | .r k => vals (At κ t) τ an (.inr (.inl k))
  | .short i => vals (At κ t) τ an (.inr (.inr i)) | .form j k => formL τ an j k | .e k => eLin τ an step k
  | _ => 0
/-- The point that a kept show leaves. -/
def held (k : Kept) : Fq :=
  if isSum (.inl k) then sumVal (At κ t) (lin t τ an k) (mask κ τ k) (ans an (.inl k)) else kept (At κ t) (mask κ τ k) (ans an (.inl k))
/-- A show before its mask. -/
def ush : Nm → Show Fq
  | .inr (.square p) => prodShow (fresh τ (.bit p)) (fresh τ (.bit p))
  | .inl (.tritSq p) => prodShow (fresh τ (.trit p)) (fresh τ (.trit p))
  | .inl (.testSq g) => prodShow (fresh τ (.test g)) (fresh τ (.test g))
  | .inr (.cube p) => prodShow (fresh τ (.trit p)) (held t τ an (.tritSq p))
  | .inl (.testA g) => prodShow (held t τ an (.testSq g))
      (2 * fresh τ (.bit (.test g.1 g.2)) + 3 * At κ t (beta an (.test g.1 g.2)))
  | .inl (.times c h) => prodShow (fresh τ (.cand c)) (held t τ an (.sum c h))
  | .inr (.range c) => prodShow (held t τ an (.times c 0)) (held t τ an (.times c 1))
  | .inr (.d k) => (dLin (At κ t) τ an A k).toShow (At κ t)
  | .inr (.test j k) => prodShow (held t τ an (.testA (k, j))) (held t τ an (.form j k))
  | .inl k => (lin t τ an k).toShow (At κ t)
/-- A show less its mask. -/
def msh : Nm → Show Fq
  | .inl k => ⟨(ush t A τ an (.inl k)).pairs, (ush t A τ an (.inl k)).lin - mask κ τ k⟩
  | .inr o => ush t A τ an (.inr o)
/-- The answers after the lanes `o` of round `r`. -/
def setA (r : ℕ) (o : List (Fin κ → Fq)) : Ans κ :=
  let g {N : Type} [DecidableEq N] (l : List N) : N → Fin κ → Fq := fun n => o.getD (l.idxOf n) 0
  match r with
  | 0 => { an with o1 := g l1 } | 1 => { an with o2 := g (l2 κ) } | 2 => { an with o3 := g l3 } | 3 => { an with o4 := g cands }
  | 4 => { an with o5 := g (l5 κ) } | 5 => { an with o6 := g lK } | 6 => { an with o7 := g (lS κ) } | 7 => { an with o8 := g lK }
  | 8 => { an with o9 := g (lS κ) } | 9 => { an with o10 := g lK } | 10 => { an with o11 := g (lS κ) }
  | 11 => { an with o12 := g lK } | 12 => { an with o13 := g (lS κ) } | _ => an
/-- Two lists of answers agree before round `r`. -/
def Agree (r : ℕ) (a b : Ans κ) : Prop := ∀ n : Nm, n.elim rndK rndO < r → ans a n = ans b n
/-- The circuit from round `r` on, `n` rounds. -/
def rest : ℕ → ℕ → Ans κ → Circ κ Fq (Out κ Fq)
  | 0, _, an => .ret (outOf (At κ t) step τ an)
  | n + 1, r, an => if shown κ r = [] then rest n (r + 1) (setA an r []) else
    .ask ((shown κ r).map (msh t A τ an)) fun o => rest n (r + 1) (setA an r o)
/-- The weight of a bit before round `r`: a test's bit changes after its test. -/
def weightAt (r : ℕ) : BitPlace → Fin κ → Fq
  | .test k j => if 7 + 2 * j.val < r then dlt' an step j (fun k => ans an (.inr (.test j k))) k else dlt an (.test k j)
  | p => dlt an p
/-- A lane is void before round `r`. -/
def voidAt (r : ℕ) (s : Fin κ) : Prop :=
  (0 < r ∧ ∃ p : BitPlace, an.o1 (.inl p) s = 0 ∨ ¬ IsSquare (an.o1 (.inl p) s)) ∨
  (1 < r ∧ ∃ p : TritPlace, an.o2 (.inl p) s = 0 ∨ ¬ ∃ y : Fq, y ^ 3 = an.o2 (.inl p) s) ∨
  (3 < r ∧ live an s = false) ∨ ∃ j k, 7 + 2 * j.val < r ∧ ans an (.inr (.test j k)) s = 0
end Values

/-! ## The invariant -/

section Inv
variable {κ : ℕ} (t : Fq) (A : Mat) (kid : Bytes) (τ : ℕ → Fq) (an : Ans κ)
def IsMat (a : mldsa.ring.Matrix) (A : Mat) : Prop := ∃ M, Mldsa.IsMatrix a M ∧ Fips204.toMat M = A
/-- What holds at every step. -/
structure Fix (κ : ℕ) (t : Fq) (A : Mat) (kid : Bytes) (x : circuit.Attempts) : Prop where
  range : 1 ≤ κ ∧ κ ≤ 128
  view : IsView κ x.view t
  lanes : x.lanes.val = κ
  mat : IsMat x.a A
  kid : bytes x.kid.val = kid
  handed : x.handed = false
  sizes : ∀ F, (fld x F).length = F.size
  lens : [x.bit.val.length, x.delta.val.length, x.delta_point.val.length, x.root.val.length, x.trit.val.length,
    x.over_s.val.length, x.over_s2.val.length, x.t.val.length, x.pick_xi.val.length, x.pick_r.val.length, x.same_xi.val.length,
    x.same_r.val.length, x.d.val.length, x.void.val.length] =
    [85334, 85334 * κ, 85334, 4608 * κ, 5632, 5632, 5632, 2842, 1280 * κ, 1536 * κ, 1280, 1536, 1536 * κ, κ]
/-- The kept point of `k` is in its place in round `r`, before the build (phase 0), after it (1) or after the take (2). -/
def Valid (κ r ph : ℕ) (k : Kept) : Prop :=
  (rndK k < r ∨ rndK k = r ∧ (ph = 2 ∨ ph = 1 ∧ κ = 1 ∧ isSum (.inl k) = true)) ∧ ((slot k).1 = .form → r ≤ rndK k + 1)
structure Drawn (x : circuit.Attempts) : Prop where
  bit : ∀ p, Is x.bit.val[bi p]! (fresh τ (.bit p))
  trit : ∀ p, Is x.trit.val[ti p]! (fresh τ (.trit p))
  coin : ∀ c, Is x.t.val[ci c]! (fresh τ (.cand c))
structure Rooted (r : ℕ) (x : circuit.Attempts) : Prop where
  delta : ∀ p (s : Fin κ), Is x.delta.val[bi p * κ + s]! (weightAt an r p s)
  point : ∀ p, Is x.delta_point.val[bi p]! (At κ t (weightAt an r p))
  root : ∀ (g : TestPlace) (s : Fin κ), Is x.root.val[gi g * κ + s]! (beta an (.test g.1 g.2) s)
structure Cubed (x : circuit.Attempts) : Prop where
  one : ∀ p, Is x.over_s.val[ti p]! (At κ t (sqrtMinus3 • sroot an p)⁻¹)
  two : ∀ p, Is x.over_s2.val[ti p]! (At κ t (sqrtMinus3 • sroot an p ^ 2)⁻¹)
structure Picked (x : circuit.Attempts) : Prop where
  xi : ∀ (c : Fin (5 * 256)) (s : Fin κ), x.pick_xi.val[c * κ + s]!.val = ci (.inl (pickX an s c))
  r : ∀ (c : NK) (s : Fin κ), x.pick_r.val[c * κ + s]!.val = ci (.inr (pickR an s c))
  sameX : ∀ c : Fin (5 * 256), x.same_xi.val[c.val]! = true → ∀ s s', pickX an s c = pickX an s' c
  sameR : ∀ c : NK, x.same_r.val[c.val]! = true → ∀ s s', pickR an s c = pickR an s' c
/-- The state in round `r` and phase `ph`. -/
structure Inv (r ph : ℕ) (x : circuit.Attempts) : Prop where
  fix : Fix κ t A kid x
  round : x.round.val = r
  drawn : 0 < r ∨ 0 < ph → Drawn τ x
  rooted : 0 < r → Rooted t an r x
  cubed : 1 < r → Cubed t an x
  picked : 3 < r → Picked an x
  d : 5 < r → ∀ (k : NK) (s : Fin κ), Is x.d.val[k * κ + s]! (an.o6 k s)
  void : ∀ s : Fin κ, x.void.val[s.val]! = true ↔ voidAt an r s
  kept : ∀ k, Valid κ r ph k → Is (cell x (slot k)) (held t τ an k)
  room : 0 < ph → nOpen r ≠ 0 → x.opened.val.length = nOpen r * κ
  opened : ph = 2 → ∀ o, rndO o = r → ∀ s : Fin κ, Is x.opened.val[oi o * κ + s]! (ans an (.inr o) s)
/-- The shows `v` and their places `ds` are those of the names `l`. -/
structure Built (v : List shows.Show) (ds : List circuit.Dest) (l : List Nm) : Prop where
  shows : List.Forall₂ (fun s n => IsShow s (ush t A τ an n) ∧ Small (ush t A τ an n).pairs ∧ (s.kind = .Keep ↔ n.isLeft = true)) v l
  dests : ds.map code = l.map place'
/-- What comes back for the names `l`. -/
def Back (l : List Nm) (outs : List shows.Out) : Prop := List.Forall₂ (fun n out => match n with
  | .inl k => ∃ p, out = .Kept p ∧ Is p (kept (At κ t) (mask κ τ k) (ans an n))
  | .inr _ => ∃ w p, out = .Opened w p ∧ Holds w.val (ofFn (ans an n))) l outs
/-- The state without the lists that keep points and without the places of the round. -/
def core (x : circuit.Attempts) : circuit.Attempts :=
  let e := alloc.vec.Vec.new U32
  { x with dests := alloc.vec.Vec.new _, trit_square := e, test_square := e, test_a := e, sums := e, times := e, xi := e, r := e,
           short := e, form := e, e := e }
/-- A build from `x₀` has made the shows of the names `l`, and at one lane stored the sums among them. -/
structure Acc (x₀ x : circuit.Attempts) (v : List shows.Show) (l : List Nm) : Prop where
  same : core x = core x₀
  sizes : ∀ F, (fld x F).length = (fld x₀ F).length
  built : Built t A τ an v x.dests.val (shownOf κ l)
  stored : κ = 1 → ∀ k, .inl k ∈ l → isSum (.inl k) = true → Is (cell x (slot k)) (ush t A τ an (.inl k)).value
  frame : ∀ c, (¬ ∃ k, κ = 1 ∧ .inl k ∈ l ∧ isSum (.inl k) = true ∧ slot k = c) → cell x c = cell x₀ c
/-- The show `s` holds the sum `L`, with at most `n` pairs. -/
def IsLin (s : shows.Show) (L : Lin κ Fq) (n : ℕ) : Prop := IsShow s (L.toShow (At κ t)) ∧ L.terms.length ≤ n
/-- The build of round `r`. -/
def Builds (κ r : ℕ) : Prop := ∀ t A kid τ (an : Ans κ) x f, Inv t A kid τ an r 0 x → x.dests.val = [] →
  (r = 0 → Feeds f τ 98416) → circuit.Attempts.build x f ⦃ v x' f' => Inv t A kid τ an r 1 x' ∧
    Built t A τ an v.val x'.dests.val (shown κ r) ∧ f'.values = f.values ∧ f'.next.val = f.next.val + if r = 0 then 98416 else 0 ⦄
/-- The work after round `r`. -/
def Settles (κ r : ℕ) : Prop := ∀ t A kid τ (an : Ans κ) x, Inv t A kid τ an r 2 x →
  circuit.Attempts.settle x ⦃ x' => Inv t A kid τ an (r + 1) 0 x' ⦄
end Inv
end Refine.GyreHelpedBatch.Attempt
