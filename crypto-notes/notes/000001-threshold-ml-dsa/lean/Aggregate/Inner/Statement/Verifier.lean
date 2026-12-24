import Aggregate.Inner.Statement.RingCheckEnd
import Aggregate.Inner.Statement.VerifierBase
/-! # The inner proof with the module digest: the whole verifier

This module states the arithmetic-table check of the inner proof for a count of 2^c spare slots. It defines the true
rows, the error bounds of its rounds, step R7 and the whole machine of section 6 of specs/aggregate-inner-proof.md.
It then fills the remaining parts of the inner verifier for the module form of the digest, with 64 spare slots. It
closes with the soundness and control statements for that verifier. -/
open Aggregate.Iop.Fields Aggregate.Iop.Inner

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt
open Aggregate.Iop.Inner.Trees
open scoped Classical

namespace Aggregate.Iop.Mod

namespace Mach
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] (c : ℕ) (M : Rm K)

/-- `slotOf` gives the slot that holds the set offset `x`: 2^c plus the number of set offsets of the bitmap below `x`.
`Count` says that the count `M.s` equals 2^c plus the bitmap's weight and is at most 2^n. -/
def slotOf (x : ℕ) : ℕ := 2 ^ c + #{y ∈ M.bm | y < x}
@[inherit_doc slotOf]
def Count : Prop := M.s = 2 ^ c + #M.bm ∧ M.s ≤ 2 ^ M.n

/-- The arithmetic table `b` has true rows for items `t`. In each half `π`, every row below 2^lr is true, and the rows of
the `CK` block have `tau` zero. The CLEAR region holds the clear items, and EH entry `x` copies the TAU entry at row
`we + 4 * slotOf c M x` if `x` is set in the bitmap, and is zero otherwise. -/
def Rows (t : Items K) (a b : Tab K) : Prop :=
  ∀ π, (∀ ρ < 2 ^ M.lr, M.RowTrue a b π ρ) ∧
    (∀ ρ, Rm.In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0) ∧
    (∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j) ∧
    ∀ x < 2 ^ M.n, ∀ w < 5,
      M.c3 b π 2 x w = if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * slotOf c M x) w else 0

/-- The numeric conditions under which each round of the arithmetic-table check errs with chance at most `κ` over a field
of size `Q`. The width `W` meets three lower bounds, and R0's error (W + 2^23 + 2 * 2^n + (2^c + 22) + 2^(lclear + 1)
+ 2^(lr + 1)) / Q, times the pass rate of its nonce, is at most `κ`. Also 2^22 / Q is at most `κ`, and lck + 12 is at
most 127. -/
def Lines (Q W : ℕ) (κ : ℚ) : Prop :=
  2 ^ 56 ≤ W ∧ 4 * 2 ^ M.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) ≤ W ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ M.KB - 1) + 4 * 2 ^ M.n * (2 ^ 23 - 1) * 2 ^ 13 ≤ W ∧
    ((W + 2 ^ 23 + 2 * 2 ^ M.n + (2 ^ c + 22) + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) : ℕ) : ℚ) / Q *
      pass M.grind ≤ κ ∧
    (2 ^ 22 : ℚ) / Q ≤ κ ∧ M.lck + 12 ≤ 127

variable [Field E] [Fintype E] [Algebra K E]

/-- Step R7 of section 6 of specs/aggregate-inner-proof.md, with `p_0 = χ^(2^c)`. It checks the bits of `s` and the
bitmap's product, runs `n` rounds of degree 2, and requires `cL B + cR D` to equal the claim. The added term of `cR`
removes the slots below 2^c, and the step returns the two claims on the EH and TAU regions. -/
noncomputable def r7 (χ χ' η' : E) : Prot (Claim E × Claim E) :=
  let b : ℕ → E := fun x => if x ∈ M.bm then 1 else 0
  let s : ℕ → E := bitsOf M.s
  let p : ℕ → E := fun x => χ ^ 2 ^ c * ∏ y ∈ range x, (1 + b y * (χ + 1))
  check ((∀ i < M.n, s M.n * s i = 0) ∧
    p (2 ^ M.n) = ∏ i ∈ range (M.n + 1), (1 + s i * (χ ^ 2 ^ i + 1))) <|
  (machRounds (polyRound 2) (List.range M.n) 0).bind fun r =>
  send (E × E) fun v =>
  let pt := r.2
  let cL := (χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * (p x + p (x + 1)) +
    χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * χ' ^ x * (1 + b x)
  let cR := ∑ x ∈ range M.s, eqv M.n pt x * χ ^ x +
    (∏ i ∈ range c, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico c M.n, (1 + pt i)
  let ww : ℕ → E := fun w => if w < 5 then η' ^ w else 0
  let e₁ : ℕ → E := fun k => if k < M.n then pt k else 0
  let e₂ : ℕ → E := fun k => if k < 2 then 0 else if k < M.n + 2 then pt (k - 2)
    else bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))
  check (cL * v.1 + cR * v.2 = r.1) <|
  ret (M.onC3 (M.region 2 e₁ ww) M.k64 (η' ^ 5) e₁ v.1,
    M.onC3 (M.region 0 e₂ ww) M.k64 (η' ^ 5) e₂ v.2)

/-- The arithmetic-table check R0 to R8 of section 6 of specs/aggregate-inner-proof.md, with the link `xlink` and this
R7. After the nonce it draws 14 challenges and requires the first nine (eta_0 to eta_8) to be nonzero and the tenth
(chi) to differ from 1. It returns link 0, the link's claim on O2, the six claims on O3, and the claims on the wirings
gamma, beta and alpha and on the table omega. -/
noncomputable def machine (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (t : Items K) :
    Prot (Machine E) :=
  ground M.grind (Fin 14 → E) fun dr =>
  let ch := point dr
  check ((∀ i < 9, ch i ≠ 0) ∧ ch 9 ≠ 1) <|
  (M.r1 (ch 0) (ch 13)).bind fun b =>
  (xlink (fun k => if k < 11 then b.pt k else b.pt M.lr) b.ll b.nl).bind fun lo =>
  (M.r2 b.pt b.lt).bind fun g =>
  (M.r3 g.1 g.2.1).bind fun x =>
  (M.r45 b lo x).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun y =>
  (r7 c M (ch 9) (ch 10) (ch 11)).bind fun r =>
  ret ⟨lo.link0, lo.onC2, ![y.1, y.2, f.1, M.r8 t (ch 12), r.1, r.2],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc x.pa, x.lp, x.va⟩, lo.omega]⟩

/-- The parts `P` use machine `M` with 2^c spare slots. They agree with `M` on their sizes and wiring, run `machine c M
xlink`, take `Rows c M` as their true rows, and their count holds exactly when `Count c M` does. -/
def Fits (P : Parts K E) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.β = M.β ∧ P.n = M.n ∧ P.lr0 = M.lr0 ∧ P.g₁.logMsg = M.hc + 1 ∧ P.g₁.kappa = M.kappa ∧
    M.Wired P.data ∧ P.machine = machine c M xlink ∧ P.Rows = Rows c M ∧ (P.Count ↔ Count c M)

end Mach

section Program
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (s : Shape) (c : ℕ) (M : Rm K)

/-- The premise that the arithmetic table computes the four checks of section 5 of specs/aggregate-inner-proof.md, for
all items `t`, tables `b` and halves `π` with `M.Runs t b π`. The rows from `M.we` hold e[j][h], the rows from `M.wk`
hold eq(xk, key), and check 2 holds outright. Check 1 holds for `T` if the link rows of segments 0 to 18 hold LS for
`T`, check 3 holds if the EH entries hold eh, and check 4 holds for `f` if the link rows of segments 19 to 27 hold LK
for `f`. -/
def Means (l : InnerStmt) (nq : ℕ) : Prop :=
  ∀ t b π, M.Runs t b π →
    let V := valsA M.β M.n π t
    let B := valsB M.β M.n nq π t
    (∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) ∧
    (∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) ∧
    (∀ T, (∀ m < 19, ∀ u < 64, M.value b π (u + 64 * m) = V.ls M.n T m u) →
      Check1 s V M.n M.s (onF π) (inv32 π) T) ∧
    Check2 s B V M.n nq ∧
    ((∀ key < 2 ^ M.n, M.ehatValue b π key = ehat s V M.n l key) → Check3 s B V M.n l) ∧
    ∀ f, (∀ v < 9, ∀ u < 64, M.value b π (u + 64 * (19 + v)) = B.lk M.n f u v) →
      B.Check4 M.n (AdjoinRoot.root _) f

/-- The prover's side, used only for completeness. Wherever a table `x` of `O2` columns meets the four checks, some table
`b` of the `O2` and `O3` columns extends `x` and has true rows. -/
def Solves (l : InnerStmt) (nq : ℕ) (g : Inner.Group) : Prop :=
  ∀ t a x, On g M.ids₂ x → Checks s M.β l M.n M.lr0 M.hc nq M.s t a x →
    ∃ b, On g (M.ids₂ ∪ M.ids₃) b ∧ only M.ids₂ b = x ∧ Mach.Rows c M t a b

/-- The length in words of clear item `i`, counted after the n + 1 bits of the absorbed count. An item with 5 n + 278 ≤ i < 5 n + 278 + t is an opened row of the key table,
and it takes half 0's 148 + cols + np values at two a word. Every other item has the length `Inner.itemLen n t i` of
the inner proof with the ring digest. -/
def itemLen (n t i : ℕ) : ℕ :=
  if 5 * n + 278 ≤ i ∧ i < 5 * n + 278 + t then (148 + s.cols + np n) / 2 else Inner.itemLen n t i

end Program

open Aggregate.Iop.Fields (K E4)

/-- One size class and one statement of the inner proof with the digest. `pins` holds the parameters of the size class,
and `M` is the arithmetic-table machine. `ids₁` holds the sent columns of `O1`, `l` is the statement, and `msg` gives
the words of each row of the message table. -/
structure Statement where
  pins : Pins
  M : Rm K
  ids₁ : Finset ℕ
  l : InnerStmt
  msg : ℕ → ℕ → BitVec 64

namespace Statement
variable (S : Statement)

/-- This is the matching size class and statement of the inner proof with the ring digest. It keeps the parameters, the
machine, the columns, the key table, the bitmap and the messages, and it sets the digest to zero. The parts that do
not read the digest come from it. -/
def old : Inner.Statement := ⟨S.pins, S.M, S.ids₁, ⟨S.l.R, S.l.bm, S.l.msg, 0⟩, S.msg⟩

/-- The absorbed count `s` equals 64 plus the bitmap's weight and does not exceed the number of slots. -/
def Counted : Prop := Count pinned S.l S.pins.n S.M.s

/-- The parts of the inner verifier for this statement. They take the front with an 18-bit nonce before `wr`, the machine
with 2^6 spare slots, link 1, the count `Counted` and the true rows `Mach.Rows 6`. The conditions on slots, the middle
and the checks are those of the statement with the digest, and all other parts come from `old`. -/
noncomputable def parts : Parts K E4 :=
  { S.old.parts with
    frontA := frontA (pinsOf S.pins 18)
    frontB := frontB pinned Fields.β (pinsOf S.pins 18) S.l
    machine := Mach.machine 6 S.M (XLink.xlink S.pins.n S.pins.g₁)
    link1 := link1 pinned Fields.β 6 S.l
    Count := S.Counted
    Good := fun a => On S.pins.g₀ S.ids₁ a →
      Good pinned S.l (S.old.slotsOf a) ∧ Clear pinned S.l (S.old.slotsOf a)
    Ring := fun a => Ring pinned S.l (S.old.slotsOf a) ∧ DigestRows pinned S.l (S.old.slotsOf a)
    Tie := fun a => Clear pinned S.l (S.old.slotsOf a)
    Middle := Middle pinned Fields.β S.l S.pins.n S.pins.lr0 S.M.s
    Checks := Checks pinned Fields.β S.l S.pins.n S.pins.lr0 S.M.hc S.pins.t S.M.s
    Rows := Mach.Rows 6 S.M }

/-- The size class is one of the three, and the machine passes its tests and matches the class. The machine meets its
bounds at 2^-218, and the clear items have the right count and lengths. The machine's bitmap is the statement's, and
`ids₁` lies among the columns of group 0. -/
def Fits : Prop :=
  S.pins ∈ [pins8, pins10, pins12] ∧ S.M.Ok ∧ S.M.β = Fields.β ∧ S.M.n = S.pins.n ∧
    S.M.lr0 = S.pins.lr0 ∧ S.M.hc + 1 = S.pins.g₁.logMsg ∧ S.M.kappa = S.pins.g₁.kappa ∧
    S.M.grind = S.pins.gR0 ∧ Mach.Lines 6 S.M (2 ^ 256) S.pins.width (1 / 2 ^ 218) ∧
    S.M.nItems = nItems S.pins.n S.pins.t ∧ S.M.len = itemLen pinned S.pins.n S.pins.t ∧
    S.M.bm = S.l.bm ∧ S.ids₁ ⊆ range (2 ^ S.pins.g₀.kappa)

/-- For each set offset, the row of the message table at its slot holds the 27 words of that offset's message. -/
def Messages : Prop :=
  ∀ i ∈ S.l.bm, ∀ k < 27, S.msg (S.l.slot pinned i) k = Circ.Slot.sw (S.l.msg i) k

end Statement

/-- Soundness of the arithmetic-table check. Suppose the machine passes its tests, fits the parts and meets its bounds at
`κ`, and the link is sound at `κ`. Then each round keeps false rows false, and a false count is refused, with error at
most `κ` per round. -/
def MachineStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (c : ℕ) (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (W : ℕ) (κ : ℚ),
    M.Ok → Mach.Fits c M P xlink → Mach.Lines c M (Fintype.card E) W κ → P.XLinkOk κ xlink →
    P.MachineOk κ ∧ P.CountOk κ

/-- The control for the arithmetic-table check. Suppose the machine passes its tests and fits the parts `P`, the count is
true, and the table `b` lies on the columns of O2 and O3 and has true rows. Suppose also that the link meets its own
control at `δ`, where 0 ≤ δ and `δ` is below the pass rate of R0's nonce times 1 - 10 / |E|. Then some prover passes
each round of the machine with chance above `δ` and leaves true claims. -/
def MachineLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (c : ℕ) (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (δ : ℚ)
    (t : Items K) (a b : Tab K),
    M.Ok → Mach.Fits c M P xlink → P.XLinkLive δ xlink → 0 ≤ δ →
    δ < pass M.grind * (1 - 10 / Fintype.card E) → Mach.Count c M →
    On P.g₁ (P.ids₂ ∪ P.ids₃) b → Mach.Rows c M t a b →
    ¬ Doomed (ENNReal.ofReal δ) (fun m => P.MachineTrue m a b) (P.machine t)

/-- The equation 2^6 + 22 = 86 holds. In each of the three size classes, any machine with the class's sizes, its nonce and
`lck = 2` meets its bounds with 2^6 spare slots at error 2^-218. The field has size 2^256, and the width is the
class's width. -/
def MachineLinesStmt : Prop :=
  2 ^ 6 + 22 = 86 ∧ ∀ P ∈ [pins8, pins10, pins12], ∀ M : Rm K, M.n = P.n → M.KB = P.kb →
    M.grind = P.gR0 → M.lr = P.lr → M.lclear = P.lclear → M.lck = 2 →
    Mach.Lines 6 M (2 ^ 256) P.width (1 / 2 ^ 218)

/-- True rows give the four checks of section 5 of specs/aggregate-inner-proof.md. The hypotheses are 2^c spare slots, a
machine that passes its tests, `6 ≤ n ≤ hc ≤ n + 4`, the statement's bitmap, a true count, and the premise `Means`.
Under them, the `O2` columns of the table meet the checks. -/
def StepStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (s : Shape) (c : ℕ) (M : Rm K) (l : InnerStmt) (nq : ℕ)
    (t : Items K) (a b : Tab K), s.s0 = 2 ^ c →
    M.Ok → 6 ≤ M.n → M.n ≤ M.hc → M.hc ≤ M.n + 4 → M.bm = l.bm → Mach.Count c M → Means s M l nq →
    Mach.Rows c M t a b → Checks s M.β l M.n M.lr0 M.hc nq M.s t a (only M.ids₂ b)

/-- Soundness of the inner verifier with the digest. The statement fits its class, and where the count is true the
arithmetic table computes the checks and the messages are correct. Suppose also that no table in the list of `O1`'s
commitment meets the conditions on slots with true digest words. Then each round leaves a doomed state with chance at
most 2^-218, and a doomed end refuses or leaves a false claim. -/
def BaseStmt : Prop :=
  ∀ (S : Statement) (f₁ : Tab K), S.Fits →
    (S.Counted → Means pinned S.M S.l S.pins.t ∧ S.Messages) →
    (∀ a ∈ S.old.list f₁,
      ¬ (Good pinned S.l (S.old.slotsOf a) ∧ Clear pinned S.l (S.old.slotsOf a))) →
    Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.old.data)
      (S.parts.tree f₁)

/-- This is the control, at a chance far above 2^-218. Suppose the statement fits its size class, the count is true, and
`Solves` lets the prover complete the arithmetic table. Suppose the nonzero table `a` lies on the columns `S.ids₁`,
and `f₁` is its committed word in the sense of `Commits`. Suppose also that `a` meets the slot circuit in all slots,
the ring and digest rows, the digest words, and the condition `Filled` at the count `S.M.s`. Then `a` lies in the list
of candidate witnesses of `f₁`, and some prover passes each round with chance above 2^-24 and leaves true claims. -/
def BaseLiveStmt : Prop :=
  ∀ (S : Statement) (a f₁ : Tab K), S.Fits → S.Counted → Solves pinned 6 S.M S.l S.pins.t S.pins.g₁ →
    On S.pins.g₀ S.ids₁ a → a ≠ 0 → Commits cm S.pins.g₀ S.ids₁ a f₁ →
    S.parts.Circuit a → S.parts.Ring a → S.parts.Tie a →
    Filled pinned S.pins.n S.M.s (S.old.slotsOf a) → a ∈ S.old.list f₁ ∧ ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ))
      (fun out => ∀ x ∈ out, x.Holds S.old.data) (S.parts.tree f₁)

/-- Every accepting end of the inner verifier leaves exactly five claims, of the types 0 to 4 in that order. -/
def BaseTypesStmt : Prop :=
  ∀ (S : Statement) (f₁ : Tab K),
    Doomed 0 (fun out => out.map Leaving.ty ≠ [0, 1, 2, 3, 4]) (S.parts.tree f₁)

end Aggregate.Iop.Mod
