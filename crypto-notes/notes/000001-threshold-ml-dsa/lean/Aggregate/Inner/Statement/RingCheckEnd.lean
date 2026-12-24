import Aggregate.Inner.Statement.RingCheck
/-! # The ring check after phi for the module digest

This module states the values of a row of the key table and the words that hold them, as in section 3 of specs/aggregate-inner-proof.md, where a key's rows from
37 on hold its matrix. It defines y_q, X_q and checks 2 and 3 of
section 5, joins the four checks over both halves, and gives the items and the protocol from the queries to the key
table to the end of the ring check. It states that, when `Middle` fails after the challenge phi, one of the four
checks fails but for the error bound at each draw. It also states a control: when `Middle` holds, a prover passes the
four checks but for the tests of nonces. -/
open Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt
open scoped Classical

namespace Aggregate.Iop.Mod

variable (s : Shape)

/-- The count of columns (x, h) for the rows x of a key's matrix, four columns a row, which is 4 ((k + w) w). It is 144 at
the pinned shape. -/
def Shape.cols : ℕ := 4 * ((s.k + s.w) * s.w)

/-- Value `i` of half `π` in a row of the key table built from `l`, evaluated at the point `z`. The first `s.cols` values
are the columns (37 + i / 4, i mod 4), then the `np n` power columns `z ^ powExp n`, then the columns (x, h) for x <
37, with h innermost throughout. -/
def leafVal (l : InnerStmt) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (i : ℕ) : ZMod (prime π) :=
  let col := keyCol ⟨l.R, l.bm, l.msg, 0⟩ n π z
  if i < s.cols then col (37 + i / 4) (i % 4)
  else if i < s.cols + np n then z ^ powExp n (i - s.cols)
  else col ((i - s.cols - np n) / 4) ((i - s.cols - np n) % 4)

/-- The place of column (x, h) among a half's values in a row of the key table. It is 4 (x - 37) + h for x of at least 37,
and `s.cols + np n + 4 x + h` otherwise. -/
def leafCol (n x h : ℕ) : ℕ := if 37 ≤ x then 4 * (x - 37) + h else s.cols + np n + 4 * x + h

section Ring
variable {F : Type} [CommRing F] (B : ValsB F) (V : ValsA F) (n nq : ℕ)

/-- The value y_q of check 2 in section 5 of specs/aggregate-inner-proof.md for query `q`. It sums r^(64 h) wc[x] times
the value of opened row `q` at place `leafCol s n x h`, over all rows x and h < 4. -/
def yq (q : ℕ) : F :=
  ∑ x ∈ range (37 + (s.k + s.w) * s.w), ∑ h ∈ range 4,
    V.r ^ (64 * h) * wc s V x * B.leaf q (leafCol s n x h)

/-- `xq` is X_q of section 5 of specs/aggregate-inner-proof.md for query `q`, a product of four factors read from the
power columns of opened row `q`, which start at place `s.cols`. `Check2` is check 2 there: the `n + 6` rounds take
`V.batch` plus the sum of mq^(nq - q) y_q to fs (us R6 + the sum of mq^(nq - q) X_q), with sums over q < `nq`.
`Check3` is check 3: `B.u` equals the sum over key < 2^n of eq(xk, key) eh[key], where `ehat` gives eh. -/
def xq (q : ℕ) : F :=
  B.powers q 3 n s.cols * B.powers q 3 (n + 3) (s.cols + 7) * B.powers q (n / 2) 0 (s.cols + 14) *
    B.powers q (n / 2) (n / 2) (s.cols + 14 + (2 ^ (n / 2) - 1))
@[inherit_doc xq]
def Check2 : Prop :=
  rounds B.regStep (n + 6) (V.batch + ∑ q ∈ range nq, B.mu ^ (nq - q) * yq s B V n q) =
    B.f * (B.u * ∏ k ∈ range 6, (1 - B.y (n + k) + B.y (n + k) * V.r ^ 2 ^ k) +
      ∑ q ∈ range nq, B.mu ^ (nq - q) * xq s B n q)
@[inherit_doc xq]
def Check3 (l : InnerStmt) : Prop := B.u = ∑ key ∈ range (2 ^ n), eqZ n B.y key * ehat s V n l key

end Ring

section Listing
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Word `w` of half `π` in the row of the key table at position `x`, as an element of `K`. It packs values 2 w and 2 w +
1 at the point of that position, low half-word first, while 2 w is below 148 + `s.cols` + `np n` in half 0 or below
`s.cols` + `np n` in half 1. Past that length the word is 0. -/
noncomputable def leafItem (l : InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (w : ℕ) : K :=
  if 2 * w < (if π = 0 then 148 + s.cols else s.cols) + np n then
    wordOf β ((leafVal s l n π (regPoint π x) (2 * w)).val +
      2 ^ 32 * (leafVal s l n π (regPoint π x) (2 * w + 1)).val)
  else 0

/-- The four checks of section 5 of specs/aggregate-inner-proof.md hold in both halves on the items `t`. Check 1 reads
the slots from table `a`, and check 2 reads the opened rows from `t` through `yq` and `xq`. Check 3 reads `l` through
`ehat`, and check 4 reads the values f from table `c` through `fInt`. -/
def Checks (l : InnerStmt) (n lr0 m1 nq m : ℕ) (t : Items K) (a c : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    let B := valsB β n nq π t
    Check1 s V n m (onF π) (inv32 π) (slots β n lr0 a) ∧ Check2 s B V n nq ∧ Check3 s B V n l ∧
      B.Check4 n (AdjoinRoot.root _) (fInt β n m1 c π)

variable [Fintype K]

/-- `packB` gives the items of each half at the end of the ring check: item i with 5 n + 278 <= i < 5 n + 278 + `nq` holds
that half's words (`leafItem`) of the key table's row at entry i - (5 n + 278) of `qs`. Every other item is that of
`Inner.packB` on `l.R`, `l.bm`, `l.msg` and the same arguments. `frontB` is the protocol after phi: the nonce
`p.gReg`, the draw of the query words and the nine words of mq, `p.n + 6` rounds under the nonce `p.gRound`, the read
of (fs, us), and the return of `packB`. -/
noncomputable def packB (l : InnerStmt) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
    (qs : List (ℕ × ℕ)) (o : Rounds K) (fu : Read K 2 2) : Items K := fun π i =>
  if 5 * n + 278 ≤ i ∧ i < 5 * n + 278 + nq then leafItem s β l n π (qs.getD (i - (5 * n + 278)) 0)
  else Inner.packB β ⟨l.R, l.bm, l.msg, 0⟩ n nq t₀ mu qs o fu π i
@[inherit_doc packB]
noncomputable def frontB (p : FrontPins) (l : InnerStmt) (t₀ : Items K) : Prot (Items K) :=
  ground p.gReg ((Query p.t p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) fun d =>
  (roundsTree p.gRound 2 2 (p.n + 6) 0).bind fun o =>
  send (Read K 2 2) fun fu =>
  ret (packB s β l p.n p.t t₀ d.2 (queryList p.t p.capLog d.1) o fu)

end Listing

/-- Assume `PinsOk s p`, and assume `Lines s p κ`, which bounds the round errors by κ. Suppose `Middle` fails on the items
`t` held after phi and on table `a`. Then for every table `c` the protocol `frontB` is `Doomed` at κ for `Checks`.
That is, one of the four checks of section 5 of specs/aggregate-inner-proof.md fails in some half, but for an error
of at most κ at each draw. -/
def FrontBStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (s : Shape) (p : FrontPins) (l : InnerStmt) (lr0 m1 m : ℕ) (κ : ℚ) (t : Items K) (a c : Tab K),
    PinsOk s p → Lines s p κ → ¬ Middle s β l p.n lr0 m t a →
    Doomed (ENNReal.ofReal κ) (fun t' => Checks s β l p.n lr0 m1 p.t m t' a c) (frontB s β p l t)

/-- This is the control for `FrontBStmt`, and it first states that the `pinned` shape has 292 key columns in half 0 and
144 in half 1, besides the power columns. It then assumes `PinsOk s p`, 6 <= `p.n` <= `m1` <= `p.n` + 4, `g.logMsg` =
`m1` + 1, and 0 <= δ with δ below the pass chance of each of the nonces `p.gReg` and `p.gRound`. If `Middle` holds,
there is a table `c` that is `On` the group `g` at the columns below 14 * 2^(`p.n` + 4 - `m1`). For this `c` the
protocol `frontB` is not `Doomed` at δ for `Checks`, so a prover passes the four checks but for the tests of nonces. -/
def FrontBLiveStmt : Prop :=
  148 + pinned.cols = 292 ∧ pinned.cols = 144 ∧
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (s : Shape) (p : FrontPins) (l : InnerStmt) (lr0 m1 m : ℕ) (g : Inner.Group) (δ : ℚ) (t : Items K)
    (a : Tab K), PinsOk s p → 6 ≤ p.n → p.n ≤ m1 → m1 ≤ p.n + 4 → g.logMsg = m1 + 1 → 0 ≤ δ →
    (∀ b ∈ [p.gReg, p.gRound], δ < pass b) → Middle s β l p.n lr0 m t a →
    ∃ c, On g (range (14 * 2 ^ (p.n + 4 - m1))) c ∧ ¬ Doomed (ENNReal.ofReal δ)
      (fun t' => Checks s β l p.n lr0 m1 p.t m t' a c) (frontB s β p l t)

end Aggregate.Iop.Mod
