import Faest.Spec.CappedSUF
import Faest.Spec.Wire
import Faest.Spec.Instances
/-! # The main theorems, as propositions. They are proved in `Faest/Main.lean`.

Throughout `Faest/`, "the paper" is *A Security Proof for FAEST v3*, which names the assumptions
A0 to A5. "Spec" is the FAEST specification, version 3.0, and numbered sections, figures and tables are its own.

**Scope.** Classical adversaries, one key pair, SHAKE as one random oracle (also for `H₃` in randomised
signing; the sponge's own birthday term is not included). Bits are ordered least significant first
within a byte. The official CRT tables are not printed in the specification: the theorems hold for any
tables with `TablesOK`. By `RegenTablesOK` these include the tables regenerated from App. B, which equal
those of the reference code (tested).

**How to read a bound.** The terms `advOW`, `advTree`, `advMU`, `advPRP`, `advInj`, `advSPR` are the
success probabilities of explicit programs built from the forger; no assumption is an axiom. Running
time is not formalised. `Resources` bounds oracle calls and tested keys. With dictionaries in the
place of lists, a reduction costs the forger's time, about `qs + 2` verifications, `qs / p_adm` samples
and `1 + q₃ + 7 (q₅ + n_mult (qs + 1))` evaluations of the one-way function, with memory linear in that.

**Which `η`.** For `EufCma`, `EufCmaMU`, `SufCma`, `SufCmaMU` take `η ≥ 2^-45`, for example `2^-10`.
`EufCmaPRP` and `EufCmaAES` sum `n = nh · τ · qs` advantages and multiply by `(1 + η)^n`, so they need
`η ≲ 1/n` and lose a factor `n`; for `λ = 128` they guarantee nothing beyond `2^51` to `2^53` signatures,
by the set (an estimate), and they are meant for uniform adversaries. The `MU` forms lose a factor `nh ≤ 18`.

**A3** (FAEST-EM only) is not efficiently falsifiable and is meant for uniform adversaries. -/
namespace Faest

/-- Quantify over parameter sets, tables, both readings of `sk` in `H₃`, randomised or deterministic
signing, forgers on bit strings with `q t` queries to oracle `t` and `qs` signing queries, and `η`. -/
def ForAll (P : (s : ParamSet) → (C : Ctx) → (det : Bool) → C.WForger → (Tag → Nat) → Nat → Rat → Prop) :
    Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX det : Bool), (faest s T skWithX).TablesOK →
    ∀ (A : (faest s T skWithX).WForger) (q : Tag → Nat) (qs : Nat), (faest s T skWithX).WBounded A q qs →
    ∀ η : Rat, 0 ≤ η → P s (faest s T skWithX) det A q qs η

/-- The same for forgers that choose the signer's randomness `ρ`. -/
def ForAllRho (P : (s : ParamSet) → (C : Ctx) → C.Forger → (Tag → Nat) → Nat → Rat → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool), (faest s T skWithX).TablesOK →
    ∀ (A : (faest s T skWithX).Forger) (q : Tag → Nat) (qs : Nat), (faest s T skWithX).Bounded A q qs →
    ∀ η : Rat, 0 ≤ η → P s (faest s T skWithX) A q qs η

/-! ## Security -/

/-- EUF-CMA from one-wayness (A0), hiding of the seed tree (A2*) and, for FAEST-EM, A3. -/
def EufCma : Prop := ForAll fun _ C det A q qs η =>
  C.advEUFWire det A ≤ C.eufBoundCapped (C.adapt det A) q qs η

/-- The same with multi-user security of AES under hashed IVs (A2, PRF form) in place of A2*. -/
def EufCmaMU : Prop := ForAll fun _ C det A q qs η =>
  C.advEUFWire det A ≤ C.eufBoundMUCapped (C.adapt det A) q qs η

/-- The same with single-key PRP security of AES in place of A2*, with a loss linear in `qs`. -/
def EufCmaPRP : Prop := ForAll fun _ C det A q qs η =>
  C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 →
    C.advEUFWire det A ≤ C.eufBoundPRPCapped (C.adapt det A) q qs η

/-- FAEST (not FAEST-EM) from single-key PRP security of AES alone, with a loss linear in `qs`. -/
def EufCmaAES : Prop := ForAll fun s C det A q qs η =>
  C.P.em = false → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 → ∀ η' : Rat, 0 ≤ η' →
    C.advEUFWire det A ≤ C.eufBoundAES s.owf.beta (C.adapt det A) q qs η η'

/-- Strong unforgeability, with the extra assumption A4. -/
def SufCma : Prop := ForAll fun _ C det A q qs η =>
  C.advSUFWire det A ≤ C.sufBoundCapped (C.adapt det A) q qs η

/-- The same with A2 in place of A2*. -/
def SufCmaMU : Prop := ForAll fun _ C det A q qs η =>
  C.advSUFWire det A ≤ C.sufBoundMUCapped (C.adapt det A) q qs η

/-- Both bounds also hold when the forger chooses `ρ`. -/
def ChosenRho : Prop := ForAllRho fun _ C A q qs η =>
  C.advEUF A ≤ C.eufBoundCapped A q qs η ∧ C.advSUF A ≤ C.sufBoundCapped A q qs η

/-! ## Resources of the reductions -/

/-- Every output of the program, on every path, satisfies `P`. -/
def Prog.Always {S : Sig} {α : Type} (P : α → Prop) : Prog S α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Always P (k i)
  | .query _ k => ∀ r, Always P (k r)

/-- `adapt` keeps the query bounds, so `Resources` applies to the forgers of `ForAll`. -/
def AdaptBounded : Prop := ForAll fun _ C det A q qs _ => C.Bounded (C.adapt det A) q qs

/-- Oracle calls and tested keys of every reduction. -/
def Resources : Prop := ForAllRho fun s C A q qs _ =>
  let h := C.qhat q qs
  let hS := C.qhatS q qs
  let tag (t : Tag) (x : Query) : Bool := x.tag = t
  (∀ B ∈ [C.treeAdv A, C.sufTreeAdv A],
    B.AtMost C.isTree qs ∧ B.AtMost C.isWideTree 0 ∧ (∀ t, B.AtMost (Ctx.isTreeRO t) (h t)) ∧
    ∀ l, C.MuBounded (C.muAdv B l) qs C.muBlocks ∧
      (∀ t, (C.muAdv B l).AtMost (Ctx.isMuRO t) (h t + qs)) ∧
      ∀ J, (C.prpAdv (C.muAdv B l) J).AtMost (fun _ => true) C.muBlocks) ∧
  (∀ pk, (∀ t, (C.testedCapped A pk).AtMost (tag t) (h t)) ∧
    (C.testedCapped A pk).Always (·.length ≤ 1 + h .H3 + 7 * h .H5) ∧
    (∀ t, (C.sufTestedCapped A pk).AtMost (Ctx.sprTag t) (hS t)) ∧
    (C.sufTestedCapped A pk).Always (·.length ≤ 1 + h .H3 + 7 * h .H5)) ∧
  (∀ t, (C.injAdv A).AtMost (tag t) (h t) ∧ (C.sufInjAdv A).AtMost (tag t) (hS t)) ∧
  (C.sprAdv A).AtMost C.isSprNew qs ∧ (∀ t, (C.sprAdv A).AtMost (Ctx.sprTag t) (hS t)) ∧
  (C.owPrp1 s.owf.beta (C.inverterCapped A)).AtMost (fun _ => true) s.owf.beta ∧
  (C.owPrp2 s.owf.beta (C.inverterCapped A)).AtMost (fun _ => true) (2 * s.owf.beta)

/-! ## The statements are not vacuous -/

/-- Signatures produced for an honestly generated key verify. -/
def Correctness : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∀ (msg : Bits) (rho : C.Key), probROM (do
      let (k, pk) ← C.keyGen
      match ← C.sign k pk msg rho with
      | none => pure true
      | some σ => C.verifyBits pk msg σ.toBits) = 1

/-- The probability that a uniform `chall₃` is accepted by the signer (measured: `2^-15` to `2^-8`). -/
def Ctx.pAdm (C : Ctx) : Rat := ((Prog.bits C.P.lam).bind fun ch => .pure (C.admissible ch)).prob

/-- The first signature fails exactly when `2^32` independent challenges are rejected, which is rare. -/
def SignFails : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    1 / 2 ^ 20 ≤ C.pAdm ∧ (1 - C.pAdm) ^ 2 ^ 32 ≤ (1 / 2) ^ 4096 ∧ ∀ k pk msg rho,
      probROM ((C.sign k pk msg rho).bind fun σ => .pure σ.isNone) = (1 - C.pAdm) ^ 2 ^ 32

/-- The games can be won, without signing queries, by a forger that finds a key. -/
def Winnable : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX det : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∃ A q, C.WBounded A q 0 ∧ (∀ t, q t ≤ 2 ^ 32) ∧
      1 - (1 - C.pAdm) ^ 2 ^ 32 ≤ C.advEUFWire det A ∧ 1 - (1 - C.pAdm) ^ 2 ^ 32 ≤ C.advSUFWire det A

/-- The terms of `restBound` that are not assumptions, for `q` queries to each oracle. -/
def Ctx.statPart (C : Ctx) (q qs : Nat) : Rat :=
  let h := C.qhat (fun _ => q) qs
  C.epsMult qs + C.epsSnd h + C.epsSim h qs +
    (if C.P.em then (0 : Rat) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (C.P.lam + 1))

/-- Three sample points of the statistical terms of the EUF bound at `2^64` signatures (they are about
`8 q / 2^λ` for FAEST-EM and `(8 + τ/2) q / 2^λ` for FAEST while `q ≤ 2^128`); the side
condition of the PRP theorems holds and their factor at `η = 0` is close to 1. -/
def StatNumbers : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    (∀ A q qs, C.restBound A (fun _ => q) qs =
      (if C.P.em then C.advInj (C.injAdv A) else 0) + C.statPart q qs) ∧
    C.statPart (2 ^ (C.P.lam - 8)) (2 ^ 64) ≤ (if s = .f128s ∨ s = .f128f then 17 else 9) / 2 ^ 8 ∧
    C.statPart (2 ^ 100) (2 ^ 64) ≤ 25 * 2 ^ 100 / 2 ^ C.P.lam ∧
    C.statPart 0 (2 ^ 64) ≤ 2 ^ 69 / 2 ^ C.P.lam ∧
    C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 < 2 ^ 128 ∧ C.renyi (2 ^ 64) ^ C.nh ≤ 1 + 1 / 2 ^ 40

/-- Signature sizes in bytes (Table 3.2). -/
def ParamSet.sigBytes : ParamSet → Nat
  | .f128s => 4066 | .f128f => 5170 | .f192s => 9410 | .f192f => 11738 | .f256s => 16626
  | .f256f => 20856 | .em128s => 3466 | .em128f => 4170 | .em192s => 7874 | .em192f => 9818
  | .em256s => 14554 | .em256f => 18084

/-- Table 3.2 agrees with Table 3.3 and with the signature layout, and `c_mult` needs no padding. -/
def ParamsConsistent : Prop := ∀ s : ParamSet,
  s.params.ell = s.owf.ell ∧ s.params.nmult % 8 = 0 ∧ s.params.sigLen = 8 * s.sigBytes

end Faest
