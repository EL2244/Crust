import Faest.Spec.QIdealForgery
/-! # The quantum ideal-cipher model is the intended one -/
namespace Faest
open Prog hiding pure bind

/-- A classical adversary, seen as a quantum one. -/
def Prog.classical {S : Sig} {κ n m d : Nat} {α : Type} (B : Prog (S.cipher κ n) α) : QProg (S.qcipher κ n d) m d α :=
  .ofProg (B.lift (S := S.cipher κ n) fun
    | .inl q => ask (S := S.qcipher κ n d) (.ask q)
    | .inr c => ask (S := S.qcipher κ n d) (.call c))

/-- On classical adversaries the answers and the budgets are those of `IdealCipher.lean`. -/
def QCipherExtends : Prop := ∀ (S : Sig) (κ n m d : Nat) (α : Type) (B : Prog (S.cipher κ n) α),
  let B' : QProg _ m d α := B.classical
  (∀ E, B'.given E = .ofProg (B.given E)) ∧ (∀ p, B'.Calls 0 p ↔ B.Calls p) ∧ ∀ P j, B'.Asks P j ↔ B.Asks P j

/-- So are the games. -/
def QIdealGamesExtend : Prop := ∀ C : Ctx,
  (∀ S (B : C.Adv S Bool) O, C.qicmProb (d := 1) B.classical O = C.icmProb B O) ∧
  (∀ B, C.qinjFree (d := 1) B.classical = C.injFree B) ∧ ∀ B, C.qsprIdeal (d := 1) B.classical.given = C.sprIdeal B

/-- A program without calls does not depend on the cipher, and answering the calls adds no other query. -/
def QCipherCounts : Prop := ∀ (S : Sig) (κ n m d : Nat) (α : Type) (B : QProg (S.qcipher κ n d) m d α) E,
  (B.Calls 0 0 → ∀ E', B.given E = B.given E') ∧ (∀ P j, B.Asks P j → (B.given E).AtMost P (fun _ => false) j) ∧
  ∀ P j, B.Calls 0 0 → (B.given E).AtMost P (fun _ => false) j → B.Asks P j

/-- One call in superposition compares a forward answer under one key with an inverse answer under another, for every cipher.
One classical call does not help, whatever else the program does. -/
def QCipherDeutsch : Prop := ∀ m,
  let win {d : Nat} (B : QProg ((RO m).qcipher 1 1 d) m d Bool) (E : Cipher 1 1) :=
    probQROM ((B.given E).bind fun b => .pure (b == (E.enc 0 0 == E.dec 1 0)))
  (∃ B : QProg _ m 4 Bool, B.Calls 1 0 ∧ ¬B.Calls 0 1 ∧ ∀ E, win B E = 1) ∧
  ∀ d (B : QProg _ m d Bool), B.Calls 0 1 → icm (win B) ≤ 1 / 2

/-- One search step over two keys, with one call in superposition, beats the classical value for one call in the PRP game. -/
def QCipherGrover : Prop := ForSets fun _ C => ∃ B : C.QAdv C.QPrpSig 4 Bool, B.Calls 1 0 ∧
  1.99 * C.ideal.prp 1 ≤ icm (fun E => (C.withE E).qPrpReal (B.given E)) - icm fun E => C.qPrpIdeal (B.given E)

/-- `KeyGuessing` in the game of `QIdealMU`. With one call, the same adversary breaks every cipher that ignores its key. -/
def QKeyGuessing : Prop := ForSets fun _ C => ∀ p ≤ 2 ^ C.P.lam, ∃ B : C.QAdv C.MuSig 1 Bool,
  B.Calls 0 p ∧ B.Asks C.isNew 1 ∧ B.Asks (C.badNew 1) 0 ∧ B.Asks (C.longNew 1) 0 ∧
  p / 2 ^ C.P.lam * (1 - p / 2 ^ 128) ≤ C.qicmProb B C.muReal - C.qicmProb B (fun _ => C.muOracle false) ∧
  (p = 1 → ∀ E : C.Ciph, (∀ k k', E.enc k = E.enc k') →
    probQROM ((B.given E).lift (C.muReal E)) = 1 ∧ probQROM ((B.given E).lift (C.muOracle false)) = 1 / 2 ^ 128)

/-- `swapIn` exchanges two values under one key and keeps the inverse. A uniform triple meets the hypothesis of `Resample` with
`K = 1`, and changes the answer to a given forward call with probability about `h`. -/
def SwapInSane : Prop := ∀ κ n,
  let D : Prog Sig.empty (BitVec κ × BitVec n × BitVec n) :=
    (bits κ).bind fun k => (bits n).bind fun x => (bits n).bind fun t => .pure (k, x, t)
  (∀ T, (D.bind fun T' => .pure (T' == T)).prob = 1 / (2 ^ κ * 2 ^ n * 2 ^ n)) ∧
  ∀ E : Cipher κ n, (∀ k x t, (E.swapIn (k, x, t)).enc k x = E.enc k t ∧ (E.swapIn (k, x, t)).enc k t = E.enc k x ∧
      ∀ j z, j ≠ k ∨ z ≠ x ∧ z ≠ t → (E.swapIn (k, x, t)).enc j z = E.enc j z) ∧
    ((∀ k x, E.dec k (E.enc k x) = x) → (∀ T k x, (E.swapIn T).dec k ((E.swapIn T).enc k x) = x) ∧
      ∀ k x, (D.bind fun T => .pure ((E.swapIn T).enc k x != E.enc k x)).prob = 2 / (2 ^ κ * 2 ^ n) * (1 - 1 / 2 ^ n))

/-- At `2^64` simulated signatures and `2^(λ/2 - 6)` calls in superposition, the side conditions of `QIdealMU` and `QIdealTree`
hold, and the values are at most 1/4 for A2 and A2*, 1/64 for A3 (at `η = 1`) and `2^-36` for A4. -/
def QIdealNumbers : Prop := ForSets fun _ C =>
  let p := 2 ^ (C.P.lam / 2 - 6)
  let c := C.work 0 (2 ^ 64)
  let B := C.P.tau * C.muBlocks
  let b := Ctx.nblk (2 * C.P.lam)
  B ≤ 2 ^ 50 ∧ 2 ^ 64 * B * B < 2 ^ 128 ∧ C.qidealMu p c ≤ 1 / 4 ∧ C.qepsMu C.P.lam 8 B (2 ^ 64) p c ≤ 1 / 8 ∧
  2 ^ 64 * C.bStar * C.bStar < 2 ^ 128 ∧ C.qidealTree p c ≤ 1 / 4 ∧
  1.001 * (2 * (1.1 * C.P.L + b * c) + 2 * (4 * p * p * b)) / (2 : Rat) ^ C.P.lam ≤ 1 / 64 ∧
  (1 + 2 * C.P.lam * C.P.L * C.D * 2 ^ 64 : Nat) / (2 : Rat) ^ C.P.lam ≤ 1 / 2 ^ 36

/-- A quantum program that does not call the cipher. -/
def QProg.blind {S : Sig} {κ n m d : Nat} {α : Type} (B : QProg S m d α) : QProg (S.qcipher κ n d) m d α :=
  B.lift fun q => ask (S := S.qcipher κ n d) (.ask q)

/-- Superposition queries to the random oracle are kept and cost no call. A call in superposition costs one call and nothing else. -/
def QCipherSteps : Prop := ∀ (S : Sig) (κ n m d : Nat) (α : Type),
  (∀ B : QProg S m d α, let B' : QProg (S.qcipher κ n d) m d α := B.blind
    (∀ E, B'.given E = B) ∧ B'.Calls 0 0 ∧ ∀ P j, B'.Asks P j ↔ B.AtMost P (fun _ => false) j) ∧
  ∀ (B : QProg (S.qcipher κ n d) m d α) (u : SuperQ κ n d) (p c : Nat),
    let B' : QProg (S.qcipher κ n d) m d α := .query (.super u) fun _ => B
    (B'.Calls (p + 1) c ↔ B.Calls p c) ∧ ¬B'.Calls 0 c ∧ ∀ P j, B'.Asks P j ↔ B.Asks P j

/-- One call in superposition compares the answers at any two points. -/
def QCipherPairs : Prop := ∀ (κ n m : Nat) (z z' : CipherQ κ n) (t : BitVec n → Bool),
  ∃ B : QProg ((RO m).qcipher κ n 4) m 4 Bool, B.Calls 1 0 ∧
    ∀ E, probQROM (B.given E) = if t (E.answer z) = t (E.answer z') then 1 else 0

/-- Every assignment of calls to basis states that `qquery` allows for the random oracle is allowed for the cipher, and the call
acts on every state as `qquery` does. -/
def QCipherFull : Prop := ∀ (κ n m d : Nat) (c : Fin d → CipherQ κ n) (put : BitVec n → Fin d → Fin d),
  (∀ y w, c (put y w) = c w ∧ put y (put y w) = w) →
  ∃ q : ((RO m).qcipher κ n d).Q, ∀ (k : _ → QProg ((RO m).qcipher κ n d) m d Bool) (p c' : Nat), (∀ r, (k r).Calls p c') →
    (QProg.query q k).Calls (p + 1) c' ∧ ∃ r, ∀ E ψ,
      ((QProg.query q k).given E).weight ψ = ((k r).given E).weight fun w => ψ (put (E.answer (c w)) w)

/-- `Close` bounds both differences. -/
def CloseSane : Prop := Close 0 1 1 ∧ ¬Close 0 1 (9 / 10) ∧ ¬Close 1 0 (9 / 10)

/-- Guessing `p` roots against the `10 w` mask bits of one tree. With one call, the same adversary breaks every cipher that ignores
its key. -/
def QTreeGuessing : Prop := ForSets fun _ C => ∀ p ≤ 2 ^ C.P.lam, ∃ B : C.QAdv C.TreeSig 1 Bool,
  B.Calls 0 p ∧ B.Asks C.isTree 1 ∧ B.Asks C.isWideTree 0 ∧
  p / 2 ^ C.P.lam * (1 - p / 2 ^ (10 * C.P.w)) ≤ C.qicmProb B C.treeRealE - C.qicmProb B (fun _ => C.treeIdeal) ∧
  (p = 1 → ∀ E : C.Ciph, (∀ k k', E.enc k = E.enc k') →
    probQROM ((B.given E).lift (C.treeRealE E)) = 1 ∧ probQROM ((B.given E).lift C.treeIdeal) = 1 / 2 ^ (10 * C.P.w))

/-- A program that follows a list makes at most one call for each entry, and a call must use the first entry. At `2^64` calls and
`K = 98, 126, 153` the bound for adversaries that know the cipher is below `2^-41`, `2^-104` and `2^-167`. -/
def FollowsSane : Prop := ForSets fun _ C =>
  (∀ d α (B : QProg C.SprSig C.P.M d α) δs, C.Follows B δs → B.AtMost C.isSprNew (fun _ => false) δs.length) ∧
  (∀ d α mu δ δ' δs (B : QProg C.SprSig C.P.M d α),
    C.Follows (.query (.new mu δ) fun _ => B) (δ' :: δs) ↔ δ' = δ ∧ C.Follows B δs) ∧
  (∀ d δs, C.Follows (d := d) (.pure ()) δs) ∧
  let b := Ctx.nblk (2 * C.P.lam)
  let K : Nat := if C.P.lam = 128 then 98 else if C.P.lam = 192 then 126 else 153
  C.deltaK K + K * 2 ^ 64 * (2 * C.P.L) * (2 ^ C.P.lam + C.D) / (2 ^ 128 - (C.D + 1) * b) ^ b <
    1 / 2 ^ (if C.P.lam = 128 then 41 else if C.P.lam = 192 then 104 else 167)

/-- `Bounded` implies the bounds of the existing games. It holds of every forger within these bounds, after any cipher calls
within the two budgets. Without such calls the games are the existing ones. -/
def QIForgerBudgets : Prop := ∀ (C : Ctx) (q qs : Nat),
  (∀ A : C.QIForger, A.Bounded q qs →
    (∀ E, (C.withE E).QBounded (A.given E) (qBudget q qs) qs) ∧ ∀ pk, (A.run pk).Calls q (q * q + C.work 0 qs)) ∧
  ∀ B : C.QForger, (∀ X : C.QAdv C.WSig B.d Unit, C.QBounded B (qBudget q qs) qs → X.Calls q (q * q + C.work 0 qs) →
      X.AtMost (S := C.WSig.qcipher _ _ _) (fun | .ask _ => true | _ => false) (fun _ => true) 0 →
      Ctx.QIForger.Bounded ⟨B.d, fun pk => X.bind fun _ => (B.run pk).blind⟩ q qs) ∧
    let A : C.QIForger := ⟨B.d, fun pk => (B.run pk).blind⟩
    (∀ adv, A.avg adv = icm fun E => adv (C.withE E) ⟨B.d, B.run⟩) ∧ ∀ η, A.prg η Ctx.famRand Ctx.finEuf =
      icm fun E => let D := C.withE E; D.advQPrg η (D.qPrgAdv (D.famRand ⟨B.d, B.run⟩) D.finEuf)

/-- The hypotheses of every row hold of a forger that loses no weight and spends its budgets for cipher calls and signatures. -/
def QIdealBusy : Prop := ForSets fun _ C => ∀ q qs, ∃ A : C.QIForger, A.d = 2 ∧ A.Bounded q qs ∧
  (∀ E, (C.withE E).QRepeats (A.given E) 1 ∧ ∀ pk, ((A.given E).run pk).Unitary) ∧
  (∀ pk, (∀ p c, (A.run pk).Calls p c → q ≤ p ∧ q * q + C.work 0 qs ≤ c) ∧ ∀ j, (A.run pk).Asks Ctx.WQ.isSign j → qs ≤ j) ∧
  ∀ η ≥ 0, (∀ F ∈ [Ctx.famRand, Ctx.famPunct, Ctx.famFixed], ∀ fin ∈ [Ctx.finEuf, Ctx.finSuf], A.prg η F fin = 0) ∧
    ∀ n, ∀ F ∈ [fun D B => D.famPick B n, Ctx.famFind], A.prg η F Ctx.finBit = 0

/-- The first three rows, written out. -/
def QIdealRowsSpelled : Prop := ∀ fin adv advDet advSecret, QIdealRows fin adv advDet advSecret →
  ForSets fun _ C => C.TablesOK → ∀ A : C.QIForger,
    let level (a b c : Nat) : Nat := 2 ^ if C.P.lam = 128 then a else if C.P.lam = 192 then b else c
    let Small (q : Nat) (x : Rat) := x ≤ (2 ^ 14 * q * q + 2 ^ 86) / 2 ^ C.P.lam
    let η : Rat := 1 / 2 ^ 10
    (let q := level 50 81 113
     A.Bounded q (2 ^ 64) → ((∀ E, (C.withE E).QRepeats (A.given E) 1) → Small q (A.prg η Ctx.famRand fin) → A.avg adv ≤ 1 / 2) ∧
       (Small q (A.prg η Ctx.famFixed fin) → A.avg advSecret ≤ 1 / 2)) ∧
    (let q := level 40 72 104
     A.Bounded q (2 ^ 64) → Small q (A.prg η Ctx.famRand fin) → Small q (A.prg η (fun D B => D.famPick B q) Ctx.finBit) →
       A.avg adv ≤ 1 / 2) ∧
    (let q := level 29 54 76
     A.Bounded q (2 ^ 64) → Small q (A.prg η Ctx.famPunct fin) → Small q (A.prg η Ctx.famFind Ctx.finBit) →
       A.avg (advDet · 0) ≤ 1 / 2)

/-- Every other step keeps the budgets: cipher calls may follow queries, gates and measurements. -/
def QCipherCases : Prop := ∀ (S : Sig) (κ n m d : Nat) (α : Type) (p c : Nat),
  let T := QProg (S.qcipher κ n d) m d α
  (∀ q (k : S.R q → T), QProg.Calls (.query (.ask q) k) p c ↔ ∀ r, (k r).Calls p c) ∧
  (∀ z (k : BitVec n → T), (QProg.Calls (.query (.call z) k) p (c + 1) ↔ ∀ r, (k r).Calls p c) ∧
    ¬QProg.Calls (.query (.call z) k) p 0) ∧
  (∀ U h (k : T), QProg.Calls (.gate U h k) p c ↔ k.Calls p c) ∧
  (∀ b (k : Bool → T), QProg.Calls (.measure b k) p c ↔ ∀ r, (k r).Calls p c) ∧
  (∀ x put h (k : T), QProg.Calls (.qquery x put h k) p c ↔ k.Calls p c) ∧
  ∀ j (k : Fin (j + 1) → T), QProg.Calls (.unif j k) p c ↔ ∀ r, (k r).Calls p c

/-- `Follows` restricts only the calls to `new`. -/
def FollowsCases : Prop := ∀ (C : Ctx) d α (B : QProg C.SprSig C.P.M d α) (k : α → QProg C.SprSig C.P.M d α) δs,
  B.AtMost C.isSprNew (fun _ => false) 0 → (∀ a, C.Follows (k a) δs) → C.Follows (B.bind k) δs

/-- The forger's calls are answered by the cipher of the game, and they may follow its signing queries. -/
def QIForgerInterleaves : Prop := ∀ (C : Ctx) (q qs : Nat),
  (∀ (A : C.QIForger) E pk, (A.given E).d = A.d ∧ HEq ((A.given E).run pk) ((A.run pk).given E)) ∧
  ∀ (B : C.QForger) (X : Bits × Bits → C.QAdv C.WSig B.d (Bits × Bits)), C.QBounded B (qBudget q qs) qs →
    (∀ r, (X r).Calls q (q * q + C.work 0 qs) ∧
      (X r).AtMost (S := C.WSig.qcipher _ _ _) (fun | .ask _ => true | _ => false) (fun _ => true) 0) →
    Ctx.QIForger.Bounded ⟨B.d, fun pk => (B.run pk).blind.bind X⟩ q qs

/-- The other rows, written out, with deterministic signing for every `ρ`. -/
def QIdealRowsFurther : Prop := ∀ fin adv advDet advSecret, QIdealRows fin adv advDet advSecret →
  ForSets fun _ C => C.TablesOK → ∀ A : C.QIForger,
    let level (a b c : Nat) : Nat := 2 ^ if C.P.lam = 128 then a else if C.P.lam = 192 then b else c
    let Small (f q qs : Nat) (x : Rat) := x ≤ (2 ^ f * q * q + 2 ^ 22 * qs : Nat) / 2 ^ C.P.lam
    let η : Rat := 1 / 2 ^ 10
    let Rand (f qs q t : Nat) := A.Bounded q qs → Small f q qs (A.prg η Ctx.famRand fin) →
      Small f q qs (A.prg η (fun D B => D.famPick B q) Ctx.finBit) → A.avg adv ≤ 1 / t
    let Det (f qs q t : Nat) := A.Bounded q qs → Small f q qs (A.prg η Ctx.famPunct fin) →
      Small f q qs (A.prg η Ctx.famFind Ctx.finBit) → ∀ ρ : C.Key, icm (fun E => advDet (C.withE E) ρ (A.given E)) ≤ 1 / t
    let Once (f qs q : Nat) := A.Bounded q qs →
      ((∀ E, (C.withE E).QRepeats (A.given E) 1) → Small f q qs (A.prg η Ctx.famRand fin) → A.avg adv ≤ 1 / 2) ∧
      (Small f q qs (A.prg η Ctx.famFixed fin) → A.avg advSecret ≤ 1 / 2)
    Det 14 (2 ^ 64) (level 29 54 76) 2 ∧
    Rand 32 (2 ^ 64) (level 36 68 100) 2 ∧ Det 32 (2 ^ 64) (level 27 48 70) 2 ∧ Once 32 (2 ^ 64) (level 41 72 104) ∧
    Rand 14 (2 ^ 64) (level 35 67 99) (2 ^ 20) ∧ Det 14 (2 ^ 64) (level 10 48 69) (2 ^ 20) ∧
    Rand 14 (2 ^ 32) (level 48 60 60) 2 ∧ Det 14 (2 ^ 32) (level 27 27 27) 2 ∧ Once 14 (2 ^ 32) (level 50 60 60) ∧
    Rand 14 (2 ^ 64) (level 27 38 38) (level 26 87 150) ∧ Det 14 (2 ^ 64) (level 16 16 16) (level 14 77 141)

/-- The families and final tests in the bounds of `QEufCma`, `QSufCma` and their variants: those that end in a forgery and those
that look for the key. -/
def ForQReductions (P : (α : Type) → ((D : Ctx) → (B : D.QForger) → D.QFam B.d α) → ((D : Ctx) → D.Final α) → Prop) : Prop :=
  (∀ F ∈ [Ctx.famRand, Ctx.famPunct, Ctx.famFixed], ∀ fin ∈ [Ctx.finEuf, Ctx.finSuf], P _ F fin) ∧
  ∀ n, ∀ F ∈ [fun D B => D.famPick B n, Ctx.famFind], P _ F Ctx.finBit

/-- For every forger within the budgets and up to `2^64` signatures, the reductions in this list obey the value `qidealTree` for
A2*, and their hybrids the value `qidealMu` for A2, at `η = 2^-10`. Both probabilities are averaged over the cipher before they
are compared. -/
def QTreeReductions : Prop := ForSets fun _ C => C.TablesOK → ∀ (A : C.QIForger) q qs, A.Bounded q qs → qs ≤ 2 ^ 64 →
  let c := q * q + C.work 0 qs + (qs + 2) * C.W
  ForQReductions fun _ F fin =>
    A.avg (fun D B => probQROM ((D.qTreeAdv (F D B) (fin D)).lift D.treeReal)) -
      (1 + 1 / 2 ^ 10) * A.avg (fun D B => probQROM ((D.qTreeAdv (F D B) (fin D)).lift D.treeIdeal)) ≤ C.qidealTree q c ∧
    ∀ l, A.avg (fun D B => probQROM ((D.qMuAdv (D.qTreeAdv (F D B) (fin D)) l).lift (D.muOracle true))) -
      (1 + 1 / 2 ^ 10) * A.avg (fun D B => probQROM ((D.qMuAdv (D.qTreeAdv (F D B) (fin D)) l).lift (D.muOracle false))) ≤
      C.qidealMu q (c + qs * C.W)

/-- With the calls of the reductions, the values for A2 and A2* are below those that `QConcrete` assumes in the rows with at least
`2^40` queries. In the row for deterministic signing at `2^29` queries they are above it for FAEST-128s. -/
def QIdealValuesRows : Prop := ForSets fun s C =>
  let c (q qs : Nat) := q * q + C.work 0 qs + (qs + 2) * C.W
  (∀ r ∈ qRows, r.prp = false → ∀ e ∈ (r.logQ C.P.lam).toList, 40 ≤ e →
    C.qidealMu (2 ^ e) (c (2 ^ e) (2 ^ r.lqs) + 2 ^ r.lqs * C.W) ≤ r.adv r.lf C.P.lam (2 ^ e) ∧
    C.qidealTree (2 ^ e) (c (2 ^ e) (2 ^ r.lqs)) ≤ r.adv r.lf C.P.lam (2 ^ e)) ∧
  (s = .f128s → (2 ^ 14 * 2 ^ 58 + 2 ^ 86) / 2 ^ 128 < C.qidealTree (2 ^ 29) (c (2 ^ 29) (2 ^ 64)))

/-- A forger that spends its budgets in any way and then gives up meets the hypotheses on the families that end in a forgery.
If it hashes only classically and does not query `H₃`, it meets those on the families that look for the key. -/
def QBusyForger : Prop := ForSets fun _ C => ∀ (A : C.QIForger) (η : Rat), 0 < A.d → 0 ≤ η →
  let A' : C.QIForger := ⟨A.d, fun pk => (A.run pk).bind fun _ => .pure ([], [])⟩
  (∀ q qs, A.Bounded q qs → A'.Bounded q qs) ∧
  (∀ F ∈ [Ctx.famRand, Ctx.famPunct, Ctx.famFixed], ∀ fin ∈ [Ctx.finEuf, Ctx.finSuf], A'.prg η F fin = 0) ∧
  ((∀ E pk, ((A.given E).run pk).AtMost (Ctx.WQ.isRO .H3) (fun _ => true) 0) →
    ∀ n, ∀ F ∈ [fun D B => D.famPick B n, Ctx.famFind], A.prg η F Ctx.finBit = 0)

end Faest
