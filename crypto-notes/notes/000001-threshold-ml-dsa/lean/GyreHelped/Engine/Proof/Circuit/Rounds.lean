import GyreHelped.Engine.Statement.Circuit
/-! # The circuit as a chain of rounds

This file writes the circuit of one group as a chain of rounds with named answers: `Ans` holds the answers of the thirteen
rounds by name, each round's shows are a function of the tape and of the answers before it (`sh1` to `sh13`), and `outOf` reads
the outputs. `prepareBy_eq` says that this chain is the circuit. Proofs then speak of one round at a time. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)

/-- The names of the shows of round 1. -/
abbrev N1 := BitPlace ⊕ TritPlace ⊕ TestPlace
/-- The names of the shows of round 2. -/
abbrev N2 := TritPlace ⊕ (Cand × Fin 2) ⊕ TestPlace
/-- The names of the shows of round 3. -/
abbrev N3 := Cand × Fin 2
/-- The names of the shows of round 5. -/
abbrev N5 := Fin (5 * 256) ⊕ Fin (6 * 256) ⊕ Fin (5 * 256)
/-- The names of the shows of rounds 6 to 13: the coefficients of `R`. -/
abbrev NK := Fin (6 * 256)

/-- The answers of the thirteen rounds, by name. -/
structure Ans (κ : ℕ) where
  (o1 : N1 → Fin κ → Fq) (o2 : N2 → Fin κ → Fq) (o3 : N3 → Fin κ → Fq) (o4 : Cand → Fin κ → Fq) (o5 : N5 → Fin κ → Fq)
  (o6 o7 o8 o9 o10 o11 o12 o13 : NK → Fin κ → Fq)

/-! ## The names of each round, in order -/

def l1 : List N1 := bitList.map Sum.inl ++ tritList.map (Sum.inr ∘ Sum.inl) ++ testList.map (Sum.inr ∘ Sum.inr)
def l2 (κ : ℕ) : List N2 := tritList.map Sum.inl ++ (if κ = 1 then [] else cands.flatMap fun c => [Sum.inr (Sum.inl (c, 0)),
  Sum.inr (Sum.inl (c, 1))]) ++ testList.map (Sum.inr ∘ Sum.inr)
def l3 : List N3 := cands.flatMap fun c => [(c, 0), (c, 1)]
def l5 (κ : ℕ) : List N5 := if κ = 1 then [] else (List.finRange (5 * 256)).map Sum.inl ++
  (List.finRange (6 * 256)).map (Sum.inr ∘ Sum.inl) ++ (List.finRange (5 * 256)).map (Sum.inr ∘ Sum.inr)
def lK : List NK := List.finRange (6 * 256)
def lS (κ : ℕ) : List NK := if κ = 1 then [] else List.finRange (6 * 256)

/-! ## What the answers make public -/

section Public
variable {κ : ℕ} (an : Ans κ)
/-- The root of a bit's opened square, lane by lane. -/
def beta (p : BitPlace) : Fin κ → Fq := fun s => sqRoot (an.o1 (.inl p) s)
/-- Its inverse. -/
def dlt (p : BitPlace) : Fin κ → Fq := (beta an p)⁻¹
/-- The cube root of a trit's opened cube, lane by lane. -/
def sroot (p : TritPlace) : Fin κ → Fq := fun s => cubeRoot (an.o2 (.inl p) s)
/-- A lane is void by round 4. -/
def early (s : Fin κ) : Bool := decide ((∃ p : BitPlace, an.o1 (.inl p) s = 0 ∨ ¬ IsSquare (an.o1 (.inl p) s)) ∨
  (∃ p : TritPlace, an.o2 (.inl p) s = 0 ∨ ¬ ∃ y : Fq, y ^ 3 = an.o2 (.inl p) s) ∨ ∃ c : Cand, an.o4 c s = 0)
/-- A lane's own picks for `ξ`. -/
def ownX (s : Fin κ) : Option (Fin (5 * 256) → Fin 1292) := pickFirst 1292 (5 * 256) fun i => !decide (IsSquare (an.o4 (.inl i) s))
/-- A lane's own picks for `R`. -/
def ownR (s : Fin κ) : Option (Fin (6 * 256) → Fin 1550) := pickFirst 1550 (6 * 256) fun k => !decide (IsSquare (an.o4 (.inr k) s))
/-- A lane is live after round 4. -/
def live (s : Fin κ) : Bool := !early an s && (ownX an s).isSome && (ownR an s).isSome
/-- The picks for `ξ`. -/
def pickX : Fin κ → Fin (5 * 256) → Fin 1292 := lanePicks (live an) (ownX an) (Fin.castLE (by norm_num))
/-- The picks for `R`. -/
def pickR : Fin κ → Fin (6 * 256) → Fin 1550 := lanePicks (live an) (ownR an) (Fin.castLE (by norm_num))
/-- `τ₀`, `ϑ₀` and `τ₁` of the threshold of `D`. -/
def tau0 (k : NK) (s : Fin κ) : ℕ := theta (an.o6 k s) / 2 % 64
def th0 (k : NK) (s : Fin κ) : ℕ := theta (an.o6 k s) % 2
def tau1 (k : NK) (s : Fin κ) : ℕ := theta (an.o6 k s) / 128
end Public

/-! ## Held values along the answers -/

section Held
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ : ℕ → S) (an : Ans κ)
/-- The kept square of a trit. -/
def a2 (p : TritPlace) : S := kept pub (mask κ τ (.tritSq p)) (an.o1 (.inr (.inl p)))
/-- The kept square of a test's coin. -/
def tt2 (t : TestPlace) : S := kept pub (mask κ τ (.testSq t)) (an.o1 (.inr (.inr t)))
/-- A bit times a weight. -/
def bitL (p : BitPlace) (w : Fin κ → Fq) : Lin κ S := bitLin (fresh τ (.bit p)) (dlt an p) w
/-- The range test's two sums of a candidate. -/
def sums (c : Cand) (h : Fin 2) : Lin κ S :=
  if h = 0 then Lin.ofPub 296 + Lin.total ((List.finRange 23).map fun b => if 13 ≤ b.val then bitL τ an (c.bit b) 1 else 0)
  else Lin.ofPub (941781 + 13) +
    Lin.total (((List.finRange 23).rotate 13).map fun b => bitL τ an (c.bit b) (if 13 ≤ b.val then 1 else -1))
/-- A trit times a weight. -/
def tritL (p : TritPlace) (w : Fin κ → Fq) : Lin κ S :=
  tritLin (fresh τ (.trit p)) (a2 pub τ an p) (fun s => cubeRoot (an.o2 (.inl p) s)) w
/-- A range test's sum, held. -/
def sumH (c : Cand) (h : Fin 2) : S := sumVal pub (sums τ an c h) (mask κ τ (.sum c h)) (an.o2 (.inr (.inl (c, h))))
/-- A test's `τ'² (2 a₀ + 3 β₀)`, held. -/
def testAH (t : TestPlace) : S := kept pub (mask κ τ (.testA t)) (an.o2 (.inr (.inr t)))
/-- A candidate's coin times a sum, held. -/
def timesH (c : Cand) (h : Fin 2) : S := kept pub (mask κ τ (.times c h)) (an.o3 (c, h))
/-- Bit `b` of the candidate for `ξ` that each lane picked, times a weight. -/
def xBit (i : Fin (5 * 256)) (b : Fin 23) (w : Fin κ → Fq) : Lin κ S :=
  pickedLin (fun p => fresh τ (.bit p)) (dlt an) (fun s => .inl (pickX an s i)) b w
/-- Bit `b` of the candidate for `R` that each lane picked, times a weight. -/
def rBit (k : NK) (b : Fin 23) (w : Fin κ → Fq) : Lin κ S :=
  pickedLin (fun p => fresh τ (.bit p)) (dlt an) (fun s => .inr (pickR an s k)) b w
/-- The mask `m` of coefficient `i`. -/
def mLin (i : Fin (5 * 256)) : Lin κ S := Lin.total ((List.finRange 6).map fun b => bitL τ an (.m i b) (9 * 2 ^ b.val)) +
  tritL pub τ an (.m i 1) 3 + tritL pub τ an (.m i 0) 1 + Lin.ofPub (-288)
/-- The sums of round 5: `ξ`, `R` and `y₀ - m`. -/
def vals : N5 → Lin κ S
  | .inl i => Lin.total ((List.finRange 23).map fun b => xBit τ an i b (2 ^ b.val))
  | .inr (.inl k) => Lin.total ((List.finRange 23).map fun b => rBit τ an k b (2 ^ b.val))
  | .inr (.inr i) => Lin.total ((List.finRange 23).map fun b => if 3 ≤ b.val then xBit τ an i b (2 ^ (b.val - 3)) else 0) +
      Lin.ofPub (-523776) - mLin pub τ an i
/-- The masks of round 5. -/
def vmask : N5 → Kept
  | .inl i => .xi i
  | .inr (.inl k) => .r k
  | .inr (.inr i) => .short i
/-- `ξ`, held. -/
def xiH (i : Fin (5 * 256)) : S := sumVal pub (vals pub τ an (.inl i)) (mask κ τ (.xi i)) (an.o5 (.inl i))
/-- `R`, held. -/
def RH (k : NK) : S := sumVal pub (vals pub τ an (.inr (.inl k))) (mask κ τ (.r k)) (an.o5 (.inr (.inl k)))
/-- `y₀ - m`, held. -/
def shortH (i : Fin (5 * 256)) : S := sumVal pub (vals pub τ an (.inr (.inr i))) (mask κ τ (.short i)) (an.o5 (.inr (.inr i)))
/-- `m'`. -/
def m'Lin (k : NK) : Lin κ S := tritL pub τ an (.m' k 1) 3 + tritL pub τ an (.m' k 0) 1 + bitL τ an (.m' k) 9 + Lin.ofPub (-5)
/-- `u`. -/
def uLin (k : NK) : Lin κ S := Lin.total ((List.finRange 4).map fun b => bitL τ an (.u k b) (2 ^ b.val))
/-- `D`, as a sum. -/
def dLin (A : Mat) (k : NK) : Lin κ S := Lin.ofHeld ((16 : Fq) • Gyre.Circuit.matAct A (shortH pub τ an) k - RH pub τ an k) +
  (16 : Fq) • m'Lin pub τ an k + uLin τ an k + Lin.ofPub (16 * 261888)
/-- The form of test 0. -/
def form0 (k : NK) : Lin κ S := Lin.ofPub (fun s => ((table (tau0 an k s) 4 + 1 - th0 an k s : ℕ) : Fq)) +
  rBit τ an k 10 (fun s => (th0 an k s : Fq)) +
  Lin.total ((List.finRange 6).map fun (i : Fin 6) => rBit τ an k ⟨11 + i.val, by omega⟩ fun s => (table (tau0 an k s) (column i.val) : Fq))
/-- The new weight of test `j`'s bit. -/
def dlt' (step : Fin 3 → Fq → Fq → Fq → Fq) (j : Fin 3) (o : NK → Fin κ → Fq) (k : NK) : Fin κ → Fq :=
  fun s => step j (o k s) (beta an (.test k j) s) (dlt an (.test k j) s)
/-- The bit of test 0 after the test, times a weight. -/
def tb0 (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) (w : Fin κ → Fq) : Lin κ S :=
  bitLin (fresh τ (.bit (.test k 0))) (dlt' an step 0 an.o8 k) w
/-- The form of test 1. -/
def form1 (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) : Lin κ S := Lin.ofPub (fun s => (table (tau1 an k s) 4 : Fq)) +
  tb0 τ an step k 1 +
  Lin.total ((List.finRange 6).map fun (i : Fin 6) => rBit τ an k ⟨17 + i.val, by omega⟩ fun s => (table (tau1 an k s) (column i.val) : Fq))
/-- The bit of test 1 after the test, times a weight. -/
def tb1 (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) (w : Fin κ → Fq) : Lin κ S :=
  bitLin (fresh τ (.bit (.test k 1))) (dlt' an step 1 an.o10 k) w
/-- The form of test 2, the borrow. -/
def form2 (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) : Lin κ S := Lin.ofPub 48140 +
  Lin.total ((List.finRange 3).map fun (i : Fin 3) => rBit τ an k ⟨i.val, by omega⟩ (2 ^ i.val) - bitL τ an (.u k ⟨i.val, by omega⟩) (2 ^ i.val)) +
  rBit τ an k 3 6846142 + bitL τ an (.u k 3) 3222806 - tb1 τ an step k 1
/-- The bit of test 2 after the test, times a weight. -/
def tb2 (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) (w : Fin κ → Fq) : Lin κ S :=
  bitLin (fresh τ (.bit (.test k 2))) (dlt' an step 2 an.o12 k) w
/-- `E`, as a sum. -/
def eLin (step : Fin 3 → Fq → Fq → Fq → Fq) (k : NK) : Lin κ S :=
  Lin.total ((List.finRange 4).map fun (i : Fin 4) => rBit τ an k ⟨i.val, by omega⟩ (2 ^ i.val) - bitL τ an (.u k i) (2 ^ i.val)) -
    tb1 τ an step k 1 + tb2 τ an step k 16
end Held

/-! ## The shows of each round -/

section Shows
variable {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (step : Fin 3 → Fq → Fq → Fq → Fq)
  (A : Mat) (τ : ℕ → S) (an : Ans κ)
def sh1 : N1 → Show S
  | .inl p => prodShow (fresh τ (.bit p)) (fresh τ (.bit p))
  | .inr (.inl p) => prodKept (fresh τ (.trit p)) (fresh τ (.trit p)) (mask κ τ (.tritSq p))
  | .inr (.inr t) => prodKept (fresh τ (.test t)) (fresh τ (.test t)) (mask κ τ (.testSq t))
def sh2 : N2 → Show S
  | .inl p => prodShow (fresh τ (.trit p)) (a2 pub τ an p)
  | .inr (.inl (c, h)) => keepShow pub (sums τ an c h) (mask κ τ (.sum c h))
  | .inr (.inr t) => prodKept (tt2 pub τ an t) ((2 : Fq) • fresh τ (.bit (.test t.1 t.2)) + pub ((3 : Fq) • beta an (.test t.1 t.2)))
      (mask κ τ (.testA t))
def sh3 : N3 → Show S := fun ch => prodKept (fresh τ (.cand ch.1)) (sumH pub τ an ch.1 ch.2) (mask κ τ (.times ch.1 ch.2))
def sh4 : Cand → Show S := fun c => prodShow (timesH pub τ an c 0) (timesH pub τ an c 1)
def sh5 : N5 → Show S := fun n => keepShow pub (vals pub τ an n) (mask κ τ (vmask n))
def sh6 : NK → Show S := fun k => (dLin pub τ an A k).toShow pub
def sh7 : NK → Show S := fun k => keepShow pub (form0 τ an k) (mask κ τ (.form 0 k))
def sh8 : NK → Show S := fun k => prodShow (testAH pub τ an (k, 0)) (sumVal pub (form0 τ an k) (mask κ τ (.form 0 k)) (an.o7 k))
def sh9 : NK → Show S := fun k => keepShow pub (form1 τ an step k) (mask κ τ (.form 1 k))
def sh10 : NK → Show S := fun k =>
  prodShow (testAH pub τ an (k, 1)) (sumVal pub (form1 τ an step k) (mask κ τ (.form 1 k)) (an.o9 k))
def sh11 : NK → Show S := fun k => keepShow pub (form2 τ an step k) (mask κ τ (.form 2 k))
def sh12 : NK → Show S := fun k =>
  prodShow (testAH pub τ an (k, 2)) (sumVal pub (form2 τ an step k) (mask κ τ (.form 2 k)) (an.o11 k))
def sh13 : NK → Show S := fun k => keepShow pub (eLin τ an step k) (mask κ τ (.e k))
/-- The outputs along the answers. -/
def outOf : Out κ S :=
  ⟨xiH pub τ an, fun k => pub (an.o6 k) + RH pub τ an k, fun k => sumVal pub (eLin τ an step k) (mask κ τ (.e k)) (an.o13 k),
    fun i => (mLin pub τ an i).toShow pub, an.o6,
    fun s => !live an s || decide (∃ k, an.o8 k s = 0 ∨ an.o10 k s = 0 ∨ an.o12 k s = 0)⟩

/-- The circuit is the chain of its rounds. -/
theorem prepareBy_eq : prepareBy pub step A τ =
    opens l1 (sh1 (κ := κ) τ) >>= fun o1 =>
    opens (l2 κ) (sh2 pub τ ⟨o1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o2 =>
    opens l3 (sh3 pub τ ⟨o1, o2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o3 =>
    opens cands (sh4 pub τ ⟨o1, o2, o3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o4 =>
    opens (l5 κ) (sh5 pub τ ⟨o1, o2, o3, o4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o5 =>
    opens lK (sh6 pub A τ ⟨o1, o2, o3, o4, o5, 0, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o6 =>
    opens (lS κ) (sh7 pub τ ⟨o1, o2, o3, o4, o5, o6, 0, 0, 0, 0, 0, 0, 0⟩) >>= fun o7 =>
    opens lK (sh8 pub τ ⟨o1, o2, o3, o4, o5, o6, o7, 0, 0, 0, 0, 0, 0⟩) >>= fun o8 =>
    opens (lS κ) (sh9 pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, 0, 0, 0, 0, 0⟩) >>= fun o9 =>
    opens lK (sh10 pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, 0, 0, 0, 0⟩) >>= fun o10 =>
    opens (lS κ) (sh11 pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, 0, 0, 0⟩) >>= fun o11 =>
    opens lK (sh12 pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, 0, 0⟩) >>= fun o12 =>
    opens (lS κ) (sh13 pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, 0⟩) >>= fun o13 =>
    pure (outOf pub step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩) := rfl
end Shows
end GyreHelped.Engine.Circuit
