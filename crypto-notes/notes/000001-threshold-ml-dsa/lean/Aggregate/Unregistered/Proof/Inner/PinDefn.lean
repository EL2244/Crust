import Aggregate.Inner.Proof.TablesBase.Defn
import Aggregate.Unregistered.Proof.Inner.PinCore
import Aggregate.Unregistered.Proof.Key.Lg
open Aggregate.Circuit.Ring Aggregate.Circuit.Unregistered

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step
open Aggregate.Iop.Inner.Tables.Tabs (ch oX pkX slX shX)
open Aggregate.Circuit.Unregistered (lgTree)
open Aggregate.Circuit.Ring (bitRev8 zetaAt)

section Ring
variable {R : Type} [CommRing R]

def acc (V : ValsA R) (B : ValsB R) (h : ℕ) : ℕ → R
  | 0 => 0
  | q + 1 => ∑ c ∈ range 32, V.wc (37 + c) * B.leaf q (4 * c + h) + B.mu * acc V B h q

theorem acc_sum (V : ValsA R) (B : ValsB R) : ∀ q,
    B.mu * ∑ h ∈ range 4, V.r ^ (64 * h) * acc V B h q =
      ∑ i ∈ range q, B.mu ^ (q - i) * yq V B i
  | 0 => by simp [acc]
  | q + 1 => by
    have e : ∑ i ∈ range q, B.mu ^ (q + 1 - i) * yq V B i =
        B.mu * ∑ i ∈ range q, B.mu ^ (q - i) * yq V B i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show q + 1 - i = q - i + 1 by have := mem_range.1 hi; omega]; ring
    have y : yq V B q = ∑ h ∈ range 4, V.r ^ (64 * h) *
        ∑ c ∈ range 32, V.wc (37 + c) * B.leaf q (4 * c + h) := by
      rw [yq, sum_Ico_eq_sum_range, sum_comm]
      simp only [Nat.add_sub_cancel_left]
      exact sum_congr rfl fun h _ => by rw [mul_sum]; exact sum_congr rfl fun c _ => mul_assoc _ _ _
    rw [sum_range_succ (n := q), e, ← acc_sum V B q, y, Nat.add_sub_cancel_left, pow_one, ← mul_add]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by rw [acc]; ring

end Ring

def lgK (d v : ℕ) : ℕ := 1753 ^ ((511 - 2 * bitRev8 (v * 2 ^ (8 - d))) * 2 ^ (7 - d) % 512) % 8380417

noncomputable def lgN (π : Fin 2) (r : F π) : ℕ → ℕ → F π
  | 0, _ => ((if π = 0 then 8347681 else 0 : ℕ) : F π)
  | d + 1, w =>
    let x := lgN π r d (w / 2)
    let plus := x + ((if π = 0 then lgK d (w / 2) else 0 : ℕ) : F π) * (r ^ 2 ^ (7 - d) * x)
    if w % 2 = 0 then plus else 2 * x - plus

theorem lgN_even (π : Fin 2) (r : F π) (d : ℕ) {w : ℕ} (h : w % 2 = 0) : lgN π r (d + 1) w = lgN π r d (w / 2) +
    ((if π = 0 then lgK d (w / 2) else 0 : ℕ) : F π) * (r ^ 2 ^ (7 - d) * lgN π r d (w / 2)) := by
  rw [lgN, if_pos h]

theorem lgN_odd (π : Fin 2) (r : F π) (d : ℕ) {w : ℕ} (h : ¬ w % 2 = 0) :
    lgN π r (d + 1) w = 2 * lgN π r d (w / 2) - lgN π r (d + 1) (w - 1) := by
  rw [lgN_even π r d (show (w - 1) % 2 = 0 by omega), show (w - 1) / 2 = w / 2 by omega, lgN, if_neg h]

theorem lgK_inv : ∀ d < 8, ∀ v < 128, v < 2 ^ d →
    lgK d v * 1753 ^ ((2 * bitRev8 (v * 2 ^ (8 - d)) + 1) * 2 ^ (7 - d) % 512) % 8380417 = 1 := by
  simp only [bitRev8]; decide +kernel

theorem lgK_eq {d v : ℕ} (hd : d < 8) (hv : v < 2 ^ d) :
    (zetaAt (v * 2 ^ (8 - d)))⁻¹ ^ 2 ^ (7 - d) = (lgK d v : Circuit.Ring.F) := by
  have h := lgK_inv d hd v (hv.trans_le (Nat.pow_le_pow_right two_pos (show d ≤ 7 by omega))) hv
  have h2 : ((lgK d v * 1753 ^ ((2 * bitRev8 (v * 2 ^ (8 - d)) + 1) * 2 ^ (7 - d) % 512) : ℕ) : Circuit.Ring.F) = 1 := by
    rw [← ZMod.natCast_mod _ 8380417]
    exact (congrArg _ h).trans Nat.cast_one
  rw [inv_pow, zetaAt, ← pow_mul, ← pow_mod_orderOf, Lg.zeta_order]
  push_cast at h2
  exact inv_eq_of_mul_eq_one_left h2

theorem lgN_one (r : F 1) : ∀ d w, lgN 1 r d w = 0
  | 0, _ => by simp [lgN]
  | d + 1, w => by simp [lgN, lgN_one r d]

theorem lgN_eq (π : Fin 2) (r : F π) {u : ℕ} (hu : u < 256) : lgN π r 8 u = lagr (onF π) r u := by
  fin_cases π
  · haveI : CharP (F 0) 8380417 := FrontProof.charF 0
    letI : Algebra Circuit.Ring.F (F 0) := ZMod.algebra (F 0) 8380417
    have hv : ∀ x : Circuit.Ring.F, algebraMap Circuit.Ring.F (F 0) x = (x.val : F 0) := fun x => by
      rw [← map_natCast (algebraMap Circuit.Ring.F (F 0)), ZMod.natCast_zmod_val]
    have tree : ∀ d ≤ 8, ∀ w < 2 ^ d, lgN 0 r d w = lgTree (R := F 0) r d w := by
      intro d
      induction d with
      | zero =>
        intro _ w _
        have : (256 : Circuit.Ring.F)⁻¹ = ((8347681 : ℕ) : Circuit.Ring.F) :=
          inv_eq_of_mul_eq_one_left (by decide +kernel)
        rw [lgN, lgTree, this, map_natCast, if_pos rfl]
      | succ d ih =>
        intro hd w hw
        have h2 : w / 2 < 2 ^ d := by rw [pow_succ] at hw; omega
        rw [lgN, lgTree, lgK_eq (by omega) h2, map_natCast, ih (by omega) _ h2, if_pos rfl]
    refine (tree 8 le_rfl u hu).trans ((Lg.lg_tree (R := F 0) r u hu).trans ?_)
    simp only [lg, lagr, hv, onF]
    simp
  · exact (lgN_one r 8 u).trans (by simp [lagr, onF])

namespace Tabs
variable (T : Tabs)

def rd (i : ℕ) : X := v 6 (2 * T.place (T.n + 1 + i)) 1
def lf (q c : ℕ) : X := v 7 (2 * T.place (T.n + 1 + (5 * T.n + 271 + q)) + c) 0
def rX : X := ch (T.n + 257)
def phiX : X := ch (5 * T.n + 269)
def muX : X := ch (5 * T.n + 270)
def tfX (k : ℕ) : X := ch (T.n - k)
def xsX (k : ℕ) : X := ch (T.n + 258 + 4 * (T.n - 1 - k) + 3)
def dX (k j : ℕ) : X := T.rd (T.n + 258 + 4 * (T.n - 1 - k) + j)
def mqX (u : ℕ) : X := T.rd (T.n + 1 + u)
def vX (i : ℕ) : X := T.rd (5 * T.n + 258 + i)
def mX (k j : ℕ) : X := T.rd (5 * T.n + 271 + T.nq + 3 * (T.n + 5 - k) + j)
def yX (k : ℕ) : X := ch (5 * T.n + 271 + T.nq + 3 * (T.n + 5 - k) + 2)
def fX : X := T.rd (8 * T.n + 289 + T.nq)
def uX : X := T.rd (8 * T.n + 290 + T.nq)
def bS (k : ℕ) : X := v 6 (2 * T.place (T.n - k)) 1
def bL (k : ℕ) : X := v 7 (2 * T.place (T.n - k)) 0
def len (g : ℕ) : ℕ := if g < 2 then 3 else T.n / 2
def off (g : ℕ) : ℕ := if g = 0 then T.n else if g = 1 then T.n + 3 else if g % 2 = 0 then 0 else T.n / 2
def first (g : ℕ) : ℕ :=
  if g = 0 then 128 else if g = 1 then 135 else if g = 2 then 142 else 142 + (2 ^ (T.n / 2) - 1)
def coX (g k : ℕ) : X := if g < 4 then T.yX (T.off g + k) else T.xsX (T.off g + k)
def oaX (k : ℕ) : X := if k < 16 then oX k else .mul T.rX (oX (k - 16))
def obX (k : ℕ) : X := if k < 16 then (if k < 11 then oX (16 + k) else .num 0) else .mul T.rX (oX k)
def etX : X := .mul (two 1 0) (v 19 (T.n - 1) 0)
def ekX (k : ℕ) : X :=
  .add (.sub (.sub (.num 1) (T.tfX k)) (T.xsX k)) (.mul (.mul (nat 2) (T.tfX k)) (T.xsX k))
def eX (k : ℕ) : X :=
  .add (.sub (.sub (.num 1) (T.xsX k)) (T.bS k)) (.mul (nat 2) (.mul (T.xsX k) (T.bL k)))
def wsX (m : ℕ) : X :=
  if m < 5 then .sub (.add (.mul (T.etX) (v 27 m 0)) (T.vX m)) (slX m)
  else if m = 5 then .mul (T.etX) (v 27 5 0)
  else if m = 6 then T.vX 10
  else if m < 13 then .neg (.mul (.mul (T.etX) (.pow (ch 0) (m - 7))) (.neg (two 261888 258048)))
  else if m = 13 then .neg (.mul (T.etX) (.pow (ch 0) 6))
  else .sub (.add (.mul (.mul (nat 1024) (T.etX)) (v 27 (m - 14) 0)) (T.vX (5 + (m - 14))))
    (shX (m - 14))
def ghX (h : ℕ) : X :=
  .neg (.mul (.mul (.add (.pow T.rX 256) (.num 1)) (prodX T.xsX T.n)) (.pow T.rX (64 * h)))

def check2X : X :=
  .sub (.mul T.fX (.add (.mul T.uX (v 17 5 0))
    (sumX (fun q => .mul (.pow T.muX (T.nq - q))
      (.mul (.mul (.mul (v 14 0 q) (v 14 1 q)) (v 14 2 q)) (v 14 3 q))) T.nq)))
  (roundsX (fun k c => .add (T.mX k 0) (.mul (T.yX k) (.add (.sub (.sub c (.mul (nat 2) (T.mX k 0)))
      (T.mX k 1)) (.mul (T.yX k) (T.mX k 1))))) (T.n + 6)
    (.add (sumX (fun i => .mul (.pow T.phiX i) (T.vX i)) 11)
      (.mul T.muX (sumX (fun h => .mul (.pow T.rX (64 * h)) (v 13 (T.nq - 1) h)) 4))))

def check3X : X :=
  .sub (.add (v 28 (T.n - 1) 0) (.mul (v 29 (T.n - 1) 0) (T.bL T.n))) T.uX

def check4X : X :=
  .sub (sumX (fun l => .mul (.mul (v 9 1 (l / 2 ^ 3)) (v 9 0 (l % 2 ^ 3))) (v 22 l 0)) 64) T.fX

def check1X : X :=
  .sub (.add (sumX (fun l => .mul (.pow T.rX l) (v 24 l 0)) 64)
    (.mul (T.etX) (.neg
      (.mul (.mul (.add (T.bS T.n) (sumX (fun i => .mul (.mul (.sub (.num 1) (T.xsX (T.n - 1 - i)))
          (pkX i)) (T.bL (T.n - 1 - i))) T.n)) (v 18 7 0))
        (.add (.mul (nat 524091) (sumX (fun i => v 27 i 0) 5))
          (sumX (fun k => .mul (.pow (ch 0) k) (.neg (two 261888 258048))) 6))))))
  (roundsX (fun k c => .add (T.dX k 0) (.mul (T.xsX k) (.add (.sub (.sub (.sub c
      (.mul (nat 2) (T.dX k 0))) (T.dX k 1)) (T.dX k 2))
      (.mul (T.xsX k) (.add (T.dX k 1) (.mul (T.xsX k) (T.dX k 2))))))) T.n (.num 0))

def f1X (i : ℕ) : X := .mul (T.yX i) (T.xsX i)
def f0X (i : ℕ) : X := .add (.sub (.sub (.num 1) (T.yX i)) (T.xsX i)) (T.f1X i)
def belowX (i : ℕ) : X := if i = 0 then .num 0 else v 28 (i - 1) 0
def allX (i : ℕ) : X := if i = 0 then .num 1 else v 29 (i - 1) 0

def defn (tag i j : ℕ) : X :=
  match tag with
  | 8 => .add (v 6 (2 * T.place (T.n + 1 + i)) 2)
      (.mul (nat (2 ^ 23)) (v 6 (2 * T.place (T.n + 1 + i) + 1) 2))
  | 9 => prodX (fun k => if j.testBit k then T.coX i k else .sub (.num 1) (T.coX i k)) (T.len i)
  | 10 => .mul (v 9 5 (i / 2 ^ (T.n / 2))) (v 9 4 (i % 2 ^ (T.n / 2)))
  | 11 => .mul (v 9 3 (i / 2 ^ (T.n / 2))) (v 9 2 (i % 2 ^ (T.n / 2)))
  | 12 => if i < 53 then sumX (fun u => .mul (.pow T.phiX u) (T.oaX (i - 37 + u))) 11
      else sumX (fun u => .mul (.pow T.phiX u) (T.obX (i - 53 + u))) 11
  | 13 => .add (sumX (fun c => .mul (v 12 (37 + c) 0) (T.lf i (4 * c + j))) 32)
      (.mul T.muX (if i = 0 then .num 0 else v 13 (i - 1) j))
  | 14 => sumX (fun u => .mul (v 9 i u) (if u = 0 then .num 1 else T.lf j (T.first i + u - 1)))
      (2 ^ T.len i)
  | 15 => if 16 ≤ i / 8 ∧ i % 8 < 6 then .mul (.pow (ch 0) (i % 8)) (v 10 (i / 8) 0) else .num 0
  | 16 => .mul (pkX (i - 1)) (T.eX (T.n - 1 - (i - 1)))
  | 17 => .mul (if i = 0 then .num 1 else v 17 (i - 1) 0)
      (.add (.sub (.num 1) (T.yX (T.n + i))) (.mul (T.yX (T.n + i)) (.pow T.rX (2 ^ i))))
  | 18 => .mul (if i = 0 then .num 1 else v 18 (i - 1) 0) (.add (.num 1) (.pow T.rX (2 ^ i)))
  | 22 => sumX (fun u => .mul (.pow (v 4 0 0) u) (v 0 (i + 64 * (19 + u)) 0)) 9
  | 19 => .mul (if i = 0 then .num 1 else v 19 (i - 1) 0) (T.ekX (T.n - 1 - i))
  | 20 => .mul (v 10 i 0) (.pow T.rX (64 * j))
  | 21 => if i = 0 then sumX (fun k => .mul (oX k) (v 10 k 0)) 16
      else sumX (fun k => .mul (oX (16 + k)) (v 10 k 0)) 11
  | 23 => if i = 0 then two 8347681 0
      else if j % 2 = 0 then .add (v 23 (i - 1) (j / 2))
        (.mul (two (lgK (i - 1) (j / 2)) 0) (.mul (.pow T.rX (2 ^ (7 - (i - 1)))) (v 23 (i - 1) (j / 2))))
      else .sub (.mul (nat 2) (v 23 (i - 1) (j / 2))) (v 23 i (j - 1))
  | 27 => if i < 5 then sumX (fun u => .mul (v 23 8 u) (v 0 (u + 64 * (28 + 4 * i)) 0)) 256
      else sumX (fun u => .mul (.num (-8192)) (.mul (.pow T.rX u) (v 0 (u + 64 * (28 + 4 * 5)) 0))) 256
  | 28 => .add (.mul (T.f0X i) (belowX i)) (.mul (T.bL i) (.sub (.add (.mul (T.f0X i) (allX i))
      (.mul (T.f1X i) (belowX i))) (.mul (T.f0X i) (belowX i))))
  | 29 => .add (.mul (T.f0X i) (allX i)) (.mul (T.f1X i) (allX i))
  | 24 => .add (sumX (fun m => if m = 13 then .num 0 else .mul (T.wsX m) (v 0 (i + 64 * m) 0)) 19)
      (sumX (fun h => .mul (T.ghX h) (T.mqX (64 * h + i))) 4)
  | 25 => if i = 0 then T.check2X else if i = 1 then T.check3X else if i = 2 then T.check4X
      else T.check1X
  | _ => .pow (ch i) j

def repl (tag i j : ℕ) : X :=
  if tag = 11 ∨ tag = 15 ∨ tag = 20 ∨ tag = 25 ∨ tag = 26 then T.defn tag i j else v tag i j

def valid (tag i j : ℕ) : Bool :=
  match tag with
  | 8 => i < nItems T.n T.nq ∧ 9 ≤ itemLen T.n T.nq i ∧ j = 0
  | 9 => i < 6
  | 10 => j = 0
  | 12 => 37 ≤ i ∧ j = 0
  | 13 => i < T.nq ∧ j < 4
  | 14 => i < 4 ∧ j < T.nq
  | 16 => 1 ≤ i ∧ i ≤ T.n ∧ j = 0
  | 17 => i < 6 ∧ j = 0
  | 18 => j = 0
  | 22 => j = 0
  | 19 => i < T.n ∧ j = 0
  | 21 => j = 0
  | 24 => i < 64 ∧ j = 0
  | 23 => true
  | 27 => j = 0
  | 28 => i < T.n ∧ j = 0
  | 29 => i < T.n ∧ j = 0
  | 11 | 15 | 20 | 25 | 26 => true
  | _ => false

def lab (ρ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if T.we ≤ ρ ∧ ρ < T.we + 2 ^ (T.n + 2) then
    (if (ρ - T.we) % 4 = 0 then some (10, (ρ - T.we) / 4, 0, T.rankWE)
    else some (20, (ρ - T.we) / 4, (ρ - T.we) % 4, 100000))
  else if T.wk ≤ ρ ∧ ρ < T.wk + 2 ^ T.n then some (11, ρ - T.wk, 0, 100000)
  else if T.wa ≤ ρ ∧ ρ < T.wa + 2 ^ (T.n + 3) then some (15, ρ - T.wa, 0, 100000)
  else if T.ck ≤ ρ ∧ ρ < T.ck + 4 then some (25, ρ - T.ck, 0, 100000) else T.label ρ

noncomputable def test (ρ : ℕ) : Bool := T.rowOk T.lab T.repl T.defn T.valid ρ

def Good (π : Fin 2) (ρ : ℕ) : Prop :=
  T.RowGood π T.lab T.repl T.defn T.valid ρ

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

noncomputable def aVal (M : Rm K) (b : Tab K) (π : Fin 2) (r : F π) (p : ℕ) : F π :=
  if p < 5 then ∑ u ∈ range 256, lgN π r 8 u * M.value b π (u + 64 * (28 + 4 * p))
  else -2 ^ 13 * ∑ u ∈ range 256, r ^ u * M.value b π (u + 64 * (28 + 4 * 5))

noncomputable def sem (β : Module.Basis (Fin 64) (ZMod 2) K) (s : ℕ) (t : Items K)
    (b : Tab K) (π : Fin 2) (tag i j : ℕ) : F π :=
  let M := T.rm β s
  let V := valsA β T.n π t
  let B := valsB β T.n T.nq π t
  match tag with
  | 0 => M.value b π i
  | 1 => inF π (M.cellVec b π i)
  | 2 => ∑ u ∈ range 9, (M.limbAt b π (i + j * u) : F π) * AdjoinRoot.root _ ^ u
  | 3 => M.limbAt b π i
  | 4 => AdjoinRoot.root _
  | 6 => ∑ u ∈ range 9, half M t π (i + j * u) * AdjoinRoot.root _ ^ u
  | 7 => half M t π i
  | 8 => chalF β π (t π i)
  | 9 => eqZ (T.len i) (fun k => if i < 4 then B.y (T.off i + k) else V.xs (T.off i + k)) j
  | 10 => V.e T.n i 0
  | 12 => V.wc i
  | 13 => acc V B j (i + 1)
  | 14 => B.powers j (T.len i) (T.off i) (T.first i)
  | 16 => ∏ u ∈ range i, eS V.xs s (T.n - 1 - u)
  | 17 => ∏ k ∈ range (i + 1), (1 - B.y (T.n + k) + B.y (T.n + k) * V.r ^ 2 ^ k)
  | 18 => ∏ k ∈ range (i + 1), (1 + V.r ^ 2 ^ k)
  | 22 => ∑ u ∈ range 9, AdjoinRoot.root _ ^ u * M.value b π (i + 64 * (19 + u))
  | 19 => ∏ u ∈ range (i + 1), (1 - V.tf (T.n - 1 - u) - V.xs (T.n - 1 - u) +
      2 * V.tf (T.n - 1 - u) * V.xs (T.n - 1 - u))
  | 21 => if i = 0 then V.sw1 T.n else V.sw2 T.n
  | 23 => lgN π V.r i j
  | 27 => aVal M b π V.r i
  | 28 => (indexRun B.y V.xs s (i + 1)).1
  | 29 => (indexRun B.y V.xs s (i + 1)).2
  | 24 => ∑ m ∈ (range 19).erase 13, (withKeys V (aVal M b π V.r)).ws T.n (onF π) (inv32 π) m * M.value b π (i + 64 * m) +
      ∑ h ∈ range 4, -((V.r ^ 256 + 1) * (∏ k ∈ range T.n, V.xs k) * V.r ^ (64 * h)) *
        V.mq (64 * h + i)
  | _ => 0

end Tabs

end Aggregate.Iop.Inner.Any.Pin
