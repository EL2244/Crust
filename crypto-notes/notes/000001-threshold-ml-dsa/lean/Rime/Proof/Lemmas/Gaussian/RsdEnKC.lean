import Rime.Proof.Lemmas.Gaussian.RsdEnCore
import Rime.Proof.Lemmas.Hybrids.CT

open Finset Matrix

set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Common.Smoothing (nega rmul)
open Rime.Lemmas.Hybrids.C (Q cR conj shr ONE stepZ conjZ rV sq_rmul SA_rmul_conj SA_add SA_smul SA_iff Q_add Q_smul Q_sum cast_rmul cast_conjZ SA capGetD_ofFn)

structure KP where
  PA : ℕ
  PE : ℕ
  a1 : ℤ
  a2 : ℤ
  nb : ℕ
  nom : ℤ
  lam : ℤ
  off : ℤ
  S : SetC
  cut : ℕ → ℤ

def rangeW (nb : ℕ) {PA PE : ℕ} (N1 : Fin PA → Fin 256 → ℤ) (N2 : Fin PE → Fin 256 → ℤ) : Prop :=
  (∀ l k, -2 ^ nb ≤ N1 l k ∧ N1 l k < 2 ^ nb) ∧ ∀ l k, -2 ^ nb ≤ N2 l k ∧ N2 l k < 2 ^ nb

def gW (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) : Array ℤ :=
  Array.ofFn (n := 128) fun j =>
    P.a1 * ∑ l, rmul (N1 l) (conjZ (N1 l)) ⟨j.1, by omega⟩ + P.a2 * ∑ l, rmul (N2 l) (conjZ (N2 l)) ⟨j.1, by omega⟩

def logMgfW (W : ℕ) (cut : ℕ → ℤ) (a : Array ℤ) : ℤ × Bool :=
  let r := (List.range (W - 1)).foldl (fun (s : Array ℤ × ℤ × Bool) i =>
    let o := stepZ cut (W - i) s.1
    (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (a, 0, true)
  (r.2.1, r.2.2)

def keyCheck (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) : Prop :=
  rangeW P.nb N1 N2 ∧
  let inv := 2 ^ 88 / P.nom
  let g := gW P N1 N2
  let mean := meanZ P.S.WC inv g
  let room := P.S.CAP * ONE - mean
  let r := logMgfW P.S.WC P.cut (Array.ofFn (n := 128) fun j => shr (P.lam * UZ inv g j) 10)
  r.2 = true ∧ P.off + P.lam * mean + r.1 ≤ 0 ∧ shr (2 * P.S.E0 * offZ inv g) 20 < room * room

def keyCheckOne (P : KP) (XE : ℤ) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) : Prop :=
  rangeW P.nb N1 N2 ∧
  let inv := 2 ^ 88 / P.nom
  let g := gW P N1 N2
  let room := 2 ^ 10 * XE - meanZ P.S.WC inv g
  0 < room ∧ shr (4 * P.S.FILT * offZ inv g) 20 < room * room

def Qint (P : KP) (N1 : Fin P.PA → Fin 256 → ℤ) (N2 : Fin P.PE → Fin 256 → ℤ) (c : Fin 256 → ℤ) : ℤ :=
  P.a1 * ∑ l, ∑ k, rmul c (N1 l) k ^ 2 + P.a2 * ∑ l, ∑ k, rmul c (N2 l) k ^ 2

def LemB2 (P : KP) : Prop := 0 < P.nom → P.nom ≤ 2 ^ 60 → 0 < P.lam → 0 < P.off + P.S.CAP * P.lam * ONE → P.S.CAP ≤ 8 →
  P.S.E0 = ((P.S.WC : ℤ) - 1) ^ 2 * P.S.WC → 2 ≤ P.S.WC → P.S.WC ≤ 64 → P.S.E0 ≤ 2 ^ 18 → 0 ≤ P.a1 → 0 ≤ P.a2 →
  (∀ i, 0 ≤ P.cut i) → ∀ N1 N2, keyCheck P N1 N2 →
  ∀ c ∈ ball P.S.WC, (Qint P N1 N2 c : ℝ) / P.nom ≤ P.S.CAP + 1 / 2 ^ 20
def LemE1 (P : KP) : Prop := 0 < P.nom → P.nom ≤ 2 ^ 60 → 0 < P.lam → 0 < P.off + P.S.CAP * P.lam * ONE → P.S.CAP ≤ 8 →
  0 < P.S.FILT → 2 * P.S.FILT ≤ P.S.E0 → P.S.E0 = ((P.S.WC : ℤ) - 1) ^ 2 * P.S.WC → P.S.WC ≤ 64 → P.S.E0 ≤ 2 ^ 18 → 0 ≤ P.a1 → 0 ≤ P.a2 →
  (∀ i, 0 ≤ P.cut i) → ∀ N1 N2, keyCheck P N1 N2 →
  ∀ c ∈ ball P.S.WC, Adm P.S.FILT c →
    let m : ℝ := -(P.off : ℝ) / (P.lam * 2 ^ 30)
    (Qint P N1 N2 c : ℝ) / P.nom ≤ m + √(2 * P.S.FILT / P.S.E0) * (P.S.CAP - m) + 1 / 2 ^ 20
def LemOne (P : KP) : Prop := ∀ XE : ℤ, 0 < P.nom → P.nom ≤ 2 ^ 60 → 0 < P.S.FILT → P.S.FILT ≤ 2 ^ 17 →
  P.S.WC ≤ 64 → 0 ≤ XE → XE ≤ 2 ^ 23 → 0 ≤ P.a1 → 0 ≤ P.a2 → ∀ N1 N2, keyCheckOne P XE N1 N2 →
  ∀ c ∈ ball P.S.WC, Adm P.S.FILT c → (Qint P N1 N2 c : ℝ) / P.nom ≤ XE / 2 ^ 20 + 1 / 2 ^ 20

end Rime.Lemmas.Energy
