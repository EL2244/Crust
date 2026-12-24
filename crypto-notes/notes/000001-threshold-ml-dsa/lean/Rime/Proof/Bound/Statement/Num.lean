import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Terms
open Common Rime.Bound Rime.Constants
noncomputable section
namespace Rime.Num
open Finset Shared.Games Rime.Core
def order (high : Bool) : ℕ := if high then 4096 else 1024
def pick (high : Bool) (x : ℕ × ℕ) : ℕ := if high then x.2 else x.1
structure EntryOpen where (low high flip : ℕ)
def tableOpen : List EntryOpen := [⟨335, 1554, 3484⟩, ⟨333, 1494, 3308⟩, ⟨322, 1421, 3222⟩, ⟨293, 1282, 3151⟩, ⟨343, 1561, 3030⟩,
  ⟨319, 1387, 2727⟩, ⟨276, 1175, 2526⟩, ⟨353, 1587, 2748⟩, ⟨294, 1256, 2350⟩, ⟨345, 1534, 2515⟩]
structure EntryMasked where (lam : List (ℕ × ℕ)) (flip : ℕ)
def tableMasked : List EntryMasked := [
  ⟨[(350, 1626), (246, 1142)], 3473⟩,
  ⟨[(356, 1630), (356, 1630)], 3155⟩,
  ⟨[(360, 1629), (360, 1629)], 2939⟩,
  ⟨[(354, 1591), (354, 1591)], 2742⟩,
  ⟨[(354, 1611), (353, 1605), (264, 1199)], 3022⟩,
  ⟨[(323, 1433), (357, 1584), (357, 1584)], 2520⟩,
  ⟨[(301, 1315), (372, 1625), (372, 1625)], 2171⟩,
  ⟨[(293, 1318), (346, 1555), (363, 1632), (286, 1284)], 2742⟩,
  ⟨[(204, 890), (290, 1265), (366, 1596), (366, 1596)], 2119⟩,
  ⟨[(195, 868), (259, 1152), (323, 1435), (357, 1590), (297, 1321)], 2512⟩,
  ⟨[(364, 1615), (290, 1287)], 2683⟩,
  ⟨[(365, 1602), (365, 1602)], 2448⟩,
  ⟨[(371, 1613), (371, 1613)], 2276⟩,
  ⟨[(374, 1618), (374, 1618)], 2158⟩,
  ⟨[(317, 1383), (368, 1609), (322, 1405)], 2341⟩,
  ⟨[(284, 1224), (376, 1619), (376, 1619)], 2016⟩,
  ⟨[(223, 948), (337, 1433), (382, 1624)], 1790⟩,
  ⟨[(210, 908), (297, 1285), (373, 1615), (352, 1525)], 2127⟩,
  ⟨[(118, 499), (206, 875), (321, 1364), (376, 1597)], 1746⟩,
  ⟨[(111, 478), (180, 773), (273, 1173), (368, 1582), (372, 1602)], 1977⟩,
  ⟨[(152, 673), (121, 537)], 2683⟩,
  ⟨[(157, 687), (157, 687)], 2448⟩,
  ⟨[(153, 665), (153, 665)], 2276⟩,
  ⟨[(166, 719), (166, 719)], 2158⟩,
  ⟨[(123, 536), (143, 623), (125, 544)], 2341⟩,
  ⟨[(107, 459), (141, 608), (141, 608)], 2016⟩,
  ⟨[(84, 354), (126, 535), (143, 607)], 1790⟩,
  ⟨[(79, 339), (111, 480), (140, 604), (132, 570)], 2127⟩,
  ⟨[(43, 183), (76, 321), (118, 500), (138, 585)], 1746⟩,
  ⟨[(41, 175), (66, 282), (100, 428), (134, 578), (136, 585)], 1977⟩]
def Near1 (F : Core.Frame) (φ : Figures) (m : ℕ) : Prop :=
  loopFactor F φ ^ F.na ≤ 1 + 1 / 2 ^ 19 ∧ φ.e ^ (2 * F.na) ≤ 1 + 1 / 2 ^ 35 ∧ φ.e ^ (m * F.na) ≤ 1 + 1 / 2 ^ 34
def ending (flip : ℕ) (x U : ℝ) (weak : Bool) : ℝ := (1 + 1 / 2 ^ 19) *
  (x + 1 / 2 ^ 218 + if weak then U else (1 + 1 / 2 ^ 35) * (flip / 1000 * ((1 + 1 / 2 ^ 19) * U) + 1 / 2 ^ 309))
def plain (P : ℝ) (k Λ a : ℕ) (X : ℝ) (v : Gains) (m : ℕ) : ℝ := let ε := ec * cell
  1 / P * (1 / 2 ^ 218 + Real.exp (k / 128000) * ((√(Real.exp (Λ / a) * X ^ (1 - 1 / a : ℝ) + v.freshE 1 (8 * m + 8) m ε)
    + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ))
def Fresh (v : Gains) (m : ℕ) : Prop := 0 ≤ v.freshX 1 (8 * m + 8) m (ec * cell)

def EachOpen (P : ∀ (ℓ : Line) (_ : World ℓ.n) (_ : Figures) (_a _Λ _flip : ℕ), Prop) : Prop :=
  tableOpen.length = lines.length ∧ ∀ x ∈ lines.zip tableOpen, ∀ (W : World x.1.n) high, W.qS ≤ 2 ^ 64 →
    P x.1 W (figOpen x.1 (order high)) (order high) (pick high (x.2.low, x.2.high)) x.2.flip
def NumbersOpen : Prop := EachOpen fun ℓ W φ _ Λ flip => let F := Single.frame ℓ W (leastM ℓ) 480
  Single.lam ℓ W φ ≤ Λ ∧
  Single.lamS ℓ W φ vector ≤ (ℓ.K + 2 : ℕ) / 128000 ∧ F.least / (F.least - 1) ≤ flip / 1000 ∧ Near1 F φ 1
def PlainOpen : Prop := EachOpen fun ℓ W φ a Λ flip => let F := Single.frame ℓ W (leastM ℓ) 480
  ∀ v B weak, Fresh v F.na → let D := (Single.toIdeal ℓ W mark).run B
  Single.bound ℓ W mark φ vector F.least 480 v B weak ≤ plain (passRate (Open.setting ℓ W)) (ℓ.K + 2) Λ a
    (ending flip (mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D)) (unsetBound F φ v D) weak) v F.na

/-- Each listed row, with its own K or fewer attempts, beside the entry of the listed row. -/
def entriesMasked : List (Row × EntryMasked) := (rows.zip tableMasked).flatMap fun x => x.1.fewer.map (·, x.2)
def EachMasked (P : ∀ (ρ : Row) (_ : World ρ.n) (_ : Figures) (_top : ℝ) (_a _Λ _flip : ℕ), Prop) : Prop :=
  tableMasked.length = rows.length ∧ ∀ x ∈ entriesMasked, x.2.lam.length = x.1.t ∧ ∀ (W : World x.1.n) high, W.qS ≤ 2 ^ 64 →
    ∀ y ∈ x.2.lam[#W.C]?, P x.1 W (figMasked x.1 (order high))
      (fR (ofRow x.1) (order high) (ofRow x.1).bmax) (order high) (pick high y) x.2.flip
def NumbersMasked : Prop := EachMasked fun ρ W φ top _ Λ flip => let F := Many.frame ρ W 480
  Many.lam ρ W φ (ec - 1) top ≤ Λ ∧
  Many.lamS ρ W φ ≤ (Many.most ρ W * ρ.K + 1 : ℕ) / 128000 ∧ F.least / (F.least - 1) ≤ flip / 1000 ∧ Near1 F φ (Many.most ρ W)
def PlainMasked : Prop := EachMasked fun ρ W φ top a Λ flip => let F := Many.frame ρ W 480
  ∀ (C' : PieceSet (Masked.setting ρ W)) v B weak, Fresh v F.na → let D := (Many.toIdeal C').run B
  Many.bound C' φ (ec - 1) top 480 v B weak ≤ plain (passRate (Masked.setting ρ W)) (Many.most ρ W * ρ.K + 1) Λ a
    ((1 + 1 / 2 ^ 34) * ending flip (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D)) (unsetBound F φ v D) weak) v F.na
def Claims : Prop := NumbersOpen ∧ PlainOpen ∧ NumbersMasked ∧ PlainMasked
end Rime.Num
