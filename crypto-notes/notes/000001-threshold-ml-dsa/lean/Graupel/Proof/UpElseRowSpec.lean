import Graupel.Statement.Reductions.Ciphertexts
open Common
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset
open Graupel.Proof.Sign (Engine)
variable {E : Engine} (S : Setup E) (κ : Keys E)

structure Setup.KeyRow (turn : Challenge → S.R) (row : S.Ct) (e : Vec 5 ℤ) (b : ℤ) : Prop where
  turns : ∀ c x, S.coef (turn c * x) = scale c (S.coef x)
  phase : ∀ i, S.coef (S.phase κ row) (i.castLE (by decide)) = (round (realQ / q) * κ.k.s.1 i + e i : ℤ)
  norm : ∑ i, e i ^ 2 ≤ b ^ 2
  small : ∀ i, |κ.k.s.1 i| ≤ 15
  times : ∀ c, S.ctZ κ.table c = (turn c * row.1, turn c * row.2)
def Setup.Row (c : Challenge) : Prop :=
  Within (fun i : Fin (5 * 256) => S.coef (S.phase κ (S.ctZ κ.table c)) (i.castLE (by decide)))
    (fun i => (scale c κ.k.s.1 i : ℤ) / q) ((49 * 42200 + 49 * 15 * √1280 / 2) / realQ)
def RowMet : Prop := (∀ E (S : Setup E) κ other, Setup.Exact { S with ctZ := other } κ → (S.Exact κ ↔ ∀ c, GoodChallenge c → S.Row κ c)) ∧
  (∀ E (S : Setup E) κ turn row e, S.KeyRow κ turn row e 42200 → ∀ c, GoodChallenge c → S.Row κ c) ∧
  ∀ s ∈ testedKey.support, ∀ i, |s.1 i| ≤ 15
end Graupel.Proof.Up
