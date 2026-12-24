import Sylvanite.Proof.Math.Quantum.G9Lift
import Sylvanite.Proof.Math.Quantum.G9Coll
import Sylvanite.Proof.Math.Quantum.Hide
/-! One-more unforgeability against quantum forgers when the symbols are uniform. -/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite} {M : Reg S.Q} {A : S.WAdv M} {qH qE qV : ℕ}

/-- Collisions, then guessing a symbol, a check point or an output. -/
noncomputable def bound (S : Suite) (ε₁ εT : ℝ≥0∞) (qH qE qV : ℕ) : ℝ≥0∞ :=
  8 * ((qH + qE * (S.P.nMain + 2) + 2 * qV + 2 : ℕ) : ℝ≥0∞) ^ 3 * (ε₁ + εT) +
    (2 * qH * rt (S.P.l : ℝ≥0∞)⁻¹ +
      2 * rt ((if S.P.nChk = 0 then 0 else qE : ℕ) * qH * (S.P.l : ℝ≥0∞)⁻¹) +
      rt ((qV + 1 : ℕ) * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹)) ^ 2

/-- The same when `a` bounds the queries that can reach a final or check hash. -/
noncomputable def boundAt (S : Suite) (ε₁ εT : ℝ≥0∞) (a qH qE qV : ℕ) : ℝ≥0∞ :=
  8 * ((qH + qE * (S.P.nMain + 2) + 2 * qV + 2 : ℕ) : ℝ≥0∞) ^ 3 * (ε₁ + εT) +
    (2 * a * rt (S.P.l : ℝ≥0∞)⁻¹ +
      2 * rt ((if S.P.nChk = 0 then 0 else qE : ℕ) * a * (S.P.l : ℝ≥0∞)⁻¹) +
      rt ((qV + 1 : ℕ) * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹)) ^ 2

/-- Final and check hashes. -/
def wLast : S.Q → ℕ
  | .inl (.h2 ..) => 1
  | .inl (.hc ..) => 1
  | _ => 0

theorem ideal_le {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) (hl : Folds S) (hA : A.Bounded qH qE qV)
    {a : ℕ} (ha : ∀ k, (A k).Cost (weight 1 (Sum.elim wLast fun _ => 0)) a) :
    A.play.IdealLe (boundAt S ε₁ εT a qH qE qV) := by
  intro k L hL
  obtain ⟨L₀, h₀, e⟩ := sym_eq A k hL
  rw [pr_bind_ex]
  simp only [e]
  rw [prefill k.kid (fun G => den ask (runG G A k) >>= final G k.kid) h₀]
  refine (ex_mono _ fun b _ => ex_mono _ fun ω _ => win_le hS.untagged hl hA k b ω L₀).trans ?_
  simp only [ex_add]
  rw [← prefill k.kid (fun G => den ask (collG G A k (qE * (S.P.nMain + 1) + 2))) h₀]
  refine add_le_add (ex_le_of_le _ fun G _ => (coll_le hS hA k G _ h₀).trans (le_of_eq ?_))
    (ex_le_of_le _ fun b _ => ?_)
  · congr 4; ring
  · refine Hide.won_le (s := st₀ b) (fun _ h => absurd rfl h) ?_ rfl
      (cost_playH (m := 0) hl k b (ha k) (cost_srvH hl k b (fun _ _ => rfl) (fun q => by
        rcases q with (_ | _ | _ | _ | _ | _) | _ <;> simp [Hide.wAsk, key, wLast] <;>
          split_ifs <;> simp) (fun _ _ _ _ _ _ => Nat.zero_le _) fun _ _ _ _ => Nat.zero_le _)
        (cost_lastBet b (fun _ _ => rfl) fun _ => le_rfl))
      (cost_hide hl hA k b) (cost_bet hl hA k b)
    intro x hx c hc
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t | p, rfl⟩ := b.mem_tab.1 hx <;> cases hc
    · obtain ⟨q | q, r⟩ := x
      · rcases h₀ _ hx q rfl with ⟨s, rfl⟩ | ⟨pk, π, rfl⟩ <;> cases hc
      · cases hc

theorem g9Le {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) (hl : Folds S) : S.G9Le (bound S ε₁ εT) :=
  fun _ _ _ _ _ hA => ideal_le hS hl hA fun k => (hA k).1.mono_weight fun x => by
    rcases x with (_ | _) | ((_ | _ | _ | _ | _ | _) | _) | _ <;> simp [weight, wLast]

end Sylvanite.Suite.G9
