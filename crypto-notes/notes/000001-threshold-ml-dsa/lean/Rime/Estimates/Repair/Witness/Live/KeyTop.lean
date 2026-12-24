import Rime.Estimates.Repair.Witness.Live.KeyWin
import Rime.Estimates.Witness.Live.RowGood
noncomputable section
namespace Rime.Estimates.Repair.Live
open Rime.Estimates.Live (rowW Good row row_mem row_sizes row_good)
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common
def Lucky : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ W.h ∉ W.C ∧
  1 ≤ W.qG ∧ 1 ≤ W.qS ∧ W.qRun ≤ 2 ^ 256 ∧
  (∀ x c m rnd s, W.identity.sign (W.identity.gen x).2 c m rnd = some s → W.identity.verify (W.identity.gen x).1 c m s) ∧
  ∀ c, ∃ (l : Play (Call.Reply (T := Masked.signer ρ W))) (f : Forgery (Masked.setting ρ W)) (z₀ : Ora (Masked.signer ρ W))
    (r₀ : z₀.Ans), 0 < (game (Masked.signer ρ W) c).chance fun _ => (fun _ => f) <$> script (⟨.ora z₀, r₀⟩ :: l)
attribute [local irreducible] keyCheck gaussianSample in
theorem lucky_at {ρ : Row} (h : Good ρ) (l : ℕ) (hl : l < ρ.n) : ∃ W : World ρ.n, #W.C = l ∧ W.h ∉ W.C ∧
    1 ≤ W.qG ∧ 1 ≤ W.qS ∧ W.qRun ≤ 2 ^ 256 ∧
    (∀ x c m rnd s, W.identity.sign (W.identity.gen x).2 c m rnd = some s → W.identity.verify (W.identity.gen x).1 c m s) ∧
    ∀ c, ∃ (l : Play (Call.Reply (T := Masked.signer ρ W))) (f : Forgery (Masked.setting ρ W)) (z₀ : Ora (Masked.signer ρ W))
      (r₀ : z₀.Ans), 0 < (game (Masked.signer ρ W) c).chance fun _ => (fun _ => f) <$> script (⟨.ora z₀, r₀⟩ :: l) := by
  refine ⟨rowW ρ (Iio ⟨l, hl⟩) ⟨l, hl⟩ fun _ => 0, Fin.card_Iio _, notMem_Iio_self, by show 1 ≤ 99; decide, by show 1 ≤ 99; decide,
    by show 99 ≤ _; norm_num, fun x c m rnd s e => ?_, fun c => ⟨_, _, .f [], (0 : Out), good_wins h _ _ _ c⟩⟩
  cases e; exact decide_eq_true rfl
theorem lucky : Lucky := fun z hz => by
  have : z.1 = 5 ∧ z.2.1 = 7 ∧ z.2.2 < 7 := by revert z; decide
  exact ⟨row, row_mem, row_sizes.1.trans this.1.symm, row_sizes.2.1.trans this.2.1.symm,
    lucky_at row_good _ (this.2.2.trans_eq row_sizes.2.1.symm)⟩
end Rime.Estimates.Repair.Live
