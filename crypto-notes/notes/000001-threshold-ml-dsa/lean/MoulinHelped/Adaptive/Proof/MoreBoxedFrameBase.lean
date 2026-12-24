import MoulinHelped.Adaptive.Proof.MoreBoxedSum
import MoulinHelped.Adaptive.Proof.MoreBoxedGain
/-! # Small facts on sessions, blocks and masks -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}


theorem crowds_size (w : World G) : (crowds w).length = w.committed.length := by simp [crowds]
theorem Roster.home (ro : Roster w) (hC : C ∈ crowds w) : (crowds w)[C.no]? = some C := by
  obtain ⟨no, e⟩ := List.getElem?_of_mem hC
  rw [(ro.one no C e).1, e]
theorem Roster.below (ro : Roster w) (hC : C ∈ crowds w) : C.no < w.committed.length :=
  crowds_size w ▸ (List.getElem?_eq_some_iff.1 (ro.home hC)).1
theorem onBlocks_at {S : ℕ → ℕ → Prop} {no k : ℕ} (lt : k < 32) : onBlocks S (8 * no + k / 4) (.ofNat 4 k) ↔ S no k := by
  have a : (8 * no + k / 4) / 8 = no := by omega
  have b : 4 * ((8 * no + k / 4) % 8) + ((Fin.ofNat 4 k : Fin 4) : ℕ) = k := by
    show _ + k % 4 = k
    omega
  rw [onBlocks, a, b]
theorem Chain.at (ch : Chain Sx Sp w Cl) (ro : Roster w) (hC : C ∈ crowds w) (cl : Cl d) (under : C.Under d) : Round C d := by
  obtain ⟨C₀, h₀, r⟩ := ch.round d cl
  rwa [ro.apart C hC C₀ h₀ d under r.under] at r
theorem Round.small (r : Round C d) (ro : Roster w) (hC : C ∈ crowds w) {k : ℕ} (hk : k ∈ C.ts d) : k < 32 :=
  (ro.one _ C (ro.home hC)).2.2.2.2.2 k (r.tries.2.2 k hk)
theorem one_reads {row : Row} {M : Mat} {req} {σ' : OutputShares} {k : ℕ} (e : σ' (.nonce k) = σ (.nonce k)) (x : Step) (y : Try) :
    one g row M req σ' k x y = one g row M req σ k x y := by
  unfold one; simp only [e]
theorem after_reads {σ' : OutputShares} {k : ℕ} (e : σ' (.nonce k) = σ (.nonce k)) (y : Try) (m : ℕ) : after g C d σ' k y m = after g C d σ k y m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [after, ih, one_reads e]
theorem owed_none (h : ∀ d, Top Cl d → ¬ C.Under d) : owed g Cl C l σ = 0 := by
  unfold owed
  exact sum_eq_zero fun k _ => dif_neg fun ⟨d, top, under, _⟩ => h d top under
theorem mask_same (masks : n₁.masks d = n.masks d) (sums : n₁.sums = n.sums) (σ : OutputShares) (x : Step) : n₁.mask d σ x = n.mask d σ x := by
  unfold Notes.mask; rw [masks, sums]
end MoulinHelped.Adaptive.More
