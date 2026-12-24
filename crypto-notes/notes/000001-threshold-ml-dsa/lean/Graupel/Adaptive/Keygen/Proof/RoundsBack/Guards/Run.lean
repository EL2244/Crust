import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Run
/-! # Part (b) on real messages, the points and the commitment of h: whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}

/-- A coupling with the factor 1 holds in both directions. -/
theorem flipped {α β : Type} {Rel : α → β → Prop} {ε : ℝ≥0∞} {p : PMF α} {q : PMF β} (c : Coupled Rel 1 ε p q) {φ : α → ℝ≥0∞} {ψ : β → ℝ≥0∞}
    (one : ∀ a, φ a ≤ 1) (one' : ∀ b, ψ b ≤ 1) (le : ∀ a b, Rel a b → ψ b ≤ φ a) : mean q ψ ≤ mean p φ + ε := by
  have a := c (fun a => 1 - φ a) (fun b => 1 - ψ b) (fun _ => tsub_le_self) fun a b r => tsub_le_tsub_left (le a b r) 1
  have whole {γ : Type} (μ : PMF γ) {χ : γ → ℝ≥0∞} (l : ∀ a, χ a ≤ 1) : mean μ χ + mean μ (fun a => 1 - χ a) = 1 := by
    rw [← mean_add]
    exact (mean_congr _ fun a _ => add_tsub_cancel_of_le (l a)).trans (mean_const ..)
  have fin : mean q (fun b => 1 - ψ b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq (whole q one'))
  rw [one_mul] at a
  refine ENNReal.le_of_add_le_add_right fin ((whole q one').trans_le ((whole p one).symm.trans_le ?_))
  rw [add_assoc, add_comm ε]
  exact add_le_add_right a _
theorem tie_first {l : Low U} (q : U.fallen l.2 = ∅) :
    Tie h P e 0 ((none, Wire.Desk.start Λ), first U l) (Wire.Desk.start Λ, fun _ => none, l) := by
  refine ⟨rfl, rfl, q.symm, fun _ => rfl, by simp [first], ⟨notMem_empty h, fun _ => rfl, fun _ => .inr ⟨le_rfl, show 21 ≤ 32 by omega⟩,
    fun _ _ => rfl, fun _ => Subset.rfl, nofun, fun _ m => absurd m (show ¬ 23 ≤ 21 by omega), Iff.rfl, Iff.rfl, nofun, nofun,
    fun _ _ => nofun, nofun⟩, fun _ _ _ _ _ _ _ m => (m rfl).elim, ⟨nofun, nofun, fun _ => rfl, nofun, nofun⟩, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => ⟨fun _ => id, fun _ _ => (if_neg fun m => nomatch m.1).symm⟩, nofun⟩
theorem couples_of (others : Others) (orders : Orders) : Couples := by
  intro Λ T N h loads E F U P d b o y l keep fit zero fell e st Y q M u u'
  obtain ⟨move, stream, hash, fall, look, seat, name⟩ := others Λ T N h loads E F U P d b o e y st keep fit zero
  let S := standing (y h).2 st
  let δ : ℝ≥0∞ := (q + 256 * M : ℕ) / 2 ^ 512
  have run := Wire.Guard.run_two (H := left h loads U P d b o e y S) (H' := right h loads U P d b o e y S) (δ := δ) (δ' := 256 * δ + 128 / 2 ^ 256)
    (Inv := fun m m' x z => ∃ n, n + m + 256 * m' ≤ q + 256 * M ∧ Tie h P e n x z ∧ (z.1.named = false → (z.1.seats h).round = 21)) ?_ u u'
    ⟨0, by omega, tie_first fell, fun _ => rfl⟩
  · have one (f C w) : inCell h U f C w ≤ 1 := mul_le_one' (ind_le_one _) (U.le_one ..)
    refine (flipped run (φ := fun r => inCell h U r.1 r.2.1.2.fallen r.2.2.1.2) (ψ := fun r => inCell h U r.1 r.2.1.fallen r.2.2.2.2)
      (fun _ => one ..) (fun _ => one ..) ?_).trans (add_le_add_right (le_of_eq ?_) _)
    · rintro ⟨f, ⟨B, k'⟩, x⟩ ⟨_, k, z⟩ ⟨rfl, _, _, _, -, ⟨eq, core⟩, -⟩
      dsimp only at eq core ⊢
      rw [core.below, eq]; rfl
    · simp only [δ, div_eq_mul_inv]
      push_cast
      ring
  rintro c x z m m' v v' ⟨n, le, tie, waits⟩
  have go {s s' : ℕ} (k : Keeps h loads U P d b o e y S s s' c)
      (a : s ≤ (Wire.isHash Λ T N F c).toNat + 256 * (Wire.isMessage Λ T N F c).toNat) (a' : s' ≤ 128 * (Wire.isMessage Λ T N F c).toNat) :
      Coupled (fun r r' => r.1 = r'.1 ∧ ∃ n, n + (m - (Wire.isHash Λ T N F c).toNat) + 256 * (m' - (Wire.isMessage Λ T N F c).toNat) ≤ q + 256 * M ∧
        Tie h P e n r.2 r'.2 ∧ (r'.2.1.named = false → (r'.2.1.seats h).round = 21)) 1
        ((Wire.isHash Λ T N F c).toNat * δ + (Wire.isMessage Λ T N F c).toNat * (256 * δ + 128 / 2 ^ 256))
        (left h loads U P d b o e y S c x) (right h loads U P d b o e y S c z) := by
    refine (k n x z tie waits).mono (fun r r' w => ⟨w.1, n + s, by omega, w.2⟩) le_rfl ?_
    rw [mul_add, ← add_assoc, ← mul_assoc, ← add_mul, ← mul_div_assoc _ (128 : ℝ≥0∞)]
    have small : n + s ≤ q + 256 * M := by omega
    refine add_le_add (mul_le_mul' ?_ (ENNReal.div_le_div_right (Nat.cast_le.2 small) _)) (ENNReal.div_le_div_right ?_ _)
    · exact_mod_cast a.trans_eq (by rw [mul_comm])
    · exact_mod_cast a'.trans_eq (mul_comm ..)
  rcases c with (c | c | c | ⟨i, a⟩ | i | c | ⟨j, c⟩) | σ
  exacts [go (move c) (Nat.zero_le _) (Nat.zero_le _), go (stream c) (Nat.zero_le _) (Nat.zero_le _), go (hash c) le_rfl (Nat.zero_le _),
    go (orders Λ T N h loads E F U P d b o e y st keep fit zero i a) le_rfl le_rfl, go (fall i) (Nat.zero_le _) (Nat.zero_le _),
    go (look c) (Nat.zero_le _) (Nat.zero_le _), go (seat j c) (Nat.zero_le _) (Nat.zero_le _), go (name σ) (Nat.zero_le _) (Nat.zero_le _)]
theorem guards_of (lays : Lays) (plants : Plants) (couples : Couples) : RoundsBack.Guards := by
  intro Λ T N h loads E F U P d b o y l keep fit zero fell Y q M u u'
  have a := plants Λ T N h loads E F U P d b o y l keep fit zero fell Y q M u u'
  refine (mean_mono _ fun e _ => (mean_mono _ fun x _ => couples Λ T N h loads E F U P d b o y l keep fit zero fell e x Y q M u u').trans_eq
    (mean_add_const ..)).trans ((mean_add_const ..).trans_le ((add_le_add_left a _).trans ?_))
  rw [add_assoc]
  refine add_le_add (mean_mono _ fun e _ => lays Λ T N h loads E F U P d b o y l keep fit zero fell e Y) (le_of_eq ?_)
  rw [Keygen.Links.guesses, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv]
  ring
end Graupel.Adaptive.Keygen.RoundsBack.Guard
