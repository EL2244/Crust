import Graupel.Adaptive.Keygen.Proof.Unread
import Graupel.Keygen.Whole.Proof.Items
import Graupel.Keygen.Whole.Proof.Moduli
/-! # The game with one party: a false upload passes the checks with the chance of the experiment on two uniform coins -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Unread
open Graupel.Keygen.Whole (Names Coin Lead Others View layout)
open Graupel.Keygen.Checks (Upload Bits Weights)
open Graupel.Keygen.Whole.Late (late_seen)
open Graupel.Keygen.Whole.Items (one Slips Bounds soundness exists_bounds uploaded_congr late_two eq_of_seen mean_redraw total
  claims_injective projection_injective)
open scoped ENNReal
namespace Items
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {L : Lead} {R : Others} {ω : Fin 4 → Coin}
  {U : Upload layout} {b : Bits}

/-! ## What a run keeps -/
variable (T N L R) in
/-- The upload on the view of round 25. -/
def early (s : Solo) : Upload layout := upload T N L 0 R (s.at 25)
variable (h L R ω U b) in
/-- Party h has sent in round 25 with the upload U, and the table holds the bits b on the coin of that round. -/
def Past (u : Stage T N F × Answers) : Prop :=
  Good T N h F (L.whole ω R) u ∧ Sent 25 u.1 ∧ early T N L R u.1.2.1 = U ∧ u.2 (.inr (.projection (ω 1))) = some b
theorem past_put {u : Stage T N F × Answers} (hu : Past h L R ω U b u) {z} (e : u.2 z = none) (a) :
    Past h L R ω U b (u.1, written u.2 z a) := ⟨good_put hu.1 e a, hu.2.1, hu.2.2.1, grows_put e a _ _ hu.2.2.2⟩
variable (h L R ω) in
/-- The event at the last state. -/
def Event (u : Stage T N F) : Prop := FalseItem T N L ω R (u.2.1.holding N h u.1 (L.whole ω R))
variable {α : Type} {p : Prog (Solo.Call T N F ⊕ Names) (Tamper.Named (Solo.Call.Ans T N F) Names) α} {n : ℕ}
  {u : Stage T N F × Answers}
variable (h L R ω p u) in
/-- The chance of the event after the rest p of the caller, from the state u. -/
def chance : ℝ≥0∞ := mean (lawWith (served T N h F (L.whole ω R) R.keys) p u) fun r => ind (Event h L R ω r.2.1)
variable (H : Orders) (fit : Fit T N h)
include H fit
theorem past_step (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Past h L R ω U b u) :
    ∀ r ∈ (served T N h F (L.whole ω R) R.keys x u).support, Past h L R ω U b r.2 := fun r hr => by
  have later := later_step H fit x u hu.1 r hr
  obtain ⟨-, view, sent⟩ := later_fixed later hu.1 hu.2.1
  exact ⟨good_step H fit x u hu.1 r hr, sent, by rw [early, view]; exact hu.2.2.1, later.table _ _ hu.2.2.2⟩
theorem event_shut (hu : Good T N h F (L.whole ω R) u) {ι : ℕ} (a : 23 ≤ ι) (a' : ι ≤ 31) (op : ¬ Sent ι u.1) :
    ind (Event h L R ω u.1) = 0 :=
  ind_neg fun e => op (sent_of_last H fit hu (last_of_changed hu e.1.1) a a')

/-! ## The chance of a false item from a state -/
variable (H' : Tested)
include H'
/-- With both answers in the table, the event gives the tests on the fixed upload and the fixed projections. -/
theorem chance_last (hu : Past h L R ω U b u) (op : Sent 27 u.1) {x : Weights layout} (hx : u.2 (.inr (.claims (ω 2))) = some x) :
    chance h L R ω p u ≤ ind (Slips T U b (u.1.2.1.at 27).shown x) := by
  refine mean_le _ fun r hr => ind_mono fun ⟨⟨st, coin, forms⟩, sized, wrong⟩ => ?_
  have later := (later_run H fit p hu.1 r hr).2
  obtain ⟨good, -, up, hb⟩ := lawWith_inv (past_step H fit) p hu r hr
  have S := settled H fit good (last_of_changed good st)
  have a := S.kept 25 (by omega)
  have e : upload T N L ω R r.2.1.2.1.view = U :=
    (uploaded_congr L R ω 0 rfl (a.1 (by omega)).1.symm (a.2.1 le_rfl).symm).trans up
  have coin : r.2.1.2.1.view.coin = ω := coin
  have bits := S.answers.2.2.2.1
  have weights := S.answers.2.2.2.2.1
  rw [coin] at bits weights
  have shown : (r.2.1.2.1.at 27).shown = _ := (S.kept 27 (by omega)).2.2.2.1 le_rfl
  have passes := (H' T N L ω R _ _ _ (one_le_two.trans fit.1) S forms).2.1
  rw [e, Option.some.inj (bits.symm.trans hb), Option.some.inj (weights.symm.trans (later.table _ _ hx)), ← shown,
    (later_fixed later hu.1 op).2.1] at passes
  exact ⟨e ▸ sized, e ▸ wrong, passes⟩
theorem chance_claims (hu : Past h L R ω U b u) (op : Sent 27 u.1) {β : ℝ≥0∞} (hβ : Bounds T U b β) :
    chance h L R ω p u ≤ ind (u.2 (.inr (.claims (ω 2))) ≠ none) + β := by
  refine fresh p u _ (Event h L R ω) fun e => le_trans (mean_mono _ fun x _ => ?_) (hβ (u.1.2.1.at 27).shown)
  exact chance_last H fit H' (past_put hu e x) op (written_self ..)
/-- The coin of round 27 is read late. -/
theorem chance_second (hp : Law.Calls (fun _ => true) p n) (hu : ∀ d, Past h L R (update ω 2 d) U b u) {β : ℝ≥0∞}
    (hβ : Bounds T U b β) : mean (unif Coin) (fun d => chance h L R (update ω 2 d) p u) ≤ hit .claims u.2 + n * one + β := by
  have opens (n : ℕ) (t : Answers) : mean (unif Coin) (fun d => ind (t (.inr (.claims (update ω 2 d 2))) ≠ none) + β) ≤
      hit .claims t + n * one + β := by
    rw [mean_add_const]; exact add_le_add le_self_add le_rfl
  by_cases op : Sent 27 u.1
  · exact (mean_mono _ fun d _ => chance_claims H fit H' (hu d) op hβ).trans (opens n u.2)
  refine late_seen (h := fun d => served T N h F (L.whole (update ω 2 d) R) R.keys)
    (Inv := fun d => Past h L R (update ω 2 d) U b) (Op := fun u => Sent 27 u.1) (π := id)
    (Φ := fun n u => hit .claims u.2 + n * one + β)
    (Ψ := fun d _ y => ind (y.2 (.inr (.claims (update ω 2 d 2))) ≠ none) + β) (fun d => past_step H fit)
    (fun x u hu op d d' => ?_) (fun d x u n l _ => ?_) (fun n u _ => opens n u.2)
    (fun d p _ u _ hu op => chance_claims H fit H' hu op hβ) (fun a _ u hu op => ?_) hp hu op
  · have lt := round_lt (hu d).1 (by omega) op
    refine served_seen x u (agree fit (by omega) (by omega) rfl fun k hk ne => ?_)
    have : k ≠ 2 := fun e => by subst e; exact ne hk
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · rw [mean_add_const]; exact add_le_add (hit_falls claims_injective x u l) le_rfl
  · exact mean_le _ fun d _ => (event_shut H fit (hu d).1 (by omega) (by omega) op).le.trans zero_le
theorem chance_bits (hp : Law.Calls (fun _ => true) p n) (hu : ∀ d, Good T N h F (L.whole (update ω 2 d) R) u) (op : Sent 25 u.1) :
    mean (unif Coin) (fun d => chance h L R (update ω 2 d) p u) ≤
      ind (u.2 (.inr (.projection (ω 1))) ≠ none) + (hit .claims u.2 + n * one + soundness) := by
  by_cases e : u.2 (.inr (.projection (ω 1))) = none
  swap
  · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _).trans ((ind_pos e).ge.trans le_self_add)
  obtain ⟨β, hβ, small⟩ := exists_bounds Keygen.Whole.Moduli.fits (one_le_two.trans fit.1) (fit.2.1.trans fit.2.2.1)
    (early T N L R u.1.2.1)
  refine ((mean_congr _ fun d _ => served_early p u e fun s => ind (Event h L R (update ω 2 d) s)).trans (mean_comm ..)).le.trans
    (le_trans ?_ le_add_self)
  refine (mean_mono _ fun b _ => chance_second H fit H' hp (fun d => ⟨good_put (hu d) e b, op, rfl, written_self ..⟩) (hβ b)).trans ?_
  have same (b) : hit .claims (written u.2 (.inr (.projection (ω 1))) b) = hit .claims u.2 :=
    mean_congr _ fun c _ => by rw [written_ne _ (by simp)]
  simp only [same]
  rw [mean_add, mean_const]
  exact add_le_add le_rfl small
/-- The coin of round 25 is read late. -/
theorem chance_first (hp : Law.Calls (fun _ => true) p n)
    (hu : ∀ c d, Good T N h F (L.whole (update (update ω 1 c) 2 d) R) u) (op : ¬ Sent 25 u.1) :
    mean (unif Coin) (fun c => mean (unif Coin) fun d => chance h L R (update (update ω 1 c) 2 d) p u) ≤
      hit .projection u.2 + n * one + (hit .claims u.2 + n * one + soundness) := by
  refine late_two (h := fun c d => served T N h F (L.whole (update (update ω 1 c) 2 d) R) R.keys)
    (Inv := fun c d => Good T N h F (L.whole (update (update ω 1 c) 2 d) R)) (Op := fun u => Sent 25 u.1) (π := id)
    (Φ := fun n u => hit .projection u.2 + n * one + (hit .claims u.2 + n * one + soundness))
    (Ψ := fun c n y => ind (y.2 (.inr (.projection (update ω 1 c 1))) ≠ none) + (hit .claims y.2 + n * one + soundness))
    (fun c d => good_step H fit) (fun x u hu op c c' d => ?_)
    (fun x u hu op c d d' => eq_of_seen (Op := fun u => Sent 0 u.1) (π := id) (fun r hr => not_sent_zero (good_step H fit x u (hu c d) r hr))
      (fun r hr => not_sent_zero (good_step H fit x u (hu c d') r hr)) ?_)
    (fun c d x u n l => ?_) (fun n u => ?_) (fun c p n u hp hu op => chance_bits H fit H' hp hu op)
    (fun c d a u hu op => event_shut H fit hu (by omega) (by omega) op) hp hu op
  · have lt := round_lt (hu c d) (by omega) op
    refine served_seen x u (agree fit (by omega) (by omega) rfl fun k hk ne => ?_)
    obtain rfl : k = 0 := by omega
    rfl
  · have lt := round_lt (hu c d) (by omega) op
    refine served_seen x u (agree fit (by omega) (by omega) rfl fun k hk _ => ?_)
    have : k ≠ 2 := by omega
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · exact (mean_add ..).le.trans (add_le_add (hit_falls projection_injective x u l)
      ((mean_add_const ..).le.trans (add_le_add (hit_falls claims_injective x u l) le_rfl)))
  · rw [mean_add_const]; exact add_le_add le_self_add le_rfl
end Items

theorem itemCheck (H : Orders) (H' : Tested) : ItemCheck := fun T N h E F c B fit n hB => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => (mean_comm ..).le.trans (mean_le _ fun R _ => ?_)
  simp only [fun ω => mean_outcome B (fun _ => none) (Keygen.Whole.real κ f) ω R 0
    fun s => ind (FalseItem T N (Keygen.Whole.real κ f) ω R s)]
  rw [mean_redraw 2, mean_redraw 1, ← total]
  refine mean_le _ fun ω _ => (Items.chance_first H fit H' hB (fun c d => good_start H fit ..) Bool.noConfusion).trans ?_
  simp only [hit_none, zero_add, le_refl]
end Graupel.Adaptive.Keygen
