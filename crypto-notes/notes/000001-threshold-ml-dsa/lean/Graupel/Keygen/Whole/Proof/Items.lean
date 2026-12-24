import Graupel.Keygen.Whole.Proof.ItemsTools
import Graupel.Keygen.Whole.Proof.Orders
import Graupel.Keygen.Checks.Main
/-! # Key generation: a false upload passes the checks with the chance of the experiment on two uniform coins -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold _root_.Graupel.Keygen.Whole.Order Unread
open Checks (P' Upload Layout Bits Weights Shown)
open Late (late_seen)
open scoped ENNReal
namespace Items

/-! ## The best answer to the first coin -/
/-- A false upload passes all tests. -/
def Slips {L : Layout} (T : ℕ) (U : Upload L) (b : Bits) (S : Shown L) (x : Weights L) : Prop :=
  U.Sized ∧ U.False T ∧ Checks.Passes T U (fun _ => S) (b, x)
/-- The bound β on the chance over the second coin holds for all shown projections. -/
def Bounds {L : Layout} (T : ℕ) (U : Upload L) (b : Bits) (β : ℝ≥0∞) : Prop :=
  ∀ S, mean (unif (Weights L)) (fun x => ind (Slips T U b S x)) ≤ β
def soundness : ℝ≥0∞ := 2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ)
theorem exists_bounds {L : Layout} (fits : L.Fits) {T : ℕ} (h₁ : 1 ≤ T) (h₂ : T ≤ 128) (U : Upload L) :
    ∃ β : Bits → ℝ≥0∞, (∀ b, Bounds T U b (β b)) ∧ mean (unif Bits) β ≤ soundness := by
  choose answer best using fun b => exists_best (unif (Weights L)) (Slips T U b)
  refine ⟨_, best, ?_⟩
  by_cases h : U.Sized ∧ U.False T
  · refine le_trans ?_ (Checks.sound L T U answer fits h₁ h₂ h.1 h.2)
    refine le_trans ?_ (mean_unif_prod _).ge
    exact mean_mono _ fun b _ => mean_ind_mono _ fun x _ e => e.2.2
  · exact mean_le _ fun b _ => mean_le _ fun x _ => (ind_neg fun e => h ⟨e.1, e.2.1⟩).le.trans zero_le

/-! ## What a run keeps -/
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {w w' : Held} {lift : Party → RQ}
theorem sent_below {s : Run} {t : Answers} (h : Orderly T N C loads s t) {j : Party} {ι κ : ℕ} (a : 23 ≤ ι) (b : ι ≤ κ)
    (e : (s.sent j κ).isSome) : (s.sent j ι).isSome := by
  induction κ, b using Nat.le_induction with
  | base => exact e
  | succ κ b ih =>
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨v, hv, -⟩ := h.next j κ v' (a.trans b) hv
    exact ih (by rw [hv]; rfl)
/-- Until all honest parties have sent in round ι, no party is the last to send in a later round. -/
theorem not_last {u : Stage T N F × Answers} (hu : Good T N C loads w u) {ι : ℕ} (a : 23 ≤ ι) (b : ι ≤ 31)
    (op : ¬ Sent N C ι u.1.2.1) {i : Party} (hi : i ∈ honest N C)
    (all : ∀ j ∈ honest N C, j ≠ i → (u.1.2.1.sent j (u.1.2.1.round i + 1)).isSome) : u.1.2.1.round i < ι := by
  by_contra l
  refine op fun j hj => ?_
  by_cases e : j = i
  · exact e ▸ sent_below hu.1 a (le_min (not_lt.1 l) b) (hu.1.now i hi (a.trans (not_lt.1 l))).2
  · exact sent_below hu.1 a (by omega) (all j hj e)
/-- Two sums of shares that differ in coins of round ι or of later rounds agree until round ι is complete. -/
theorem agree {u : Stage T N F × Answers} (hu : Good T N C loads w u) {ι κ : ℕ} (a : 23 ≤ ι) (b : ι < 31)
    (op : ¬ Sent N C ι u.1.2.1) (e : w.1 = w'.1) (e' : ∀ k : Fin 4, 23 + 2 * k.val ≤ ι → 23 + 2 * k.val ≠ κ → w.2.2.1 k = w'.2.2.1 k) :
    Agree T N C w w' κ u.1.1 u.1.2.1 := fun i hi ne all j v =>
  have := not_last hu a b.le op hi all
  holding_share _ _ j v (by omega) e fun k hk => e' k (by omega) (by omega)
theorem not_sent_zero (fit : Fit T N C) {u : Stage T N F × Answers} (hu : Good T N C loads w u) : ¬ Sent N C 0 u.1.2.1 := fun h => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h _ (lead_mem fit))
  exact absurd (hu.1.range _ _ v hv).2.1 (by omega)
theorem good_put {u : Stage T N F × Answers} (hu : Good T N C loads w u) {z} (h : u.2 z = none) (a) :
    Good T N C loads w (u.1, put u.2 z a) := ⟨orderly_mono (grows_put h a) hu.1, hu.2⟩
theorem points_step (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Good T N C loads w u) (op : Sent N C 25 u.1.2.1) :
    ∀ r ∈ (served T N C loads F w lift x u).support, r.2.1.2.1.points T N C = u.1.2.1.points T N C := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have hm := (moved hy).1
  dsimp only
  generalize y.1.2.1 = n, y.1.2.2.1 = s at hm
  cases hm with
  | still => rfl
  | named σ h => rfl
  | step i x z hi h =>
    cases h with
    | sent v' a h hι hp =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (op i hi)
      have := (hu.1.range i 25 v hv).2.2.2
      have := h.range
      exact points_congr (note_draws ..) (note_streams ..) (h.named (by omega) ..) (h.extra (by omega) ..)
    | _ => rfl
variable (L : Lead) (R : Others)
theorem uploaded_congr (ω ω' : Fin 4 → Coin) {s s' : Run} {v v' : View} (hp : s.points T N C = s'.points T N C)
    (hc : v.came = v'.came) (ht : v.table = v'.table) : uploaded T N C L ω R s v = uploaded T N C L ω' R s' v' := by
  have a : v.opened = v'.opened := by unfold View.opened; rw [hc]
  have b : values L ω R v = values L ω' R v' := by unfold values View.shift View.gamma; rw [a, hc]; rfl
  unfold uploaded
  rw [hp, ht, a, b]
variable (T N C) in
/-- The upload on the view of round 25. -/
def early (s : Run) : Upload layout := uploaded T N C L 0 R s (s.at N C 25)
variable (T N C loads) in
/-- Round 25 is complete with the upload U, and the table holds the bits b on the coin of that round. -/
def Past (ω : Fin 4 → Coin) (U : Upload layout) (b : Bits) (u : Stage T N F × Answers) : Prop :=
  Good T N C loads (L.whole ω R) u ∧ Sent N C 25 u.1.2.1 ∧ early T N C L R u.1.2.1 = U ∧ u.2 (.inr (.projection (ω 1))) = some b
variable {L R} {ω : Fin 4 → Coin} {U : Upload layout} {b : Bits}
theorem past_step (H : Orders) (fit : Fit T N C) (x : Call T N F ⊕ Names) (u : Stage T N F × Answers)
    (hu : Past T N C loads L R ω U b u) :
    ∀ r ∈ (served T N C loads F (L.whole ω R) lift x u).support, Past T N C loads L R ω U b r.2 := fun r hr => by
  have later := later_step x u hu.1 r hr
  refine ⟨good_step H fit x u hu.1 r hr, fun j hj => ?_, Eq.trans ?_ hu.2.2.1, later.2.2 _ _ hu.2.2.2⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hu.2.1 j hj)
    rw [later.2.1 j 25 v hv]; rfl
  · rw [early, early, (later.fixed fit hu.1 hu.2.1).2]
    exact uploaded_congr L R 0 0 (points_step x u hu.1 hu.2.1 r hr) rfl rfl
theorem past_put {u : Stage T N F × Answers} (hu : Past T N C loads L R ω U b u) {z} (h : u.2 z = none) (a) :
    Past T N C loads L R ω U b (u.1, put u.2 z a) := ⟨good_put hu.1 h a, hu.2.1, hu.2.2.1, grows_put h a _ _ hu.2.2.2⟩

/-! ## The chance of a false item from a state -/
variable (L R) in
/-- The event at the last state. -/
def event (ω : Fin 4 → Coin) (u : Stage T N F) : ℝ≥0∞ :=
  ind (FalseItem T N C L ω R (u.2.1.holding N C u.1 (L.whole ω R)))
theorem event_shut (H : Orders) (fit : Fit T N C) {u : Stage T N F × Answers} (hu : Good T N C loads (L.whole ω R) u) {ι : ℕ}
    (a : 23 ≤ ι) (b : ι ≤ 31) (op : ¬ Sent N C ι u.1.2.1) : event (C := C) L R ω u.1 = 0 :=
  ind_neg fun e => op (sent_of_settled (settled H fit hu e.1.1) a b)
variable {α : Type} {p : Prog (Call T N F ⊕ Names) (Tamper.Named (Call.Ans T N F) Names) α} {n : ℕ} {u : Stage T N F × Answers}
variable (C loads L R lift ω p u) in
/-- The chance of the event after the rest p of the adversary, from the state u. -/
def chance : ℝ≥0∞ := mean (lawWith (served T N C loads F (L.whole ω R) lift) p u) fun r => event (C := C) L R ω r.2.1
theorem chance_fresh (z : Oracle ⊕ Stream) {β : ℝ≥0∞}
    (h : u.2 z = none → mean (dist z) (fun a => chance C loads lift L R ω p (u.1, put u.2 z a)) ≤ β) :
    chance C loads lift L R ω p u ≤ ind (u.2 z ≠ none) + β := by
  by_cases e : u.2 z = none
  · exact ((served_early p u e _).le.trans (h e)).trans le_add_self
  · exact (mean_le_one _ fun _ => ind_le_one _).trans ((ind_pos e).ge.trans le_self_add)
/-- With both answers in the table, the event gives the tests on the fixed upload and the fixed projections. -/
theorem chance_last (H : Orders) (H' : Tested) (fit : Fit T N C) (hu : Past T N C loads L R ω U b u) (op : Sent N C 27 u.1.2.1)
    {x : Weights layout} (hx : u.2 (.inr (.claims (ω 2))) = some x) :
    chance C loads lift L R ω p u ≤ ind (Slips T U b (u.1.2.1.at N C 27).shown x) := by
  refine mean_le _ fun r hr => ind_mono fun ⟨⟨st, coin, forms⟩, sized, wrong⟩ => ?_
  have later := (later_run H fit p hu.1 r hr).2
  obtain ⟨good, -, up, hb⟩ := lawWith_inv (past_step H fit) p hu r hr
  have S := settled H fit good st
  have a := S.kept 25 (by omega)
  have e : uploaded T N C L ω R (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)) (r.2.1.2.1.at N C 31) = U :=
    (uploaded_congr L R ω 0 rfl (a.1 (by omega)).1.symm (a.2.1 le_rfl).symm).trans up
  have coin : (r.2.1.2.1.at N C 31).coin = ω := coin
  have bits := S.answers.2.2.2.1
  have weights := S.answers.2.2.2.2.1
  rw [coin] at bits weights
  have shown : (r.2.1.2.1.at N C 27).shown = _ := (S.kept 27 (by omega)).2.2.2.1 le_rfl
  have passes := (H'.2 T N C L ω R _ _ _ fit S forms).2.1
  rw [e, Option.some.inj (bits.symm.trans hb), Option.some.inj (weights.symm.trans (later.2.2 _ _ hx)), ← shown,
    (later.fixed fit hu.1 op).2] at passes
  exact ⟨e ▸ sized, e ▸ wrong, passes⟩
theorem chance_claims (H : Orders) (H' : Tested) (fit : Fit T N C) (hu : Past T N C loads L R ω U b u) (op : Sent N C 27 u.1.2.1)
    {β : ℝ≥0∞} (hβ : Bounds T U b β) : chance C loads lift L R ω p u ≤ ind (u.2 (.inr (.claims (ω 2))) ≠ none) + β := by
  refine chance_fresh _ fun e => le_trans (mean_mono _ fun x _ => ?_) (hβ (u.1.2.1.at N C 27).shown)
  exact chance_last H H' fit (past_put hu e x) op (put_self ..)
theorem falls {g : Coin → Stream} (hg : Injective g) (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) (l : true.toNat ≤ n) :
    mean (served T N C loads F w lift x u) (fun r => hit g r.2.2 + (n - true.toNat : ℕ) * one) ≤ hit g u.2 + n * one := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [mean_add_const, Nat.add_sub_cancel, Nat.cast_add, add_mul, add_comm (_ * _), ← add_assoc]
  simpa using add_le_add (hit_step hg x u) le_rfl
theorem claims_injective : Injective Stream.claims := fun _ _ => Stream.claims.inj
theorem projection_injective : Injective Stream.projection := fun _ _ => Stream.projection.inj
/-- The coin of round 27 is read late. -/
theorem chance_second (H : Orders) (H' : Tested) (fit : Fit T N C) (hp : Law.Calls (fun _ => true) p n)
    (hu : ∀ d, Past T N C loads L R (update ω 2 d) U b u) {β : ℝ≥0∞} (hβ : Bounds T U b β) :
    mean (unif Coin) (fun d => chance C loads lift L R (update ω 2 d) p u) ≤ hit .claims u.2 + n * one + β := by
  have opens (n : ℕ) (t : Answers) : mean (unif Coin) (fun d => ind (t (.inr (.claims (update ω 2 d 2))) ≠ none) + β) ≤
      hit .claims t + n * one + β := by
    rw [mean_add_const]; exact add_le_add le_self_add le_rfl
  by_cases op : Sent N C 27 u.1.2.1
  · exact (mean_mono _ fun d _ => chance_claims H H' fit (hu d) op hβ).trans (opens n u.2)
  refine late_seen (h := fun d => served T N C loads F (L.whole (update ω 2 d) R) lift)
    (Inv := fun d => Past T N C loads L R (update ω 2 d) U b) (Op := fun u => Sent N C 27 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun n u => hit .claims u.2 + n * one + β)
    (Ψ := fun d _ y => ind (y.2 (.inr (.claims (update ω 2 d 2))) ≠ none) + β) (fun d => past_step H fit)
    (fun x u hu op d d' => served_seen x u (agree (hu d).1 (by omega) (by omega) op rfl fun k _ ne => ?_))
    (fun d x u n l _ => ?_) (fun n u _ => opens n u.2) (fun d p _ u _ hu op => chance_claims H H' fit hu op hβ)
    (fun a _ u hu op => ?_) hp hu op
  · have : k ≠ 2 := fun e => ne (e ▸ rfl)
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · rw [mean_add_const]; exact add_le_add (falls claims_injective x u l) le_rfl
  · exact mean_le _ fun d _ => (event_shut H fit (hu d).1 (by omega) (by omega) op).le.trans zero_le
theorem chance_bits (H : Orders) (H' : Tested) (fit : Fit T N C) (hp : Law.Calls (fun _ => true) p n)
    (hu : ∀ d, Good T N C loads (L.whole (update ω 2 d) R) u) (op : Sent N C 25 u.1.2.1) :
    mean (unif Coin) (fun d => chance C loads lift L R (update ω 2 d) p u) ≤
      ind (u.2 (.inr (.projection (ω 1))) ≠ none) + (hit .claims u.2 + n * one + soundness) := by
  by_cases e : u.2 (.inr (.projection (ω 1))) = none
  swap
  · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _).trans ((ind_pos e).ge.trans le_self_add)
  obtain ⟨β, hβ, small⟩ := exists_bounds H'.1 (Nat.zero_lt_of_lt fit.2.2) (fit.1.trans fit.2.1) (early T N C L R u.1.2.1)
  refine ((mean_congr _ fun d _ => served_early p u e _).trans (mean_comm ..)).le.trans (le_trans ?_ le_add_self)
  refine (mean_mono _ fun b _ => chance_second H H' fit hp (fun d => ⟨good_put (hu d) e b, op, rfl, put_self ..⟩) (hβ b)).trans ?_
  have same (b) : hit .claims (put u.2 (.inr (.projection (ω 1))) b) = hit .claims u.2 :=
    mean_congr _ fun c _ => by rw [put_ne _ (by simp)]
  simp only [same]
  rw [mean_add, mean_const]
  exact add_le_add le_rfl small
/-- The coin of round 25 is read late. -/
theorem chance_first (H : Orders) (H' : Tested) (fit : Fit T N C) (hp : Law.Calls (fun _ => true) p n)
    (hu : ∀ c d, Good T N C loads (L.whole (update (update ω 1 c) 2 d) R) u) (op : ¬ Sent N C 25 u.1.2.1) :
    mean (unif Coin) (fun c => mean (unif Coin) fun d => chance C loads lift L R (update (update ω 1 c) 2 d) p u) ≤
      hit .projection u.2 + n * one + (hit .claims u.2 + n * one + soundness) := by
  refine late_two (h := fun c d => served T N C loads F (L.whole (update (update ω 1 c) 2 d) R) lift)
    (Inv := fun c d => Good T N C loads (L.whole (update (update ω 1 c) 2 d) R)) (Op := fun u => Sent N C 25 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun n u => hit .projection u.2 + n * one + (hit .claims u.2 + n * one + soundness))
    (Ψ := fun c n y => ind (y.2 (.inr (.projection (update ω 1 c 1))) ≠ none) + (hit .claims y.2 + n * one + soundness))
    (fun c d => good_step H fit)
    (fun x u hu op c c' d => served_seen x u (agree (hu c d) (by omega) (by omega) op rfl fun k l ne => ?_))
    (fun x u hu op c d d' => eq_of_seen (fun r hr => not_sent_zero fit (good_step H fit x u (hu c d) r hr))
      (fun r hr => not_sent_zero fit (good_step H fit x u (hu c d') r hr))
      (served_seen x u (agree (hu c d) (by omega) (by omega) op rfl fun k l _ => ?_)))
    (fun c d x u n l => ?_) (fun n u => ?_) (fun c p n u hp hu op => chance_bits H H' fit hp hu op)
    (fun c d a u hu op => event_shut H fit hu (by omega) (by omega) op) hp hu op
  · obtain rfl : k = 0 := by omega
    rfl
  · have : k ≠ 2 := by omega
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · exact (mean_add ..).le.trans (add_le_add (falls projection_injective x u l)
      ((mean_add_const ..).le.trans (add_le_add (falls claims_injective x u l) le_rfl)))
  · rw [mean_add_const]; exact add_le_add le_self_add le_rfl
theorem one_eq : one = .ofReal (1 / P' ^ 12) := by
  have card (p : ℕ) [NeZero p] : Fintype.card (Fin 4 → Fin 3 → ZMod p) = p ^ 12 := by simp [← pow_mul]
  have : Fintype.card Coin = P' ^ 12 := card Moulin.P
  rw [one, this, one_div, ENNReal.ofReal_inv_of_pos (by unfold P'; positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast]
theorem total (n : ℕ) : n * one + (n * one + soundness) =
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 * n / P' ^ 12) := by
  rw [one_eq, soundness, show (2 * n / P' ^ 12 : ℝ) = n * (1 / P' ^ 12) + n * (1 / P' ^ 12) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  ring
end Items

theorem itemCheck (H : Orders) (H' : Tested) : ItemCheck := fun T N C loads E F A n fit hA => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => (mean_comm ..).le.trans (mean_le _ fun R _ => ?_)
  simp only [fun ω => mean_outcome (lift := 0) A (fun _ => none) (real κ f) ω R fun s => ind (FalseItem T N C (real κ f) ω R s)]
  rw [Items.mean_redraw 2, Items.mean_redraw 1, ← Items.total]
  refine mean_le _ fun ω _ => (Items.chance_first H H' fit hA (fun c d => good_start H fit _ R _) (not_sent_start fit _ R 25)).trans ?_
  simp only [Items.hit, ne_eq, not_true, ind_false, mean_const, zero_add, le_refl]
end Graupel.Keygen.Whole
