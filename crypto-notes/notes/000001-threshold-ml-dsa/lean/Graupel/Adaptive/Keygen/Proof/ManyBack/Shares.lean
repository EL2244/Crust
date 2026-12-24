import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.ManyBack.Costs
import Graupel.Adaptive.Keygen.Proof.NetBack.Shares
/-! # Part (b) for many key generations: the shares of the cells lie inside the forgers for the numbers of sessions -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Moulin.Engine (Crs Trapdoor Q0 learning)
open Moulin.Engine.End (stringP plantP lawM_string)
open Graupel.Keygen.Whole (Made lead)
open Net (Seat Base)
open Many (Target)
open Back (lowered)
open NetBack (strings Kernel Kernels lower trapdoors total_blind sure_three lowered_eq wins_draws)
open After.Exact
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}
  {A : Adversary T N D F}

theorem dummy_blind (s π y pick keep κ) :
    dummy T N loads D F c n s (update π h y) (· = h) pick keep κ A = dummy T N loads D F c n s π (· = h) pick keep κ A := by
  have old (P d b o) : NetBack.answer T N loads D F n P d b o s (update π h y) (· = h) = NetBack.answer T N loads D F n P d b o s π (· = h) := by
    unfold NetBack.answer; rw [total_blind]
  have e (P d b o) : answer T N loads D F n P d b o s (update π h y) (· = h) pick = answer T N loads D F n P d b o s π (· = h) pick := by
    funext x u
    rcases x with ((x | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j) | z) | x <;> simp only [answer, old]
  unfold dummy; simp only [e]

/-! ## Means over strings -/
variable (loads c n A) in
/-- The chance below the run on dummy secrets, in the mean over these secrets. -/
def below (who : Seat N → Prop) (pick : ℕ → Net.Digest N → Prop) (keep : Finset Party → Option (Net.Digest N) → Prop) (s : Crs (Base N))
    (π : Trapdoor (Base N)) : ℝ≥0∞ := mean (given Made.law (·.bit = 1)) fun κ => lowered T N F c κ (dummy T N loads D F c n s π who pick keep κ A)
theorem below_le_one (who pick keep s π) : below loads c n A who pick keep s π ≤ 1 := mean_le_one _ fun _ => Back.game_le_one ..
variable (loads c n A) in
/-- The same on a string with trapdoors at all places, for any short reading. -/
def full (pick : ℕ → Net.Digest N → Prop) (keep : Finset Party → Option (Net.Digest N) → Prop) : ℝ≥0∞ := mean (stringP (Base N)) fun s =>
  mean (plantP (Base N) (gauss 3.2 0)) fun π => below loads c n A (fun _ => True) pick keep (NetBack.planted s π fun _ _ => True) π
theorem full_ne_top (pick keep) : full loads c n A pick keep ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..)
variable (loads c n A h m) in
/-- The run on the reading of h that keeps the cell (h, m). -/
def own := below loads c n A (· = h) (fun _ => Target N h m) fun C d => lead N C = h.party ∧ d.isSome
variable (loads c n A h m) in
def part := full loads c n A (fun _ => Target N h m) fun C d => lead N C = h.party ∧ d.isSome
theorem solver_eq (g x) : NetBack.Hop.sure (toTrapdoor T N loads D F c n h m g A x) = NetBack.Hop.given' h (own loads c n h m A) g x := by
  unfold toTrapdoor
  rw [sure_three, lawM_string, NetBack.Hop.trapdoors_law]
  simp only [NetBack.Hop.given', own, below, lowered_eq]
variable (hosts : Back.Hosts) (room : T ≤ N) (most : N ≤ 128) (lt : h.val < T)
include hosts room most lt
theorem gathered (gathers : Gathers) : Back.portion T N h.party F c (soloist T N loads D F c n h m A) ≤
    NetBack.Hop.upTo h (own loads c n h m A) 0 + .ofReal (2 ^ (-200 : ℝ)) := by
  have one (κ) : lowered T N F c κ (Back.trueAll T N h.party F c (soloist T N loads D F c n h m A) κ) ≤ (mean (strings N h) fun y =>
      lowered T N F c κ (dummy T N loads D F c n y.1 y.2 (· = h) (fun _ => Target N h m) (fun C d => lead N C = h.party ∧ d.isSome) κ A)) +
        .ofReal (2 ^ (-200 : ℝ)) := by
    obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
    simp only [host]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun y l => gathers T N loads D E F c n h m A κ U y.2 y.1 room most lt (start y l)
  refine (mean_mono _ fun κ _ => one κ).trans ((mean_add_const ..).trans_le (add_le_add_left (le_of_eq ?_) _))
  rw [mean_comm, strings, mean_bind, lawM_string, NetBack.Hop.trapdoors_law]
  simp only [mean_map, NetBack.Hop.upTo, own, below, Nat.not_lt_zero, or_false]
theorem wider (widens : Widens) (kernels : Kernels) :
    NetBack.Hop.upTo h (own loads c n h m A) 32 ≤ part loads c n h m A + .ofReal (2 ^ (-200 : ℝ)) := by
  have all := kernels N
  rw [lawM_string] at all
  simp only [NetBack.Hop.upTo, Fin.is_lt, or_true]
  refine (mean_le_add_bad _ (B := fun s => ¬ Kernel s) (fun s => mean_le_one _ fun _ => below_le_one ..) fun s _ k =>
    mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_).trans (add_le_add_right all _)
  obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
  simp only [host]
  exact mean_mono _ fun y l => widens T N loads D E F c n h m A κ U y.2 y.1 _ π room most lt (start y l) (not_not.1 k)
/-- The share of one cell. -/
theorem share_le (gathers : Gathers) (widens : Widens) (kernels : Kernels) {a : ℝ}
    (rows : ∑ g, learning 16 Q0 6 6 (toTrapdoor T N loads D F c n h m g A) ≤ a) :
    (Back.portion T N h.party F c (soloist T N loads D F c n h m A)).toReal ≤ (part loads c n h m A).toReal + a + 2 * 2 ^ (-200 : ℝ) := by
  have top (g) : NetBack.Hop.upTo h (own loads c n h m A) g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => below_le_one ..)
  have plus {x y : ℝ≥0∞} (t : y ≠ ⊤) (l : x ≤ y + .ofReal (2 ^ (-200 : ℝ))) : x.toReal ≤ y.toReal + 2 ^ (-200 : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, ENNReal.ofReal_ne_top⟩) l
    rwa [ENNReal.toReal_add t ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  have a := plus (top 0) (gathered (A := A) (loads := loads) (c := c) (n := n) (m := m) hosts room most lt gathers)
  have b := NetBack.Hop.rows_le h (φ := own loads c n h m A) (fun s π y => by simp only [own, below, dummy_blind]) solver_eq
  have d := plus (y := part loads c n h m A) (full_ne_top _ _) (wider (A := A) (loads := loads) (c := c) (n := n) (m := m) hosts room most lt widens kernels)
  linarith
omit hosts lt in
attribute [local irreducible] Law.Calls Leaves dummy in
/-- The run for the session with number k ends in a key-only forgery. -/
theorem full_le (ends : Back.Ends) (pos : 1 ≤ T) {qH M : ℕ} (u : Counted T N D F A qH M)
    (top : Back.reach (qH + 16400 * M) (M + 1) ≤ 2 ^ 256) (k : ℕ) :
    (full loads c n A (fun j _ => j = k) fun _ _ => True).toReal ≤ Back.core c (oblivious T N loads D F c n k A) := by
  have c0 : 0 ≤ Back.factor c.late := by unfold Back.factor; split_ifs <;> positivity
  let K (κ : Made) (s π) : Ladder.KeyOnly .rom := (Back.toForger c.late).run (lower T N F κ
    (dummy T N loads D F c n (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun j _ => j = k) (fun _ _ => True) κ A))
  have one (κ s π) : lowered T N F c κ (dummy T N loads D F c n (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun j _ => j = k)
      (fun _ _ => True) κ A) ≤ .ofReal (Back.factor c.late) * wins (K κ s π) + .ofReal (2 ^ (-197 : ℝ)) := by
    have few (i) := (Back.central_costs pos room most (Back.reseeded_bounded (dummy_bounded (loads := loads) (c := c) (n := n) u
      (NetBack.planted s π fun _ _ => True) π (fun _ => True) (fun j _ => j = k) (fun _ _ => True) κ)) (fun _ => ringElement κ.ok) 1 1 1 i).calls
        (c := fun _ => true) Back.marks_le
    exact (ENNReal.ofReal_le_ofReal (ends c.late _ _ (calls_fresh (After.calls_tableless (D := Back.exactly) few))
      (hinted_fresh (hinted_core (Back.central_hinted _))) top (short_fresh (short_core _)))).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_mul c0).le _))
  have law : wins (oblivious T N loads D F c n k A) = mean (stringP (Base N)) fun s => mean (plantP (Base N) (gauss 3.2 0)) fun π =>
      mean (given Made.law (·.bit = 1)) fun κ => wins (K κ s π) := by
    refine (wins_draw _ fun κ i => Moulin.Engine.draws Moulin.Engine.crs >>= fun s => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
      (Eq.trans (congrArg (mean _) (funext fun κ => (wins_draws _ fun s i => Moulin.Engine.draws (trapdoors N) >>= fun π => K κ s π i).trans
        (congrArg (mean _) (funext fun s => wins_draws _ (K κ s))))) ?_)
    rw [lawM_string, NetBack.Hop.trapdoors_law, mean_comm]
    exact congrArg _ (funext fun s => mean_comm ..)
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)) ?_
  refine (mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => one κ s π).trans ?_
  simp only [mean_add_const, mean_mul]
  rw [← law]
  exact (add_le_add_left (ENNReal.ofReal_mul c0).ge _).trans (ENNReal.ofReal_add (mul_nonneg c0 (Env.pr_nonneg ..)) (by positivity)).ge
omit lt in
attribute [local irreducible] dummy in
/-- All cells. -/
theorem shares_le (sorts : Sorts) (ends : Back.Ends) (pos : 1 ≤ T) {qH M : ℕ} (u : Counted T N D F A qH M)
    (top : Back.reach (qH + 16400 * M) (M + 1) ≤ 2 ^ 256) :
    ∑ x ∈ ({h : Seat N | h.val < T} : Finset _) ×ˢ range n, (part loads c n x.1 x.2 A).toReal ≤
      ∑ k ∈ range n, Back.core c (oblivious T N loads D F c n k A) := by
  refine le_trans ?_ (sum_le_sum fun k _ => full_le room most ends pos u top k)
  rw [← ENNReal.toReal_sum fun _ _ => full_ne_top _ _, ← ENNReal.toReal_sum (f := fun x : Seat N × ℕ => part loads c n x.1 x.2 A) fun _ _ => full_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => full_ne_top _ _) ?_
  rw [sum_product]
  simp only [part, full, below, ← mean_sum]
  refine mean_mono _ fun s _ => mean_mono _ fun π _ => mean_mono _ fun κ _ => ?_
  obtain ⟨U, μ, start, host⟩ := hosts T N E F c κ
  simp only [host, ← mean_sum]
  exact mean_mono _ fun y l => sorts T N loads D E F c n A κ U y.2 y.1 _ π pos room most (start y l)
end Graupel.Adaptive.Keygen.ManyBack
