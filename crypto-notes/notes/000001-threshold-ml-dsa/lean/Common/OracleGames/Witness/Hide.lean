import Common.OracleGames.Proof.HideTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Hide: witnesses and controls

The hosts here hold a uniform bit s, with a mark that says whether the one message has shown it. -/
noncomputable section
namespace Common.Hide.Wit
open Classical Function Finset
open scoped ENNReal

abbrev Below := Prog Unit (fun _ => Unit) Bool
abbrev Play (α : Type) := Player (fun _ : Unit => Bool) (fun _ : Bool => Bool) α
/-- The message shows s and sets the mark. -/
abbrev host (read : Bool → Bool × Bool → Bool → Below) (hit : Bool × Bool → Bool → Below) :
    Host (fun _ : Unit => Bool) (fun _ : Bool => Bool) (fun _ : Unit => Unit) :=
  ⟨Bool × Bool, fun _ => .pure (), .draw (unif Bool) fun s => .ret (s, false), fun _ s => .ret (s.1, s.1, true), read, hit⟩
/-- The oracle marks s in world true, and in both worlds once s is shown. -/
def marks (b : Bool) (s : Bool × Bool) (p : Bool) : Below := .ret ((b || s.2) && p == s.1)
/-- The set holds s until it is shown. -/
abbrev bit := host marks fun s p => .ret (!s.2 && p == s.1)
/-- A host whose set is empty although the worlds differ. -/
abbrev blind := host marks fun _ _ => .ret false
/-- A host whose worlds differ at each point, and whose test of the set is a coin. -/
abbrev tossed := host (fun b _ _ => .ret b) fun _ _ => .draw (unif Bool) .ret
/-- One call at false, whose answer is the output. -/
def probe : Play Bool := .ask (.ask false) .ret
/-- The message, and then a call at the shown point. -/
def shown : Play Bool := .ask (.send ()) fun s => .ask (.look s) .ret
def out (a : Bool) (_ : Bool × Bool) : Below := .ret a
abbrev Marked : Call Unit Bool → Bool := fun x => !x matches .send _

/-- All premises hold with μ = 1/2 and n = 1, and the gap meets the bound. -/
def Witness : Prop := bit.Ok ∧ Hidden bit (1 / 2) ∧ Law.Calls Marked probe 1 ∧
  chance bit true probe out - chance bit false probe out = 1 / 2 ∧ names bit (cut probe 0) = 1 / 2
/-- After the message the set is empty: the call finds the mark in both worlds, and its point counts for nothing. -/
def Shows : Prop := Law.Calls Marked shown 1 ∧ (∀ b, chance bit b shown out = 1) ∧ names bit (cut shown 0) = 0
/-- The bound fails with the third part of Ok left out, with a draw in hit, and with too small a count. -/
def Controls : Prop :=
  ((∀ b s p, NoDraw (blind.read b s p)) ∧ (∀ s p, NoDraw (blind.hit s p)) ∧
    ∑ i ∈ range 1, names blind (cut probe i) < |chance blind true probe out - chance blind false probe out|) ∧
  ((∀ b s p, NoDraw (tossed.read b s p)) ∧ (∀ g s p, fixed g (tossed.hit s p) = .pure false →
      fixed g (tossed.read true s p) = fixed g (tossed.read false s p)) ∧
    ∑ i ∈ range 1, names tossed (cut probe i) < |chance tossed true probe out - chance tossed false probe out|) ∧
  ¬ Law.Calls Marked probe 0 ∧
    ∑ i ∈ range 0, names bit (cut probe i) < |chance bit true probe out - chance bit false probe out|

theorem meanOf_bool (f : Bool → ℝ≥0∞) : meanOf (unif Bool) f = 2⁻¹ * (f false + f true) := by
  simp [meanOf, mul_add, add_comm]
theorem chance_host {α : Type} (read hit) (b : Bool) (D : Play α) (o) : chance (host read hit) b D o =
    (2⁻¹ * (val (host read hit) b D o (false, false) (fun _ => none) +
      val (host read hit) b D o (true, false) fun _ => none)).toReal :=
  congrArg ENNReal.toReal ((meanOf_bind ..).trans (meanOf_bool _))
theorem pure_true (a : Bool) : (PMF.pure a) true = if a then 1 else 0 := by cases a <;> simp
theorem after (P : Play (Option Bool)) (s : Bool) (T) : val bit false P (named bit) (s, true) T = 0 := by
  induction P with
  | ret o => cases o <;> exact pure_true _
  | draw p k ih => simp [val_draw, ih, meanOf]
  | ask x k ih => cases x <;> exact ih _
theorem before (P : Play (Option Bool)) (T) :
    val bit false P (named bit) (false, false) T + val bit false P (named bit) (true, false) T ≤ 1 := by
  induction P with
  | ret o =>
    rcases o with _ | _ | _
    · exact (congrArg₂ _ (pure_true false) (pure_true false)).trans_le (by simp)
    · exact (congrArg₂ _ (pure_true true) (pure_true false)).trans_le (by simp)
    · exact (congrArg₂ _ (pure_true false) (pure_true true)).trans_le (by simp)
  | draw p k ih =>
    rw [val_draw, val_draw, ← meanOf_add]
    exact (meanOf_mono fun b _ => ih b).trans (by simp [meanOf])
  | ask x k ih =>
    cases x with
    | send x => exact (congrArg₂ _ (after (k false) false T) (after (k true) true T)).trans_le (by simp)
    | ask p => exact ih false
    | look p => exact ih false
/-- The chance when the two values of s give the outputs a and a'. -/
theorem chance_of {α : Type} {read hit b} {D : Play α} {o} (a a' : Bool)
    (h : val (host read hit) b D o (false, false) (fun _ => none) = PMF.pure a true)
    (h' : val (host read hit) b D o (true, false) (fun _ => none) = PMF.pure a' true) :
    chance (host read hit) b D o = (a.toNat + a'.toNat) / 2 := by
  rw [chance_host, h, h']
  cases a <;> cases a' <;> norm_num [ENNReal.toReal_add]
theorem gap_marks (hit) : chance (host marks hit) true probe out - chance (host marks hit) false probe out = 1 / 2 := by
  rw [chance_of true false rfl rfl, chance_of false false rfl rfl]; norm_num
theorem witness : Witness := by
  refine ⟨⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g s p h => ?_⟩, fun P => ?_, ⟨le_rfl, fun _ => trivial⟩,
    gap_marks _, (chance_of true false rfl rfl).trans (by norm_num)⟩
  · have e : (!s.2 && p == s.1) = false := by simpa [fixed] using congrArg PMF.support h
    show PMF.pure ((true || s.2) && p == s.1) = PMF.pure ((false || s.2) && p == s.1)
    revert e; cases s.2 <;> cases (p == s.1) <;> simp
  · refine (chance_host ..).trans_le ((ENNReal.toReal_mono (b := 2⁻¹ * 1) (by simp) ?_).trans (by simp))
    exact mul_le_mul_right (before P _) _
theorem shows : Shows :=
  ⟨⟨le_rfl.trans (Nat.zero_le 1), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun b => by cases b <;> exact (chance_of true true rfl rfl).trans (by norm_num),
    (chance_of false false rfl rfl).trans (by norm_num)⟩
theorem controls : Controls := by
  have coin : (unif Bool).bind PMF.pure true = 2⁻¹ := by simp
  refine ⟨⟨fun _ _ _ => trivial, fun _ _ => trivial, ?_⟩, ⟨fun _ _ _ => trivial, fun g s p h => ?_, ?_⟩,
    fun h => absurd h.1 (by decide), ?_⟩
  · rw [gap_marks, sum_range_one, names, chance_of false false rfl rfl]; norm_num
  · exact absurd (coin.symm.trans (congrArg (fun l : PMF Bool => l true) h)) (by simp)
  · have e : names tossed (cut probe 0) = (2⁻¹ * (2⁻¹ + 2⁻¹ : ℝ≥0∞)).toReal :=
      (chance_host ..).trans (congrArg (fun x : ℝ≥0∞ => (2⁻¹ * x).toReal) (congrArg₂ _ coin coin))
    rw [sum_range_one, e, chance_of true true rfl rfl, chance_of false false rfl rfl, ENNReal.inv_two_add_inv_two]
    norm_num
  · rw [gap_marks]; norm_num
end Common.Hide.Wit
