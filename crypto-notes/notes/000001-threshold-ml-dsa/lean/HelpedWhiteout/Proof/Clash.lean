import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.ClashCount
/-! # Two requests with one digest, or two messages with one `μ`, are a collision among the game's own calls -/
noncomputable section
namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ}
namespace Clash

/-! ## Marks -/
/-- The first 64 bytes of an answer. -/
def head : (z : Point G) → z.Ans → Bytes | .h _, o => take 64 o | .order _, d => List.ofFn d | _, _ => []
theorem mass_take (t : Bytes) : (unif Out).toOuterMeasure {o | take 64 o = t} ≤ .ofReal (1 / 2 ^ 512) := by
  refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by norm_num) {t} 1 (by simp)).trans (le_of_eq ?_))
  · rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    dsimp only
    by_cases e : take 64 o = t
    · rw [Set.indicator_of_mem (by exact e), ind_pos (by exact e), mul_one]
    · rw [Set.indicator_of_notMem (by exact e), ind_neg (by exact e), mul_zero]
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
set_option exponentiation.threshold 600 in
theorem mass_list (t : Bytes) : (unif Dig).toOuterMeasure {d | List.ofFn d = t} ≤ .ofReal (1 / 2 ^ 512) := by
  rcases Set.eq_empty_or_nonempty {d : Dig | List.ofFn d = t} with e | ⟨d, e⟩
  · rw [e]; simp
  · rw [show {d : Dig | List.ofFn d = t} = {d} from Set.eq_singleton_iff_unique_mem.2
      ⟨e, fun d' e' => List.ofFn_injective (Eq.trans e' (Eq.symm e))⟩, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]
    simp; norm_num
theorem spread (E : Event G w) : Spread (flat E) watch head (1 / 2 ^ 512) := by
  intro z z' y' hz _ _
  cases z <;> cases hz
  exacts [mass_take _, mass_list _]

/-! ## The points that the last step reads -/
def point (tr : Bytes) : Entry G → Point G | .dealt _ b _ _ => .order b.toOrder | .bound _ _ msg _ => .h (tr ++ msg) | _ => .h []
def points (f : Output w) (s : Whole G) : List (Point G) := .h (s.1.2 ++ f.msg) :: s.2.1.log.map (point s.1.2)
theorem ending_on {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (c : Z → Bool) (pts : α → σ → List Z)
    (fin : Bool → Seen V → Prop) : (Game.on ν f h l).ending c pts fin = Game.on ν f h fun a s => l a s >>= fun b => (fun u => decide (fin b u)) <$> reads ((pts a s).filter c) := by
  unfold Game.ending Game.on
  congr 1; funext a s
  exact ((Hop.via_bind ..).trans (congrArg _ (funext fun _ => Hop.via_map ..))).symm
theorem noDraw_reads {Z : Type} {V : Z → Type} (l : List Z) : NoDraw (reads l : Prog Z V _) := by
  induction l with
  | nil => trivial
  | cons z l ih => exact fun _ => noDraw_map _ ih
variable (g : (z : Point G) → z.Ans)
/-- At the table `g`, the state holds the true `tr`, and each digest in the log is the value at its point. -/
def Faithful (s : Whole G) : Prop :=
  s.1.2 = take 64 (g (.h (PK.of s.1.1.a s.1.1.t).encode)) ∧ ∀ e ∈ s.2.1.log, Good (fun z r => g z = r) s.1.2 e
theorem apart_of {f : Output w} {s : Whole G} (t : Faithful g s) (a : Hop.Apart head (((points f s).filter watch).map fun z => ⟨z, g z⟩)) :
    Apart s.2.1 ∧ OneMessage f (fun i => readAt (fun y => g (.h y)) (.of s.1.1.a s.1.1.t) f.msg (f.sig i)) s.2.1 := by
  have two {z z'} (m : z ∈ points f s) (m' : z' ∈ points f s) (c : watch z) (c' : watch z') (e : head z (g z) = head z' (g z')) : z = z' :=
    a _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m, c⟩)) _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m', c'⟩)) e
  have at' {e} (m : e ∈ s.2.1.log) : point s.1.2 e ∈ points f s := .tail _ (List.mem_map_of_mem m)
  refine ⟨fun j b sv o j' b' sv' o' m m' e => ?_, fun i b msg rq m k e => ?_⟩
  · have := two (at' m') (at' m) rfl rfl (congrArg List.ofFn (Eq.trans (t.2 _ m') (e.trans (Eq.symm (t.2 _ m)))))
    obtain ⟨r, d⟩ := b; obtain ⟨r', d'⟩ := b'
    cases Point.order.inj this; cases e; rfl
  · obtain ⟨_, rfl, e'⟩ := t.2 _ m
    refine List.append_cancel_left (Point.h.inj (two (at' m) (.head _) rfl rfl (e'.symm.trans (e.trans ?_))))
    simp only [readAt, head]; rw [← t.1]
theorem ending_le (𝒜 : Adversary G w) (E : Event G w) :
    ((flat E).ending watch points fun b l => b ∧ Hop.Apart head l).chance 𝒜 ≤
      (flat fun f ok x s => E f ok x s ∧ Apart s ∧ OneMessage f x s).chance 𝒜 := by
  refine le_of_eq_of_le (congrArg (Game.chance · 𝒜) (ending_on Point.law opening moves (closing E) watch points
    fun b l => b ∧ Hop.Apart head l)) ?_
  refine on_le Point.law (fun g s t => s = t ∧ Faithful g s) (fun g F F' h => avg_le_avg fun y m => h y.1 y.2 _ ⟨rfl, ?_⟩)
    (fun g x s t F F' ⟨e, r⟩ h => e ▸ avg_le_avg fun y m => h y.1 y.2 _ ⟨rfl, ?_⟩) (fun g f s t ⟨e, r⟩ => ?_) 𝒜
  · obtain ⟨e, _, rfl, e'⟩ := along_opening.fixed y m
    exact ⟨e', by simp [e]⟩
  · obtain ⟨e, l, e', -, new⟩ := (along_moves x s).fixed y m
    rw [Faithful, e, e']
    exact ⟨r.1, fun u m => (List.mem_append.1 m).elim (new u) (r.2 u)⟩
  · subst e
    have nd (E : Event G w) : NoDraw (closing E f s) := noDraw_map _ (noDraw_verified (fun _ => noDraw_call _) ..)
    rw [fixed_eval g (noDraw_bind (nd _) fun _ => noDraw_map _ (noDraw_reads _)), fixed_eval g (nd _), PMF.pure_apply, PMF.pure_apply]
    simp only [closing, eval_bind, eval_map, eval_reads, eval_verified, askH, eval_call, true_eq_decide_iff, decide_eq_true_eq]
    split_ifs with a b
    · rfl
    · exact (b ⟨a.1, apart_of g r a.2⟩).elim
    all_goals exact zero_le
theorem profile (E : Event G w) : (flat E).Profile Move.isAsk (fun _ => false) fun _ => 1 := fun x s hx => by
  cases x with
  | ask z => exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side z le_rfl⟩
  | _ => cases hx
end Clash
open Clash
theorem clashes : Clashes := fun G w qS 𝒜 v E sends bounds => by
  have cut := ((collides _ _ _ _ (flat E) Move.isAsk watch 𝒜).2 v 1 (6 * (qS + 1) + 7 * w) (profile E) bounds).1 _ head _
    (by positivity) (spread E)
  rw [odds_flat, odds_flat]
  refine (cut.2 points ?_).2.trans (add_le_add (ending_le 𝒜 E) le_rfl)
  refine own_flat sends E fun f s => calls_add (calls_lower (Law.calls_map.2 (calls_verified (fun _ => calls_one _) ..))) fun _ =>
    Law.calls_map.2 (calls_lower (Law.calls_mono (calls_reads _) ((List.length_filter_le ..).trans ?_)))
  simp [points]
end HelpedWhiteout.Plan
