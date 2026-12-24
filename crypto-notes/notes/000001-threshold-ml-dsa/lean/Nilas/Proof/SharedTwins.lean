import Nilas.Proof.SharedPlan
import Nilas.Proof.Collides
import Nilas.Proof.BoxKeys
/-! # Two lists with one hash -/
noncomputable section
namespace Nilas.Shared
open Common Common.Hop ShortLived Classical Function Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b : ℕ}

variable (P I) in
/-- The test of `twin`, as a verdict. -/
def twinB (x : (Rho × Mat) × Output I × State P I) : Code I.PK P.b Bool := (fun e : Prop => decide e) <$> twin P I x
def isList : Point IK b → Bool | .list _ => true | _ => false
/-- The hash of a list. -/
def listMark : (x : Point IK b) → x.Ans → Dig | .list _, d => d | _, _ => 0
theorem noDraw_twinB (x) : NoDraw (twinB P I x) := fun _ _ => trivial
theorem twin_logged (g : (x : Point I.PK P.b) → x.Ans) (x) (h : eval g (twinB P I x) = true) (l : Seen Point.Ans) :
    ¬ Hop.Apart listMark ((((asked g (twinB P I x)).filter isList).map fun z => ⟨z, g z⟩) ++ l) := by
  intro ap
  have h' : rival P I x.2.1.L x.2.2 (g (.list x.2.1.L)) ≠ x.2.1.L ∧
      g (.list (rival P I x.2.1.L x.2.2 (g (.list x.2.1.L)))) = g (.list x.2.1.L) := @of_decide_eq_true _ (propDecidable _) h
  have mem (L : Committee I.PK) (h : Point.list L ∈ asked g (twinB P I x)) :
      (⟨.list L, g _⟩ : (z : Point I.PK P.b) × z.Ans) ∈ (((asked g (twinB P I x)).filter isList).map fun z => ⟨z, g z⟩) ++ l :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, rfl⟩, rfl⟩)
  have := ap _ (mem _ ?_) _ (mem x.2.1.L ?_) h'.2
  · exact h'.1 (Point.list.inj this)
  · simp only [twinB, twin, G, asked_map, asked_bind, asked_call, asked_pure, eval_call, List.mem_append, List.mem_singleton]
    simp
  · simp only [twinB, twin, G, asked_map, asked_bind, asked_call, asked_pure, eval_call, List.mem_append, List.mem_singleton]
    simp
theorem twin_last (g : (x : Point I.PK P.b) → x.Ans) (x) (l : Seen Point.Ans) {F F' : Bool × Seen Point.Ans → Bool}
    (h : ∀ r, F r → r.1) (h' : ∀ r, ¬ Hop.Apart listMark r.2 → F' r) :
    fixed g (F <$> (twinB P I x).serve (logger isList) l) true ≤ fixed g (F' <$> (twinB P I x).serve (logger isList) l) true := by
  have nd := noDraw_serve (r := logger isList) (noDraw_twinB x) (fun _ _ _ => trivial) l
  rw [fixed_eval g (noDraw_map _ nd), fixed_eval g (noDraw_map _ nd), eval_map, eval_map, eval_logger,
    PMF.pure_apply, PMF.pure_apply]
  split_ifs with e e'
  · rfl
  · exact (e' (h' _ (twin_logged g _ (h _ e.symm) l)).symm).elim
  all_goals exact zero_le
variable (P I) in
/-- The game whose verdict is that two lists have one hash. -/
def twinGame (n : ℕ) : Game ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) :=
  routed P I Point.law (fun x => call (R := Two Nothing Point.Ans) (.inr x)) n fun out s => twinB P I (s.1.1, out, s.2)
theorem dig_mass (t : Dig) : (unif Dig).toOuterMeasure {d | d = t} ≤ .ofReal (1 / 2 ^ 512) := by
  have c : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by exact_mod_cast card_Dig
  rw [show {d | d = t} = {t} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, c,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]
  simp
theorem twin_spread (n : ℕ) : Spread (twinGame P I n) isList listMark (1 / 2 ^ 512) := by
  intro z z' y' hz _ _
  cases z <;> cases hz
  exact dig_mass _
theorem twinGame_le {n qS U w qI : ℕ} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) {v : Gains}
    (hv : v.Bounds Move.isOracle 𝒜) : (twinGame P I n).chance 𝒜 ≤ v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) := by
  obtain ⟨same, rest⟩ := Rule.collides plays fixes splits _ _ _ _ (twinGame P I n) Move.isOracle isList 𝒜
  refine le_trans ?_ (((rest v 1 (own P n qS w qI) (profile_routed _ n _ fun x k => weigh_side x le_rfl) hv).1 _ listMark _
    (by positivity) (twin_spread n)).1 (own_routed _ giv (fun x => calls_one _) fun out s _ h => ?_))
  · rw [← same]
    refine on_le (V := Point.Ans) Point.law (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 _ rfl)
      (fun g x s t F F' e h => e ▸ avg_le_avg fun y _ => h y.1 y.2 _ rfl) (fun g out s t e => ?_) 𝒜
    subst e
    have e : raise ((twinGame P I n).last out s.1) = twinB P I (s.1.1.1, out, s.1.2) := raise_lower _
    rw [e]
    exact twin_last g _ s.2 (fun _ h => @of_decide_eq_true _ (propDecidable _) h) fun _ h => @decide_eq_true _ (propDecidable _) h
  · refine Prog.Calls.mono (a := 1 + (1 + 0)) (Prog.Calls.map ?_) (by omega)
    exact Prog.Calls.bind (Prog.Calls.call_one _) fun _ => Prog.Calls.bind (Prog.Calls.call_one _) fun _ => trivial
theorem apart : Apart := by
  intro P I n qS U w qI 𝒜 v giv hv
  refine le_trans (le_of_eq ?_) (twinGame_le (n := n) giv hv)
  have e : (twinGame P I n).chance 𝒜 = (lazy Point.law (run P I n 𝒜 >>= twinB P I) (fun _ => none) true).toReal := by
    rw [run_play]; exact chance_on ..
  rw [e, twins, ← lazy_decide, _root_.map_bind]
  rfl
end Nilas.Shared
