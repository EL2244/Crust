import Ml87.Nilas.Proof.Calls
import Common.Hops.Proof.BoxEnd
import Ml87.Common.Hops.Proof.Eval
import Ml87.Common.Tools.Mean
-- A copy of `Nilas.Proof.Collides` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Two messages with one digest

The last step computes the digest of the output's message and of each other message that a Reveal took on the certified
vouch. If two agree, two distinct points of `H` among the game's own calls have answers with the same first 64 bytes. -/
noncomputable section
namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b : ℕ}

instance (x : Point IK b) : Countable x.Ans := by cases x <;> infer_instance
section General
variable {Z α ι : Type} {V : Z → Type}
theorem lazy_decide (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T) :
    lazy ν ((fun e : Prop => decide e) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, PMF.map_apply]
  refine (tsum_eq_single True fun e he => if_neg fun h => he (eq_true (of_decide_eq_true h.symm))).trans ?_
  simp
theorem noDraw_mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem eval_mapM (g : (z : Z) → V z) (l : List ι) (f : ι → Prog Z V α) : eval g (l.mapM f) = l.map fun i => eval g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem asked_mapM (g : (z : Z) → V z) {l : List ι} (f : ι → Prog Z V α) {i : ι} (hi : i ∈ l) {z : Z} (hz : z ∈ asked g (f i)) :
    z ∈ asked g (l.mapM f) := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    simp only [List.mapM_cons, asked_bind, asked_pure, List.nil_append, List.mem_append]
    rcases List.mem_cons.1 hi with rfl | h
    · exact .inr hz
    · exact .inl (ih h)
end General

/-! ## The game of a clash -/
variable (P I) in
/-- Some other message that a Reveal took on the certified vouch has the digest of the output's message. -/
def clash (x : (Rho × Mat) × Output I × State P I) : Code I.PK P.b Bool := do
  let v ← certVouch P I x.1 x.2.1
  let d ← apart P I x.1 x.2.1 x.2.2 v
  pure (decide ¬ d)
def isH : Point IK b → Bool | .h _ => true | _ => false
/-- The first 64 bytes of an answer of `H`. -/
def head : (x : Point IK b) → x.Ans → Bytes | .h _, o => take 64 o | _, _ => []
theorem noDraw_digest (pk m) : NoDraw (digest (hashH (IK := IK) (b := b)) pk m) := fun _ _ => trivial
theorem noDraw_certVouch (a) (out : Output I) : NoDraw (certVouch P I a out) := fun _ => trivial
theorem noDraw_apart (a) (out : Output I) (s : State P I) (v) : NoDraw (apart P I a out s v) :=
  noDraw_bind (noDraw_digest _ _) fun _ => noDraw_bind (noDraw_mapM fun _ => noDraw_digest _ _) fun _ => trivial
theorem noDraw_clash (x) : NoDraw (clash P I x) :=
  noDraw_bind (noDraw_certVouch _ _) fun _ => noDraw_bind (noDraw_apart _ _ _ _) fun _ => trivial
/-- The point of `H` whose answer gives a message's digest. -/
def at' (g : (x : Point IK b) → x.Ans) (pk : PK) (m : Bytes) : Point IK b := .h (take 64 (g (.h pk.encode)) ++ m)
theorem asked_digest (g : (x : Point IK b) → x.Ans) (pk m) : at' g pk m ∈ asked g (digest hashH pk m) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
theorem clash_logged (g : (x : Point I.PK P.b) → x.Ans) (x) (h : eval g (clash P I x) = true) (l : Seen Point.Ans) :
    ¬ Apart head ((((asked g (clash P I x)).filter isH).map fun z => ⟨z, g z⟩) ++ l) := by
  intro ap
  simp only [clash, apart, eval_bind, eval_pure, decide_eq_true_eq, not_not, eval_mapM, List.mem_map] at h
  obtain ⟨m, ⟨e, he, rfl⟩, hm⟩ := h
  have ne := (of_decide_eq_true (List.mem_filter.1 he).2).2
  have mem (m' : Bytes) (h : at' g (x.2.1.c.pk x.1) m' ∈ asked g (clash P I x)) :
      (⟨at' g (x.2.1.c.pk x.1) m', g _⟩ : (z : Point I.PK P.b) × z.Ans) ∈
        (((asked g (clash P I x)).filter isH).map fun z => ⟨z, g z⟩) ++ l :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, rfl⟩, rfl⟩)
  have := ap _ (mem e.2.2 ?_) _ (mem (formatted x.2.1.ctx x.2.1.M) ?_) hm
  · exact ne (List.append_cancel_left (Point.h.inj this))
  · simp only [clash, apart, asked_bind, List.mem_append]
    exact .inl (.inr (.inl (.inr (asked_mapM g _ (List.mem_map.2 ⟨e, he, rfl⟩) (asked_digest ..)))))
  · simp only [clash, apart, asked_bind, List.mem_append]
    exact .inl (.inr (.inr (asked_digest ..)))
theorem logged_last (g : (x : Point I.PK P.b) → x.Ans) (x) (l : Seen Point.Ans) {F F' : Bool × Seen Point.Ans → Bool}
    (h : ∀ r, F r → r.1) (h' : ∀ r, ¬ Apart head r.2 → F' r) :
    fixed g (F <$> (clash P I x).serve (logger isH) l) true ≤ fixed g (F' <$> (clash P I x).serve (logger isH) l) true := by
  have nd := noDraw_serve (r := logger isH) (noDraw_clash x) (fun _ _ _ => trivial) l
  rw [fixed_eval g (noDraw_map _ nd), fixed_eval g (noDraw_map _ nd), eval_map, eval_map, eval_logger,
    PMF.pure_apply, PMF.pure_apply]
  split_ifs with e e'
  · rfl
  · exact (e' (h' _ (clash_logged g _ (h _ e.symm) l)).symm).elim
  all_goals exact zero_le
variable (P I) in
/-- The game whose verdict is a clash. -/
def clashGame (n : ℕ) : Game ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) :=
  routed P I Point.law (fun x => call (R := Two Nothing Point.Ans) (.inr x)) n fun out s => clash P I (s.1.1, out, s.2)
theorem head_mass (t : Bytes) : (unif Out).toOuterMeasure {o | take 64 o = t} ≤ .ofReal (1 / 2 ^ 512) := by
  refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by norm_num) {t} 1 (by simp)).trans (le_of_eq ?_))
  · rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    dsimp only
    by_cases e : take 64 o = t
    · rw [Set.indicator_of_mem (by exact e), ind_pos (by exact e), mul_one]
    · rw [Set.indicator_of_notMem (by exact e), ind_neg (by exact e), mul_zero]
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
theorem spread (n : ℕ) : Spread (clashGame P I n) isH head (1 / 2 ^ 512) := by
  intro z z' y' hz _ _
  cases z <;> cases hz
  exact head_mass _
theorem clash_le {n qS U w qI : ℕ} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) {v : Gains}
    (hv : v.Bounds Move.isOracle 𝒜) : (clashGame P I n).chance 𝒜 ≤ v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) := by
  obtain ⟨same, rest⟩ := Rule.collides plays fixes splits _ _ _ _ (clashGame P I n) Move.isOracle isH 𝒜
  refine le_trans ?_ (((rest v 1 (own P n qS w qI) (profile_routed _ n _ fun x k => weigh_side x le_rfl) hv).1 _ head _
    (by positivity) (spread n)).1 (own_routed _ giv (fun x => calls_one _) fun out s _ h => ?_))
  · rw [← same]
    refine on_le (V := Point.Ans) Point.law (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 _ rfl)
      (fun g x s t F F' e h => e ▸ avg_le_avg fun y _ => h y.1 y.2 _ rfl) (fun g out s t e => ?_) 𝒜
    subst e
    have e : raise ((clashGame P I n).last out s.1) = clash P I (s.1.1.1, out, s.1.2) := raise_lower _
    rw [e]
    exact logged_last g _ s.2 (fun _ h => @of_decide_eq_true _ (propDecidable _) h) fun _ h => @decide_eq_true _ (propDecidable _) h
  · have m := Marks.all (IK := I.PK) (b := P.b) fun _ => true
    exact Prog.Calls.bind_le (calls_certVouch m ..) (fun _ => Prog.Calls.bind (b := 0) (calls_apart m ..) fun _ => trivial)
      (by dsimp only; omega)

end Nilas.Plan
