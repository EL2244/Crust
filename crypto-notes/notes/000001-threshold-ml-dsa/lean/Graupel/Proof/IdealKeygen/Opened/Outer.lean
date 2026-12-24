import Graupel.Proof.IdealKeygen.Opened.Plan
import Graupel.Proof.IdealKeygen.Outer
open Common.Hop Graupel.Proof.Text
/-! # Graupel after the ideal key generation, first online round: the PRF, collisions of the hash, and repeated strings -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common Common.Threshold
open Common (Game)
open Graupel.Tamper (Change Short keeping)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The game with fresh coins, the choice and the change. -/
def ideal (strict : Bool) : Game (Given E) (Reply F T N) (Forgery types) := let Γ := Graupel.ideal F T N .opened C strict
  let L := keeping F T N C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host Γ.last
  twice L Move.isOracle (refusal F T N) false
    (fun d s => (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2))
    (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) (fun (c : Choice) _ s => c.draw s.1)
    fun κ s => (bodies κ, κ, fillConfig F T N (bodies κ) s.2.1, s.2.2)
end Graupel.IdealKeygen.Opened
namespace Graupel.IdealKeygen.Opened.Top
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map Nothing Game Layer onSide)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Tamper (Change Named Short mm play_abs)
open Graupel.Tamper.Top (Host Late hosted ended begun hosted_via ended_via ended_lost ended_le hosted_step keyed_change changed)
open Graupel.IdealKeygen.Top (choosing drawn_eq choosing_via choosing_onto choosing_step risk_eq)
open Graupel.Release (Entry)
open Graupel.Release.Up (serve_note)
open scoped ENNReal
variable {Z Z' σ τ β : Type} {V : Z → Type} {V' : Z' → Type}
attribute [local irreducible] Short

/-! ## Runs with the choice and the change -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The reply and the state after the draw of new keys. -/
def renew (κ : Keys) (s : Late F T N σ) : Bodies × Late F T N σ := (bodies κ, s.1, κ, fillConfig F T N (bodies κ) s.2.2.1, s.2.2.2)
abbrev picked (h : Host F T N Z V σ) := choosing (onBelow Move.isOracle) (refusal F T N)
  (fun (c : Choice) (s : Late F T N σ) => c.draw s.2.1) (renew F T N) (hosted F T N C h)
abbrev shown (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) : Prog Z V (Given E × Option Unit × Late F T N σ) :=
  (fun y => (hide y.1, some (), y.2)) <$> begun F T N C ora u
/-- The run up to the last step. -/
def kept (ora : (z : Oracle) → Prog Z V z.Ans) (u : σ) (h : Host F T N Z V σ) (A : Adversary F T N) :
    Prog Z V (Forgery types × Late F T N σ) :=
  begun F T N C ora u >>= fun y => (fun r => (r.1, r.2.2)) <$> (A (hide y.1)).serve (picked F T N C h) (some (), y.2)
theorem play_kept (ora) (u : σ) (h : Host F T N Z V σ) (l : Forgery types → Late F T N σ → Prog Z V β) (A) :
    Hop.play (shown F T N C ora u) (picked F T N C h) (fun a s => l a s.2) A = kept F T N C ora u h A >>= fun y => l y.1 y.2 := by
  simp only [Hop.play, kept, map_then, then_assoc]
theorem kept_via (r : (z : Z) → Prog Z' V' (V z)) (ora) (u : σ) (h : Host F T N Z V σ) (A) : (kept F T N C ora u h A).via r =
    kept F T N C (fun z => (ora z).via r) u (fun x s => (h x s).via r) A := by
  simp only [kept, begun, Hop.via_bind, Hop.via_serve, Hop.via_map, via_twice, choosing_via, hosted_via]
theorem ideal_eq (strict) : ideal F T N C strict = Game.on Cell.dist (shown F T N C cell [])
    (picked F T N C (hosting F T N cell (Graupel.listing F C cell freshly)))
    fun a s => ended F T N (fun f s => raise ((Graupel.ideal F T N .opened C strict).last f s)) false a s.2 := by
  have e := Tamper.Top.ideal_eq F T N C .opened strict
  unfold Tamper.ideal Tamper.playing at e
  unfold ideal twice
  refine (drawn_eq _ _ (fun (c : Choice) s => c.draw s.2.1) (renew F T N) e hide (fun _ => ?_) ?_).trans ?_
  · refine (mm ..).trans (Eq.symm ?_); exact mm ..
  · exact .rfl
  unfold Game.on
  congr 1
  exact funext fun x => funext fun s => (choosing_via ..).symm
theorem kept_onto {h : Host F T N Z V σ} {h' : Host F T N Z V τ} (π : σ → τ)
    (e : ∀ x s, (fun r => (r.1, r.2.1, π r.2.2)) <$> h x s = h' x (s.1, π s.2)) (ora u A) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, π r.2.2.2.2)) <$> kept F T N C ora u h A = kept F T N C ora (π u) h' A := by
  simp only [kept, begun, map_then, then_map, map_twice]
  let φ (s : Late F T N σ) : Late F T N τ := (s.1, s.2.1, s.2.2.1, π s.2.2.2)
  refine congrArg _ (funext fun y => Eq.symm ((congrArg _ (serve_onto (H := picked F T N C h) (fun s => (s.1, φ s.2))
    (choosing_onto _ _ φ (fun x s => ?_) (fun _ _ => rfl) fun _ _ => rfl) _ (some (), none, y.2.1, y.2.2, u)).symm).trans
      (map_twice ..)))
  dsimp only [φ]
  rcases x with x | d <;> simp only [hosted] <;> split_ifs <;> try rfl
  rw [← e, map_twice, map_twice]

/-! ## The real game -/
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool := kept F T N C call () (hosting F T N call (direct F)) A >>=
  fun y => ended F T N (fun f g => verdict F T N .opened call f g.1) false y.1 y.2
/-- The states of the game after the draw and of the host. The host tests the errors at the change and keeps its keys. -/
def Same (s : (Bool × Keys × Conf F T N) × List Entry) (t : Late F T N Unit) : Prop :=
  t.2.2 = (s.1.2.2, ()) ∧ if s.1.1 then t.1 = some (decide (Short s.1.2.1)) else t.1 = none ∧ t.2.1 = s.1.2.1
theorem same_step (test g x s t) (G G' : _ → ℝ≥0∞) (e : Same F T N s t) (le : ∀ r s' t', Same F T N s' t' → G (r, s') ≤ G' (r, t')) :
    avg (fixed g (Tamper.Release.answer F T N C test x s)) G ≤ avg (fixed g (hosted F T N C (hosting F T N call (direct F)) x t)) G' := by
  obtain ⟨⟨b, κ, s⟩, n⟩ := s; obtain ⟨b', κ', _⟩ := t; obtain ⟨rfl, e⟩ := e
  dsimp only at e
  have same : b'.isSome = b := by cases b <;> simp_all
  rcases x with x | d <;> simp only [hosted, Tamper.Release.answer, Tamper.answer, same] <;> split_ifs with u
  · rw [map_twice, fixed_map, fixed_map, answer_eq, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, e⟩
  · exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, e⟩).trans_eq (avg_pure ..).symm)
  · exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, e⟩).trans_eq (avg_pure ..).symm)
  · simp only [u] at e
    obtain ⟨-, rfl⟩ : b' = none ∧ κ' = κ := e
    exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, by simp [changed]⟩).trans_eq (avg_pure ..).symm)
theorem forge_le (A : Adversary F T N) : forge F T N C A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, real, ← play_kept]
  refine le_of_eq_of_le (congrArg (lazy _ · _ true) (show _ = Hop.play ((fun y => (y.1, false, (false, y.2), [])) <$> opening F T N C)
    (answer F T N C fun _ _ _ _ _ => True) (fun f s => (fun b : Prop => decide (s.2.1.1 ∧ Short s.2.1.2.1 ∧ b)) <$>
      goal F T N .opened f s.2.1.2.2) A by
      simp only [Hop.play, then_map, map_then, map_twice]
      exact bind_congr fun _ => bind_congr fun _ => congrArg (· <$> _) (funext fun _ => by congr))) ?_
  refine lazy_of_fixed _ fun g => play_le g (fun s t => Same F T N s.2 t.2 ∧ t.1.isNone = s.1 ∧ (s.1 = false → s.2.1.1 = false))
    (fun G G' le => ?_) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · rw [shown, begun, opening, via_self, fixed_map, fixed_map, fixed_map, fixed_map, avg_map, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ ⟨⟨rfl, by simp⟩, rfl, fun _ => rfl⟩
  · obtain ⟨b, s⟩ := s; obtain ⟨b', t⟩ := t; obtain ⟨e, rfl, early⟩ := e
    dsimp only at e early ⊢
    cases b'
    · rcases x with x | c
      · simp only [answer, choosing, Option.isNone_none, true_or, if_true]
        rw [fixed_map, fixed_map, avg_map, avg_map]
        exact same_step F T N C _ g x s t _ _ e fun r s' t' v => le r (true, s') (none, t') ⟨v, rfl, nofun⟩
      · exact (avg_pure ..).trans_le ((le _ (true, s) (none, t) ⟨e, rfl, nofun⟩).trans_eq (avg_pure ..).symm)
    obtain ⟨⟨b, κ, s⟩, n⟩ := s; obtain ⟨b', κ', _⟩ := t; obtain ⟨rfl, e⟩ := e
    obtain rfl : b = false := early rfl
    obtain ⟨rfl, rfl⟩ : b' = none ∧ κ' = κ := e
    have same (n) : Same F T N ((false, κ', s), n) (none, κ', s, ()) := ⟨rfl, by simp⟩
    rcases x with x | c
    swap
    · refine (congrArg (avg · G) (fixed_map ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (fixed_map ..)).symm)
      rw [avg_map, avg_map]
      exact avg_le_avg fun k _ => le _ (true, (false, k, fillConfig F T N (bodies k) s), []) (none, none, k, _, ())
        ⟨⟨rfl, by simp⟩, rfl, nofun⟩
    rcases x with (z | _ | _ | _) | d
    all_goals simp only [answer, choosing, hosted, Tamper.Release.answer, Tamper.answer, Move.isOracle, Sum.elim_inl, Sum.elim_inr,
      Option.isNone_some, Bool.false_eq_true, or_true, or_false, if_true, if_false]
    all_goals exact (avg_pure ..).trans_le ((le _ (false, _) (some (), _) ⟨same _, rfl, fun _ => rfl⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨_, ⟨b, κ, s⟩, n⟩ := s; obtain ⟨_, b', κ', _⟩ := t; obtain ⟨⟨rfl, e⟩, -⟩ := e
    dsimp only at e
    by_cases ok : b = true ∧ Short κ
    · obtain ⟨rfl, ok⟩ := ok
      obtain rfl : b' = _ := e
      simp [ended, verdict, via_self, ok]
    · refine le_of_eq_of_le ?_ zero_le
      rw [fixed_map, map_true]
      simp only [← and_assoc, ok, false_and, decide_false, indB, Bool.false_eq_true, if_false, avg_const]

/-! ## The keys of honest pairs -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) : Prog Z V Bool :=
  kept F T N C ora () (hosting F T N ora fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) A >>=
    fun y => ended F T N (fun f g => verdict F T N .opened ora f g.1) false y.1 y.2
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, Hop.via_bind, kept_via, ended_via, verdict_via, hosting_via, Hop.via_map]
  refine congrArg (fun a => kept F T N C _ () (hosting F T N _ a) A >>= _) ?_
  funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  have e : Tamper.toPrf F T N C .opened = _ := Tamper.Top.playing_eq ..
  unfold toPrf
  dsimp only
  rw [drawn_eq _ _ (fun (c : Choice) s => c.draw s.2.1) (renew F T N) e hide (fun _ => rfl) ?_]
  swap; · exact .rfl
  refine congrArg (aside _) ((play_kept F T N C _ _ _ (ended F T N _ false) A).trans ?_)
  unfold routed Graupel.toPrf
  dsimp only
  congr 3
theorem keyed_fill (K : Party × Party → Key) (b) (s t) (h : Keyed F T N C K s t) :
    Keyed F T N C K (fillConfig F T N b s.1, s.2) (fillConfig F T N b t.1, t.2) := by
  refine ⟨congrArg (fun w : Log (scheme F T N) => { w with pub := fill b w.pub }) h.1, h.2.1, fun i m => ?_⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.2.2 i m
  refine ⟨{ p with table := fill b p.table }, k, run, batch, congrArg (fillState _) et, congrArg (fillState _) es, fun y => ?_⟩
  rcases y with _ | _ | y
  exacts [rfl, rfl, ans _]
theorem keyed_le (K : Party × Party → Key) (g p) (s t : Option Unit × Late F T N Unit)
    (h : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2.1 = t.2.2.1 ∧ Keyed F T N C K s.2.2.2 t.2.2.2) :
    val (fun x s => fixed g (picked F T N C (hosting F T N call (direct F)) x s))
      (fun a s => fixed g (ended F T N (fun f g => verdict F T N .opened call f g.1) false a s.2) true) p s ≤
    val (fun x s => fixed g (picked F T N C (hosting F T N call fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x s))
      (fun a s => fixed g (ended F T N (fun f g => verdict F T N .opened call f g.1) false a s.2) true) p t := by
  refine val_le_rel (fun s t : Option Unit × Late F T N Unit =>
    s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2.1 = t.2.2.1 ∧ Keyed F T N C K s.2.2.2 t.2.2.2) (fun a s t h => ?_)
    (choosing_step _ _ g (fun s t : Late F T N Unit => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Keyed F T N C K s.2.2 t.2.2)
      (fun x s t G G' => hosted_step F T N C g (Keyed F T N C K) (keyed_step F T N C K g) (keyed_change F T N C K) x s t G G')
      fun c s t h => ?_) p s t h
  swap; · exact ⟨congrArg c.draw h.2.1, fun κ => ⟨rfl, h.1, rfl, keyed_fill F T N C K _ s.2.2 t.2.2 h.2.2⟩⟩
  refine ended_le F T N g h.2.1 (le_of_eq ?_)
  rw [verdict_log F T N .opened call a h.2.2.2.1]
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, keys, own, id, deal⟩ := Tamper.Top.opening_eq F T N C
  simp only [real, routed, kept, begun, deal, via_self, map_then, then_map, then_assoc, map_twice, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t h) := (keyed_le F T N C K g p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (hide ((keys x).table, f))) (funext fun i => ?_)) _ _ ⟨rfl, rfl, rfl,
    rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]
    · simp only [h, if_false]
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C).run A ()) =
    (lazy Cell.dist (routed F T N C cell Out.tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _
      Sum.swap_leftInverse.injective fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
abbrev staged (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F T N) :=
  kept F T N C cell [] (hosting F T N cell (Graupel.listing F C cell hidden)) A
theorem routed_staged (hidden A) : routed F T N C cell hidden A =
    staged F T N C hidden A >>= fun y => ended F T N (fun f g => verdict F T N .opened cell f g.1) false y.1 y.2 := by
  rw [routed, ← kept_onto F T N C (h := hosting F T N cell (Graupel.listing F C cell hidden)) (fun _ => ()) ?_ cell [] A, map_then]
  · rfl
  rintro (z | ⟨i, n, x⟩ | i | ⟨_, x⟩) ⟨g, l⟩
  · exact map_twice ..
  · rw [hosting_step, hosting_step]
    split_ifs
    · rw [← serve_onto (H := Graupel.listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
      · exact map_twice ..
      rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
    · rfl
  · rfl
  · exact x.elim
theorem toCollision_run (A : Adversary F T N) : (toCollision F T N C).run A () =
    aside Cell.dist (lower (staged F T N C Out.tabled A >>= fun r => ended F T N
      (fun _ g => pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none r.1 r.2)) := by
  have e : Tamper.toCollision F T N C = _ := Tamper.Top.playing_eq ..
  unfold toCollision
  dsimp only
  rw [drawn_eq _ _ (fun (c : Choice) s => c.draw s.2.1) (renew F T N) e hide (fun _ => rfl) ?_]
  swap; · exact .rfl
  let L := Graupel.toCollision F T N C
  refine congrArg (aside _) ((play_kept F T N C _ [] L.host (ended F T N L.last none) A).trans (Eq.symm ?_))
  simp only [lower, Hop.via_bind, kept_via, ended_via, hosting_via, listing_via]
  rfl
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C cell Out.tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C Out.tabled A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2)
      (fun _ => none) true).toReal + collision F ((toCollision F T N C).run A ()) := by
  rw [collision, odds, fixed_map, toCollision_run, fixed_aside, raise_lower, ← lazy_map, routed_staged,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  rw [then_map]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine Hyb.avg_mono _ fun r => ?_
  obtain ⟨f, _ | _ | _, κ, c, l⟩ := r
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  by_cases h : Apart F l
  · exact le_add_right (ended_le F T N g rfl (by
      simp only [checked, h, decide_true, Bool.and_true]; exact (congrArg (fixed g · true) (id_map _).symm).le))
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2)
      (fun _ => none) true).toReal ≤ (ideal F T N C false).chance A := by
  rw [ideal_eq, chance_on, play_kept]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ended_le F T N g rfl (le_of_eq ?_)
  simp only [Graupel.ideal, Game.on, raise_lower, fixed_bind, bind_true]
  simp only [checked, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true]
  refine congrArg _ (funext fun b => ?_)
  show indB (b && decide (Apart F r.2.2.2.2)) = PMF.pure (b && decide (Apart F r.2.2.2.2)) true
  cases (b && decide (Apart F r.2.2.2.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (staged F T N C Out.tabled A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F T N C freshly A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (Out.tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  simp only [Hop.via_bind, kept_via, ended_via, hosting_via, listing_via, checked, Hop.via_map, verdict_via, e₁, e₂]
  rfl
theorem repeats (g) (A : Adversary F T N) : avg (fixed g ((staged F T N C Out.tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  obtain ⟨X, pre, keys, own, -, deal⟩ := Tamper.Top.opening_eq F T N C
  have idle : Leaves (fun y => Good F T N ∅ y.2.2.2.1 []) (begun F T N C cell ([] : Seen E)) := by
    rw [begun, deal]
    refine leaves_then (leaves_via (leaves_bind (leaves_true _) fun x _ => leaves_map
      (P := fun d : Given E × Keys × Conf F T N => ∀ i, (∀ r, (d.2.2.state i : State E).run r = .idle) ∧
        ∀ b, (d.2.2.state i : State E).batch b = none) _ fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) _) fun d h => ?_
    have none (π t) : ¬ owes F T N d.2.2 π t := by
      rcases π with ⟨i, r | b⟩
      · show ¬ runOwes ((d.2.2.state i : State E).run r) t; rw [(h i).1]; exact id
      · show ¬ batchOwes ((d.2.2.state i : State E).batch b) t; rw [(h i).2]; exact id
    exact ⟨fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
  have first : (begun F T N C cell ([] : Seen E)).serve (note cellKey) [] = (·, []) <$> begun F T N C cell [] := by
    rw [begun, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  rw [staged, kept, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (Law.nest (picked F T N C (hosting F T N cell (Graupel.listing F C cell Out.tabled))) (note cellKey))
    (fun r => indB !decide r.2.2.Nodup) (A (hide y.1)) ((some (), y.2), [])
  rw [Law.serve_serve, fixed_map, avg_map] at e
  rw [Proof.Text.serve_map, fixed_map, avg_map]
  refine (le_of_eq e).trans ((val_le_falls (fun s => risk F T N (s.1.2.2.2, s.2)) (fun a s => ?_) (fun x s => ?_) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · rcases x with (x | d) | c
    · simp only [Law.nest, choosing, hosted]; split_ifs
      · refine le_of_eq_of_le ?_ (risk_falls F C T N g x (s.1.2.2.2, s.2))
        simp only [noting, Law.nest, Proof.Text.serve_map, fixed_map, avg_map, Function.comp_def]
      all_goals exact (avg_pure ..).le
    · simp only [Law.nest, choosing, hosted]; split_ifs
      all_goals refine (avg_pure ..).trans_le (le_of_eq ?_)
      all_goals exact risk_eq F T N (fun ⟨_, π⟩ => by cases π <;> rfl) rfl rfl
    · obtain ⟨⟨_ | _, s⟩, l⟩ := s
      · exact (avg_pure ..).le
      refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg fun κ _ => (avg_pure ..).trans_le (le_of_eq ?_)).trans_eq (avg_const ..))
      exact risk_eq F T N (fun ⟨_, π⟩ => by cases π <;> rfl) rfl rfl
  · exact (if_pos ⟨∅, leaves_fixed g idle y m⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C Out.tabled A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2)
      (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => ended F T N (checked F T N .opened) false r.1 r.2)
      (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (r : Forgery types × Late F T N (Seen E)) (l) : (ended F T N (checked F T N .opened) false r.1 r.2).serve (note cellKey) l =
      (·, l) <$> ended F T N (checked F T N .opened) false r.1 r.2 := by
    obtain ⟨f, _ | b, s⟩ := r
    · rfl
    simp only [ended, Option.elim, checked, verdict, Proof.Text.serve_map, note_cell, map_twice]
  conv_lhs => rw [← serve_note (staged F T N C Out.tabled A), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F T N C g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.IdealKeygen.Opened.Top
namespace Graupel.IdealKeygen.Opened
open Common Common.Threshold Graupel.IdealKeygen.Opened.Top
theorem real : Real := fun _ F T N C A => (forge_le F T N C A).trans (real_le F T N C A)
theorem random_le {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) :
    (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤
      collision F ((toCollision F T N C).run A ()) + 1 / 2 ^ 257 + Game.chance (ideal F T N C false) A := by
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F T N C A
  have last := checked_le F T N C A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.IdealKeygen.Opened
