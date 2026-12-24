import Graupel.Proof.Release.Plan
import Graupel.Proof.Top.OutCoins
open Common.Hop Graupel.Proof.Text
/-! # Graupel: the outer hop for the count at a true release -/
noncomputable section
namespace Graupel.Release.Up
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (val raise)
open Common (Nothing)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_map serve_then map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open scoped ENNReal
variable {Z Z' σ τ β : Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## Runs with the record -/
section
variable (r : (z : Z) → Prog Z' V' (V z)) (ora : (z : Oracle) → Prog Z V z.Ans)
  (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
/-- A move changes no secrets and no state of a corrupt party. -/
theorem hosting_keeps (x g u) : Leaves (fun y => ∀ j, (y.2.1.state j : State E).secrets = (g.state j : State E).secrets ∧
    (g.log.Corrupt j → y.2.1.state j = g.state j)) (hosting F T N ora answer x (g, u)) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ _ => ⟨rfl, fun _ => rfl⟩
  · rw [hosting_step]
    split_ifs with a
    swap; · exact fun _ => ⟨rfl, fun _ => rfl⟩
    have own : moved (g.state i) n x = seat (g.state i : State E).secrets <$> moved (g.state i) n x := moved_keys _ _ _ _ n x
    erw [own, Proof.Text.serve_map, map_twice]
    refine leaves_map _ fun y j => ?_
    by_cases e : j = i
    · subst e; refine ⟨?_, fun c => (a.1 c).elim⟩
      simp only [after]; erw [update_self]; rfl
    · exact ⟨congrArg State.secrets (update_of_ne e ..), fun _ => update_of_ne e ..⟩
  · exact fun _ => ⟨rfl, fun _ => rfl⟩
  · exact x.elim
/-- The game's answers, with the record. -/
def keeping (x : Move (scheme F T N)) (s : (Conf F T N × σ) × List Entry) : Prog Z V (x.Reply × (Conf F T N × σ) × List Entry) :=
  (fun y => (y.1, y.2, entries F T N s.1.1 x y.1 ++ s.2)) <$> hosting F T N ora answer x s.1
/-- The run up to the last step. -/
def kept (u : σ) (A : Adversary F T N) : Prog Z V (Forgery types × (Conf F T N × σ) × List Entry) :=
  opening F T N C ora >>= fun y => (A y.1).serve (keeping F T N ora answer) ((y.2, u), [])
theorem play_kept (u : σ) (last : Forgery types → (Conf F T N × σ) × List Entry → Prog Z V β) (A) :
    Hop.play ((fun y => (y.1, (y.2, u), [])) <$> opening F T N C ora) (keeping F T N ora answer) last A =
      kept F T N C ora answer u A >>= fun y => last y.1 y.2 := by simp only [Hop.play, kept, map_then, then_assoc]
theorem kept_via (u : σ) (A) : (kept F T N C ora answer u A).via r =
    kept F T N C (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) u A := by
  simp only [kept, Hop.via_bind, Hop.via_serve, opening_via, keeping, Hop.via_map, hosting_via]
  rfl
/-- The game's verdict. -/
def judge (f : Forgery types) (s : (Conf F T N × σ) × List Entry) : Prog Z V Bool :=
  (fun b : Prop => decide b) <$> (goal F T N s.2 f s.1.1).via ora
theorem judge_via (f) (s : (Conf F T N × σ) × List Entry) :
    (judge F T N ora f s).via r = judge F T N (fun z => (ora z).via r) f s := by
  simp only [judge, Hop.via_map, via_twice]
end
def real (A : Adversary F T N) : Prog Oracle Oracle.Ans Bool :=
  kept F T N C call (direct F) () A >>= fun y => judge F T N call y.1 y.2
theorem forge_le (A : Adversary F T N) :
    forge F T N C A ≤ (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (Release.play F T N C A >>= fun r => goal F T N r.2.2 r.1 r.2.1) =
      Hop.play ((fun y => (y.1, y.2, [])) <$> opening F T N C call) (answer F T N)
        (fun f s => judge F T N call f ((s.1, ()), s.2)) A := by
    simp only [Release.play, Hop.play, opening, judge, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, real]
  erw [← play_kept F T N C call (direct F) () (judge F T N call)]
  refine lazy_of_fixed _ fun g => play_le g (fun s t => t = ((s.1, ()), s.2)) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · exact ((congrArg (avg · G) (fixed_map ..)).trans (avg_map ..)).trans_le ((avg_le_avg fun y _ => le _ _ _ rfl).trans_eq
      ((congrArg (avg · G') (fixed_map ..)).trans (avg_map ..)).symm)
  · cases e
    rw [keeping, answer, fixed_map, fixed_map, answer_eq, avg_map, avg_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl

/-! ## The keys of honest pairs -/
def routed (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (A : Adversary F T N) :
    Prog Z V Bool :=
  kept F T N C ora (fun p x (u : Unit) => (·, u) <$> route F C ora hidden p x) () A >>= fun y => judge F T N ora y.1 y.2
theorem routed_via (r : (z : Z) → Prog Z' V' (V z)) (ora hidden A) :
    (routed F T N C ora hidden A).via r = routed F T N C (fun z => (ora z).via r) (fun c => (hidden c).via r) A := by
  simp only [routed, Hop.via_bind, kept_via, judge_via, Hop.via_map]
  congr 2; funext p x u; cases x <;> simp only [route, Hop.via_pure, keyed_via]
theorem toPrf_run (A : Adversary F T N) : (toPrf F T N C).run A () =
    aside Oracle.dist (routed F T N C (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) A) := by
  refine Eq.trans ?_ (congrArg _ (play_kept F T N C _ _ () (judge F T N _) A))
  unfold Layer.run toPrf recorded Graupel.toPrf Hop.play keeping
  dsimp only
  rw [map_twice]
  congr 6
/-- The states agree but for the stored keys of honest parties, and the records agree. -/
def Alike (K : Party × Party → Key) (s t : (Conf F T N × Unit) × List Entry) : Prop :=
  Keyed F T N C K s.1 t.1 ∧ (∀ j ∈ C, s.1.1.state j = t.1.1.state j) ∧ s.2 = t.2
theorem Alike.entries {K s t} (h : Alike F T N C K s t) (x r) : entries F T N s.1.1 x r = entries F T N t.1.1 x r := by
  have same (j) : ∃ k, s.1.1.state j = { (t.1.1.state j : State E) with
      secrets := { (t.1.1.state j : State E).secrets with keys := k } } := by
    by_cases m : j ∈ C
    · exact ⟨_, h.2.1 j m⟩
    · obtain ⟨p, k, run, batch, et, es, -⟩ := h.1.2.2 j m
      exact ⟨k, by rw [es, et]⟩
  choose k e using same
  obtain ⟨⟨⟨w, st, _⟩, _⟩, _⟩ := s
  obtain rfl : st = _ := funext e
  unfold Release.entries
  split <;> rfl
theorem alike_step (K : Party × Party → Key) (g) (x : Move (scheme F T N)) (s t) (G G' : _ → ℝ≥0∞) (h : Alike F T N C K s t)
    (le : ∀ r s' t', Alike F T N C K s' t' → G (r, s') ≤ G' (r, t')) : avg (fixed g (keeping F T N call (direct F) x s)) G ≤
      avg (fixed g (keeping F T N call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G' := by
  rw [keeping, keeping, fixed_map, fixed_map, avg_map, avg_map]
  refine (avg_le_avg fun y m => (if_pos fun j b => (leaves_fixed g (hosting_keeps F T N _ _ x s.1.1 s.1.2) y m j).2
    (h.1.2.1 j b)).ge).trans ((keyed_step F T N C K g x s.1 t.1 (fun y => if ∀ j ∈ C, y.2.1.state j = s.1.1.state j then _ else 0)
      (fun y => if ∀ j ∈ C, y.2.1.state j = t.1.1.state j then _ else ⊤) h.1 fun r s' t' k => ?_).trans (avg_le_avg fun y m =>
        (if_pos fun j b => (leaves_fixed g (hosting_keeps F T N _ _ x t.1.1 t.1.2) y m j).2 (h.1.1 ▸ h.1.2.1 j b)).le))
  dsimp only
  split_ifs with a b
  exacts [le _ _ _ ⟨k, fun j m => (a j m).trans ((h.2.1 j m).trans (b j m).symm), by rw [h.entries, h.2.2]⟩,
    le_top, zero_le, zero_le]
theorem real_le (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ (prf F true).chance fun _ => (toPrf F T N C).run A () := by
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, kept, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Alike F T N C K s t) := (val_le_rel (Alike F T N C K)
    (fun a s t h => (congrArg (fixed g · true) (show judge F T N call a s = judge F T N call a t by
      simp only [judge, goal, Model.forged, h.1.1, h.2.2])).le) (alike_step F T N C K g) p s t h).trans_eq
    (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩,
      fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
theorem prf_false (A : Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C).run A ()) =
    (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal := by
  rw [prf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure, toPrf_run, lazy_side,
    ← Moment.tables.1 _ _ _ _ Cell.Ans _ Cell.dist Sum.swap (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective
      fun | .inl _ | .inr _ => PMF.map_id _, routed_via]
  rfl

/-! ## Collisions of the hash, and fresh coins -/
/-- The run with the list of hashed inputs. -/
abbrev staged (hidden : (c : PrfCall) → Prog Cell Cell.Ans c.Ans) (A : Adversary F T N) :=
  kept F T N C cell (listing F C cell hidden) [] A
theorem staged_stage (hidden A) : (fun y => (y.1, y.2.1)) <$> staged F T N C hidden A = stage F T N C hidden A := by
  simp only [staged, kept, stage, then_map]
  exact congrArg _ (funext fun y => serve_onto Prod.fst (fun x s => (map_twice ..).trans (id_map _)) ..)
theorem routed_staged (hidden A) :
    routed F T N C cell hidden A = staged F T N C hidden A >>= fun y => judge F T N cell y.1 y.2 := by
  simp only [routed, staged, kept, then_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_onto (H := keeping F T N cell (listing F C cell hidden)) (fun s => ((s.1.1, ()), s.2)) ?_ (A y.1) ((y.2, []), []),
    map_then]
  · rfl
  rintro x ⟨⟨g, l⟩, k⟩
  have e : (fun r => (r.1, r.2.1, ())) <$> hosting F T N cell (listing F C cell hidden) x (g, l) =
      hosting F T N cell (fun p x (u : Unit) => (·, u) <$> route F C cell hidden p x) x (g, ()) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact map_twice ..
    · rw [hosting_step, hosting_step]
      split_ifs
      · rw [← serve_onto (H := listing F C cell hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l, map_twice]
        · exact map_twice ..
        rintro (_ | _ | _) _ <;> first | exact map_twice .. | rfl
      · rfl
    · rfl
    · exact x.elim
  rw [keeping, keeping, ← e, map_twice, map_twice]
def checked (f : Forgery types) (s : (Conf F T N × Graupel.Seen E) × List Entry) : Prog Cell Cell.Ans Bool :=
  (· && decide (Apart F s.1.2)) <$> judge F T N cell f s
theorem hashes (A : Adversary F T N) : (lazy Cell.dist (routed F T N C cell tabled A) (fun _ => none) true).toReal ≤
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal +
      advCollision F T N C A := by
  have e : raise (run F T N C (fun z => call (Sum.inr (Sum.inl z))) (listing F C (fun z => call (Sum.inr (Sum.inl z)))
      fun c => call (Sum.inr (Sum.inr c))) [] (toCollision F T N C).last A) = staged F T N C tabled A >>= fun r =>
        pure ((r.2.1.2 ×ˢ r.2.1.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) :=
    (listed_via ..).trans ((run_stage F T N C tabled _ A).trans ((congrArg (· >>= _) (staged_stage ..).symm).trans (map_then ..)))
  rw [advCollision, collision, odds, fixed_map]
  erw [fixed_aside, e, ← lazy_map]
  rw [routed_staged, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  erw [then_map _ (staged F T N C tabled A)]
  refine key (lazy_le Cell.dist _ _ _ 1 0 fun g => ?_)
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases h : Apart F r.2.1.2
  · simp only [checked, h, decide_true, Bool.and_true]
    exact le_add_right (congrArg (fixed g · true) (id_map _).symm).le
  · refine le_add_left ((PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_)))
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact (congrArg (PMF.pure · true) (decide_eq_true ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩)).trans (PMF.pure_apply_self _)
theorem checked_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (ideal F T N C false).chance A := by
  erw [ideal, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => le_of_eq ?_)
  refine Eq.trans ?_ (congrArg (fixed g · true) (play_kept F T N C cell (listing F C cell freshly) [] _ A)).symm
  simp only [fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  simp only [checked, judge, Bool.false_eq_true, false_imp_iff, and_true, avg_const, fixed_map, map_true, PMF.map_comp]
  refine congrArg _ (funext fun b => ?_)
  show indB (decide b && decide (Apart F r.2.1.2)) = PMF.pure (decide b && decide (Apart F r.2.1.2)) true
  cases (decide b && decide (Apart F r.2.1.2)) <;> simp [indB]
theorem freshen_run (A : Adversary F T N) :
    (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      staged F T N C freshly A >>= fun r => checked F T N r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  simp only [Hop.via_bind, kept_via, listing_via, checked, Hop.via_map, judge_via, e₁, e₂]
theorem serve_note {α : Type} (p : Prog Cell Cell.Ans α) : Prod.fst <$> p.serve (note cellKey) [] = p := by
  have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl) p []
  rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
  simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (staged F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (staged F T N C freshly A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have last (r : Forgery types × (Conf F T N × Graupel.Seen E) × List Entry) (l) :
      (checked F T N r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F T N r.1 r.2 := by
    rw [checked, judge, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  have rare := repeats F C T N g A
  rw [← staged_stage, Proof.Text.serve_map, fixed_map, avg_map] at rare
  conv_lhs => rw [← serve_note (staged F T N C tabled A), map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left rare) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Release.Up
namespace Graupel.Release
open Graupel.Release.Up
theorem outer : Outer := fun _ F T N C A _ _ _ => by
  have real := (forge_le F T N C A).trans (real_le F T N C A)
  have swap : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C).run A ()) + advPrf F T N C A :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := prf_false F T N C A
  have hash := hashes F T N C A
  have coins := coins_le F T N C A
  have last := checked_le F T N C A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Release
