import Graupel.Proof.Top.OutMu
import Graupel.Turns.Whole.Proof.OutHash
import Graupel.Turns.Whole.Proof.OutMuCount
/-! # Graupel with tokens: two messages with one μ -/
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
noncomputable section
namespace Graupel.Turns.Whole.Mu
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Out.Mu (fst_logger play_logged logged_chance head take_head spends_more calls_serveBy)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) (Forgery types))

/-! ## Marks -/
/-- The calls of the hash of FIPS 204 in the game. -/
def watch : Cell → Bool | .inl (.inl (.H _)) => true | _ => false
def marks : (z : Cell) → z.Ans → (Fin 64 → Fin 256) | .inl (.inl (.H _)), v => head v | _, _ => 0

/-! ## The last step -/
def mu (g : Conf F Z) (m : Bytes) : Prog Cell Cell.Ans Bytes := digest (fun x => cell (.inl (.H x))) g.log.pub.pk m
def others (f : Forgery types) (g : Conf F Z) : List Bytes := (named F Z g.log).filter (· ≠ f.msg)
def closing (strict b : Bool) (f : Forgery types) (g : Conf F Z × Seen E) : Prog Cell Cell.Ans Bool :=
  mu F Z g.1 f.msg >>= fun own => (others F Z f g.1).mapM (mu F Z g.1) >>= fun os =>
    pure (b && decide (Apart F g.2 ∧ (strict → own ∉ os)))
/-! ## At a fixed table -/
variable (G : (z : Cell) → z.Ans)
/-- The first 64 bytes of the hash of the public key. -/
def tr (g : Conf F Z) : Bytes := take 64 (G (.inl (.inl (.H g.log.pub.pk.encode))))
def ptH (y : Bytes) : Cell := .inl (.inl (.H y))
theorem noDraw_mu (g m) : NoDraw (mu F Z g m) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem eval_mu (g m) : Hop.eval G (mu F Z g m) = take 64 (G (ptH (tr F Z G g ++ m))) := rfl
theorem asked_mu (g m) : ptH (tr F Z G g ++ m) ∈ Hop.asked G (mu F Z g m) := by
  show _ ∈ [ptH (tr F Z G g ++ m)] ++ ([ptH g.log.pub.pk.encode] ++ [])
  simp
theorem mapM_mu (g) : ∀ L : List Bytes, NoDraw (L.mapM (mu F Z g)) ∧
    Hop.eval G (L.mapM (mu F Z g)) = L.map (fun m => Hop.eval G (mu F Z g m)) ∧
    ∀ m ∈ L, ptH (tr F Z G g ++ m) ∈ Hop.asked G (L.mapM (mu F Z g))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: L => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu g L
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (noDraw_mu F Z g m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
theorem others_ne {f : Forgery types} {g : Conf F Z} {m : Bytes} (h : m ∈ others F Z f g) : m ≠ f.msg :=
  of_decide_eq_true (List.mem_filter.1 h).2
theorem closing_facts (strict b f s) : NoDraw (closing F Z strict b f s) ∧
    Hop.eval G (closing F Z strict b f s) = (b && decide (Apart F s.2 ∧ (strict → Hop.eval G (mu F Z s.1 f.msg) ∉
      (others F Z f s.1).map fun m => Hop.eval G (mu F Z s.1 m)))) ∧
    ptH (tr F Z G s.1 ++ f.msg) ∈ Hop.asked G (closing F Z strict b f s) ∧
    ∀ m ∈ others F Z f s.1, ptH (tr F Z G s.1 ++ m) ∈ Hop.asked G (closing F Z strict b f s) := by
  obtain ⟨nd, ev, pt⟩ := mapM_mu F Z G s.1 (others F Z f s.1)
  refine ⟨noDraw_bind (noDraw_mu F Z s.1 f.msg) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, ?_, fun m hm => ?_⟩
  · simp only [closing, eval_bind, eval_pure, ev]
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inr (asked_mu ..)
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inl (pt m hm)
theorem closing_split (b f s) (lg : Hop.Seen Cell.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (closing F Z false b f s) true ≤ fixed G (closing F Z true b f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (closing F Z false b f s).serve (logger watch) lg) true := by
  obtain ⟨nd, ev, own, all⟩ := closing_facts F Z G false b f s
  obtain ⟨nd', ev', -, -⟩ := closing_facts F Z G true b f s
  rw [fixed_eval G nd, fixed_eval G nd', fixed_map, fixed_eval G (noDraw_serve (r := logger watch) nd
    (fun _ _ => fun _ => trivial) lg), PMF.pure_map, eval_logger G watch, ev, ev']
  cases b
  · simp
  by_cases ap : Apart F s.2
  swap
  · simp [ap]
  by_cases hin : Hop.eval G (mu F Z s.1 f.msg) ∈ (others F Z f s.1).map fun m => Hop.eval G (mu F Z s.1 m)
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 hin
    have na : ¬ Hop.Apart marks (((Hop.asked G (closing F Z false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) :=
      fun apart => by
        have mem (y) (hy : ptH (tr F Z G s.1 ++ y) ∈ Hop.asked G (closing F Z false true f s)) :
            (⟨ptH (tr F Z G s.1 ++ y), G _⟩ : (z : Cell) × z.Ans) ∈
              ((Hop.asked G (closing F Z false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg :=
          List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
        have eq := apart _ (mem m (all m hm)) _ (mem f.msg own) (List.ofFn_injective ((take_head _).symm.trans
          (((eval_mu F Z G s.1 m).symm.trans e).trans (take_head _))))
        simp only [ptH, Sum.inl.injEq, Graupel.Oracle.H.injEq, List.append_cancel_left_eq] at eq
        exact others_ne F Z hm eq
    refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    rw [@decide_eq_true _ (inst _) na]
    exact (PMF.pure_apply_self _).symm
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_of_eq ?_))
    simp [ap, hin]
def last0 (strict : Bool) (f : Forgery types) (g : Conf F Z × Seen E) : Prog Cell Cell.Ans Bool :=
  verdict F Z win cell f g.1 >>= fun b => closing F Z strict b f g
theorem last_split (f : Forgery types) (s : Conf F Z × Seen E) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) : fixed G (last0 F Z win false f s) true ≤ fixed G (last0 F Z win true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (last0 F Z win false f s).serve (logger watch) lg) true := by
  unfold last0
  have proj : (fixed G ((verdict F Z win cell f s.1).serve (logger watch) lg)).map Prod.fst =
      fixed G (verdict F Z win cell f s.1) := by
    rw [← fixed_map, fst_logger]
  rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, Text.serve_then, fixed_map, fixed_bind, PMF.map_bind,
    bind_true, bind_true, bind_true, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split F Z G r.1 f s r.2 inst

/-- The parts of the game ideal. -/
def first0 : Prog Cell Cell.Ans (Given E × Conf F Z × Seen E) :=
  (fun y => (y.1, y.2, [])) <$> opening F Z C fun z => cell (.inl z)
def host0 := listed F Z C cell freshly
def parts (b : Bool) : Game (Given E) (Moves F Z) (Forgery types) := .on Cell.dist (first0 F Z C) (host0 F Z C) (last0 F Z win b)
theorem ideal_eq (b : Bool) : idealFor F Z C win b = parts F Z C win b := by
  unfold idealFor parts first0 host0 last0 closing others mu
  rfl
theorem spread : Spread (parts F Z C win false) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with (((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem chance_split (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    (parts F Z C win false).chance A ≤ (parts F Z C win true).chance A +
      ((parts F Z C win false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first0 F Z C) (host0 F Z C) (last0 F Z win b) A
  have e' := logged_chance Cell.dist (first0 F Z C) (host0 F Z C) (last0 F Z win false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first0 F Z C) (host0 F Z C) (last0 F Z win false)
    Move.isOracle watch, ← play_logged (first0 F Z C) (host0 F Z C) (last0 F Z win true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F Z win G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
/-! ## Counts -/
/-- The calls of the hash of FIPS 204 among the oracles. -/
def isHO : Oracle → Bool | .inl (.H _) => true | _ => false
theorem watch_ora (z : Oracle) : watch (.inl z) = isHO z := by
  rcases z with z | _; exacts [by cases z <;> rfl, rfl]
theorem calls_lower {β : Type} {p : Prog Cell Cell.Ans β} {n : ℕ} (u : Law.Calls watch p n) :
    Law.Calls (onSide watch) (lower p) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_ora {β : Type} {p : Prog Oracle Oracle.Ans β} {n : ℕ} (u : Law.Calls isHO p n) : Law.Calls watch (p.via cell) n :=
  (one_mul n) ▸ calls_via u fun z => calls_call _ (by rw [watch_ora, one_mul])
theorem calls_freshly (c : PairCall) : Law.Calls watch (freshly c) 0 := by
  unfold freshly; split
  exacts [calls_sample _, calls_sample _, calls_call _ le_rfl]
theorem calls_listing (p : Secrets) (x : Call E ⊕ Extra) (l : Seen E) :
    Law.Calls watch (listing F C cell freshly p x l) (isH x).toNat := by
  refine Law.calls_map.2 ?_
  rcases x with (z | y | ⟨j, y⟩) | (z | y | ⟨j, y⟩ | ⟨j, y⟩)
  · exact calls_call _ (le_of_eq (by cases z <;> rfl))
  · exact calls_pure _
  · exact calls_ite (calls_pure _) (calls_freshly _)
  · exact calls_call _ le_rfl
  · exact calls_pure _
  · exact calls_ite (calls_pure _) (calls_freshly _)
  · exact calls_ite (calls_pure _) (Law.calls_map.2 (calls_freshly _))
theorem host_calls (x : Move (scheme F Z)) (s : Conf F Z × Seen E) (hx : ¬ x.isOracle) :
    Law.Calls watch (host0 F Z C x s) 1792 ∧
      Leaves (fun y => y.2.1.log.events.length ≤ s.1.log.events.length + 1) (host0 F Z C x s) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · rcases s with ⟨g, u⟩
    unfold host0 listed hosting
    dsimp only
    split_ifs
    · refine ⟨Law.calls_map.2 ?_, leaves_map _ fun _ => by simp [Log.add]⟩
      cases input Z (g.state i).secrets y
      · exact calls_pure _
      · exact calls_serveBy (calls_listing F C _) (calls_step Z _ _ _) _
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
theorem calls_verify (pk : PK) (msg : Bytes) (σ : Sig) : Law.Calls isHO
    (verify (fun x => (call (Sum.inl (Graupel.Oracle.H x)) : Prog Oracle Oracle.Ans Out)) pk msg σ) 4 :=
  calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
    calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
    calls_pure _) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_list {Q γ δ : Type} {R : Q → Type} {c : Q → Bool} {f : γ → Prog Q R δ} (h : ∀ m, Law.Calls c (f m) 2) :
    ∀ L : List γ, Law.Calls c (L.mapM f) (2 * L.length)
  | [] => calls_pure _
  | m :: L => by
    rw [List.mapM_cons]
    exact calls_le (h m) (fun _ => calls_add (m := 0) (calls_list h L) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem calls_barred (f : Forgery types) (g : Conf F Z) : Law.Calls isHO (barred F Z f g) (2 * g.log.events.length) :=
  calls_le (m := 0) (calls_list (fun _ => Law.calls_map.2 (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
    calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _)) _) (fun _ => calls_pure _)
    (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _))
/-- The goal makes at most 4 calls of the hash, and 2 for each event of the log. -/
def Brief : Prop := ∀ f g, Law.Calls isHO (win f g) (4 + 2 * g.log.events.length)
theorem calls_forged (level P f) (g : Conf F Z) : Law.Calls isHO ((model F Z).forged level P f g) 4 :=
  calls_le (n := 4) (m := 0) (calls_le (n := 4) (m := 0) (calls_verify ..) (fun _ => calls_pure _) le_rfl)
    (fun _ => calls_pure _) le_rfl
theorem brief_forged (level P) : Brief F Z ((model F Z).forged level P) := fun _ _ =>
  Law.calls_mono (calls_forged ..) (Nat.le_add_right ..)
theorem brief_clean : Brief F Z (clean F Z) := fun f g => by
  rw [clean, seq_eq_bind_map]
  exact calls_add (Law.calls_map.2 (calls_forged ..)) fun _ => Law.calls_map.2 (calls_barred ..)
theorem calls_verdict (h : Brief F Z win) (f : Forgery types) (g : Conf F Z) :
    Law.Calls watch (verdict F Z win cell f g) (4 + 2 * g.log.events.length) := Law.calls_map.2 (calls_ora (h f g))
theorem calls_mu (g : Conf F Z) (m : Bytes) : Law.Calls watch (mu F Z g m) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem others_length (f : Forgery types) (g : Conf F Z) : (others F Z f g).length ≤ g.log.events.length :=
  (List.length_filter_le _ _).trans (List.length_filterMap_le _ _)
theorem calls_last (h : Brief F Z win) (strict : Bool) (f : Forgery types) (s : Conf F Z × Seen E) :
    Law.Calls watch (last0 F Z win strict f s) (4 * s.1.log.events.length + 6) :=
  calls_le (calls_verdict F Z win h ..) (fun _ => calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_list (calls_mu F Z _) _) fun _ =>
    calls_pure _) le_rfl) (by have := others_length F Z f s.1; omega)
theorem calls_deal : Law.Calls Out.Mu.isHO (deal F Z) 0 := by
  unfold deal keyGen
  repeat' (first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl |
    refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
theorem first_calls : Law.Calls watch (first0 F Z C) 0 :=
  Law.calls_map.2 (Law.calls_map.2 (calls_via (k := 1) (calls_deal F Z) fun z => calls_call _ (by cases z <;> exact le_rfl)))
theorem first_leaves : Leaves (fun y => y.2.1.log.events.length ≤ 128) (first0 F Z C) := by
  unfold first0 opening
  rw [Text.map_twice]
  refine leaves_map _ fun d => ?_
  simp only [List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ C).trans (by simp)
/-- A message costs 1,800 calls of the hash, and the last step 6 and 4 for each event of the log. -/
theorem budget (brief : Brief F Z win) (M : ℕ) : (parts F Z C win false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 4 * s.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (first_calls F Z C)) (Text.leaves_via (first_leaves F Z C) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F Z C x s (by simpa using hx)).1)
    (Text.leaves_via (host_calls F Z C x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_last F Z win brief false a s)) (by omega)
theorem profile : (parts F Z C win false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
end Graupel.Turns.Whole.Mu
namespace Graupel.Turns.Whole
open Common Common.Hop Common.Threshold Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool
/-- Two messages with one μ need a collision of 64 bytes among the game's own calls of the hash of FIPS 204. -/
theorem mus_for {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) (Forgery types))
    (brief : Mu.Brief F Z win) (A : Adversary F Z (Forgery types)) (v : Gains) (M : ℕ) (gains : v.Bounds Move.isOracle A)
    (sends : Sends Move.isOracle A M) : (idealFor F Z C win false).chance A ≤
      (idealFor F Z C win true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) := by
  have own : (Mu.parts F Z C win false).Own Move.isOracle (onSide Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (Mu.parts F Z C win false) Move.isOracle (onSide Mu.watch) A M sends).2.1 _ _
      (Mu.budget F Z C win brief M)
  rw [Mu.ideal_eq, Mu.ideal_eq]
  refine le_trans (Mu.chance_split F Z C win A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (Mu.parts F Z C win false) Move.isOracle Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Mu.profile F Z C win) gains).1 (Fin 64 → Fin 256) Mu.marks (1 / 2 ^ 512) (by positivity) (Mu.spread F Z C win)).1 own)
theorem mus : Mus := fun _ F Z C A _ _ v M gains sends => by
  rw [ideal_for, ideal_for]
  exact mus_for F Z C _ (Mu.brief_clean F Z) A v M gains sends
end Graupel.Turns.Whole
