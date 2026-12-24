import Graupel.Flat.Proof.Outer.Count
import Graupel.Flat.Proof.Outer.Ideal
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Flat Graupel: two messages with one μ

A forgery counts in the strict game unless its μ is the μ of another message on which an honest party ran R1. That
needs two different inputs of the hash of FIPS 204 whose answers agree in 64 bytes, among the calls that the game itself
makes. -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Out.Mu (fst_logger play_logged head take_head logged_chance spends_more calls_serveBy)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The calls of the hash of FIPS 204 in the game. -/
def watch : Cell → Bool | .inl (.inl (.inl (.inl (.inl (.H _))))) => true | _ => false
def marks : (z : Cell) → z.Ans → (Fin 64 → Fin 256) | .inl (.inl (.inl (.inl (.inl (.H _))))), v => head v | _, _ => 0
theorem spread : Hop.Spread (plain F T N C false) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with ((((((y | _) | _) | _) | _) | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## At a fixed table -/
section
variable (G : (z : Cell) → z.Ans) (pk : PK)
def ptH (y : Bytes) : Cell := .inl (pointH y)
/-- The first 64 bytes of the hash of the public key. -/
def tr : Bytes := take 64 (G (ptH pk.encode))
theorem noDraw_mu (m) : NoDraw (mu pk m) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem eval_mu (m) : Hop.eval G (mu pk m) = take 64 (G (ptH (tr G pk ++ m))) := rfl
theorem asked_mu (m) : ptH (tr G pk ++ m) ∈ asked G (mu pk m) := by
  show _ ∈ [ptH (tr G pk ++ m)] ++ ([ptH pk.encode] ++ [])
  simp
theorem mapM_mu : ∀ L : List Bytes, NoDraw (L.mapM (mu pk)) ∧
    Hop.eval G (L.mapM (mu pk)) = L.map (fun m => Hop.eval G (mu pk m)) ∧
    ∀ m ∈ L, ptH (tr G pk ++ m) ∈ asked G (L.mapM (mu pk))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: L => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu L
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (noDraw_mu pk m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
theorem others_ne {f : Forgery types} {w : Log (scheme F T N)} {m : Bytes} (h : m ∈ others F T N f w) : m ≠ f.msg := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split_ifs at he with hm
    simp only [Option.some.injEq] at he
    exact he ▸ hm
  · cases he
theorem closing_facts (strict b f) (s : Scene F T N (Hashed E)) : let pk := s.1.1.pub.pk
    NoDraw (closing F T N strict b f s) ∧
    Hop.eval G (closing F T N strict b f s) = (b && decide (Apart F s.2.2 ∧ (strict → Hop.eval G (mu pk f.msg) ∉
      (others F T N f s.1.1).map fun m => Hop.eval G (mu pk m)))) ∧
    ptH (tr G pk ++ f.msg) ∈ asked G (closing F T N strict b f s) ∧
    ∀ m ∈ others F T N f s.1.1, ptH (tr G pk ++ m) ∈ asked G (closing F T N strict b f s) := by
  obtain ⟨nd, ev, pt⟩ := mapM_mu G s.1.1.pub.pk (others F T N f s.1.1)
  refine ⟨noDraw_bind (noDraw_mu _ f.msg) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, ?_, fun m hm => ?_⟩
  · simp only [closing, eval_bind, eval_pure, ev]
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inr (asked_mu ..)
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inl (pt m hm)
theorem closing_split (b f s) (lg : Hop.Seen Cell.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (closing F T N false b f s) true ≤ fixed G (closing F T N true b f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (closing F T N false b f s).serve (logger watch) lg) true := by
  obtain ⟨nd, ev, own, all⟩ := closing_facts F T N G false b f s
  obtain ⟨nd', ev', -, -⟩ := closing_facts F T N G true b f s
  rw [fixed_eval G nd, fixed_eval G nd', fixed_map, fixed_eval G (noDraw_serve (r := logger watch) nd
    (fun _ _ => fun _ => trivial) lg), PMF.pure_map, eval_logger G watch, ev, ev']
  generalize s.1.1.pub.pk = pk at *
  cases b
  · simp
  by_cases ap : Apart F s.2.2
  swap
  · simp [ap]
  by_cases hin : Hop.eval G (mu pk f.msg) ∈ (others F T N f s.1.1).map fun m => Hop.eval G (mu pk m)
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 hin
    have na : ¬ Hop.Apart marks (((asked G (closing F T N false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) :=
      fun apart => by
        have mem (y) (hy : ptH (tr G pk ++ y) ∈ asked G (closing F T N false true f s)) :
            (⟨ptH (tr G pk ++ y), G _⟩ : (z : Cell) × z.Ans) ∈
              ((asked G (closing F T N false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg :=
          List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
        have eq := apart _ (mem m (all m hm)) _ (mem f.msg own) (List.ofFn_injective ((take_head _).symm.trans
          (((eval_mu G pk m).symm.trans e).trans (take_head _))))
        simp only [ptH, Sum.inl.injEq, Base.H.injEq, List.append_cancel_left_eq] at eq
        exact others_ne F T N hm eq
    refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    rw [@decide_eq_true _ (inst _) na]
    exact (PMF.pure_apply_self _).symm
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_of_eq ?_))
    simp [ap, hin]
theorem last_split (f : Forgery types) (s : Scene F T N (Hashed E)) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (ends F T N false f s) true ≤ fixed G (ends F T N true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (ends F T N false f s).serve (logger watch) lg) true := by
  unfold ends
  generalize verdict F T N cell f (conf F T N s) = p
  have proj : (fixed G (p.serve (logger watch) lg)).map Prod.fst = fixed G p := by rw [← fixed_map, fst_logger]
  rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, Text.serve_then, fixed_map, fixed_bind, PMF.map_bind,
    bind_true, bind_true, bind_true, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split F T N G r.1 f s r.2 inst
end
abbrev opens := opening F T N C cell ([] : Hashed E)
abbrev hosts := host F T N cell (listing F C cell renewed)
theorem chance_split (A : Player F T N) :
    (plain F T N C false).chance A ≤ (plain F T N C true).chance A +
      ((plain F T N C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (opens F T N C) (hosts F T N C) (ends F T N b) A
  have e' := logged_chance Cell.dist (opens F T N C) (hosts F T N C) (ends F T N false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (opens F T N C) (hosts F T N C) (ends F T N false)
    Move.isOracle watch, ← play_logged (opens F T N C) (hosts F T N C) (ends F T N true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F T N G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _

/-! ## Counts -/
theorem calls_lower {β : Type} {p : Prog Cell Cell.Ans β} {n : ℕ} (u : Law.Calls watch p n) :
    Law.Calls (onSide watch) (lower p) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_cell {β : Type} {p : Prog Oracle Oracle.Ans β} {n : ℕ} (u : Law.Calls (fun z => watch (.inl z)) p n) :
    Law.Calls watch (p.via cell) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_renewed (c : PrfCall) : Law.Calls watch (renewed c) 0 := by
  unfold renewed; split
  · exact calls_sample _
  · exact calls_call _ le_rfl
theorem calls_listing (p : Secrets) (x : Call E) (l : Hashed E) :
    Law.Calls watch (listing F C cell renewed p x l) (mark true false x).toNat := by
  rcases x with z | y | ⟨j, y⟩
  · exact Law.calls_map.2 (calls_call _ (le_of_eq (by rcases z with (((((_ | _) | _) | _) | _) | _) <;> rfl)))
  · exact calls_pure _
  · exact Law.calls_map.2 (Law.calls_mono (calls_ite (calls_pure _) (calls_renewed _)) (Nat.zero_le _))
theorem host_calls (x : Move (scheme F T N)) (s : Scene F T N (Hashed E)) (hx : ¬ x.isOracle) :
    Law.Calls watch (hosts F T N C x s) 1792 ∧
      Leaves (fun y => y.2.1.1.events.length ≤ s.1.1.events.length + 1) (hosts F T N C x s) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · rw [hosts, host_step]
    split_ifs
    · refine ⟨Law.calls_map.2 (calls_serveBy (calls_listing F C _) ?_ _), leaves_map _ fun _ => le_rfl⟩
      unfold moved
      cases input (s.1.2 i).secrets y
      exacts [calls_pure _, hashes_step ..]
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
theorem calls_verdict (f : Forgery types) (g : Config (scheme F T N)) : Law.Calls watch (verdict F T N cell f g) 4 :=
  Law.calls_map.2 (calls_cell (calls_add (n := 4) (m := 0) (calls_add (n := 4) (m := 0) (calls_add (n := 4) (m := 0)
    (calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_digest (h := 1) (fun _ => calls_one _) _ _) fun _ =>
      calls_add (m := 0) (calls_one _) fun _ => calls_pure _) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ =>
        calls_pure _) fun _ => calls_pure _) fun _ => calls_pure _) fun _ => calls_pure _))
theorem calls_mu (pk : PK) (m : Bytes) : Law.Calls watch (mu pk m) 2 := calls_digest (h := 1) (fun _ => calls_one _) _ _
theorem calls_mapM (pk : PK) : ∀ L : List Bytes, Law.Calls watch (L.mapM (mu pk)) (2 * L.length)
  | [] => calls_pure _
  | m :: L => by
    rw [List.mapM_cons]
    exact calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM pk L) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem calls_ends (strict : Bool) (f : Forgery types) (s : Scene F T N (Hashed E)) :
    Law.Calls watch (ends F T N strict f s) (2 * s.1.1.events.length + 6) :=
  calls_le (calls_verdict ..) (fun _ => calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM ..) fun _ =>
    calls_pure _) le_rfl) (by have : (others F T N f s.1.1).length ≤ _ := List.length_filterMap_le _ _; omega)
theorem calls_deal : Law.Calls (fun z => watch (.inl z)) (deal F T N) 0 := by
  unfold deal keyGen expand
  repeat' (first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl | refine none_map _ ?_ |
    refine none_bind ?_ fun _ => ?_)
theorem opens_leaves : Leaves (fun y => y.2.1.1.events.length ≤ 128) (opens F T N C) := by
  refine leaves_map _ fun d => ?_
  simp only [begin, List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ C).trans (by simp)
/-- A message costs 1,800 calls of the hash, and the last step 6 and 2 for each event of the log. -/
theorem budget (M : ℕ) : (plain F T N C false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 2 * s.1.1.events.length + 6) M (2 ^ 13 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (Law.calls_map.2 (calls_cell (calls_deal F T N))))
    (Text.leaves_via (opens_leaves F T N C) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 13 * (M + 2) = 8192 * M + 16384 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F T N C x s (by simpa using hx)).1)
    (Text.leaves_via (host_calls F T N C x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_ends F T N false a s)) (by omega)
theorem profile : (plain F T N C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
theorem mus_le (A : Player F T N) (q M : ℕ) (h : ∀ i, Law.Calls Move.isOracle (A i) q) (sends : Sends Move.isOracle A M) :
    (plain F T N C false).chance A ≤ (plain F T N C true).chance A + (q + 2 ^ 13 * (M + 2)) ^ 2 / 2 ^ 512 := by
  have own : (plain F T N C false).Own Move.isOracle (onSide watch) A (2 ^ 13 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (plain F T N C false) Move.isOracle (onSide watch) A M sends).2.1 _ _ (budget F T N C M)
  refine (chance_split F T N C A).trans (add_le_add le_rfl (le_trans
    ((((tools.collides _ _ _ _ (plain F T N C false) Move.isOracle watch A).2 (.counted q) 1 (2 ^ 13 * (M + 2))
      (profile F T N C) ((Pass.meets _ _ _ _ _).1 A q h)).1 (Fin 64 → Fin 256) marks (1 / 2 ^ 512) (by positivity)
      (spread F T N C)).1 own) ?_))
  simp only [Gains.counted, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, mul_one_div]
  have : (0 : ℝ) ≤ q + 2 ^ 13 * (M + 2) := by positivity
  generalize (q + 2 ^ 13 * (M + 2) : ℝ) = n at this ⊢
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
end Graupel.Flat.Outside
