import Graupel.Proof.Resharing.OutBase
import Graupel.Proof.Resharing.OutCount
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing: two messages with one μ -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open scoped ENNReal
open Graupel.Out.Mu (head take_head fst_logger play_logged logged_chance calls_serveBy isH calls_step spends_more isHO calls_verify)
open Common (Gains Sends onSide)
open Common.Hop (logger)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z α τ : Type} {V : Z → Type}
abbrev Joint (V : Z → Type) : Oracles ⊕ Z → Type := Two Oracles.Ans V
/-- The calls of the hash of FIPS 204, and the first 64 bytes of their answers. -/
def watch : Oracles ⊕ Z → Bool | .inl (.inl (.H _)) => true | _ => false
def marks : (z : Oracles ⊕ Z) → Joint V z → (Fin 64 → Fin 256) | .inl (.inl (.H _)), v => head v | _, _ => 0
def ptH (y : Bytes) : Oracles ⊕ Z := .inl (.inl (.H y))
def mu (pk : PK) (m : Bytes) : Prog (Oracles ⊕ Z) (Joint V) Bytes := digest (fun x => cell (.inl (.H x))) pk m
variable (F : Prims E L kem.CT)
def others (f : Forgery (types L kem.EK)) (w : Log (scheme F)) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.inl (.openers ..)) _ => if r.msg = f.msg then none else some r.msg | _ => none
variable {F}
theorem others_ne {f w m} (h : m ∈ others F f w) : m ≠ f.msg := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split_ifs at he with hm
    simp only [Option.some.injEq] at he
    exact he ▸ hm
  · cases he
/-- The end of the last step, where out gives the verdict. -/
def closing (strict : Bool) (out : Bool → Bool) (pk : PK) (m : Bytes) (ms : List Bytes) (b : Bool) :
    Prog (Oracles ⊕ Z) (Joint V) Bool :=
  mu pk m >>= fun own => ms.mapM (mu pk) >>= fun os => pure (out (b && decide (strict → own ∉ os)))
section
variable (G : (z : Oracles ⊕ Z) → Joint V z) (pk : PK)
def tr : Bytes := take 64 (G (ptH pk.encode))
theorem noDraw_mu (m) : NoDraw (mu (V := V) pk m) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem eval_mu (m) : Hop.eval G (mu pk m) = take 64 (G (ptH (tr G pk ++ m))) := rfl
theorem asked_mu (m) : ptH (tr G pk ++ m) ∈ asked G (mu pk m) := by
  show _ ∈ [ptH (tr G pk ++ m)] ++ ([ptH pk.encode] ++ [])
  simp
theorem mapM_mu : ∀ l : List Bytes, NoDraw (l.mapM (mu (V := V) pk)) ∧
    Hop.eval G (l.mapM (mu pk)) = l.map (fun m => Hop.eval G (mu pk m)) ∧ ∀ m ∈ l, ptH (tr G pk ++ m) ∈ asked G (l.mapM (mu pk))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: l => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu l
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (noDraw_mu pk m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
theorem closing_facts (strict out m ms b) : NoDraw (closing (V := V) strict out pk m ms b) ∧
    Hop.eval G (closing strict out pk m ms b) = out (b && decide (strict → Hop.eval G (mu pk m) ∉ ms.map fun m => Hop.eval G (mu pk m))) ∧
    ptH (tr G pk ++ m) ∈ asked G (closing strict out pk m ms b) ∧
    ∀ m' ∈ ms, ptH (tr G pk ++ m') ∈ asked G (closing strict out pk m ms b) := by
  obtain ⟨nd, ev, pt⟩ := mapM_mu G pk ms
  refine ⟨noDraw_bind (noDraw_mu pk m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, ?_, fun m hm => ?_⟩
  · simp only [closing, eval_bind, eval_pure, ev]
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inr (asked_mu ..)
  · simp only [closing, asked_bind, asked_pure, List.nil_append, List.mem_append]; exact .inl (pt m hm)
theorem closing_false (out m ms b) : fixed G (closing false out pk m ms b) = PMF.pure (out b) := by
  obtain ⟨nd, ev, -⟩ := closing_facts G pk false out m ms b
  rw [fixed_eval G nd, ev]; simp
theorem closing_split (out m ms b) (ne : ∀ m' ∈ ms, m' ≠ m) (lg : Hop.Seen (Joint V)) (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (closing false out pk m ms b) true ≤ fixed G (closing true out pk m ms b) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (closing false out pk m ms b).serve (logger watch) lg) true := by
  obtain ⟨nd, ev, own, all⟩ := closing_facts G pk false out m ms b
  obtain ⟨nd', ev', -, -⟩ := closing_facts G pk true out m ms b
  rw [fixed_eval G nd, fixed_eval G nd', fixed_map, fixed_eval G (noDraw_serve (r := logger watch) nd
    (fun _ _ => fun _ => trivial) lg), PMF.pure_map, eval_logger G watch, ev, ev']
  by_cases hin : Hop.eval G (mu pk m) ∈ ms.map fun m => Hop.eval G (mu pk m)
  · obtain ⟨m', hm, e⟩ := List.mem_map.1 hin
    have na : ¬ Hop.Apart marks (((asked G (closing false out pk m ms b)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) :=
      fun apart => by
        have mem (y) (hy : ptH (tr G pk ++ y) ∈ asked G (closing false out pk m ms b)) :
            (⟨ptH (tr G pk ++ y), G _⟩ : (z : Oracles ⊕ Z) × Joint V z) ∈
              ((asked G (closing false out pk m ms b)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg :=
          List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
        have eq := apart _ (mem m' (all m' hm)) _ (mem m own) (List.ofFn_injective ((take_head _).symm.trans
          (((eval_mu G pk m').symm.trans e).trans (take_head _))))
        simp only [ptH, Sum.inl.injEq, Oracle.H.injEq, List.append_cancel_left_eq] at eq
        exact ne m' hm eq
    refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    rw [@decide_eq_true _ (inst _) na]
    exact (PMF.pure_apply_self _).symm
  · exact le_add_right (le_of_eq (by simp [hin]))
end

/-! ## The game, with the last step in both forms -/
variable (F) (C : Finset (Seat L)) (moment : Moment) (P : Trace E L → Prop)
  (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool Unit Nothing Bool) (out : Bool → B.σ → Bool)
def first0 := opening F C cell (boxed (B.first ()))
def host0 := hosting F cell fun x t => boxed (B.host x t)
def last0 (strict : Bool) (f : Forgery (types L kem.EK)) (w : Players F × B.σ) : Prog (Oracles ⊕ B.Z) (Joint B.V) Bool :=
  (verdict F moment P f w.1).via cell >>= closing strict (out · w.2) w.1.log.pub.1.pk f.msg (others F f w.1.log)
def flat (strict : Bool) : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  .on (laws Oracles.dist B.ν) (first0 F C B) (host0 F B) (last0 F moment P B out strict)
theorem play_eq (strict A) : play (first0 F C B) (host0 F B) (last0 F moment P B out strict) A =
    staging F C B A >>= fun r => last0 F moment P B out strict r.1 r.2 := (then_assoc ..).symm
variable (e : ∀ b s, B.last b s = pure (out b s)) [∀ z, Countable (B.V z)]
instance [∀ z, Countable (V z)] : ∀ z : Oracles ⊕ Z, Countable (Joint V z) := by rintro (_ | _) <;> infer_instance
include e in
theorem loose_le (A) : Game.chance ((players F C (verdict F moment P)).comp B) A ≤ (flat F C moment P B out false).chance A := by
  rw [chain_chance, flat, chance_on, play_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun G => le_of_eq ?_)
  simp only [fixed_bind, ending, last0, closing_false, e]
  rfl
omit [∀ z, Countable (B.V z)] in
include e in
theorem strict_eq (A) : (flat F C moment P B out true).chance A = Game.chance ((players F C (strictly F moment P)).comp B) A := by
  rw [chain_chance, flat, chance_on, play_eq]
  refine congrArg (fun p => (lazy _ (_ >>= p) _ true).toReal) (funext fun r => ?_)
  have one (pk m) : (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _).via cell = mu (V := B.V) pk m := rfl
  have all (pk) (l : List Bytes) : (l.mapM fun m => (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _)).via
      cell = l.mapM (mu (V := B.V) pk) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, one, Hop.via_pure]
  simp only [ending, last0, strictly, Hop.via_bind, then_assoc, one, all, e, Hop.via_pure, pure_then]
  unfold closing
  simp only [true_imp_iff]
  rfl
theorem chance_split (A : Adversary F) : (flat F C moment P B out false).chance A ≤ (flat F C moment P B out true).chance A +
    ((flat F C moment P B out false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on (laws Oracles.dist B.ν) (first0 F C B) (host0 F B) (last0 F moment P B out b) A
  have e' := logged_chance (laws Oracles.dist B.ν) (first0 F C B) (host0 F B) (last0 F moment P B out false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first0 F C B) (host0 F B) (last0 F moment P B out false) Move.isOracle watch,
    ← play_logged (first0 F C B) (host0 F B) (last0 F moment P B out true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le (laws Oracles.dist B.ν) _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ (laws Oracles.dist B.ν) _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ (laws Oracles.dist B.ν) _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ (laws Oracles.dist B.ν) _ _ _ _).1 G, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold val
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  obtain ⟨f, w, lg⟩ := r
  have proj : (fixed G (((verdict F moment P f w.1).via cell).serve (logger watch) lg)).map Prod.fst =
      fixed G ((verdict F moment P f w.1).via cell) := by rw [← fixed_map, fst_logger]
  simp only [last0]
  rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, serve_then, fixed_map, fixed_bind, PMF.map_bind,
    bind_true, bind_true, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split G _ _ _ _ r.1 (fun _ => others_ne) r.2 fun _ => Classical.propDecidable _

/-! ## Counts -/
omit [∀ z, Countable (B.V z)]
theorem spread : Spread (flat F C moment P B out false) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with (((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
def isHs : Oracles → Bool | .inl (.H _) => true | _ => false
def asksH {CT : Type} : Ask E L CT → Bool | .oracle z => isHs z | _ => false
theorem watch_cell (z : Oracles) : watch (Z := Z) (.inl z) = isHs z := by rcases z with (_ | _) | _ <;> rfl
theorem calls_lower {p : Prog (Oracles ⊕ Z) (Joint V) α} {n : ℕ} (u : Law.Calls watch p n) :
    Law.Calls (onSide watch) (lower p) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_cell {p : Prog Oracles Oracles.Ans α} {n : ℕ} (u : Law.Calls isHs p n) : Law.Calls watch (p.via (cell (V := V))) n :=
  (one_mul n) ▸ calls_via u fun z => calls_call _ (by rw [watch_cell, one_mul])
theorem calls_boxed (p : Prog (Empty ⊕ Z) (Two Nothing V) α) : Law.Calls watch (boxed p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => rcases y with y | y; exacts [y.elim, ⟨le_rfl, ih⟩]
theorem hashes_step {CT EK : Type} (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    Law.Calls asksH (c.step r x) 1792 :=
  Light.step (k := 0) ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => le_rfl, fun _ _ => rfl⟩ (Nat.zero_le _)
    (fun s r x => (one_mul 1792) ▸ calls_via (calls_step s r x) fun y => by
      rcases y with (_ | _) | _ | _ <;> exact calls_call _ le_rfl) c r x
/-- The steps in the log. -/
def steps (w : Log (scheme F)) : ℕ := w.events.countP fun | .step .. => true | _ => false
theorem others_length (f) (w : Log (scheme F)) : (others F f w).length ≤ steps F w := by
  rw [others, List.length_filterMap_eq_countP]
  exact List.countP_mono_left fun e _ h => by cases e <;> first | rfl | cases h
theorem host_calls (x : Move (scheme F)) (w : Players F × B.σ) (hx : ¬ x.isOracle) : Law.Calls watch (host0 F B x w) 1792 ∧
    Leaves (fun y => steps F y.2.1.log ≤ steps F w.1.log + 1) (host0 F B x w) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · unfold host0 hosting
    dsimp only
    split_ifs
    · refine ⟨Law.calls_map.2 (calls_serveBy (fun a u => ?_) (hashes_step ..) _), leaves_map _ fun _ => (List.countP_cons_of_pos rfl).le⟩
      rcases a with z | a | a
      · exact Law.calls_map.2 (calls_call _ (congrArg Bool.toNat (watch_cell z)).le)
      · exact calls_pure _
      · exact Law.calls_map.2 (calls_boxed _)
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
theorem calls_mu (pk m) : Law.Calls watch (mu (V := V) pk m) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_mapM (pk) : ∀ l : List Bytes, Law.Calls watch (l.mapM (mu (V := V) pk)) (2 * l.length)
  | [] => calls_pure _
  | m :: l => by
    rw [List.mapM_cons]
    exact calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM pk l) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem calls_valid (f) (w : Log (scheme F)) : Law.Calls isHs ((model F).valid w 4 f) 4 :=
  calls_le (n := 4) (m := 0) (calls_le (n := 4) (m := 0) (calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1)
    (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _) fun _ =>
      calls_add (m := 0) (calls_one _) fun _ => calls_pure _) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _)
    (fun _ => calls_pure _) le_rfl) (fun _ => calls_pure _) le_rfl
theorem calls_dealt : Law.Calls (fun _ => true) ((dealt L).via fun z => cell (V := V) (.inl z)) 3 := by
  refine (one_mul 3) ▸ calls_via (c := fun _ => true) ?_ fun _ => calls_one _
  unfold dealt keyGen
  refine calls_add (n := 3) (m := 0) ?_ fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_pure _
  refine calls_add (n := 0) (m := 3) (calls_sample _) fun _ => calls_add (n := 0) (m := 3) (calls_sample _) fun _ => ?_
  refine calls_add (n := 1) (m := 2) (calls_one _) fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ => ?_
  refine calls_add (n := 1) (m := 0) (calls_one _) fun _ => ?_
  repeat' (first | exact calls_pure _ | exact calls_sample _ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
theorem calls_marked {Q β : Type} {R : Q → Type} (c : Q → Bool) {p : Prog Q R β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c p n := by
  have := calls_via (c' := c) (k := 1) (r := call) h fun x => calls_one x
  rwa [via_self, one_mul] at this
/-- A message costs 1,800 calls of the hash, and the last step 6 and 2 for each step in the log. -/
theorem budget (M : ℕ) : (flat F C moment P B out false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 2 * steps F s.1.log + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 3) (P := fun y => steps F y.2.1.log = 0)
    (calls_lower (calls_add (n := 0) (calls_boxed _) fun _ => Law.calls_map.2 (calls_marked _ calls_dealt)))
    (leaves_via (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by simp [steps, begun, List.countP_eq_zero]) _)
    (by omega) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F B x s (by simpa using hx)).1)
    (leaves_via (host_calls F B x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_add (calls_cell (Law.calls_map.2 (calls_valid F a _))) fun _ =>
    calls_add (calls_mu ..) fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _))
    (by have := others_length F a s.1.log; omega)
theorem profile : (flat F C moment P B out false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
end Graupel.Reshare.Out
namespace Graupel.Reshare
open Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
instance {CT : Type} : ∀ x : PrfIn CT, Countable x.Ans := by
  intro x; cases x <;> first | infer_instance | (rename_i d _; cases d <;> infer_instance)
/-- Two messages with one μ need a collision of 64 bytes among the game's own calls of the hash of FIPS 204. -/
theorem mus : Mus := fun _ _ _ F C moment A _ v M gains sends => by
  have : ∀ z, Countable ((named F C 3 sound).V z) := fun z => inferInstanceAs (Countable (PrfIn.Ans z.2))
  have all (B : Game (Issued _ _) StoreCall.Ans Bool) (out : Bool → B.σ → Bool) (e : ∀ b s, B.last b s = pure (out b s)) [∀ z, Countable (B.V z)] :
      Game.chance ((players F C (verdict F moment (Both F))).comp B) A ≤
      Game.chance ((players F C (strictly F moment (Both F))).comp B) A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) := by
    have own := (tools.owns _ _ _ _ _ _ _ _ (flat F C moment (Both F) B out false) Move.isOracle
      (onSide watch) A M sends).2.1 _ _ (budget F C moment _ B out M)
    refine (loose_le F C moment (Both F) B out e A).trans ((chance_split F C moment (Both F) B out A).trans
      (add_le_add (strict_eq F C moment (Both F) B out e A).le ?_))
    exact (((tools.collides _ _ _ _ (flat F C moment (Both F) B out false) Move.isOracle watch A).2 v 1 (2 ^ 14 * (M + 2))
      (profile F C moment _ B out) gains).1 (Fin 64 → Fin 256) marks (1 / 2 ^ 512) (by positivity) (spread F C moment _ B out)).1 own
  exact all (named F C 3 sound) (fun b s => sound b s.2) fun _ _ => rfl
end Graupel.Reshare
