import Graupel.Proof.Layer.All
import Graupel.Proof.TextLaw
import Graupel.Proof.Top.OutBase
import Graupel.Proof.Top.OutMuCount
import Graupel.Proof.Top.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: two messages with one μ

A forgery counts in the strict game unless its μ is the μ of another message on which an honest party ran W1. That
needs two different inputs of the hash of FIPS 204 whose answers agree in 64 bytes, among the calls that the game itself
makes. -/
noncomputable section
namespace Graupel.Out.Mu
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Game Gains Sends onSide)
open Common.Hop (logger Seen)
open Common (avg Tab)
open scoped ENNReal
variable {Z α β σ : Type} {V : Z → Type}

/-! ## Logs change nothing -/
theorem fst_logger (w : Z → Bool) (p : Prog Z V α) (l : Hop.Seen V) : Prod.fst <$> p.serve (logger w) l = p := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b l)
  | ask z k ih => exact congrArg _ (funext fun y => ih y _)
/-- A host on the states s that acts as h on π s. -/
theorem serve_onto {Q τ : Type} {R : Q → Type} {H : (x : Q) → σ → Prog Z V (R x × σ)} {h : (x : Q) → τ → Prog Z V (R x × τ)}
    (π : σ → τ) (e : ∀ x s, (fun r => (r.1, π r.2)) <$> H x s = h x (π s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, π r.2)) <$> p.serve H s = p.serve h (π s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (fun r => (r.1, π r.2)) <$> (H x s >>= fun r => (k r.1).serve H r.2) = h x (π s) >>= fun r => (k r.1).serve h r.2
    rw [← e x s, Text.map_then, Text.then_map]
    exact congrArg _ (funext fun y => ih y.1 y.2)
/-- The logged run, read with a last step that ignores the log, is the run. -/
theorem play_logged {I Q : Type} {R : Q → Type} (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V β) (o : Q → Bool) (w : Z → Bool) (A : I → Prog Q R α) :
    play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger w) [])
      (fun x s => if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger w) s.2)
      (fun a s => l a s.1) A = play f h l A := by
  have first : (fun y => (y.1, y.2.1)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger w) []) = f := by
    rw [Text.map_twice]; exact fst_logger w f []
  have host (x : Q) (s : σ × Hop.Seen V) : (fun r => (r.1, r.2.1)) <$> (if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else
      (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger w) s.2) = h x s.1 := by
    split_ifs
    · rw [Text.map_twice]; exact (congrArg (· <$> h x s.1) rfl).trans (id_map _)
    · rw [Text.map_twice]; exact fst_logger w _ _
  unfold play
  conv_rhs => rw [← first]
  simp only [Text.map_then]
  refine congrArg _ (funext fun a => ?_)
  have e := serve_onto Prod.fst host (A a.1.1) (a.1.2, a.2)
  dsimp only at e ⊢
  rw [← e, Text.map_then]

/-! ## Marks -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
/-- The calls of the hash of FIPS 204 in the game. -/
def watch : Cell → Bool | .inl (.H _) => true | _ => false
/-- The first 64 bytes of an answer. -/
def head (o : Out) : Fin 64 → Fin 256 := fun i => o (i.castLE (by decide))
theorem take_head (o : Out) : take 64 o = List.ofFn (head o) := List.ext_getElem
  (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
def marks : (z : Cell) → z.Ans → (Fin 64 → Fin 256) | .inl (.H _), v => head v | _, _ => 0
theorem spread : Spread (ideal F T N mo C false) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with ((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The last step -/
def ora' (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
def mu (g : Out.Conf F T N) (m : Bytes) : Prog Cell Cell.Ans Bytes := digest (fun x => ora' (.H x)) g.log.pub.pk m
def others (f : Forgery types) (g : Out.Conf F T N) : List Bytes := g.log.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none
def closing (strict b : Bool) (f : Forgery types) (g : Out.Conf F T N × Seen E) : Prog Cell Cell.Ans Bool :=
  mu F T N g.1 f.msg >>= fun own => (others F T N f g.1).mapM (mu F T N g.1) >>= fun os =>
    pure (b && decide (Apart F g.2 ∧ (strict → own ∉ os)))
/-! ## At a fixed table -/
variable (G : (z : Cell) → z.Ans)
/-- The first 64 bytes of the hash of the public key. -/
def tr (g : Out.Conf F T N) : Bytes := take 64 (G (.inl (.H g.log.pub.pk.encode)))
def ptH (y : Bytes) : Cell := .inl (.H y)
theorem noDraw_mu (g m) : NoDraw (mu F T N g m) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem eval_mu (g m) : Hop.eval G (mu F T N g m) = take 64 (G (ptH (tr F T N G g ++ m))) := rfl
theorem asked_mu (g m) : ptH (tr F T N G g ++ m) ∈ asked G (mu F T N g m) := by
  show _ ∈ [ptH (tr F T N G g ++ m)] ++ ([ptH g.log.pub.pk.encode] ++ [])
  simp
theorem mapM_mu (g) : ∀ L : List Bytes, NoDraw (L.mapM (mu F T N g)) ∧
    Hop.eval G (L.mapM (mu F T N g)) = L.map (fun m => Hop.eval G (mu F T N g m)) ∧
    ∀ m ∈ L, ptH (tr F T N G g ++ m) ∈ asked G (L.mapM (mu F T N g))
  | [] => ⟨noDraw_pure _, rfl, fun _ h => nomatch h⟩
  | m :: L => by
    obtain ⟨nd, ev, pt⟩ := mapM_mu g L
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (noDraw_mu F T N g m) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, fun m' hm => ?_⟩
    · simp only [eval_bind, eval_pure, ev, List.map_cons]
    · simp only [asked_bind, asked_pure, List.nil_append, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (asked_mu ..)
      · exact .inl (pt m' hm)
theorem others_ne {f : Forgery types} {g : Out.Conf F T N} {m : Bytes} (h : m ∈ others F T N f g) : m ≠ f.msg := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.1 h
  split at he
  · split_ifs at he with hm
    simp only [Option.some.injEq] at he
    exact he ▸ hm
  · cases he
theorem closing_facts (strict b f s) : NoDraw (closing F T N strict b f s) ∧
    Hop.eval G (closing F T N strict b f s) = (b && decide (Apart F s.2 ∧ (strict → Hop.eval G (mu F T N s.1 f.msg) ∉
      (others F T N f s.1).map fun m => Hop.eval G (mu F T N s.1 m)))) ∧
    ptH (tr F T N G s.1 ++ f.msg) ∈ asked G (closing F T N strict b f s) ∧
    ∀ m ∈ others F T N f s.1, ptH (tr F T N G s.1 ++ m) ∈ asked G (closing F T N strict b f s) := by
  obtain ⟨nd, ev, pt⟩ := mapM_mu F T N G s.1 (others F T N f s.1)
  refine ⟨noDraw_bind (noDraw_mu F T N s.1 f.msg) fun _ => noDraw_bind nd fun _ => noDraw_pure _, ?_, ?_, fun m hm => ?_⟩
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
  cases b
  · simp
  by_cases ap : Apart F s.2
  swap
  · simp [ap]
  by_cases hin : Hop.eval G (mu F T N s.1 f.msg) ∈ (others F T N f s.1).map fun m => Hop.eval G (mu F T N s.1 m)
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 hin
    have na : ¬ Hop.Apart marks (((asked G (closing F T N false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg) :=
      fun apart => by
        have mem (y) (hy : ptH (tr F T N G s.1 ++ y) ∈ asked G (closing F T N false true f s)) :
            (⟨ptH (tr F T N G s.1 ++ y), G _⟩ : (z : Cell) × z.Ans) ∈
              ((asked G (closing F T N false true f s)).filter watch).map (fun z => ⟨z, G z⟩) ++ lg :=
          List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)
        have eq := apart _ (mem m (all m hm)) _ (mem f.msg own) (List.ofFn_injective ((take_head _).symm.trans
          (((eval_mu F T N G s.1 m).symm.trans e).trans (take_head _))))
        simp only [ptH, Sum.inl.injEq, Oracle.H.injEq, List.append_cancel_left_eq] at eq
        exact others_ne F T N hm eq
    refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    rw [@decide_eq_true _ (inst _) na]
    exact (PMF.pure_apply_self _).symm
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_of_eq ?_))
    simp [ap, hin]
theorem last_split (f : Forgery types) (s : Out.Conf F T N × Seen E) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (verdict F T N mo ora' f s.1 >>= fun b => closing F T N false b f s) true ≤
      fixed G (verdict F T N mo ora' f s.1 >>= fun b => closing F T N true b f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$>
        (verdict F T N mo ora' f s.1 >>= fun b => closing F T N false b f s).serve (logger watch) lg) true := by
  have proj : (fixed G ((verdict F T N mo ora' f s.1).serve (logger watch) lg)).map Prod.fst = fixed G (verdict F T N mo ora' f s.1) := by
    rw [← fixed_map, fst_logger]
  rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, Text.serve_then, fixed_map, fixed_bind, PMF.map_bind,
    bind_true, bind_true, bind_true, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split F T N G r.1 f s r.2 inst
end Graupel.Out.Mu
namespace Graupel.Out.Mu
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Game Gains Sends onSide)
open Common.Hop (logger Seen)
open Common (avg Tab)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
/-- A game on oracles, with a log of its own calls that watch marks. -/
theorem logged_chance {Z V σ α} {I Q : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (o : Q → Bool) (w : Z → Bool)
    (fin : Bool → σ → Hop.Seen V → Prop) (A : I → Prog Q R α) :
    ((Game.on (I := I) (R := R) (α := α) (Z := Z) (V := V) (σ := σ) ν f h l).logged o w fin).chance A =
      (lazy (V := V) ν (play (Z := Z) (V := V) (σ := σ × Hop.Seen V) (β := Bool) ((fun r : (I × σ) × Hop.Seen V => (r.1.1, r.1.2, r.2)) <$> f.serve (logger (V := V) w) [])
        (fun (x : Q) (s : σ × Hop.Seen V) => if o x then (fun r : R x × σ => (r.1, r.2, s.2)) <$> h x s.1 else
          (fun r : (R x × σ) × Hop.Seen V => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger (V := V) w) s.2)
        (fun (a : α) (s : σ × Hop.Seen V) => (fun r : Bool × Hop.Seen V => decide (fin r.1 s.1 r.2)) <$>
          (l a s.1).serve (logger (V := V) w) s.2) A) (fun _ => none) true).toReal := by
  unfold Game.logged; rw [chance_on]; simp only [Game.on, raise_lower]; rfl
/-- The parts of the game ideal. -/
def first0 : Prog Cell Cell.Ans (Given E × Out.Conf F T N × Seen E) := (fun y => (y.1, y.2, [])) <$> opening F T N C ora'
def host0 := hosting F T N ora' (listing F C ora' freshly)
def last0 (strict : Bool) (f : Forgery types) (g : Out.Conf F T N × Seen E) : Prog Cell Cell.Ans Bool :=
  verdict F T N mo ora' f g.1 >>= fun b => closing F T N strict b f g
theorem chance_split (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (ideal F T N mo C false).chance A ≤ (ideal F T N mo C true).chance A +
      ((ideal F T N mo C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N mo b) A
  have e' := logged_chance Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N mo false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N mo false)
    Move.isOracle watch, ← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N mo true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F T N mo G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
/-! ## Counts -/
/-- The calls of the hash of FIPS 204 among the oracles. -/
def isHO : Oracle → Bool | .H _ => true | _ => false
theorem watch_ora (z : Oracle) : watch (.inl z) = isHO z := by cases z <;> rfl
theorem calls_lower {β : Type} {p : Prog Cell Cell.Ans β} {n : ℕ} (u : Law.Calls watch p n) :
    Law.Calls (onSide watch) (lower p) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem calls_ora {β : Type} {p : Prog Oracle Oracle.Ans β} {n : ℕ} (u : Law.Calls isHO p n) : Law.Calls watch (p.via ora') n :=
  (one_mul n) ▸ calls_via u fun z => calls_call _ (by rw [watch_ora, one_mul])
theorem spends_more {α} {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {P : α → Prop} {P' : α → ℕ → Prop}
    (h : Law.Calls c p k) (l : Leaves P p) (le : k ≤ n) (h' : ∀ a m, P a → n - k ≤ m → P' a m) : Law.Spends c p n P' := by
  have := (spends_of h l).add (n - k)
  rw [Nat.add_sub_cancel' le] at this
  exact this.imp fun a m ⟨j, u, e⟩ => h' a m u (by omega)
/-- A host that pays for each call what c marks. -/
theorem calls_serveBy {σ α} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x u, Law.Calls c' (h x u) (c x).toNat) {p : Prog Q R α} {n : ℕ}
    (hp : Law.Calls c p n) (u : σ) : Law.Calls c' (p.serve h u) n := by
  induction p generalizing n u with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) u
  | ask x k ih => exact calls_le (hh x u) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem calls_freshly (c : PrfCall) : Law.Calls watch (freshly c) 0 := by
  unfold freshly; split
  · exact calls_sample _
  · exact calls_call _ le_rfl
theorem calls_listing (p : Secrets) (x : Call E) (l : Seen E) :
    Law.Calls watch (listing F C ora' freshly p x l) (isH x).toNat := by
  rcases x with z | y | ⟨j, y⟩
  · exact Law.calls_map.2 (calls_call _ (le_of_eq (by cases z <;> rfl)))
  · exact calls_pure _
  · exact Law.calls_map.2 (calls_ite (calls_pure _) (calls_freshly _))
theorem host_calls (x : Move (scheme F T N)) (s : Out.Conf F T N × Seen E) (hx : ¬ x.isOracle) :
    Law.Calls watch (host0 F T N C x s) 1792 ∧
      Leaves (fun y => y.2.1.log.events.length ≤ s.1.log.events.length + 1) (host0 F T N C x s) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · rcases s with ⟨g, u⟩
    unfold host0 hosting
    dsimp only
    split_ifs
    · refine ⟨Law.calls_map.2 ?_, leaves_map _ fun _ => by simp [Log.add]⟩
      cases input (g.state i).secrets y
      · exact calls_pure _
      · exact calls_serveBy (calls_listing F C _) (calls_step _ _ _) _
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
theorem calls_verify (pk : PK) (msg : Bytes) (σ : Sig) :
    Law.Calls isHO (verify (fun x => (call (Oracle.H x) : Prog Oracle Oracle.Ans Out)) pk msg σ) 4 :=
  calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
    calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
    calls_pure _) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_verdict (f : Forgery types) (g : Out.Conf F T N) : Law.Calls watch (verdict F T N mo ora' f g) 4 :=
  Law.calls_map.2 (calls_ora (calls_le (n := 4) (m := 0) (calls_le (n := 4) (m := 0) (calls_verify ..)
    (fun _ => calls_pure _) le_rfl) (fun _ => calls_pure _) le_rfl))
theorem calls_mu (g : Out.Conf F T N) (m : Bytes) : Law.Calls watch (mu F T N g m) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem calls_mapM (g : Out.Conf F T N) : ∀ L : List Bytes, Law.Calls watch (L.mapM (mu F T N g)) (2 * L.length)
  | [] => calls_pure _
  | m :: L => by
    rw [List.mapM_cons]
    exact calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM g L) fun _ => calls_pure _)
      (by simp only [List.length_cons]; omega)
theorem others_length (f : Forgery types) (g : Out.Conf F T N) : (others F T N f g).length ≤ g.log.events.length :=
  List.length_filterMap_le _ _
theorem calls_last (strict : Bool) (f : Forgery types) (s : Out.Conf F T N × Seen E) :
    Law.Calls watch (last0 F T N mo strict f s) (2 * s.1.log.events.length + 6) :=
  calls_le (calls_verdict ..) (fun _ => calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM ..) fun _ =>
    calls_pure _) le_rfl) (by have := others_length F T N f s.1; omega)
theorem calls_deal : Law.Calls isHO (deal F T N) 0 := by
  unfold deal keyGen
  repeat' (first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl |
    refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
theorem first_calls : Law.Calls watch (first0 F T N C) 0 :=
  Law.calls_map.2 (Law.calls_map.2 (calls_ora (calls_deal F T N)))
theorem first_leaves : Leaves (fun y => y.2.1.log.events.length ≤ 128) (first0 F T N C) := by
  unfold first0 opening
  rw [Text.map_twice]
  refine leaves_map _ fun d => ?_
  simp only [List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ C).trans (by simp)
/-- A message costs 1,800 calls of the hash, and the last step 6 and 2 for each event of the log. -/
theorem budget (M : ℕ) : (ideal F T N mo C false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 2 * s.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (first_calls F T N C)) (Text.leaves_via (first_leaves F T N C) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F T N C x s (by simpa using hx)).1)
    (Text.leaves_via (host_calls F T N C x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_last F T N mo false a s)) (by omega)
theorem profile : (ideal F T N mo C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
end Graupel.Out.Mu
namespace Graupel
open Common.Threshold Graupel.Proof.Hops.Tool
/-- Two messages with one μ need a collision of 64 bytes among the game's own calls of the hash of FIPS 204. -/
theorem mus (mo : Moment) : Mus mo := fun _ F T N C A _ _ _ v M gains sends => by
  have own : (ideal F T N mo C false).Own Move.isOracle (onSide Out.Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (ideal F T N mo C false) Move.isOracle (onSide Out.Mu.watch) A M sends).2.1
      _ _ (Out.Mu.budget F T N mo C M)
  refine le_trans (Out.Mu.chance_split F T N mo C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (ideal F T N mo C false) Move.isOracle Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Out.Mu.profile F T N mo C) gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity)
      (Out.Mu.spread F T N mo C)).1 own)
end Graupel
