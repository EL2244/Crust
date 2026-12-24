import Graupel.Proof.IdealKeygen.Resharing.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: two messages with one μ -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg Game onSide)
open Common.Hop (play logger)
open Graupel.Proof.Text (serve_then map_twice map_done map_then then_map then_assoc lazy_of_fixed leaves_via)
open Graupel.Reshare.Runs (flagging)
open Graupel.Out.Mu (fst_logger play_logged logged_chance calls_serveBy spends_more)
open Graupel.Tamper (Short)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short
namespace Mu

/-! ## The game, with the last step in both forms -/
/-- Before the choice, before the change, and after it. -/
inductive Stand
  | dealt (k : Rings L kem) (x : Party → RQ) (κ : Keys) | drawn (k : Rings L kem) (x : Party → RQ) (κ : Keys)
  | running (g : Hashed E L) (κ : Keys) (w : Running (F.naming g) (Out.Lasting L kem))
/-- The state at the change. -/
def entered (s : Scene L kem) : Stand F := .running (title s.handle s.κ.table) s.κ
  ((start (s.prims F) C s.k.1 s.κ.table s.x, (s.k, .start C 6 s.k.2), ⟨[], [], []⟩), [])
def first : Prog _ (Cells L kem.CT) (Given F × Stand F) := closed (rings L kem) >>= fun k =>
  (fun y => (view F (issued C k) y.1.table y.2, .dealt k y.2 y.1)) <$> (dealing L).via fun z => cell (.inl z)
def host : (y : Call F) → Stand F → Prog _ (Cells L kem.CT) (Reply F y × Stand F)
  | .inl (.inl y), .running g κ w => (fun r => (r.1, .running g κ r.2)) <$>
      recast F (noted (F.naming g) C cell (fun _ => keeping (F.naming g) C 3) κ) y w
  | .inl (.inl y), s => (·, s) <$> waits F cell y
  | .inl (.inr d), .drawn k x κ => pure ((), entered F C (scene C k x κ d))
  | .inl (.inr _), s => pure ((), s)
  | .inr c, .dealt k x κ => (fun κ => (some (IdealKeygen.bodies κ), .drawn k x κ)) <$> sample (c.draw κ)
  | .inr _, s => pure (none, s)
def last (strict : Bool) (f : Forgery (types L kem.EK)) : Stand F → Prog _ (Cells L kem.CT) Bool
  | .running g κ w => if Short κ then Release.last0 (F.naming g) strict f w else pure false
  | _ => pure false
def flat (strict : Bool) : Game (Given F) (Reply F) (Forgery (types L kem.EK)) :=
  .on Cells.law (first F C) (host F C) (last F strict)
abbrev kept (s : Scene L kem) (q : Player (s.prims F)) :=
  run (s.prims F) C cell (fun _ => keeping (s.prims F) C 3) s.κ s.k.1 s.x (s.k, .start C 6 s.k.2) q
theorem play_eq (strict A) : play (first F C) (host F C) (last F strict) A =
    closed (rings L kem) >>= fun k => ((dealing L).via fun z => cell (.inl z)) >>= fun y => phased F cell y.1 (fun κ d q =>
      let s := scene C k y.2 κ d; kept F C s (moved _ q) >>= fun r => if Short s.κ then Release.last0 _ strict r.1 r.2 else pure false)
      (A (view F (issued C k) y.1.table y.2)) := by
  rw [play, first, then_assoc]
  refine bind_congr fun k => (map_then ..).trans (bind_congr fun y => ?_)
  refine serve_phased F cell y.1 (Stand.dealt k y.2 y.1) (Stand.drawn k y.2) _ (fun x => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun κ d p => ?_) _
  · cases x <;> rfl
  · generalize hs : scene C k y.2 κ d = s
    have := serve_running F (h := host F C) (Stand.running (title s.handle s.κ.table) s.κ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) p
      ((start (s.prims F) C s.k.1 s.κ.table s.x, (s.k, .start C 6 s.k.2), ⟨[], [], []⟩), [])
    rw [serve_moved] at this
    subst hs
    exact (congrArg (· >>= _) this).trans (map_then ..)
theorem fixed_play (G strict) (fin : (F : Prims E L kem.CT) → Release.Final F)
    (same : ∀ F r, fixed G (Release.last0 F strict r.1 r.2) = fixed G (Release.judged F (fin F) r)) (A) :
    fixed G (play (first F C) (host F C) (last F strict) A) true =
      fixed G (whole F C cell (tail F C (fun F _ => keeping F C 3) fin) A) true := by
  rw [play_eq, whole, fixed_bind, fixed_bind, bind_true, bind_true]
  refine congrArg _ (funext fun k => ?_)
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine congrArg _ (funext fun y => ?_)
  rw [fixed_phased F G (g := fun z => G (.inl z)) fun _ => rfl, fixed_phased F G (g := fun z => G (.inl z)) fun _ => rfl]
  refine congrArg (ahead F _ _ · _) (funext₃ fun κ d q => ?_)
  unfold tested tail
  dsimp only
  split_ifs
  · simp only [fixed_bind, same]
  · rw [fixed_bind]; exact congrArg (· true) (PMF.bind_const ..)
theorem chance_eq (strict) (fin : (F : Prims E L kem.CT) → Release.Final F)
    (same : ∀ G F r, fixed G (Release.last0 F strict r.1 r.2) = fixed G (Release.judged F (fin F) r)) (A) :
    (flat F C strict).chance A = staged F C fin 3 A := by
  rw [flat, chance_on]
  exact congrArg _ (le_antisymm (lazy_of_fixed _ fun G => (fixed_play F C G _ _ (same G) A).le)
    (lazy_of_fixed _ fun G => (fixed_play F C G _ _ (same G) A).ge))
theorem loose (A) : (flat F C false).chance A = staged F C both 3 A := chance_eq F C _ _ (fun G F r => by
  simp only [fixed_bind, Release.judged, Release.last0, closing_false, fixed_map]
  rfl) A
theorem strict (A) : (flat F C true).chance A = staged F C Release.strictly 3 A := chance_eq F C _ _ (fun G F r => congrArg _ (by
  have one (pk m) : (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _).via cell =
      mu (V := Spot.Ans (L := L) (CT := kem.CT)) pk m := rfl
  have all (pk) (l : List Bytes) : (l.mapM fun m => (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _)).via
      cell = l.mapM (mu (V := Spot.Ans (L := L) (CT := kem.CT)) pk) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, one, Hop.via_pure]
  simp only [Release.judged, Release.last0, Release.strictly, Hop.via_bind, then_map, one, all, Hop.via_pure, map_done]
  unfold closing
  simp only [true_imp_iff])) A
theorem last_split (G f s lg) (inst : ∀ l, Decidable (¬ Hop.Apart Out.marks l)) :
    fixed G (last F false f s) true ≤ fixed G (last F true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (last F false f s).serve (logger watch) lg) true := by
  rcases s with _ | _ | ⟨g, κ, w⟩
  · exact le_self_add
  · exact le_self_add
  simp only [last]
  split_ifs
  swap; · exact le_self_add
  generalize F.naming g = F at w ⊢
  have proj : (fixed G (((Release.verdict F (Both F) f w.1.1 w.2).via cell).serve (logger watch) lg)).map Prod.fst =
      fixed G ((Release.verdict F (Both F) f w.1.1 w.2).via cell) := by rw [← fixed_map, fst_logger]
  simp only [Release.last0]
  rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, serve_then, fixed_map, fixed_bind, PMF.map_bind,
    bind_true, bind_true, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split G _ _ _ _ r.1 (fun _ => others_ne) r.2 inst
theorem split (A : Adversary F) : (flat F C false).chance A ≤ (flat F C true).chance A +
    ((flat F C false).logged (isOracle F) watch fun _ _ l => ¬ Hop.Apart Out.marks l).chance A := by
  have e (b : Bool) := chance_on Cells.law (first F C) (host F C) (last F b) A
  have e' := logged_chance Cells.law (first F C) (host F C) (last F false) (isOracle F) watch (fun _ _ l => ¬ Hop.Apart Out.marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first F C) (host F C) (last F false) (isOracle F) watch,
    ← play_logged (first F C) (host F C) (last F true) (isOracle F) watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cells.law _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _

/-! ## Counts -/
theorem noted_calls (κ) (x : Move (scheme F)) (w) (hx : ¬ x.isOracle) :
    Law.Calls watch (noted F C cell (fun _ => keeping F C 3) κ x w) 1792 ∧
      Leaves (fun y => steps F y.2.1.1.log ≤ steps F w.1.1.log + 1) (noted F C cell (fun _ => keeping F C 3) κ x w) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact (hx rfl).elim
  · unfold noted flagging
    dsimp only
    split_ifs
    · refine ⟨Law.calls_map.2 (Law.calls_map.2 (calls_serveBy (fun a u => ?_) (hashes_step ..) _)), by
        rw [map_twice]; exact leaves_map _ fun _ => (List.countP_cons_of_pos rfl).le⟩
      rcases a with z | a | a
      · exact Law.calls_map.2 (calls_call _ (congrArg Bool.toNat (watch_cell z)).le)
      · exact calls_pure _
      · refine Law.calls_map.2 (Law.calls_map.2 ?_)
        rw [show means u.2.1 (hidden 3 spot) = means u.2.1 fun n o x => (hidden 3 call n o x).via spot from by
          simp only [hidden_via, via_call], ← vault_via]
        exact calls_via (k := 0) (Out.calls_none _) fun _ => calls_call _ le_rfl
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
variable {F} in
/-- The steps in the log, which is empty before the change. -/
def Stand.steps : Stand F → ℕ | .running g _ w => Out.steps (F.naming g) w.1.1.log | _ => 0
theorem host_calls (x : Call F) (s) (hx : ¬ isOracle F x) :
    Law.Calls watch (host F C x s) 1792 ∧ Leaves (fun y => y.2.steps ≤ s.steps + 1) (host F C x s) := by
  rcases x with ((z | ⟨i, r, y⟩ | i | ⟨_, y⟩) | d) | c
  · exact (hx rfl).elim
  · rcases s with _ | _ | ⟨g, κ, w⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
    · have := noted_calls (F.naming g) C κ (.step i r y) w nofun
      exact ⟨Law.calls_map.2 this.1, Text.leaves_then this.2 fun _ => id⟩
  · cases s <;> exact ⟨calls_pure _, Nat.le_succ _⟩
  · exact y.elim
  · rcases s with _ | _ | _
    · exact ⟨calls_pure _, Nat.le_succ _⟩
    · exact ⟨calls_pure _, (List.countP_eq_zero.2 fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun).trans_le (Nat.zero_le _)⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · rcases s with _ | _ | _
    · exact ⟨Law.calls_map.2 (calls_sample _), leaves_map _ fun _ => Nat.zero_le _⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
theorem calls_dealing : Law.Calls (fun _ => true) (dealing L) 3 := by
  unfold dealing keyGen
  refine calls_add (n := 3) (m := 0) ?_ fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_pure _
  refine calls_add (n := 0) (m := 3) (calls_sample _) fun _ => calls_add (n := 0) (m := 3) (calls_sample _) fun _ => ?_
  refine calls_add (n := 1) (m := 2) (calls_one _) fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ => ?_
  refine calls_add (n := 1) (m := 0) (calls_one _) fun _ => ?_
  repeat' (first | exact calls_pure _ | exact calls_sample _ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
/-- A message costs 1,800 calls of the hash, and the last step 6 and 2 for each step in the log. -/
theorem budget (M : ℕ) : (flat F C false).Budget (isOracle F) (onSide watch) (fun s m => 1800 * m + 2 * s.steps + 6) M
    (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 3) (P := fun y => y.2.steps = 0)
    (calls_lower (calls_add (n := 0) (calls_via (k := 0) (Out.calls_none _) fun e => e.elim) fun _ =>
      Law.calls_map.2 ((one_mul 3) ▸ calls_via calls_dealing fun _ => calls_one _)))
    (leaves_via (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by rfl) _)
    (by omega) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F C x s hx).1) (leaves_via (host_calls F C x s hx).2 _)
    (by omega) fun y r h e => by omega
  last a s m := by
    refine calls_lower ?_
    rcases s with _ | _ | ⟨g, κ, w⟩
    · exact calls_pure _
    · exact calls_pure _
    refine calls_ite (Law.calls_mono (calls_add (calls_cell (Law.calls_map.2 (calls_valid _ a _))) fun _ =>
      calls_add (calls_mu ..) fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _) ?_) (calls_pure _)
    have := others_length (F.naming g) a w.1.1.log
    simp only [Stand.steps]; omega
theorem profile : (flat F C false).Profile (isOracle F) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), by cases s <;> rfl, fun _ => weigh_side _ le_rfl⟩
end Mu
theorem mus : Mus := fun _ _ _ F C A _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (Mu.flat F C false) (isOracle F) (onSide watch) A M sends).2.1 _ _ (Mu.budget F C M)
  exact (Mu.loose F C A).ge.trans ((Mu.split F C A).trans (add_le_add (Mu.strict F C A).le
    ((((tools.collides _ _ _ _ (Mu.flat F C false) (isOracle F) watch A).2 v 1 (2 ^ 14 * (M + 2)) (Mu.profile F C) gains).1
      (Fin 64 → Fin 256) Out.marks (1 / 2 ^ 512) (by positivity)
      (spread F C .opened (fun _ => True) (named F C 3 sound) fun b _ => b)).1 own)))
end Graupel.Reshare.AfterKeygen
