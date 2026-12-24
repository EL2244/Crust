import Refine.Nunatak.Proof.WholeLink.Run
import Refine.Nunatak.Proof.Whole.Means
import Nunatak.Engine.Proof.Wire.Eager
/-! # The claims of Statement/WholeLink -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)
open Refine.Nunatak.Code (keysOf macGame macWins)
open _root_.Nunatak.Engine.Wire (fill table val val_aside val_eager val_underKeys via_aside beside)
open MeasureTheory
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {α β γ : Type}
/-! ## Tools -/

def shut : (y : world.Q) → Unit → PMF (world.R y × Unit) := world.env.answer
theorem odds_val (p : world.Prog Prop) : Code.odds p = val shut p () ind := (Env.law_true _ p).trans (mean_pure _ _)
theorem odds_table {Z V : Type} [Fintype Z] [Fintype V] [Nonempty V] (p : Prog (world.Q ⊕ Z) (Two world.R fun _ => V) Prop) :
    Code.odds (aside (fun _ => unif V) p) = mean (table Z V) fun A => Code.odds (p.via (fill (fun _ => none) A)) := by
  simp only [odds_val]; rw [aside, val_aside, val_eager]
theorem sim_back {R : α → β → Prop} {Bd p q} (h : Sim R Bd p q) {E : α → Prop} {F : β → Prop} (i : ∀ a b, R a b → F b → E a) :
    Code.odds ((fun b => F b ∧ ¬ Bd b) <$> q) ≤ Code.odds (E <$> p) := by
  induction h with
  | @ret a b r =>
    rw [Code.odds_ret, Code.odds_ret]
    by_cases e : F b ∧ ¬ Bd b
    · rw [eq_true e, eq_true (i a b r e.1)]
    · rw [eq_false e]; simp
  | draw l _ ih => rw [Code.odds_draw, Code.odds_draw]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | bad b => rw [Code.odds_of_never (leaves_mono b fun _ x y => y.2 x)]; exact bot_le
theorem odds_draw' (l : PMF γ) (k : γ → world.Prog Prop) : Code.odds (.draw l k) = mean l fun x => Code.odds (k x) := by
  have := Code.odds_draw id l k
  simp only [id_map] at this
  exact this
theorem before_le {ι : Type} (μ : PMF ι) (p : world.Prog α) {f : ι → α → world.Prog Prop} {g : α → world.Prog Prop}
    (h : ∀ a, mean μ (fun i => Code.odds (f i a)) ≤ Code.odds (g a)) : mean μ (fun i => Code.odds (p >>= f i)) ≤ Code.odds (p >>= g) := by
  induction p with
  | ret a => exact h a
  | ask x => exact x.elim
  | draw l k ih =>
    show mean μ (fun i => Code.odds (.draw l fun x => k x >>= f i)) ≤ Code.odds (.draw l fun x => k x >>= g)
    simp only [odds_draw']
    rw [mean_comm]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
section
variable {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- A host of the first family of calls, with the second passed on. -/
def near (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : (x : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × σ)
  | .inl x, s => (h x s).via fun y => call (Sum.inl y)
  | .inr z, s => (·, s) <$> call (R := Two R' V) (Sum.inr z)
theorem serve_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s) :
    (aside ν p).serve h s = aside ν (p.serve (near h) s) := by
  have k (T) : (p.serve (keeps ν) T).serve h s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (near h) s).serve (keeps ν) T := by
    induction p generalizing s T with
    | ret => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b _ _)
    | ask x k ih =>
      show (keeps ν x T >>= _).serve h s = _ <$> (near h x s >>= _).serve (keeps ν) T
      rw [serve_seq, serve_seq, _root_.map_bind]
      rcases x with x | z
      · simp only [keeps, near, serve_map, serve_call, bind_map_left, serve_via, serve_still, via_self, ih]
      · simp only [near, serve_map, serve_call, bind_map_left, keeps]
        split
        · simp only [serve_pure, pure_bind, ih]
        · simp only [serve_map, serve_sample, bind_map_left, ih]
  unfold aside
  rw [serve_map, k, Functor.map_map]
theorem aside_map (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → β) : aside ν (f <$> p) = f <$> aside ν p := by
  unfold aside; rw [serve_map, Functor.map_map, Functor.map_map]
theorem serve_shut (p : world.Prog α) (G : (x : world.Q) → Prog Q R (world.R x)) (h : (x : Q) → σ → world.Prog (R x × σ)) (s) :
    (p.via G).serve h s = (·, s) <$> p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
variable (C : Outside) (c : Corruption) (h : Coded) (G : (x : Q) → Prog Q' R' (R x))
theorem opened_via (lift hash) (record : Party → Sid → Prog Q R Record) (K keys x u) : (opened C c h lift hash record K keys x u).via G =
    opened C c h (fun y => (lift y).via G) (fun y => (hash y).via G) (fun p s => (record p s).via G) K keys x u := by
  letI := EarlyRule.specified
  obtain ⟨⟨z, st⟩, f⟩ := u
  rw [Nunatak.Engine.Wire.via_eq_serve]
  have e := Nunatak.Engine.Wire.host_serve (crateCode h) (abs := fun st => (st, ())) (hash₁ := hash)
    (hash := fun y => (hash y).via G) (fun _ _ => serve_still ..)
    (pad₁ := fun p s i j => if hiddenKey c p then (·.2 i j) <$> record p s else pure ((C.Fw (keys p) s).2 i j))
    (pad := fun p s i j => if hiddenKey c p then (·.2 i j) <$> (record p s).via G else pure ((C.Fw (keys p) s).2 i j))
    (fun _ _ _ _ _ => by
      rw [serve_still]; split
      exacts [by rw [via_map], rfl])
    (Nunatak.Engine.Wire.hook_via c C.Fw G lift (fun p s => (·.1) <$> record p s) K.a K.s K.piece keys)
    K.a.2 c K.piece x z st f
  simp only [via_map] at e
  unfold opened
  rw [e, Functor.map_map]
  exact id_map _
theorem keeping_via (parties link x u) : (keeping c parties link x u).via G =
    keeping c (fun x u => (parties x u).via G) (fun y => (link y).via G) x u := by
  rcases x with x | y <;> simp only [keeping] <;> split
  · rfl
  · cases shows c x u
    exacts [rfl, via_bind ..]
  · rfl
  · exact via_map ..
theorem begun_via (lift) (A : Adversary β) (rest : Keys → (Party → PairKey) → A.σ → Prog Q R γ) :
    (begun c lift A rest).via G = begun c (fun y => (lift y).via G) A fun K keys x => (rest K keys x).via G := by
  simp only [begun, via_bind, via_sample, via_via]
end

/-! ## The two runs on tables -/

variable (C : Outside) (c : Corruption) (h : Coded) (A : Adversary β)
abbrev start : Engines := ((.init gfField etaMac, .init), False)
/-- The key and the adversary's first stage. -/
def prelude : world.Prog (Keys × (Party → PairKey) × A.σ) := do
  let a ← world.matrix; let s ← sample Stock.key
  let (named, keys, x) ← A.first (a, image a.2 s)
  pure (keysOf c (fun _ => []) a s named, keys, x)
theorem begun_eq (lift) (rest : Keys → (Party → PairKey) → A.σ → world.Prog γ) :
    begun c lift A rest = prelude c A >>= fun y => rest y.1 y.2.1 y.2.2 := by
  simp only [begun, prelude, via_closed, LawfulMonad.bind_assoc, pure_bind]
def event (r : (β × Books) × Engines) : Prop := r.1.2.notes.forged = true ∧ ¬ (Bad r.2.1.1 ∨ r.2.2)
/-- The solver's run on the records ρ. -/
def onRecords (ρ : Records) : Prog Calls Replies Prop := begun c (fun y => call (Sum.inl y)) A fun K keys x =>
  event <$> ((A.rest x).serve (relay c C.O.mac (K.a, image K.a.2 K.s)) noBooks).serve
    (opened C c h (fun y => call (Sum.inl y)) (fun y => call (R := Replies) (Sum.inr y)) (fun p s => pure (ρ (p, s))) K keys) start
theorem solver_fill (ρ : Records) : (solver C c h A).via (fill (fun _ => none) ρ) =
    aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν (onRecords C c h A ρ)) := by
  have e : (fun y => (oracle (R := Two world.R fun _ : Party × Sid => Record) y).via (beside (beside (fill (fun _ => none) ρ)))) =
      fun y => call (R := Replies) (Sum.inl y) := by funext y; rcases y with y | z; exacts [y.elim, rfl]
  unfold solver alone onRecords
  rw [via_aside, via_aside, begun_via, e]
  simp only [bind_pure_comp, via_map, via_serve, opened_via, e]
  rfl
theorem onRecords_answer (ρ : Records) (T : Tables) : (onRecords C c h A ρ).via (answer T) = prelude c A >>= fun y =>
    event <$> ((A.rest y.2.2).serve (relay c C.O.mac (y.1.a, image y.1.a.2 y.1.s)) noBooks).serve
      (Board.host ⟨C, c, h, T, y.1, y.2.1⟩ ρ) start := by
  have e : (fun y => (call (R := Replies) (Sum.inl y)).via (answer T)) = lifting T := by
    funext y; rcases y with y | z; exacts [y.elim, rfl]
  unfold onRecords
  rw [begun_via, begun_eq]
  simp only [via_map, via_serve, opened_via, e]
  rfl
theorem keys_eq : Code.odds (Prod.fst <$> (solver C c h A).serve (Common.Channels.underKeys C.Fw) fun _ => none) =
    Code.odds (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν ((fun r => r.2.1 ∧ ¬ r.2.2) <$>
      wireRun C c h (Q := Calls) (R := Replies) (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) A))) := by
  have e : (fun r => r.2.1 ∧ ¬ r.2.2) <$> wireRun C c h (Q := Calls) (R := Replies) (fun y => call (Sum.inl y))
      (fun y => call (Sum.inr y)) A = sample (unif (Party → PairKey)) >>= fun k => onRecords C c h A fun x => C.Fw (k x.1) x.2 := by
    have pads (k keys : Party → PairKey) : (fun p s i j => if hiddenKey c p then (·.2 i j) <$> (pure (C.Fw (k p) s) : Prog Calls Replies _)
        else pure ((C.Fw (keys p) s).2 i j)) = fun p s i j => pure ((C.Fw (if hiddenKey c p then k p else keys p) s).2 i j) := by
      funext p s i j; split <;> rfl
    have par (K k keys) : opened C c h (fun y => call (Sum.inl y)) (fun y => call (R := Replies) (Sum.inr y))
        (fun p s => pure (C.Fw (k p) s)) K keys = parties C c K h (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) k keys := by
      unfold opened; rw [pads]; rfl
    simp only [wireRun, onRecords, begun, par, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, keysOf, event]
  rw [e, odds_val, odds_val, val_underKeys, aside, aside, val_aside, val_aside, Nunatak.Engine.Wire.val_draw]
  simp only [solver_fill, aside, val_aside]
  rw [show table Party PairKey = unif (Party → PairKey) from congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)]
/-- The forger's run on the records ρ and the tables T. -/
def forging (ρ : Records) (T : Tables) : world.Prog Holder := prelude c A >>= fun y => (·.2) <$>
  Play.right ⟨⟨C, c, h, T, y.1, y.2.1⟩, ρ, C.O.mac⟩ ((A.rest y.2.2).serve (linked c C.O.mac (y.1.a, image y.1.a.2 y.1.s)) noBooks) start
    ⟨[], [], 0, false⟩
theorem game_eq (Φ : Holder → Prop) : Code.odds (Φ <$> macGame C.O.mac (forger C c h A)) =
    mean (table (Party × Sid) Record) fun ρ => ∫⁻ T, Code.odds (Φ <$> forging C c h A ρ T) ∂uniform := by
  unfold macGame forger alone
  rw [serve_aside, serve_aside, serve_aside, Functor.map_map, ← aside_map, ← aside_map, ← aside_map, odds_table]
  refine congrArg _ (funext fun ρ => ?_)
  rw [via_aside, via_aside, odds_aside]
  refine congrArg _ (funext fun T => congrArg _ ?_)
  let G : (x : With (LinkAsk ⊕ Party × Sid)) → Prog LinkAsk LinkAsk.Reply (WithR (Two LinkAsk.Reply fun _ => Record) x) := fun
    | .inl (.inl (.inl y)) => call y
    | .inl (.inl (.inr y)) => pure (ρ y)
    | .inl (.inr z) => pure (T.1 z)
    | .inr y => pure (T.2 y)
  have e : (fun x s => (((near (near (near (holder C.O.mac))) x s).via (beside (beside (fill (fun _ => none) ρ)))).via (answer T))) =
      fun x s => (G x).serve (holder C.O.mac) s := by
    funext x s
    rcases x with ((y | y) | z) | y
    · simp only [near, via_via, via_closed, G, serve_call]
    all_goals rfl
  have o : (fun y => (oracle (R := Two LinkAsk.Reply fun _ : Party × Sid => Record) y).via G) =
      fun y => (lifting T y).via fun e => e.elim := by funext y; rcases y with y | z; exacts [y.elim, rfl]
  rw [via_map, via_map, via_serve, via_serve, e, ← serve_via, begun_via, forging, _root_.map_bind]
  simp only [begun, prelude, serve_seq, serve_shut, serve_sample, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind,
    via_bind, via_pure, via_serve, keeping_via, opened_via, o, serve_pure, map_pure, Play.right, Play.parties, Board.host_eq,
    Code.closed, Functor.map_map, bind_pure_comp, via_map, serve_map]
  rfl
theorem core (Y : Play) (q : Prog Move Move.Reply β) (key : Key) :
    mean (table (Party × Sid) Tag32) (fun κ => Code.odds (event <$> (q.serve (relay Y.c Y.mac key) noBooks).serve
      (Y.toBoard.host (plant (fun y => toB32 (.ofFn (κ y))) Y.ρ)) start)) ≤
    Code.odds ((·.won = true) <$> (·.2) <$> Y.right (q.serve (linked Y.c Y.mac key) noBooks) start ⟨[], [], 0, false⟩) := by
  have one (κ : Party × Sid → Tag32) : (fun x u => (Y.keyed x u).via (fill (fun _ => none) κ)) =
      Y.toBoard.swapped Y.ρ fun y => toB32 (.ofFn (κ y)) := by
    funext x u
    have i (p : world.Prog (Answering x × Engines)) : (inner p).via (fill (fun _ => none) κ) = p := by
      rw [inner, via_via, via_closed]
    unfold Play.keyed Board.swapped
    rcases x with y | y | ⟨x, hx⟩ | _ | _ <;> try exact (i _).trans (id_map _).symm
    cases x <;> try exact (i _).trans (id_map _).symm
    simp only [swap]
    cases shows Y.c _ u
    · exact (i _).trans (id_map _).symm
    · simp only [Option.elim, via_bind, via_call, Nunatak.Engine.Wire.fill, pure_bind, via_map, i]; rfl
  refine le_trans (mean_mono _ fun κ _ => ?_) ((odds_table (event <$> (q.serve (relay Y.c Y.mac key) noBooks).serve Y.keyed start)).symm.trans_le ?_)
  · rw [via_map, via_serve, one]
    rw [← show (fun b => event b ∨ False) = event (β := β) from funext fun _ => or_false _, show (fun b => event b ∨ False) <$> _ =
      event <$> _ from congrArg (· <$> _) (funext fun _ => or_false _)]
    refine (Y.toBoard.plant_serve Y.ρ _ _ rfl).odds_le (F := event) fun a b r e => ?_
    have z : a.2.1.1 = b.2.1.1 := congrArg (·.1.1) r.2
    have f : a.2.2 = b.2.2 := congrArg (·.2) r.2
    unfold event; rw [← r.1, ← z, ← f]; exact e
  · rw [aside, serve_map, Functor.map_map, Functor.map_map]
    exact sim_back (Play.pace_all (key := key) q (Y := Y) Play.good_first).1 fun _ _ r => r
theorem mean_turn {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [Nonempty V] (f : X × V → X × V) (i : Involutive f)
    (φ : X → ℝ≥0∞) : mean (unif X) φ = mean (unif X) fun a => mean (unif V) fun b => φ (f (a, b)).1 := by
  have := mean_unif_equiv i.toPerm fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem planted (φ : Records → ℝ≥0∞) : mean (table (Party × Sid) Record) φ = mean (table (Party × Sid) Record) fun ρ =>
    mean (table (Party × Sid) Tag32) fun κ => φ (plant (fun y => toB32 (.ofFn (κ y))) ρ) := by
  have len (b : B32) : (b32Bytes b).length = 32 := by simp [b32Bytes, bitBytes]
  let tag (b : B32) : Tag32 := fun j => (b32Bytes b)[j.val]'(by rw [len]; exact j.isLt)
  have a (b) : List.ofFn (tag b) = b32Bytes b := List.ext_getElem (by simp [len]) fun _ _ _ => by rw [List.getElem_ofFn]
  have b (k : Tag32) : tag (toB32 (.ofFn k)) = k := List.ofFn_injective ((a _).trans (b32Bytes_toB32 (by simp)))
  let f (x : Records × (Party × Sid → Tag32)) : Records × (Party × Sid → Tag32) :=
    (plant (fun y => toB32 (.ofFn (x.2 y))) x.1, fun y => tag (x.1 y).1.onlineMac)
  have i : Involutive f := fun x => Prod.ext (funext fun y => by simp only [f, plant, a, toB32_b32Bytes]) (funext fun y => b _)
  exact @mean_turn _ _ (_) inferInstance (_) inferInstance f i φ
theorem random_le : Code.odds (aside (fun _ => unif Record) (solver C c h A)) ≤ Code.odds ((·.won = true) <$> macGame C.O.mac (forger C c h A)) := by
  rw [odds_table, game_eq, planted]
  refine mean_mono _ fun ρ _ => ?_
  simp only [solver_fill, odds_aside]
  unfold mean
  simp only [← lintegral_const_mul _ (measurable_answer _)]
  rw [← lintegral_tsum fun _ => ((measurable_answer _).const_mul _).aemeasurable]
  refine lintegral_mono fun T => ?_
  simp only [onRecords_answer, forging, _root_.map_bind]
  exact before_le _ _ fun y => core ⟨⟨C, c, h, T, y.1, y.2.1⟩, ρ, C.O.mac⟩ _ _
theorem forged : Forged := fun h C c β A => by
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) (random_le C c h A), ?_, fun d T w => ?_⟩
  · have a : forgery C c h A = _ := congrArg ENNReal.toReal (keys_eq C c h A).symm
    have b := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (random_le C c h A)
    unfold Common.Channels.prfMany macWins
    exact a.trans_le (le_add_of_sub_left_le ((sub_sub_cancel _ _).trans_le b))
  · refine (congrArg ENNReal.toReal ((game_eq C c h A _).trans ?_)).trans ENNReal.toReal_zero
    have z (ρ T') : Code.odds ((fun S => d < S.keys.length ∨ T < S.tests) <$> forging C c h A ρ T') = 0 :=
      Code.odds_of_never (leaves_bind (leaves_true _) fun y _ => leaves_map (leaves_mono
        ((Play.pace_all (Y := ⟨⟨C, c, h, T', y.1, y.2.1⟩, ρ, C.O.mac⟩) _ Play.good_first).2 d T (w _).1 (w _).2) fun _ x => by omega))
    simp only [z, lintegral_zero, mean_const]
theorem secureMac_of (s : Secure) : SecureMac := fun W h C c A m d o L short makes hL => by
  have a := s W h C c A m d o L short makes hL
  have b := (forged h C c _ A).2.1
  unfold cost at a
  unfold Bounds costMac
  dsimp only at a ⊢
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

end Refine.Nunatak.Whole
