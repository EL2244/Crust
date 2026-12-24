import Graupel.Proof.Top.MirLastAll
import Graupel.Proof.Top.MirTopStep
import Graupel.Proof.Top.NumRanged
open Common Common.Hop Graupel.Proof Graupel.Reductions
/-! # Graupel: the simulation from its steps -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α : Type}
open Graupel.Proof.Up (beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Two.Up (start)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {w : Under E T N C}

/-! ## The run of the adversary -/
theorem fin_dead (f : Forgery types) (u : ¬ Apart F l) : G.leftGame.fin f (c, l) = 0 := by
  refine (Up.fin_on ..).trans ?_
  have zero {β : Type} (p : Prog Cell Cell.Ans β) (k : β → Prog Cell Cell.Ans Bool) (h : ∀ b, fixed G.cells (k b) true = 0) :
      fixed G.cells (p >>= k) true = 0 := by
    rw [fixed_bind, bind_true]; exact (congrArg _ (funext h)).trans (avg_const ..)
  refine zero _ _ fun b => zero _ _ fun own => zero _ _ fun others => ?_
  rw [decide_eq_false fun v => u v.1, Bool.and_false]
  exact (PMF.pure_apply ..).trans (if_neg nofun)
theorem run_dead (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.leftGame.fin p (c, l) = 0 := by
  induction p with
  | ret a => exact fun c l u => (val_ret ..).trans (fin_dead a u)
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem run_le (d : G.Dealt) (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : ∀ c l H w, G.Rel c l H w →
    Hop.val G.leftGame.host G.leftGame.fin p (c, l) ≤ Hop.val G.rightGame.host G.rightGame.fin p (H, G.low.up w) := by
  induction p with
  | ret a => exact fun c l H w h => (val_ret ..).trans_le ((last_le d h a).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l H w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H w h => (val_ask ..).trans_le ((move_le d.sound h x _ _ (fun r c' l' v => run_dead (k r) c' l' v)
      fun r c' l' H' w' h' => ih r c' l' H' w' h').trans_eq (val_ask ..).symm)
theorem run_one (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) (s) : Hop.val G.leftGame.host G.leftGame.fin p s ≤ 1 :=
  (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le

/-! ## The first step -/
variable (F T N) in
def _root_.Graupel.Mirror.dealt (t : Table) (share : Party → RQ) (K : Party × Party → Key) (i : Party) : State E :=
  ⟨⟨i, T, N, t, F.hash (.sharing t.toPublished T N), share i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
variable (T) in
def _root_.Graupel.Mirror.shares (κ : Keys) (a : Fin (T - 1) → RQ) (i : Party) : RQ :=
  ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
variable (G)
theorem fixed_ora (p : Prog Oracle Oracle.Ans α) : fixed G.cells (p.via fun z => call (Sum.inl z)) = fixed G.ora p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem left_first (X) : avg G.leftGame.first X = avg (fixed G.ora keyGen) fun κ => avg (unif (Fin (T - 1) → RQ)) fun a =>
    avg (unif (Party × Party → Key)) fun K => let s := dealt F T N κ.table (shares T κ a) K
      X ((κ.table, fun i => if i ∈ C then some (s i) else none), ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩, []) := by
  refine (congrArg (avg · X) ((first_on ..).trans ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans
    (congrArg _ (G.fixed_ora _))))))).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun κ => ?_)))
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun K => avg_pure ..))))
theorem keyGen_below : (fixed G.ora keyGen).map Keys.below = fixed G.low.top (start engine) := by
  have draw {Z β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) (f : β → Prog Z V γ) :
    fixed g (sample p >>= f) = p.bind fun b => fixed g (f b) := rfl
  have ask {Z γ : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (f : V z → Prog Z V γ) :
    fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  unfold keyGen start
  simp only [draw, ask, fixed_pure, PMF.map_bind, PMF.pure_map, Two.Sign.holder, PMF.bind_bind, PMF.bind_map]
  rfl
theorem keyGen_table {κ : Keys} (h : κ ∈ (fixed G.ora keyGen).support) : Table.above ⟨κ.below.table.toPublic,
    G.ora (.expandA κ.table.ρ), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩ = κ.table := by
  iterate 9 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
/-- The store after the layer's first message, which adds no error. -/
def _root_.Graupel.Mirror.held (E : Evaluator) (T N : ℕ) (C : Finset Party) :
    Two.Up.Held.State (setup E T N C) (Vec 5 Fq) := (Two.Up.Held.State.start.add (rosters E T N C) 0).2
def _root_.Graupel.Mirror.floor (E : Evaluator) (T N : ℕ) (C : Finset Party) : Under E T N C :=
  ⟨⟨some 0, 0, fun _ => .none, 0, fun _ _ => .new, []⟩, [], fun _ => .new, fun _ => none⟩
theorem ops_first (Y) : avg G.low.ops.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
    Y ((κ.table, z.1), ((κ, (.start, z.2), []), fun _ => .new, fun _ => none), []) := by
  have reads : Up.Reads G.low.top G.low.inner fun z => Wide.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  refine (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_))
  refine (val_map ..).trans ((val_serve ..).trans ((val_bind ..).trans ((Up.val_via reads ..).trans ?_)))
  exact congrArg _ (funext fun κ => (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => val_pure ..))))
theorem below_add (κ : Up.Keys engine) (d) (Φ) : avg (G.low.beneath.host (.pass (.add 0))
      ((κ.table, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩), ((κ, (.start, d), []), fun _ => .new, fun _ => none), [])) Φ =
    Φ (some (Two.Up.Held.State.start (Y := Vec 5 Fq) |>.add (rosters E T N C) 0).1, (κ.table, (floor E T N C).mem),
      ((κ, (held E T N C, d), []), fun _ => .new, fun _ => none), []) := by
  refine (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (if_pos ⟨rfl, rfl⟩)).trans ?_))
  refine (val_map ..).trans ((val_call G.low.above (Sum.inl (.pass (.add 0))) ..).trans ?_)
  exact (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans (val_pure ..)))))
theorem right_first (Y) : avg G.rightGame.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      let s := dealt F T N t z.1 K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        (κ.table, (floor E T N C).mem), ((κ, (held E T N C, z.2), []), fun _ => .new, fun _ => none), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((val_relay ..).trans ((val_bind ..).trans ((val_relay ..).trans ((val_bind ..).trans ((val_relay ..).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  exact (val_call (Up.beside G.side G.low.beneath.host) (Sum.inl (Wide.Call.pass (.add 0))) ..).trans ((G.below_add ..).trans (val_pure ..))
/-- The same tables with other keys. -/
def again (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Ground F T N C := { G with
  keys := κ.below, store := (held E T N C, ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).2), pairs := K
  picked := none }
theorem held_e : (held E T N C).e = 0 ∧ (held E T N C).lists = 0 := by
  unfold held Two.Up.Held.State.add; split_ifs <;> exact ⟨rfl, rfl⟩
theorem again_T (κ a K) : (G.again κ a K).low.T = κ.below.table := by
  show Up.Held.added κ.below.table (held E T N C).e = _
  rw [held_e.1, Up.Held.added, add_zero]
theorem again_table (κ a K) : (G.again κ a K).table = κ.table := congrArg Table.above (G.again_T κ a K)
theorem again_cells (κ a K) : (G.again κ a K).cells = G.cells := by
  funext z; rcases z with z | ⟨_, z⟩ <;> cases z <;> rfl
theorem again_low (κ a K) : (G.again κ a K).low.cells = G.low.cells := by funext z; cases z <;> rfl
theorem rel_first (κ a K) : let G' := G.again κ a K
    G'.Rel ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (shares T κ a) K, ()⟩ []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
        ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩ (floor E T N C) := by
  refine ⟨rfl, (G.again_table ..).symm, fun i => ?_, fun i r x o n m => ?_, fun _ _ _ _ ⟨_, _, m⟩ => ?_,
    fun _ _ _ _ _ _ m => ?_, ?_, Nat.zero_le _,
    ⟨congrArg some held_e.1.symm, Nat.zero_le _, fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩,
    fun i hi => ⟨?_, ?_⟩, nofun⟩
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩
  iterate 3 · obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, ⟨_, _, m⟩, -⟩
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · exact congrArg (fun x : RQ => dealt F T N κ.table (fun _ => x) K i) (if_neg hi)
  · by_cases lt : i.val < N
    · refine .inl ⟨?_, fun _ => trivial, nofun, fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
      unfold secrets name
      rw [again_table]
      have e : (G.again κ a K).store.2.disk 0 0 i = some (shares T κ a i) := if_pos ⟨rfl, rfl, lt, hi⟩
      rw [e]; rfl
    · exact .inr ⟨Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem worth_le (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    G.leftGame.worth A ≤ G.rightGame.worth A + avg (fixed G.low.top (start engine)) fun κ =>
      indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
  refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (G.right_first _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E T N C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => run_one ..).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  have d : (G.again κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2,
    (G.again_T κ a K).symm ▸ short⟩
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  have k := run_le d (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none)) _ _ _ _
    (G.rel_first κ a K)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((ideal F T N .opened C true).fix g).host ((ideal F T N .opened C true).fix g).fin _ _)
    (G.again_cells κ a K).symm) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := ((((streams' (setup E T N C) true).fix G.stream).under (Two.Whole.store caps
    (rosters E T N C) (links F T N C) 0 (fun (a : Sign.Output) _ _ => a) Up.Held.forging) g).under
      (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) fun e => e.elim).under (toWide F T N C) G.side
    Hop.val M.host M.fin _ (_, (_, _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightGame.host G.rightGame.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, (κ.below.table, (floor E T N C).mem),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## The tables of a family -/
variable (g : (z : Joint F T N C) → (stored F T N C).V z)
def ground (κ : Up.Keys engine) : Ground F T N C :=
  ⟨fun z => g (.inr (.inr (.inl (.inl z)))), fun c => g (.inr (.inr (.inl (.inr c)))), fun z => g (.inr (.inr (.inr z))),
    fun c => g (.inl c), κ, (.start, ⟨0, fun _ => .gone, fun _ _ _ => none, fun _ => none⟩), 0, none⟩
theorem cast_at {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {a b : Z} (e : a = b) : cast (congrArg V e) (g a) = g b := by
  subst e; rfl
theorem left_fix (κ) : (leftPart F T N C).pull g = (ground g κ).cells := by
  funext z
  rcases z with z | ⟨⟨i, j⟩, ⟨i', j', m, x⟩ | _ | _⟩
  · cases z <;> rfl
  · by_cases h : i = i' ∧ j = j'
    · have e : place F T N C (.inr ((i, j), .pad i' j' m x)) = padCell i j m x := if_pos h
      exact (dif_pos h).trans ((congrArg m.read (cast_at g e)).trans (if_pos h).symm)
    · have e : place F T N C (.inr ((i, j), .pad i' j' m x)) = .inl (.inr ((i, j), .pad i' j' m x)) := if_neg h
      exact (dif_neg h).trans ((cast_at g e).trans (if_neg h).symm)
  all_goals rfl
theorem right_fix (κ) : (stored F T N C).fix g = (ground g κ).rightGame := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E T N C) (links F T N C) 0
        (fun (a : Sign.Output) _ _ => a) Up.Held.forging)) (funext fun z => ?_))) (funext fun e => e.elim))))
  cases z <;> rfl
theorem long_fix (κ) : fixed g (longRows F T N C) true = avg (fixed (ground g κ).low.top (start engine)) fun κ =>
    indB (decide (¬ (rosters E T N C).Short κ κ.table)) :=
  (congrArg (· true) ((fixed_map ..).trans (congrArg _ (Up.fixed_via g (fun z => topCell z) (fun _ v => v) _)))).trans (map_true ..)
end Graupel.Mirror
namespace Graupel
open Graupel.Mirror
/-- The ideal game gives no more than the game on single attempts, but for long rows. -/
theorem mirrors : Mirrors := mirrors_of fun _ F T N C A _ _ _ => chance_le F T N C A fun g => by
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [left_fix g κ, right_fix g κ, long_fix g κ]
  exact (ground g κ).worth_le A
end Graupel
