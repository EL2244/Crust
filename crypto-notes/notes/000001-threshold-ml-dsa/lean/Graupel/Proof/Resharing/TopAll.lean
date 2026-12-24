import Graupel.Proof.Resharing.TopLast
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the simulation from its steps -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Proof.Up (first_under first_on)
open Graupel.Proof.Two.Up (start)
open Graupel.Mirror (shares floor val_serve)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment} {α : Type}
attribute [local irreducible] rings
theorem fixed_closed {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (p : Closed α) :
    fixed t (closed p) = fixed (fun e => e.elim) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact z.elim
variable (L kem) in
/-- The law of the lasting keys. -/
def lasting : PMF (Lasting L kem) := fixed (fun e => e.elim) (rings L kem)
variable (E C) in
/-- The store after the layer's first message, which adds no error. -/
def added : Two.Up.Held.State (setup E C) (Vec 5 Fq) := (Two.Up.Held.State.start.add (rosters E C) 0).2
theorem added_e : (added E C).e = 0 ∧ (added E C).lists = 0 := by
  unfold added Two.Up.Held.State.add; split_ifs <;> exact ⟨rfl, rfl⟩
variable (F C) in
def given (t : Table) (x : Party → RQ) (k : Lasting L kem) : Given F :=
  ((t, k.1), fun s => ((issued C k).2 s).map (cores F k.1 t x s, ·, k.1))
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine}

/-! ## The run of the adversary -/
theorem run_dead (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) : ∀ (a : Players F) u, Over C a →
    Hop.val (g.leftGame moment κ).host (g.leftGame moment κ).fin p (a, u) = 0 := by
  induction p with
  | ret f => exact fun a u n => (val_ret ..).trans (fin_dead f u n)
  | draw q k ih => exact fun a u n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b a u n)).trans (avg_const ..))
  | ask x k ih => exact fun a u n => (val_ask ..).trans (move_dead (k := (u.1.1, u.2)) n x _ fun r a' u' n' => ih r a' u' n')
theorem run_le (hands : Hands) (fits : Fits C) (k : Lasting L kem) (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) :
    ∀ f a v H d site w P, g.Rel κ f a v H d site w P → Hop.val (g.leftGame .opened κ).host (g.leftGame .opened κ).fin p (a, (k, v), f) ≤
      Hop.val (g.rightGame κ).host (g.rightGame κ).fin p ((k, H), g.up κ d w) := by
  induction p with
  | ret f => exact fun _ a v H d site w P h => (val_ret ..).trans_le ((last_le h f).trans_eq (val_ret ..).symm)
  | draw q f ih =>
    exact fun _ a v H d site w P h =>
      (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b _ a v H d site w P h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    exact fun fl a v H d site w P h => (val_ask ..).trans_le ((move_le (k := (k, fl)) hands fits h x _ _
      (fun r a' u n => run_dead (f r) a' u n) fun r f' a' v' H' d' site' w' P' h' => ih r f' a' v' H' d' site' w' P' h').trans_eq (val_ask ..).symm)
theorem run_one (p : Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))) (s) :
    Hop.val (g.leftGame moment κ).host (g.leftGame moment κ).fin p s ≤ 1 := by
  have one (f s) : (g.leftGame moment κ).fin f s ≤ 1 := PMF.coe_le_one ..
  generalize g.leftGame moment κ = M at s one ⊢
  exact (avg_le_avg fun r _ => one r.1 r.2).trans (avg_const ..).le

/-! ## The first step -/
variable (g κ)
theorem left_first (X) : avg (g.leftGame moment κ).first X = avg (fixed (g.bare κ).ora keyGen) fun κ₀ =>
    avg (unif (Fin (L.t 0 - 1) → RQ)) fun a => avg (lasting L kem) fun k => let x := shares (L.t 0) κ₀ a
      X (given F C κ₀.table x k, ⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table x,
        .first k.1 κ₀.table⟩, (k, .start C 6 k.2), ⟨[], [], []⟩) := by
  have box : fixed (g.cells κ) (Out.starting C 6) = (lasting L kem).map fun k => (issued C k, k, Vault.start C 6 k.2) :=
    (fixed_map ..).trans (congrArg _ (fixed_closed ..))
  have cell {γ : Type} (p : Prog Oracle Oracle.Ans γ) : fixed (g.cells κ) (p.via fun z => Out.cell (.inl z)) = fixed (g.bare κ).ora p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask z k ih => exact ih _
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((fixed_bind ..).trans (congrArg (PMF.bind · _) box))).trans ((Hyb.avg_bind' ..).trans ((Hyb.avg_map ..).trans ?_))
  refine Eq.trans (congrArg _ (funext fun k => ?_)) ((Hyb.avg_comm ..).trans (congrArg _ (funext fun κ₀ => Hyb.avg_comm ..)))
  refine (congrArg (avg · _) ((fixed_map ..).trans (congrArg (PMF.map _) (cell _)))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun κ₀ => ?_)))
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => avg_pure ..))
theorem keyGen_below : (fixed (g.bare κ).ora keyGen).map Keys.below = fixed (g.bare κ).low.top (start engine) := by
  have draw {Z β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) (f : β → Prog Z V γ) :
    fixed g (sample p >>= f) = p.bind fun b => fixed g (f b) := rfl
  have ask {Z γ : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (f : V z → Prog Z V γ) :
    fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  unfold keyGen start
  simp only [draw, ask, fixed_pure, PMF.map_bind, PMF.pure_map, Two.Sign.holder, PMF.bind_bind, PMF.bind_map]
  rfl
/-- The table that the layer completes from the oracles. -/
def whole (κ₁ : Up.Keys engine) : Table := .above ⟨κ₁.table.toPublic, (g.bare κ).ora (.expandA κ₁.table.rho),
  (g.bare κ).ora (.halvesSk κ₁.table.seed), (g.bare κ).ora (.halvesOk κ₁.table.seed)⟩
theorem keyGen_table {κ₀ : Graupel.Keys} (h : κ₀ ∈ (fixed (g.bare κ).ora keyGen).support) : g.whole κ κ₀.below = κ₀.table := by
  iterate 9 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
theorem ops_first (Y) : avg (g.bare κ).low.ops.first Y = avg (fixed (g.bare κ).low.top (start engine)) fun κ₁ => avg (unif _) fun a =>
    let z := (rosters E C).targets.shared ((setup E C).whole κ₁) a
    Y ((κ₁.table, z.1), ((κ₁, (.start, z.2), []), fun _ => .new, fun _ => none), []) := by
  have reads : Up.Reads (g.bare κ).low.top (g.bare κ).low.inner fun z => Wide.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  refine (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_))
  refine (val_map ..).trans ((val_serve ..).trans ((val_bind ..).trans ((Up.val_via reads ..).trans ?_)))
  exact congrArg _ (funext fun κ => (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => val_pure ..))))
theorem below_add (κ₁ : Up.Keys engine) (d) (Φ) : avg ((g.bare κ).low.beneath.host (.pass (.add 0))
      ((κ₁.table, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩), ((κ₁, (.start, d), []), fun _ => .new, fun _ => none), [])) Φ =
    Φ (some (Two.Up.Held.State.start (Y := Vec 5 Fq) |>.add (rosters E C) 0).1,
      g.up κ₁ ⟨(added E C, d), []⟩ (floor E (L.t 0) (L.n 0) (bad C 0))) := by
  refine (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (if_pos ⟨rfl, rfl⟩)).trans ?_))
  refine (val_map ..).trans ((val_call (g.bare κ).low.above (Sum.inl (.pass (.add 0))) ..).trans ?_)
  exact (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans (val_pure ..)))))
theorem right_first (Y) : avg (g.rightGame κ).first Y = avg (fixed (g.bare κ).low.top (start engine)) fun κ₁ =>
    avg (unif _) fun a => avg (lasting L kem) fun k =>
      let z := (rosters E C).targets.shared ((setup E C).whole κ₁) a; let t := g.whole κ κ₁
      Y (given F C t z.1 k, (k, ⟨⟨(t, k.1), C.toList.map .corrupt⟩, cores F k.1 t z.1, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩),
        g.up κ₁ ⟨(added E C, z.2), []⟩ (floor E (L.t 0) (L.n 0) (bad C 0))) := by
  refine (first_under ..).trans ((first_under ..).trans ((g.ops_first κ _).trans ?_))
  refine congrArg _ (funext fun κ₁ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((Graupel.Mirror.law_fixed (H := g.rightHost κ) (r := fun e : Empty => e.elim) (g := fun e => e.elim)
    (fun e => e.elim) ..).trans (congrArg _ (funext fun k => ?_)))
  refine (val_bind ..).trans ((g.val_relay κ κ ..).trans ((val_bind ..).trans ((g.val_relay κ κ ..).trans ((val_bind ..).trans
    ((g.val_relay κ κ ..).trans ((val_bind ..).trans ?_))))))
  exact (val_call (g.rightHost κ) (Sum.inl (Wide.Call.pass (.add 0))) ..).trans ((g.below_add ..).trans (val_pure ..))
theorem first_T (κ₀ : Graupel.Keys) (z site) : (g.at' κ₀.below ⟨(added E C, z), []⟩ site).low.T = κ₀.below.table := by
  show Up.Held.added κ₀.below.table (added E C).e = _
  rw [added_e.1, Up.Held.added, add_zero]
theorem rel_first (κ₀ : Graupel.Keys) (a) (k : Lasting L kem) (short : (rosters E C).Short κ₀.below κ₀.below.table) :
    let z := (rosters E C).targets.shared ((setup E C).whole κ₀.below) a
    g.Rel κ₀.below ⟨[], [], []⟩ ⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table (shares (L.t 0) κ₀ a),
        .first k.1 κ₀.table⟩ (.start C 6 k.2)
      ⟨⟨(κ₀.table, k.1), C.toList.map .corrupt⟩, cores F k.1 κ₀.table z.1, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩
      ⟨(added E C, z.2), []⟩ (fun _ => (0, 0, 0)) (floor E (L.t 0) (L.n 0) (bad C 0))
      ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ := by
  intro z
  have table : (g.at' κ₀.below ⟨(added E C, z.2), []⟩ fun _ => (0, 0, 0)).table = κ₀.table := congrArg Table.above (g.first_T ..)
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have book := book_start (ek := k.1) (F := F) (C := C) (table := κ₀.table) (shares (L.t 0) κ₀ a) k.2
  refine ⟨rfl, rfl, rfl, fun s hs => ?_, table.symm, ⟨fun s => ?_, fun _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ ⟨_, _, m⟩ => (empty m).elim,
    fun _ _ _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ _ m => (empty m).elim, ?_, ?_⟩, Nat.zero_le _,
    Out.tidy_begun (issued C k) (κ₀.table, _), ⟨nofun, nofun, nofun⟩, fun s st e => ?_,
    ⟨table.symm ▸ { book with begun := nofun }, ⟨congrArg some added_e.1.symm, Nat.zero_le _,
      fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩, (g.first_T ..).symm ▸ short,
      fun s hs st e _ => ?_, ⟨Nat.zero_le _, nofun, nofun, nofun, fun _ _ => trivial, nofun, added_e.2.le, nofun, fun s hs e name => ?_⟩,
      alive_start ..⟩,
    nofun⟩
  · unfold cores Core.veil
    dsimp only
    by_cases c : s.1 = 0
    · have : z.1 s.2 = 0 := if_neg fun m => hs (by rw [show s = (0, s.2) from Prod.ext c rfl]; exact kept_bad (p := 0) m)
      rw [if_pos c, if_pos c, Option.map_some, if_pos (show Flags.Holds _ s from .inl c), this]
      exact congrArg (Core.mk _ _ _ _) (funext fun _ => (if_neg id).symm)
    · rw [if_neg c, if_neg c]
      exact congrArg (Core.mk _ _ _ _) (funext fun _ => (if_neg id).symm)
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨s, mem_toList.2 m, rfl⟩⟩
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, ⟨_, _, m⟩, -⟩
    exact empty m
  · refine le_trans (le_of_eq (List.sum_eq_zero fun n m => ?_)) (Nat.zero_le _)
    obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m'
    rfl
  · simp only [cores] at e
    split_ifs at e <;> cases e
    constructor <;> simp
  · simp only [cores] at e
    split_ifs at e with c <;> cases e
    refine ⟨by rw [table, c]; exact congrArg (0, 0, ·) (if_pos rfl).symm, ?_⟩
    by_cases lt : s.2.val < L.n 0
    · have e : z.2.disk 0 0 s.2 = some (shares (L.t 0) κ₀ a s.2) := if_pos ⟨rfl, rfl, lt, fun m =>
        hs (by rw [show s = (0, s.2) from Prod.ext c rfl]; exact kept_bad (p := 0) m)⟩
      refine .inl ⟨Option.isSome_iff_exists.2 ⟨_, e⟩, ?_, fun _ => trivial, nofun, fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
      unfold Ground.secrets
      rw [show (g.holder κ₀.below s _ _ _ _).table = κ₀.table from table]
      exact congrArg (fun y : Option RQ => (⟨s.2, _, _, _, _, y.getD 0, 0⟩ : Secrets)) e.symm
    · exact .inr ⟨c, Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [cores] at e
    split_ifs at e with c
    exact if_neg fun u => c (Fin.ext u.1)
/-- At each family of tables, the ideal game gives no more than the game below, unless the rows are long. -/
theorem worth_le (hands : Hands) (fits : Fits C) (A : Adversary F) : (g.leftGame .opened κ).worth A ≤ (g.rightGame κ).worth A +
    avg (fixed (g.bare κ).low.top (start engine)) fun κ => indB (decide (¬ (rosters E C).Short κ κ.table)) := by
  refine (g.left_first κ _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (g.right_first κ _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ₀ m => ?_
  by_cases short : (rosters E C).Short κ₀.below κ₀.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => run_one ..).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun k _ => ?_)
  have e : given F C κ₀.table ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 k =
      given F C κ₀.table (shares (L.t 0) κ₀ a) k := by
    refine Prod.ext rfl (funext fun s => ?_)
    simp only [given, issued, cores]
    split_ifs with c u
    · have : ((rosters E C).targets.shared ((setup E C).whole κ₀.below) a).1 s.2 = shares (L.t 0) κ₀ a s.2 :=
        if_pos ((if_pos rfl : kept C 0 = _).ge ((bad_iff (p := 0)).2 (by rwa [show s = (0, s.2) from Prod.ext c rfl] at u)))
      rw [this]
    all_goals rfl
  have run := run_le hands fits k (A (given F C κ₀.table (shares (L.t 0) κ₀ a) k)) _ _ _ _ _ _ _ _
    (g.rel_first κ₀ a k short)
  dsimp only
  rw [g.keyGen_table κ m, e]
  exact le_of_eq_of_le (congrArg (fun c : (z : Side L kem.CT) → z.Ans =>
    let M := (sorted F C .opened).fix c
    Hop.val M.host M.fin _ _) (g.cells_keys κ κ₀.below)) run
end Tables
/-- The simulation, from the steps of resharing. -/
theorem mirrors_of_hands (sorted : Sorted) (hands : Hands) : Mirrors :=
  mirrors_of (fun _ _ _ _ _ A g κ fits => g.worth_le κ hands fits A) sorted
end Graupel.Reshare.Mirror
