import Graupel.Proof.Tamper.Counts
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.Top.MirTop
import Graupel.Proof.Top.NumThrough
import Graupel.Proof.TwoWholeWideMoreCount
open Common Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the simulation on single attempts -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common.Threshold Graupel.Mirror
open Common (Game Layer)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (first_under avg_under fix_comp val_call)
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Two.Up (start)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

/-! ## The store keeps the draws -/
abbrev kept := store caps (rosters E T N C) (links F T N C) 0 given forging
def storing := late (kept F T N C) Wide.Op.isOra any false
  fun (d : Change) s => pure (d.passes s.1.1, (d.low s.1.1, d.store E T N C s.1.1 s.1.2.1, s.1.2.2), s.2)
open Graupel.Proof.Two.Whole.Routed in
theorem streamed (B) : (streams' (setup E T N C) false).chance ((storing F T N C).run B) ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N C).run B) := by
  have := left_countable (C := caps) (S := setup E T N C)
  refine (chance_flat ..).trans_le (le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_flat ..).ge)
  refine kept_le (V := Left.Ans (setup E T N C)) _ Up.Draws.dist Routed.place same
    (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) e <;> cases e <;> rfl)
    (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _) _ _ fun g => ?_
  let L := shares F T N C
  have e : play ((storing F T N C).first ()) (storing F T N C).host (storing F T N C).last B =
      (play (L.first ()) L.host L.last B).serve serving' (fun _ => .new, fun _ => none) >>= fun r => pure r.1 := by
    refine Eq.symm ((play_nest _ _ _ _ _ (fun r => pure r.1) B).symm.trans (play_abs
      (fun s : (storing F T N C).σ => ((s.1, s.2.1), s.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) B))
    · refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ((mm ..).trans ?_))); exact mm ..
    · obtain ⟨b, s, u⟩ := s
      rcases x with x | d
      · by_cases h : b.isSome ∨ x.isOra
        · refine (congrArg (fun p => _ <$> Prog.serve _ p _) (host_live _ _ _ _ _ x (b, s) h)).trans
            ((congrArg _ (Common.serve_map ..)).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
          refine (mm ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
        · refine (congrArg (fun p => _ <$> Prog.serve _ p _) (host_refused _ _ _ _ _ x (b, s) h)).trans (Eq.symm ?_)
          exact congrArg (_ <$> ·) (if_neg h)
      · cases b <;> rfl
    · obtain ⟨_ | b, s, u⟩ := s
      · rfl
      refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.symm ?_))
      exact mm ..
  rw [e]
  have k := served_le g (play (L.first ()) L.host L.last B) indB (fun _ => .new) (fun _ => none) []
  refine (fixed_run g _ (fun b m => second (pure (b && decide (Rename.Matched m)))) ..).trans_le
    (le_trans ?_ (k.trans (Eq.ge ((congrArg (val _ _ · _) (Hop.via_bind ..)).trans ((val_bind ..).trans ?_)))))
  · refine (val_bind ..).trans_le (avg_le_avg fun r _ => (val_pure ..).trans_le ?_)
    show PMF.pure (r.1.1 && _) true ≤ indB r.1.1
    cases r.1.1
    exacts [by simp, PMF.coe_le_one ..]
  · exact congrArg (val _ · _ _) (funext fun r => funext fun _ => Hop.val_ret ..)

/-! ## All layers over the store, as one game -/
abbrev under := (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output).comp
  ((kept F T N C).comp (streams' (setup E T N C) true))
/-- The state of the layer toWide after the change. -/
def Change.holding (d : Change) (g : Holding F T N) : Holding F T N :=
  ⟨{ g.log with pub := d.table g.log.pub }, fun i => { d with whole := false, shares := 0 }.state F T N C 0 i (g.state i), g.numbers⟩
def sent (d : Change) (s : ((silent F T N C).comp (under F T N C)).σ) :=
  (fun r => (d.passes s.2.2.1.1.1, r.1, r.2)) <$> ((fun _ => d.holding F T N C s.1) <$> call (Sum.inl (Wide.Call.pass (.add 0)))).serve
    ((under F T N C).inner Cell.Ans) ((d.below s.2.1.1, s.2.1.2),
      ((d.low s.2.2.1.1.1, d.store E T N C s.2.2.1.1.1 s.2.2.1.1.2.1, s.2.2.1.1.2.2), s.2.2.1.2), s.2.2.2)
def stored : Game (Given E) (Named (Moves F T N) Change) (Forgery types) :=
  late ((silent F T N C).comp (under F T N C)) Move.isOracle (refusal F T N) false (sent F T N C)
theorem only_silent (y) : Only Wide.Call.isOra ((silent F T N C).first y) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩
theorem stored_eq (A : Adversary F T N) : (stored F T N C).chance A =
    (streams' (setup E T N C) true).chance ((storing F T N C).run ((control F T N C).run ((toWide F T N C).run A))) := by
  suffices e : (streams' (setup E T N C) true).run ((storing F T N C).run ((control F T N C).run ((toWide F T N C).run A))) =
    (stored F T N C).run A by unfold Game.chance; rw [e]
  unfold storing control toWide
  refine (run_late (kept F T N C) (streams' (setup E T N C) true) Wide.Op.isOra any false false
    (fun b m => b && decide (Rename.Matched m)) (fun _ _ => rfl) (fun _ => rfl) _ _).trans ?_
  refine (run_passing (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) _ Wide.Call.isOra Wide.Op.isOra any any
    (none, []) false (Wide.counts_control ..).profile (fun _ => trivial) id _ _ _).trans ?_
  exact run_passing (silent F T N C) (under F T N C) Move.isOracle Wide.Call.isOra (refusal F T N) any none false profile_toWide
    (only_silent F T N C) id _ _ A

/-! ## The two games at one family of tables -/
/-- A change that passes the test leaves the rows short in the terms of the games below. -/
theorem Short.low {κ : Up.Keys engine} (h : Short (above κ)) : (rosters E T N C).Short κ κ.table := by
  unfold Short at h
  obtain ⟨-, -, -, -, zero, lock⟩ := h
  refine ⟨fun r => ?_, fun r => ?_⟩
  · obtain ⟨v, small, e⟩ := zero r
    refine (congrArg (Within · 0 _) (congrArg coefficients ((Actual.phase_zero ..).trans e))).mpr
      (Actual.within_red ((Actual.norm_le (b := 42200) small).trans (by norm_num [realQ])))
  · obtain ⟨v, small, e⟩ := lock r
    have := (Bind.norm_sq _).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' _)
      ((Actual.norm_centred v).trans (Actual.norm_le (b := 42200) small)) 2)
    rw [← e] at this
    exact_mod_cast this
/-- The ideal game with the dealer's keys beside its state. -/
def withKeys : Game (Given E) (Moves F T N) (Forgery types) := let Γ := Graupel.ideal F T N .opened C true
  keeping F T N C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host Γ.last
variable {F T N C} (G : Ground F T N C)
abbrev left := (withKeys F T N C).fix G.cells
abbrev right := G.low.beneath.under (silent F T N C) G.side
theorem left_host (x κ s) : (left G).host x (κ, s) = (G.leftGame.host x s).map fun r => (r.1, κ, r.2) :=
  (congrArg _ (raise_map ..)).trans (fixed_map ..)
theorem val_left (q κ s) : val (left G).host (left G).fin q (κ, s) ≤ val G.leftGame.host G.leftGame.fin q s :=
  val_le_rel (fun s t => s.2 = t) (fun _ _ _ e => e ▸ le_rfl) (fun x s t X Y e le => by
    cases e; exact (congrArg (avg · X) (left_host G x s.1 s.2)).trans_le
      ((Hyb.avg_map ..).trans_le (avg_le_avg fun _ _ => le _ _ _ rfl))) q _ _ rfl
theorem left_first (X) : avg (left G).first X = avg (fixed G.ora keyGen) fun κ => avg (unif (Fin (T - 1) → RQ)) fun a =>
    avg (unif (Party × Party → Key)) fun K => let s := dealt F T N κ.table (Mirror.shares T κ a) K
      X ((κ.table, fun i => if i ∈ C then some (s i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩, []) := by
  have e : raise ((opening F T N C).via fun z => (call (Sum.inr (Sum.inl z)) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) _)) =
    (opening F T N C).via fun z => call (Sum.inl z) := Common.via_via ..
  refine (congrArg (avg · X) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ ((congrArg _ e).trans
    ((G.fixed_ora _).trans (fixed_map ..))))))).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ?_))
  refine (congrArg (avg · _) (fixed_bind ..)).trans ((Hyb.avg_bind' ..).trans (congrArg _ (funext fun κ => ?_)))
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun K => avg_pure ..))))
/-- The states below before the change. -/
def waiting (κ : Up.Keys engine) (z : Up.Held.Disks (setup E T N C)) : G.low.beneath.σ :=
  ((κ.table, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩), ((κ, (.start, z), []), fun _ => .new, fun _ => none), [])
theorem right_first (Y) : avg (right G).first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      let s := dealt F T N t z.1 K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩, waiting G κ z.2) := by
  refine (first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ?_))
  refine (val_bind ..).trans ((Ground.val_relay ..).trans ((val_bind ..).trans ((Ground.val_relay ..).trans
    ((val_bind ..).trans ((Ground.val_relay ..).trans ?_)))))
  exact (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => val_pure ..)))
/-- The same tables with the changed keys. -/
def changed (d : Change) (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Ground F T N C := { G with
  keys := d.low κ.below
  store := (Mirror.held E T N C, d.records E T N C κ.below ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).2)
  pairs := fun p => if p.1 ∈ C ∨ p.2 ∈ C then d.keys p else K p
  picked := d.handle }
variable (d : Change) (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key)
theorem changed_T : (changed G d κ a K).low.T = (d.low κ.below).table := by
  show Up.Held.added (d.low κ.below).table (Mirror.held E T N C).e = _
  rw [Ground.held_e.1, Up.Held.added, add_zero]
theorem changed_table : (changed G d κ a K).table = d.table κ.table := congrArg Table.above (changed_T G d κ a K)
theorem rel_changed : (changed G d κ a K).Rel
    (d.config F T N C κ ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩) []
    (d.holding F T N C ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
      ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩) (floor E T N C) := by
  refine ⟨rfl, (changed_table ..).symm, fun i => ?_, fun i r x o n m => ?_, fun _ _ _ _ ⟨_, _, m⟩ => ?_,
    fun _ _ _ _ _ _ m => ?_, ?_, Nat.zero_le _, ⟨congrArg some Ground.held_e.1.symm, Nat.zero_le _,
      fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, nofun, nofun, nofun⟩, fun i hi => ⟨?_, ?_⟩, nofun⟩
  · exact ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact mem_toList.1 a, fun m => List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩⟩
  iterate 3 · obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · refine (congrArg _ (Set.eq_empty_of_forall_notMem ?_)).trans_le (Set.ncard_empty _ ▸ Nat.zero_le _)
    rintro _ ⟨_, _, _, _, ⟨_, _, m⟩, -⟩
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  · exact congrArg (fun x : RQ => (⟨{ (d.state F T N C 0 i (dealt F T N κ.table 0 K i)).secrets with share := x }, fun _ => .idle,
      fun _ => none⟩ : State E)) ((add_zero _).trans (if_neg hi))
  · by_cases lt : i.val < N
    · refine .inl ⟨?_, fun _ => trivial, nofun, fun _ _ => False.elim, fun _ _ _ _ => False.elim⟩
      unfold Ground.secrets Ground.name
      rw [changed_table]
      have e : (changed G d κ a K).store.2.disk 0 0 i = some (d.share C (ringElement κ.ok) i (Mirror.shares T κ a i)) :=
        congrArg (Option.map (d.share C (ringElement κ.ok) i)) (if_pos ⟨rfl, rfl, lt, hi⟩)
      rw [e]
      refine congrArg (fun k => (⟨i, T, N, _, _, _, k⟩ : Secrets)) (funext fun j => if_congr ?_ rfl rfl)
      rcases le_total i j with h | h <;> simp [h, hi]
    · exact .inr ⟨Nat.not_lt.1 lt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem pure_of_avg {α : Type} {p : PMF α} {a : α} (h : ∀ Φ, avg p Φ = Φ a) : p = .pure a := PMF.ext fun b => by
  have := h fun c => if b = c then 1 else 0
  rw [avg, tsum_eq_single b fun c e => by simp [Ne.symm e], if_pos rfl, mul_one] at this
  rw [this, PMF.pure_apply]
theorem val_first {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (M : Up.Fix I' R' α') (L : Layer I R α I' R' α')
    (f : I' → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × L.σ)) (g q) (s : L.σ × M.σ) :
    val (M.under L g).host (M.under L g).fin q s = val (M.under { L with first := f } g).host (M.under { L with first := f } g).fin q s := rfl
theorem val_right (q) (s : Holding F T N × G.low.beneath.σ) : val G.rightGame.host G.rightGame.fin q s = val (right G).host (right G).fin q s :=
  val_first _ (Graupel.toWide F T N C) _ _ q s
theorem worth_le (mv) (move : ∀ d H κ z Φ, avg (mv d (H, waiting G κ z)) Φ = Φ (d.passes κ, d.holding F T N C H,
      ((d.low κ).table, (floor E T N C).mem),
      ((d.low κ, (Mirror.held E T N C, d.records E T N C κ z), []), fun _ => .new, fun _ => none), []))
    (A : Adversary F T N) : ((left G).late Move.isOracle (refusal F T N) fun d s =>
      .pure (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)).worth A ≤
      ((right G).late Move.isOracle (refusal F T N) mv).worth A := by
  refine late_le _ _ (fun s t => ∃ κ a K, let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    s = (κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (Mirror.shares T κ a) K, ()⟩, []) ∧
    t = (⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table z.1 K, fun _ => ⟨0, 0⟩⟩, waiting G κ.below z.2))
    (fun X Y le => ?_) (fun x s t hx _ => ?_) ?_ A
  · refine (left_first G _).trans_le (le_of_le_of_eq ?_ (right_first G _).symm)
    rw [← G.keyGen_below, Hyb.avg_map]
    refine avg_le_avg fun κ m => avg_le_avg fun a _ => avg_le_avg fun K _ => ?_
    have e : (fun i => if i ∈ C then some (dealt F T N κ.table (Mirror.shares T κ a) K i) else none) = fun i => if i ∈ C then
        some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
      funext i
      split_ifs with u
      · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
      · rfl
    refine (le _ _ _ ⟨κ, a, K, rfl, rfl⟩).trans_eq ?_
    rw [e]
    exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
      Y ((t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none),
        ⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, waiting G κ.below z.2)) (G.keyGen_table m).symm
  · rcases x with z | _ | _ | _ <;> try cases hx
    refine ⟨G.ora z, (left_host G _ s.1 s.2).trans ((congrArg _ (Up.host_on ..)).trans (PMF.pure_map ..)), pure_of_avg fun Φ => ?_⟩
    exact (avg_under ..).trans ((val_map _ _ (relay T N C z) (·, t.1) _).trans (Ground.val_relay ..))
  · rintro d _ _ q ⟨κ, a, K, rfl, rfl⟩
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (move ..).symm)
    by_cases ok : Short (d.moved κ)
    swap; · exact (if_neg (by simpa using ok)).trans_le zero_le
    refine (if_pos (decide_eq_true ok)).trans_le ((val_left ..).trans (le_of_le_of_eq ?_ (if_pos (decide_eq_true ok)).symm))
    have sound : (changed G d κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2
      ⟨_, congrArg (Option.map (d.share C (ringElement κ.ok) j)) (if_pos ⟨rfl, rfl, a, b⟩)⟩, Ground.held_e.2,
      (changed_T G d κ a K).symm ▸ Short.low T N C (κ := d.low κ.below) ok⟩
    have cells : (changed G d κ a K).cells = G.cells := by funext z; rcases z with z | ⟨_, z⟩ <;> cases z <;> rfl
    have low : (changed G d κ a K).low.cells = G.low.cells := by funext z; cases z <;> rfl
    refine le_of_eq_of_le (congrArg (fun g => val ((Graupel.ideal F T N .opened C true).fix g).host
      ((Graupel.ideal F T N .opened C true).fix g).fin _ _) cells.symm) ((Ground.run_le sound q _ _ _ _ (rel_changed G d κ a K)).trans_eq ?_)
    refine (congrArg (fun g => let M := ((((streams' (setup E T N C) true).fix G.stream).under (kept F T N C) g).under
      (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) fun e => e.elim).under (Graupel.toWide F T N C) G.side
      val M.host M.fin _ (_, (_, _), (_, _), _)) low).trans ?_
    exact val_right G ..
section
variable {I Q α D : Type} {R : Q → Type} {M M' : Up.Fix I R α} (e : M = M')
include e
theorem late_of_eq (o no) (mv : D → M.σ → PMF (Bool × M.σ)) (mv' : D → M'.σ → PMF (Bool × M'.σ)) (h : HEq mv mv') (A) :
    (M.late o no mv).worth A = (M'.late o no mv').worth A := by subst e; cases h; rfl
theorem host_of_eq (x) (s : M.σ) (s' : M'.σ) (h : HEq s s') (Φ Φ') (h' : HEq Φ Φ') : avg (M.host x s) Φ = avg (M'.host x s') Φ' := by
  subst e; cases h; cases h'; rfl
end
variable (g : (z : Joint F T N C) → (Graupel.stored F T N C).V z) (κ₀ : Up.Keys engine)
theorem under_fix : Game.fix (under F T N C) (fun z => g (.inr z)) = (ground g κ₀).low.beneath :=
  (fix_comp ..).trans (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) h)
    ((fix_comp ..).trans (congrArg (Up.Fix.under _ (kept F T N C)) (funext fun z => by cases z <;> rfl))) (funext fun e => e.elim))
theorem stored_fix (A : Adversary F T N) : ((stored F T N C).fix g).worth A =
    ((right (ground g κ₀)).late Move.isOracle (refusal F T N) fun d s => fixed g (raise (sent F T N C d s))).worth A :=
  (congrArg (Up.Fix.worth · A) (fix_late ((silent F T N C).comp (under F T N C)) Move.isOracle (refusal F T N)
    (sent F T N C) g)).trans (late_of_eq ((fix_comp (silent F T N C) (under F T N C) g).trans
    (congrArg (fun X => Up.Fix.under X (silent F T N C) _) (under_fix g κ₀))) _ _ _ _ HEq.rfl A)
theorem sent_fix (d H κ z Φ) : avg (fixed g (raise (sent F T N C d (H, waiting (ground g κ₀) κ z)))) Φ = Φ (d.passes κ, d.holding F T N C H,
      ((d.low κ).table, (floor E T N C).mem),
      ((d.low κ, (Mirror.held E T N C, d.records E T N C κ z), []), fun _ => .new, fun _ => none), []) := by
  refine (congrArg (avg · Φ) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (Up.fixed_right ..)).trans ((host_of_eq (under_fix g κ₀) (.pass (.add 0)) _
    (waiting (ground g κ₀) (d.low κ) (d.records E T N C κ z)) HEq.rfl _ _ HEq.rfl).trans ?_)
  exact ((ground g κ₀).below_add (d.low κ) (d.records E T N C κ z) _).trans (avg_pure ..)
omit g κ₀
theorem ideal_fix (A : Adversary F T N) : ((ideal F T N C .opened true).fix G.cells).worth A =
    ((left G).late Move.isOracle (refusal F T N) fun (d : Change) s =>
      .pure (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)).worth A :=
  (congrArg (Up.Fix.worth · A) (fix_late (withKeys F T N C) Move.isOracle (refusal F T N) (fun (d : Change) s =>
    pure (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)) G.cells)).trans (late_of_eq rfl _ _ _ _ HEq.rfl A)
theorem mirrors : Mirrors := fun E F T N C A _ _ _ => by
  have := countable_joint F T N C
  refine le_trans ?_ ((stored_eq F T N C A).trans_le ((Moment.renames.1 ..).symm.trans_le (streamed F T N C _)))
  refine Up.compare' (ν := (Graupel.stored F T N C).ν) (Γ := ideal F T N C .opened true)
    ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩ (.self (stored F T N C)) A A fun g => ?_
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (start engine)).support_nonempty
  have a := (ideal_fix (ground g κ) A).trans_le ((worth_le (ground g κ) (fun d s => fixed g (raise (sent F T N C d s)))
    (sent_fix g κ) A).trans_eq (stored_fix g κ A).symm)
  rw [← left_fix g κ] at a
  exact a
end Graupel.Tamper
