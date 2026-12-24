import Graupel.Resets.Proof.MirrorCellsQuiet
import Graupel.Resets.Proof.MirrorCellsRoute
/-! # Graupel under copies: from fixed tables to the games -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Graupel.Falls.Mirror (go fixed_route lazy_le_at val_seq val_served val_aside avg_seq lawWith_go go_map keyGen_below start_fits)
open Graupel.Resets.Wide (Dealt Memory)
open scoped ENNReal
variable {Q Z α τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

/-! ## Hosts whose replies do not read their state -/
section
variable {g : (z : Z) → V z} {h : (x : Q) → τ → Prog Z V (R x × τ)} {g' : (x : Q) → R x}
  (e : ∀ x t, ∃ t', fixed g (h x t) = .pure (g' x, t'))
include e
theorem avg_blind (p : Prog Q R α) (t : τ) {φ : α → ℝ≥0∞} {ψ : α × τ → ℝ≥0∞} (l : ∀ a t, φ a ≤ ψ (a, t)) :
    avg (fixed g' p) φ ≤ avg (fixed g (p.serve h t)) ψ := by
  induction p generalizing t with
  | ret a => exact (avg_pure ..).trans_le ((l a t).trans_eq (avg_pure (a, t) ψ).symm)
  | draw q k ih => exact (avg_seq ..).trans_le (le_of_le_of_eq (avg_le_avg fun b _ => ih b t) (avg_seq ..).symm)
  | ask x k ih =>
    obtain ⟨t', u⟩ := e x t
    refine le_of_le_of_eq (ih (g' x) t') (congrArg (avg · ψ) ((fixed_bind g (h x t) _).trans ?_).symm)
    rw [u, PMF.pure_bind]
theorem fixed_blind {p : Prog Q R α} (n : NoDraw p) (t : τ) : ∃ t', fixed g (p.serve h t) = .pure (eval g' p, t') := by
  induction p generalizing t with
  | ret a => exact ⟨t, rfl⟩
  | draw q k ih => exact n.elim
  | ask x k ih =>
    obtain ⟨t', u⟩ := e x t
    obtain ⟨t'', v⟩ := ih (g' x) (n _) t'
    exact ⟨t'', (fixed_bind g (h x t) _).trans (by rw [u, PMF.pure_bind]; exact v)⟩
end

/-! ## The dealer -/
/-- The same tables in the form on which the dealer's draws were compared under adaptive corruption. -/
def Data.ground (D : Data) : Falls.Mirror.Data :=
  ⟨fun | .top z => D.top z | .seal z => D.g (.seal z) | .coin z => D.g (.coin z) | .mask z => D.mask z, fun _ x => D.own x, 0⟩
variable (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) (D : Data)
/-- The law of the dealt secrets. -/
def dealer : PMF Dealt := (fixed D.top (Two.Up.start engine)).bind fun κ => (unif (Fin (T - 1) → RQ)).bind fun a =>
  (unif (Party × Party → Key)).map fun K => ⟨κ, Adaptive.shares T (ringElement κ.x') a, K⟩
/-- What the adversary gets at the start. -/
def Scene.given (G : Scene E) : Given E := (G.P.T, fun i => if i ∈ G.C then some (G.dealt i) else none)
theorem left_first : fixed D.cell ((fun y => (y.1, (⟨y.2, ⟨[], [], []⟩, []⟩ : Real E))) <$> opening F T N C ora) =
    (dealer T D).map fun κ => (Scene.given ⟨F, T, N, C, k, D, κ⟩, Scene.leftStart ⟨F, T, N, C, k, D, κ⟩) := by
  have e : fixed D.top (Two.Up.start engine) = (fixed D.oracle keyGen).map Falls.Mirror.below :=
    (keyGen_below D.ground).symm.trans (congrArg _ (fixed_route (fun z => by cases z <;> rfl) _))
  rw [opening, fixed_map, fixed_map, fixed_route (g' := D.oracle) fun _ => rfl, dealer, e, deal, fixed_bind]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine congrArg _ (funext fun κ => ?_)
  simp only [sample, fixed_bind, fixed, fixed_pure, PMF.map_bind, PMF.pure_map, PMF.bind_pure, PMF.map_comp, comp_def]
  rfl
theorem right_first (rel) : fixed D.low ((Wide.gated F T N C rel).first ()) = (dealer T D).map fun κ => (κ.handed C, κ, .start, ()) :=
  (fixed_map ..).trans (congrArg _ ((fixed_bind ..).trans (congrArg₂ PMF.bind (fixed_route (fun _ => rfl) _) rfl)))
theorem left_eq (A : Adversary E) : fixed D.cell (play ((fun y => (y.1, (⟨y.2, ⟨[], [], []⟩, []⟩ : Real E))) <$> opening F T N C ora)
    (host F C) (last F C k) A) true = avg (dealer T D) fun κ => let G : Scene E := ⟨F, T, N, C, k, D, κ⟩
      val (fun x s => .pure (G.left x s)) (fun f s => indB (G.leftEnd f s)) (A G.given) G.leftStart := by
  rw [play, fixed_bind, bind_true, left_first F T N C k, avg_map]
  refine congrArg _ (funext fun κ => (fixed_run ..).trans ?_)
  refine congrArg₂ (val · · _ _) (funext fun x => funext fun s => fixed_eval _ (noDraw_host F C x s)) (funext fun f => funext fun s => ?_)
  rw [fixed_eval _ (noDraw_last F C k f s), ← avg_true, avg_pure]; rfl

/-! ## The layer front -/
namespace Scene
variable (G : Scene E)
/-- The verdict below on an output of the layer. -/
def ending (o : Wide.Output) (m : Memory E) : ℝ≥0∞ := indB (eval G.D.low ((Wide.gated G.F G.T G.N G.C G.k.late).last o (G.κ, m, ())))
theorem front_le (A : Adversary E) (fit : Falls.Mirror.Fits G.D.ground G.κ.keys) :
    val (fun x s => .pure (G.right x s)) (fun f s => indB (G.rightEnd f s.2)) (A G.given) ([], .start) ≤
      val (fun x m => .pure (G.ask x m)) G.ending ((front G.F G.T G.N G.C).run A (G.κ.handed G.C)) .start := by
  have one (z : Oracle) (v : z.Ans) (s : Memory E) (h : G.below (.inl (.ora z)) s = (v, s))
      (k : z.Ans → Lower E (Given E × Table × List (Thin E))) (fin) :
      val (fun y s => PMF.pure (G.below y s)) fin (k v) s = val (fun y s => PMF.pure (G.below y s)) fin (wide (.ora z) >>= k) s :=
    ((val_ask ..).trans (by rw [avg_pure, h]; rfl)).symm
  refine le_of_le_of_eq ?_ ((val_aside _ (fun y s => .pure (G.below y s)) ..).trans (val_seq ..)).symm
  refine le_of_le_of_eq ?_ (one (.expandA _) G.κ.keys.table.A _ (Prod.ext fit.1.symm rfl) _ _)
  refine le_of_le_of_eq ?_ (one (.halvesSk _) G.κ.keys.table.a _ (Prod.ext fit.2.1.symm rfl) _ _)
  refine le_of_le_of_eq ?_ (one (.halvesOk _) G.κ.keys.table.a' _ (Prod.ext fit.2.2.symm rfl) _ _)
  refine le_of_le_of_eq ?_ (val_ret ..).symm
  refine le_of_le_of_eq ?_ (val_seq ..).symm
  refine le_of_le_of_eq ?_ (val_served ..).symm
  have e : G.given = (G.P.T, fun i => if i ∈ G.C then some (Resets.dealt G.F G.T G.N G.P.T (((G.κ.handed G.C).2.1 i).getD 0)
      (fun j => G.κ.K (min i j, max i j)) i) else none) :=
    Prod.ext rfl (funext fun i => by by_cases c : i ∈ G.C <;> simp only [given, Dealt.handed, c, if_true, if_false]; rfl)
  rw [e]
  refine val_le_rel (fun s t => t = ((G.P.T, s.1), s.2)) (fun f s t r => le_of_eq ?_) (fun x s t φ φ' r l => ?_) _ _ _ rfl
  · subst r
    refine Eq.trans ?_ (val_ret _ G.ending (if weight f.2.h ≤ 55 then some f else none) s.2).symm
    unfold rightEnd ending; with_reducible rfl
  · subst r
    have u := lawWith_go G.below (noDraw_map (fun r => (r.1, G.P.T, r.2)) (noDraw_fronting G.F G.T G.N G.C G.P.T x s.1)) s.2
    rw [go_map] at u
    refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (PMF.map _ p) φ') u).trans ((avg_map ..).trans (avg_pure ..))).symm
    exact (avg_pure ..).trans_le (l _ _ _ rfl)
end Scene

/-! ## The games on the gate -/
/-- The host of the games on the gate. -/
def gating (x : Shifted.Call) (s : Shifted.Record) :
    Prog (Gate.Edge ⊕ Shifted.Point) Shifted.Cell.Ans (x.Reply × Shifted.Record) := (·, s.after x) <$>
  Shifted.answer (fun e => call (R := Shifted.Cell.Ans) (Sum.inl e)) (fun z => call (R := Shifted.Cell.Ans) (Sum.inr z)) x
theorem fixed_gating (G : (z : Joint) → z.Ans) (y t) : ∃ t', fixed G (under Table'.Ans gating y t) = .pure ((data G).low y, t') := by
  rcases y with x | z
  · refine ⟨t.after x, (fixed_route (g' := (data G).box) (fun z => by cases z <;> rfl) _).trans ((fixed_map ..).trans ?_)⟩
    rw [fixed_eval _ (noDraw_answer (by exact fun _ _ => trivial) (by exact fun _ _ => trivial) x), PMF.pure_map]; rfl
  · exact ⟨t, rfl⟩
/-- The three parts of the layer on the gate. -/
def lowFirst (rel : Bool) : Prog (Shifted.Call ⊕ Table') (Two Shifted.Call.Reply Table'.Ans) (Wide.Handed × Dealt × Memory E × Unit) :=
  (Wide.gated F T N C rel).first ()
def lowHost (rel : Bool) (x : Wide.Call E) (s : Dealt × Memory E × Unit) :
    Prog (Shifted.Call ⊕ Table') (Two Shifted.Call.Reply Table'.Ans) (x.Reply × Dealt × Memory E × Unit) := (Wide.gated F T N C rel).host x s
def lowLast (rel : Bool) (o : Wide.Output) (s : Dealt × Memory E × Unit) :
    Prog (Shifted.Call ⊕ Table') (Two Shifted.Call.Reply Table'.Ans) Bool := (Wide.gated F T N C rel).last o s
/-- The last step of the layer over the game with no test. -/
def closing (rel : Bool) (o : Wide.Output) (s : (Dealt × Memory E × Unit) × Shifted.Record) : Prog Joint Joint.Ans Bool :=
  (lowLast F T N C rel o s.1).serve (under Table'.Ans gating) s.2 >>= fun r => pure r.1
/-- The run of the game on single attempts, on the one family. -/
def rightRun (rel : Bool) (B : Wide.Caller E) : Prog Joint Joint.Ans Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> (lowFirst F T N C rel).serve (under Table'.Ans gating) .start)
    (Law.nest (lowHost F T N C rel) (under Table'.Ans gating)) (closing F T N C rel) B
theorem loose_eq (rel) (B : Wide.Caller E) : Shifted.loose.chance ((Wide.gated F T N C rel).run B) =
    (lazy Joint.law (rightRun F T N C rel B) (fun _ => none) true).toReal := by
  have e : Shifted.loose = Game.on Shifted.Cell.law (pure ((), .start)) gating fun b _ => pure b := by
    unfold Shifted.loose Shifted.tabled Hop.box
    congr 1
    funext b s; simp
  rw [e]
  exact (comp_on ..).trans (chance_on ..)
theorem right_le (G : (z : Joint) → z.Ans) (κ : Dealt) (p : Prog (Wide.Call E) Wide.Call.Reply Wide.Output) (m t) :
    let S : Scene E := ⟨F, T, N, C, k, data G, κ⟩
    val (fun x m => .pure (S.ask x m)) S.ending p m ≤
      val (fun x s => fixed G (Law.nest (lowHost F T N C k.late) (under Table'.Ans gating) x s))
        (fun o s => fixed G (closing F T N C k.late o s) true) p ((κ, m, ()), t) := by
  refine val_le_rel (fun m s => s.1 = (κ, m, ())) (fun o m s r => ?_) (fun x m s φ φ' r l => ?_) p m _ rfl
  · obtain ⟨_, t⟩ := s; subst r
    obtain ⟨t', u⟩ := fixed_blind (fixed_gating G) (p := lowLast F T N C k.late o (κ, m, ())) (noDraw_gatedLast F T N C _ o _) t
    rw [closing, fixed_bind, u, PMF.pure_bind, fixed_pure, ← avg_true, avg_pure]
    exact le_rfl
  · obtain ⟨_, t⟩ := s; subst r
    obtain ⟨t', u⟩ := fixed_blind (fixed_gating G) (p := lowHost F T N C k.late x (κ, m, ())) (noDraw_gatedHost F T N C _ x _) t
    unfold Law.nest
    rw [fixed_map, u, PMF.pure_map, avg_pure, avg_pure, show eval (data G).low (lowHost F T N C k.late x (κ, m, ())) = _ from eval_map ..]
    exact l _ _ _ rfl
theorem right_ge (G : (z : Joint) → z.Ans) (B : Wide.Caller E) : (avg (dealer T (data G)) fun κ =>
    let S : Scene E := ⟨F, T, N, C, k, data G, κ⟩
    val (fun x m => .pure (S.ask x m)) S.ending (B (κ.handed C)) .start) ≤ fixed G (rightRun F T N C k.late B) true := by
  let φ (y : Wide.Handed × Dealt × Memory E × Unit) := let S : Scene E := ⟨F, T, N, C, k, data G, y.2.1⟩
    val (fun x m => .pure (S.ask x m)) S.ending (B y.1) y.2.2.1
  have e : avg (fixed (data G).low (lowFirst F T N C k.late)) φ = avg (dealer T (data G)) fun κ => φ (κ.handed C, κ, .start, ()) :=
    (congrArg (avg · φ) (right_first F T N C (data G) k.late)).trans (avg_map ..)
  rw [rightRun, play, fixed_bind, bind_true, fixed_map, avg_map]
  refine e.symm.trans_le (avg_blind (fixed_gating G) _ _ fun y t => ?_)
  exact (right_le F T N C k G y.2.1 (B y.1) y.2.2.1 t).trans_eq (fixed_run ..).symm
theorem dealer_fits {κ} (h : κ ∈ (dealer T D).support) :
    Falls.Mirror.Fits D.ground κ.keys ∧ ∃ a, κ.share = Adaptive.shares T (ringElement κ.keys.x') a := by
  obtain ⟨κ₀, h₀, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨K, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨start_fits D.ground _ h₀, a, rfl⟩

theorem lifted : Lifted := fun sim E F T N C A k h1 h2 h3 => by
  rw [checked, chance_on, loose_eq, ← lazy_left]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_at _ _ _ _ fun G _ => ?_)
  rw [fixed_left, left_eq]
  refine le_trans (avg_le_avg fun κ hκ => ?_) (right_ge F T N C k G _)
  obtain ⟨fit, share⟩ := dealer_fits T _ hκ
  exact (sim E ⟨F, T, N, C, k, data G, κ⟩ _ ⟨h1, h2, h3⟩ share).trans (Scene.front_le ⟨F, T, N, C, k, data G, κ⟩ A fit)
end Graupel.Resets.Mirror
