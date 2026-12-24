import Common.Hops.Proof.LawVal
import Moulin.Proof.Engine.Bridge
import Moulin.Proof.Engine.TossGain
open Common Common.Hop Shared.Circuit Shared.Gauss Moulin.Base
noncomputable section
namespace Moulin.Engine.Toss
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazy lazyT avg lazyT_bind lazyT_map lazy_bind lazy_map lazyT_ret lazyT_draw lazyT_ask_some lazyT_ask_none)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside avg_bind' avg_map)
variable {G : Setup} {F : Face G} {α β γ σ τ Q Z : Type} {R : Q → Type} {V : Z → Type}

attribute [local irreducible] crs answer layer ideal

theorem mean_avg (p : PMF β) (f : β → ℝ≥0∞) : mean p f = avg p f := rfl
theorem val_call (h : (x : Q) → τ → PMF (R x × τ)) (x : Q) (fin : R x → τ → ℝ≥0∞) (t : τ) :
    Hop.val h fin (call x) t = avg (h x t) fun r => fin r.1 r.2 := by simp [call]
theorem val_below (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (x : Q) (fin : R x → τ × Tab V → ℝ≥0∞) (t T) :
    Hop.val (α := R x) (Tool.Hyb.both h ν) fin (call (Sum.inl x)) (t, T) = avg (h x t) fun r => fin r.1 (r.2, T) :=
  (val_call (R := Two R V) (Tool.Hyb.both h ν) (Sum.inl x) fin (t, T)).trans (Tool.Hyb.avg_map ..)
theorem val_table (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (z : Z) (fin : V z → τ × Tab V → ℝ≥0∞) (t T) :
    Hop.val (α := V z) (Tool.Hyb.both h ν) fin (call (Sum.inr z)) (t, T) = avg (tab ν z T) fun r => fin r.1 (t, r.2) :=
  (val_call (R := Two R V) (Tool.Hyb.both h ν) (Sum.inr z) fin (t, T)).trans (Tool.Hyb.avg_map ..)
theorem val_side (h : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (fin : β → τ × Tab V → ℝ≥0∞)
    (t : τ) (T : Tab V) : Hop.val (Tool.Hyb.both h ν) fin (p.via fun z => call (Sum.inr z)) (t, T) =
      avg (lazyT ν p T) fun r => fin r.1 (t, r.2) := by
  induction p generalizing T with
  | ret a => simp [Prog.via, lazyT_ret, avg_pure]
  | draw p k ih => simp [Prog.via, lazyT_draw, avg_bind', ih]
  | ask z k ih =>
    rw [Prog.via, val_bind', val_call]
    cases e : T z with
    | some v => simp [lazyT_ask_some k e, Tool.Hyb.both, tab, e, Tool.Hyb.avg_map, avg_pure, ih]
    | none => simp [lazyT_ask_none k e, Tool.Hyb.both, tab, e, avg_bind', Tool.Hyb.avg_map, ih]
theorem mean_serve (H : Bytes → Out) (U : Upper F) (h : (x : Q) → σ → Mid F (R x × σ)) (q : Coin.Prog Q R β) (w : σ) (u : U.σ)
    (g : β → σ × U.σ → ℝ≥0∞) :
    mean (lawU H U (q.serve h w) u) (fun r => g r.1.1 (r.1.2, r.2)) = Hop.val (kern H U h) g (ofCoins q) (w, u) := by
  induction q generalizing w u with
  | ret b => exact (mean_pure _ _).trans (Tool.Hyb.val_ret ..).symm
  | coin n k ih => rw [serve_coin, lawU_coin, mean_bind, ofCoins, Tool.Hyb.val_draw]; exact congrArg _ (funext fun i => ih i w u)
  | ask x k ih =>
    rw [serve_ask, lawU_bind, mean_bind, ofCoins, Tool.Hyb.val_ask, kern, Tool.Hyb.avg_map]
    exact congrArg _ (funext fun r => ih _ _ _)
variable (K : After F α) (ρ : Rules G) (s : Crs G)
abbrev up : Upper F := ⟨K.σ × Tab K.V, K.upper.init, K.upper.answer, K.upper.enter⟩
theorem lawU_upper (p : Mid F β) (u : K.σ × Tab K.V) : lawU 0 (up K) p u =
    (lazyT K.ν ((ofCoins p).serve K.around u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := by
  induction p generalizing u with
  | ret b => exact (PMF.pure_map (fun r : (β × K.σ) × Tab K.V => (r.1.1, r.1.2, r.2)) ((b, u.1), u.2)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i u)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    have e : lawU 0 (up K) (.ask x k) u = (distM 0 (around (up K) x u)).bind fun r => lawU 0 (up K) (k r.1) r.2 :=
      lawM_bind _ _ _
    have e' : lazyT K.ν ((ofCoins (.ask x k)).serve K.around u.1) u.2 = (lazyT K.ν (K.around x u.1) u.2).bind
      fun r => lazyT K.ν ((ofCoins (k r.1.1)).serve K.around r.1.2) r.2 := lazyT_bind _ _ _
    have a : distM 0 (around (up K) x u) = (lazyT K.ν (K.around x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := by
      cases x with
      | base y => exact Bridge.lawM_ofLaw _ _
      | enter v n => exact Bridge.lawM_ofLaw _ _
      | draw x l =>
        have d : lazyT K.ν (K.around (.draw x l) u.1) u.2 = (l.pmf x).map fun z => ((z, u.1), u.2) := rfl
        rw [d, PMF.map_comp]
        exact (lawM_map _ _ _).trans (congrArg _ (Bridge.lawM_draw x l))
    rw [e, e', a, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
def pay (a : α) (u : K.σ × Tab K.V) : ℝ≥0∞ := lazy K.ν (K.last a u.1) u.2 true
def start (f : Crs G → F.I → K.σ × Tab K.V → ℝ≥0∞) : ℝ≥0∞ :=
  avg (distM 0 crs) fun s => avg (lazyT K.ν K.init fun _ => none) fun y => f s y.1.1 (y.1.2, y.2)

theorem real_run (B : Prog (Move F) Move.Reply α) (w : World G) (k : K.σ) (T : Tab K.V) :
    lazy K.ν (B.serve (Bridge.host ρ K) ((s, real ρ s), w, k) >>= fun r => Bridge.ending (fun _ => True) K r.1 r.2) T true =
      gain 0 (up K) (answer ρ s (real ρ s)) (pay K) B w (k, T) := by
  induction B generalizing w k T with
  | ret a =>
    rw [gain_ret]
    show lazy K.ν (Bridge.ending (fun _ => True) K a ((s, real ρ s), w, k)) T true = _
    simp only [Bridge.ending, decide_true, Bool.and_true, id_map', pay]
  | draw p f ih => rw [gain_draw]; exact (bind_true _ _).trans (congrArg _ (funext fun b => ih b w k T))
  | ask x f ih =>
    refine (congrArg (lazy K.ν · T true) (LawfulMonad.bind_assoc (Bridge.host ρ K x _) _ _)).trans ?_
    rw [gain_ask, lazy_bind, Bridge.host, lazyT_map, PMF.bind_map, bind_true, lawU_upper, mean_map]
    exact congrArg _ (funext fun r => ih _ _ _ _)
theorem under_eq (pre : M (Crs G)) (B : F.I × Crs G → Prog (Move F) Move.Reply α) :
    ENNReal.ofReal (Game.chance (K.under ρ (fun _ => pre) (fun s => pure (s, real ρ s)) fun _ => True) B) =
    avg (distM 0 pre) fun s => avg (lazyT K.ν K.init fun _ => none) fun y =>
      gain 0 (up K) (answer ρ s (real ρ s)) (pay K) (B (y.1.1, s)) .empty (y.1.2, y.2) := by
  rw [Game.chance, odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (congrArg (fun p : PMF Bool => p true) (Bridge.law_on K.ν _ (Bridge.host ρ K) (Bridge.ending (fun _ => True) K) B)).trans ?_
  simp only [play, LawfulMonad.bind_assoc, pure_bind]
  rw [lazy_bind, Bridge.lazyT_draws, PMF.bind_map, bind_true]
  refine congrArg _ (funext fun s => ?_)
  rw [Function.comp_apply, lazy_bind, bind_true]
  exact congrArg _ (funext fun y => real_run K ρ s _ _ _ _)
theorem real_eq (B : F.I × Crs G → Prog (Move F) Move.Reply α) : ENNReal.ofReal ((K.real ρ).chance B) =
    start K fun s i u => gain 0 (up K) (answer ρ s (real ρ s)) (pay K) (B (i, s)) .empty u := under_eq K ρ crs B

variable (κ : Reader G)
theorem avg_ask (b : Book G) (p : Point G) (H : Bytes → Out) (U : Upper F) (u : U.σ) (g : (Val G × Book G) × U.σ → ℝ≥0∞) :
    mean (lawU H U (b.ask p) u) g = (b.set p).elim (avg (tab (V := fun _ => Val G) (fun _ => unif _) p b.table)
      fun r => g ((r.1, { b with table := r.2 }), u)) fun v => g ((v, b), u) := by
  unfold Book.ask tab
  rcases b.set p with _ | v
  · rcases h : b.table p with _ | v
    · simp only [Option.elim_none, lawU_map, lawU_unif, mean_map, Tool.Hyb.avg_map]
      exact congrArg _ (funext fun v => by congr; exact Subsingleton.elim _ _)
    · simp only [Option.elim_none, Option.elim_some, lawU_pure, mean_pure, avg_pure]
  · simp only [Option.elim_some, lawU_pure, mean_pure]
def idle : (x : Down F) → (Point G → Option (Val G)) →
    Prog (Move F ⊕ Point G) (Two Move.Reply fun _ => Val G) (x.Reply × (Point G → Option (Val G)))
  | .move y, T => (·, T) <$> call (Sum.inl y)
  | .ask p, T => (·, T) <$> (T p).elim (call (Sum.inr p)) pure
  | .fix .., T => pure ((), T)
  | .pick e d f, T => do
    let x ← sample (unif Piece)
    let v : Option (Val G) ← call (Sum.inl (Move.coin e d))
    let z ← sample (unif (Val G))
    pure (x, v.elim T fun v => Function.update T (f x) (some (e.mix v z)))
def plainHost (x : Act F) (t : Opened G × (Point G → Option (Val G))) :
    Prog (Move F ⊕ Point G) (Two Move.Reply fun _ => Val G) (x.Reply × Opened G × (Point G → Option (Val G))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (layer κ x t.1)).serve idle t.2
theorem plain_run (T : Lots ρ) (U : Upper F) (pay : α → U.σ → ℝ≥0∞) (B : Prog (Act F) Act.Reply α) (l S Tb w u) :
    Hop.val (Tool.Hyb.both (V := fun _ => Val G) (kern 0 U (ideal ρ s T)) fun _ => unif _) (fun a z => pay a z.1.2)
      (B.serve (plainHost κ) (l, S) >>= fun r => pure r.1) ((w, u), Tb) =
      gain 0 U (stacked κ (reading ρ s T)) pay B (l, ⟨0, S, Tb⟩, w) u := by
  induction B generalizing l S Tb w u with
  | ret a => exact (Tool.Hyb.val_ret ..).trans (gain_ret ..).symm
  | draw p f ih => rw [gain_draw]; exact (Tool.Hyb.val_draw ..).trans (congrArg _ (funext fun b => ih b l S Tb w u))
  | ask x f ih =>
    refine (congrArg (Hop.val _ _ · _) (LawfulMonad.bind_assoc (plainHost κ x _) _ _)).trans ?_
    rw [val_bind, gain_ask, stacked, lawU_map, mean_map, plainHost, val_map]
    refine Eq.trans ?_ (mean_serve 0 U (reading ρ s T) (layer κ x l) _ u fun r z =>
      gain 0 U (stacked κ (reading ρ s T)) pay (f r.1) (r.2, z.1) z.2).symm
    refine Eq.trans (congrArg (Hop.val _ · _ _) (funext fun r : (x.Reply × Opened G) × _ => funext fun z => ih r.1.1 r.1.2 r.2 z.2 z.1.1 z.1.2)) ?_
    refine val_project (h' := kern 0 U (reading ρ s T)) (fun S z => ((⟨0, S, z.2⟩, z.1.1), z.1.2)) (fun y S z g => ?_)
      (fun (r : x.Reply × Opened G) z => gain 0 U (stacked κ (reading ρ s T)) pay (f r.1) (r.2, z.1) z.2) _ S ((w, u), Tb)
    obtain ⟨⟨w, u⟩, Tb⟩ := z
    rw [kern, Tool.Hyb.avg_map, ← mean_avg]
    cases y with
    | move y =>
      simp only [idle, val_map, reading, lawU_map, mean_map]
      exact (val_below ..).trans (Tool.Hyb.avg_map ..)
    | ask p =>
      simp only [idle, val_map, reading, lawU_map, mean_map, avg_ask]
      rcases S p with _ | v
      · exact val_table ..
      · exact val_pure ..
    | fix e d v => simp only [idle, reading, lawU_pure, mean_pure, val_pure]
    | pick e d f =>
      simp only [idle, val_bind, val_sample, val_pure, reading, lawU_bind, lawU_map, lawU_unif, mean_bind, mean_map]
      exact congrArg _ (funext fun a => (val_below _ _ (Move.coin e d) ..).trans (Tool.Hyb.avg_map ..))
theorem middle_eq (T : Lots ρ) (U : Upper F) (pay : α → U.σ → ℝ≥0∞) (A : F.I × Crs G → Prog (Act F) Act.Reply α) (i w u) :
    gain 0 U (ideal ρ s T) pay ((plain κ).run A i) w u = gain 0 U (stacked κ (reading ρ s T)) pay (A i) ([], .empty, w) u :=
  (val_aside ..).trans (plain_run ρ s κ T U pay (A i) [] _ _ w u)

variable {h : (x : Q) → τ → PMF (R x × τ)} {book : τ → Book G} {ask : Point G → Prog (Q ⊕ K.Z) (Two R K.V) (Val G)}
  {pick : (Piece → Point G) → Prog (Q ⊕ K.Z) (Two R K.V) Piece} {srv : Crs G → Server F}
variable (h book ask pick srv) in
structure Serves : Prop where
  move : ∀ s y z, srv s (.move y) z = (fun r => (r.1, z.1, r.2)) <$> answer ρ s (real ρ s) y z.2
  fix : ∀ s e d v z, srv s (.fix e d v) z = pure ((), z.1, z.2.fix e d v)
  ask : ∀ s p t w k T g, Hop.val (Tool.Hyb.both h K.ν) (fun v z => g (v, (book z.1, w), k, z.2)) (ask p) (t, T) =
    avg (kern 0 (up K) (srv s) (.ask p) ((book t, w), k, T)) g
  pick : ∀ s e d f t w k T g, Hop.val (Tool.Hyb.both h K.ν) (fun x z => g (x, (book z.1, w), k, z.2)) (pick f) (t, T) =
    avg (kern 0 (up K) (srv s) (.pick e d f) ((book t, w), k, T)) g
variable (ask pick) in
def inner : (x : Down F) → World G × K.σ → Prog (Q ⊕ K.Z) (Two R K.V) (x.Reply × World G × K.σ)
  | .move y, w => (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2)) <$>
    K.beside ((ofCoins (answer ρ s (real ρ s) y w.1)).serve K.around w.2)
  | .ask p, w => (·, w) <$> ask p
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .pick _ _ f, w => (·, w) <$> pick f
variable (ask pick) in
def overHost (x : Act F) (t : Crs G × Opened G × World G × K.σ) :
    Prog (Q ⊕ K.Z) (Two R K.V) (x.Reply × Crs G × Opened G × World G × K.σ) :=
  (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (layer κ x t.2.1)).serve (inner K ρ t.1 ask pick) t.2.2
variable {K ρ}
theorem over_run (hs : Serves K ρ h book ask pick srv) (B : Prog (Act F) Act.Reply α) (l w k t T) :
    Hop.val (Tool.Hyb.both h K.ν) (fun b _ => indB b)
      (B.serve (overHost K ρ κ ask pick) (s, l, w, k) >>= fun r => K.beside (K.last r.1 r.2.2.2.2)) (t, T) =
      gain 0 (up K) (stacked κ (srv s)) (pay K) B (l, book t, w) (k, T) := by
  induction B generalizing l w k t T with
  | ret a =>
    rw [gain_ret]
    refine (val_side h K.ν (K.last a k) _ t T).trans ?_
    rw [pay, lazy_eq_map, ← Tool.Hyb.avg_ind, Tool.Hyb.avg_map]
  | draw p f ih => rw [gain_draw]; exact (Tool.Hyb.val_draw ..).trans (congrArg _ (funext fun b => ih b l w k t T))
  | ask x f ih =>
    refine (congrArg (Hop.val _ _ · _) (LawfulMonad.bind_assoc (overHost K ρ κ ask pick x _) _ _)).trans ?_
    rw [val_bind, gain_ask, stacked, lawU_map, mean_map, overHost, val_map]
    refine Eq.trans ?_ (mean_serve 0 (up K) (srv s) (layer κ x l) _ (k, T) fun r z =>
      gain 0 (up K) (stacked κ (srv s)) (pay K) (f r.1) (r.2, z.1) z.2).symm
    refine Eq.trans (congrArg (Hop.val _ · _ _) (funext fun r : (x.Reply × Opened G) × _ => funext fun z => ih r.1.1 r.1.2 r.2.1 r.2.2 z.1 z.2)) ?_
    refine val_project (h' := kern 0 (up K) (srv s)) (fun v z => ((book z.1, v.1), v.2, z.2)) (fun y v z g => ?_)
      (fun (r : x.Reply × Opened G) z => gain 0 (up K) (stacked κ (srv s)) (pay K) (f r.1) (r.2, z.1) z.2) _ (w, k) (t, T)
    obtain ⟨w, k⟩ := v
    obtain ⟨t, T⟩ := z
    cases y with
    | move y =>
      refine (val_map ..).trans ((val_side ..).trans ?_)
      rw [kern, Tool.Hyb.avg_map, hs.move, lawU_map, Tool.Hyb.avg_map, lawU_upper, Tool.Hyb.avg_map]
    | ask p => exact (val_map ..).trans (hs.ask s p t w k T g)
    | fix e d v => rw [kern, Tool.Hyb.avg_map, hs.fix, lawU_pure, avg_pure]; exact val_pure ..
    | pick e d f => exact (val_map ..).trans (hs.pick s e d f t w k T g)
theorem over_eq (hs : Serves K ρ h book ask pick srv) (A : F.I × Crs G → Prog (Act F) Act.Reply α) (t : τ) :
    Hop.val h (fun b _ => indB b) ((K.over κ ρ ask pick).run A ()) t =
      start K fun s i u => gain 0 (up K) (stacked κ (srv s)) (pay K) (A (i, s)) ([], book t, .empty) u := by
  have e : (K.over κ ρ ask pick).run A () = aside K.ν ((K.beside do
      let s ← draws crs; let y ← K.init; pure ((y.1, s), s, [], ⟨[], [], [], []⟩, y.2)) >>= fun y =>
      (A y.1).serve (overHost K ρ κ ask pick) y.2 >>= fun r => K.beside (K.last r.1 r.2.2.2.2)) := rfl
  rw [e, val_aside, val_bind, After.beside, val_side]
  rw [lazyT_bind, Bridge.lazyT_draws, PMF.bind_map, avg_bind']
  refine congrArg _ (funext fun s => ?_)
  rw [Function.comp_apply, lazyT_bind, avg_bind']
  exact congrArg _ (funext fun y => (avg_pure _ _).trans (over_run s κ hs _ _ _ _ _ _))
theorem box_eq (ν : (z : Z) → PMF (V z)) (t : σ) (host : (x : Q) → σ → Prog Z V (R x × σ)) (B : Caller R) :
    ENNReal.ofReal ((Hop.box ν t host fun _ => True).chance B) =
      Hop.val (fun x (z : σ × Tab V) => (lazyT ν (host x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)) (fun b _ => indB b) (B ())
        (t, fun _ => none) := by
  rw [Hop.box, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (lazy_run ν host (fun b _ => pure (b && @decide True (Classical.propDecidable _))) (B ()) t _).trans (congrArg (Hop.val _ · _ _) (funext fun b => funext fun z => ?_))
  cases b <;> simp [lazy_pure, indB]
end Moulin.Engine.Toss
