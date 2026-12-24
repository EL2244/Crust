import Graupel.Proof.Release.EndAll
import Graupel.Proof.Tamper.Ending
import Graupel.Proof.Tamper.Release.Plan
import Graupel.Proof.Tamper.SignTools
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel after a tampered key generation: a valid signature on a value μ that was not released gives a key-only forgery -/
noncomputable section
namespace Graupel.Tamper.Release
namespace End
open Classical Function Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End Graupel.Tamper.Phase
open Common (Game Gains World)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind')
open Graupel.Key (bothLaw keys Hinted accepting spare)
open Graupel.Release (serving fixed_serving fixed_noted Freed)
open Graupel.Release.End (tracked tracked_le forges_le looping_le)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood

/-! ## The verdict as two coins, at the moved r -/
/-- The simulator's rate of acceptance stays under most at each good challenge. -/
def Tilts (E : Engine) (k : Sign.Plain) : Prop := ∀ l c, GoodChallenge c →
  0 ≤ E.g l ∧ E.g l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * k.r i) ≤ most
theorem tilts {E : Engine} (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) {k : Sign.Plain} (fine : Fine k) (d : Near) :
    Tilts E (shift d k) := fun l c hc => by
  refine ⟨(cap l).1, ?_⟩
  have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
    by_cases h : i = 0
    · simp [autocorrelation, h]
    · exact_mod_cast hc.2.2.1 i h
  have pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
  have a : |∑ i, (autocorrelation c i : ℝ) * k.r i| ≤ 128 * (12 * 64) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 64) fun i _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w i) (fine.2 i) (abs_nonneg _) (by norm_num)
  have b : |∑ i, (autocorrelation c i : ℝ) * d.1 i| ≤ 136 * 11900 := by
    have near : ∑ i, (d.1 i : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2
    have few : ∑ i, (autocorrelation c i : ℝ) ^ 2 ≤ 128 * 12 ^ 2 :=
      (Finset.sum_le_card_nsmul _ _ (12 ^ 2) fun i _ => sq_le_sq' (abs_le.1 (w i)).1 (abs_le.1 (w i)).2).trans_eq (by simp)
    refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by norm_num)
    exact (mul_le_mul few near (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num)
  have sum : |∑ i, (autocorrelation c i : ℝ) * (shift d k).r i| ≤ 128 * (12 * 64) + 136 * 11900 := by
    simp only [shift, mul_add, Finset.sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add a b)
  have small : |-Rejection.slope * ∑ i, (autocorrelation c i : ℝ) * (shift d k).r i| ≤ 1 / 2 ^ 15 := by
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by norm_num [Rejection.slope])
  have e := (abs_le.1 ((Real.abs_exp_sub_one_le (small.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left small zero_le_two))).2
  exact (mul_le_mul (cap l).2 (sub_le_iff_le_add.1 e) (Real.exp_pos _).le (by norm_num)).trans (by norm_num [most])
section
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) {k : Sign.Plain} (tilt : Tilts E k)
include tilt
theorem mock_split (x : Open) (b) {c} (hc : GoodChallenge c) :
    E.mock k.r b x.k c x.dev x.u = (Figures.coin most).bind fun d => outcome E k x b d c := by
  have e (d : Bool) : outcome E k x b d c = E.P0.bind fun l => (if d then
      Figures.coin (E.g l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * k.r i) / most) else .pure false).bind fun acc =>
        Rejection.outcome l acc x.dev (scaledNonce (E.nonce b x.k) - x.u) := by
    cases d
    · simp only [outcome, Bool.false_eq_true, if_false, PMF.pure_bind, Rejection.outcome]; rfl
    · rfl
  simp only [e]
  rw [PMF.bind_comm, Engine.mock, Engine.flag, PMF.bind_bind]
  refine congrArg _ (funext fun l => ?_)
  rw [PMF.bind_map, ← PMF.bind_bind, ← coin_split (mul_nonneg (tilt l c hc).1 (Real.exp_pos _).le) (tilt l c hc).2]
  rfl
theorem after_split (x : Open) (b o c) : Sign.after k.pk.A k.T o c (fun c => E.mock k.r b x.k c x.dev x.u) =
    (Figures.coin most).bind fun d => Sign.after k.pk.A k.T o c (outcome E k x b d) := by
  unfold Sign.after
  cases e : firstGood c with
  | none => exact (PMF.bind_const ..).symm
  | some j => simp only [Option.elim]; rw [mock_split E tilt x b (pick_ok e), PMF.bind_bind]
theorem opens_split (x mu b) (s : Covers) : fixed G ((Sign.simulated C E call k).opens x mu b (vis s)) =
    (fixed G ((twin C E true k).opens x mu b s)).map fun r => (r.1, r.2.1, vis r.2.2) := by
  have e : fixed G ((Sign.simulated C E call k).opens x mu b (vis s)) = values.bind fun o =>
      (Sign.after k.pk.A k.T o (ballsOf (seen G (vis s)) o) fun c => E.mock k.r b x.k c x.dev x.u).map fun r =>
        (r.1, r.2, (vis s).put (x.cells k.pk.A mu r.1) o) := by
    refine congrArg _ (funext fun o => (yields_balls (yields_vis G _) _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
    unfold Sign.after
    cases firstGood (ballsOf (seen G (vis s)) o) <;> rfl
  rw [e, fixed_twin, PMF.map_bind]
  simp only [after_split E tilt, PMF.map_bind, LastMessage.End.opening, PMF.map_comp, comp_def, vis_moved]
  exact PMF.bind_comm ..
theorem serve_twin (x) (s : Board E) : fixed G ((Sign.simulated C E call k).serve C k.pk x (s.1, vis s.2)) =
    (answers C E G k true x s).map fun r => (r.1, r.2.1, vis r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold LastMessage.End.answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (vis s)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E true k).hash s) (yields_vis _ _),
        yields_digest (hash := (Sign.simulated C E call k).hash (vis s)) (yields_vis _ _), fixed_bind, fixed_bind,
        opens_split C E G tilt, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem listing_le (g : (z : Bytes ⊕ Sign.Inner) → Both z) (good : SetAt.Good k.pk.A)
    (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (Graupel.Release.End.simulating C E g k) (Graupel.Release.End.listing E g k) p ((.start, fun _ => none), .start) ≤
      .ofReal unseen * val (answers C E (inside g) k true) (fun o s => fixed (inside g) (spared E k o s) true) p
        (.start, fun _ => none, fun _ => none) := by
  have a := val_proj (h := Graupel.Release.End.simulating C E g k) (h' := tracked C E (inside g) k)
    (fun s => ((s.1.1.1, vis s.1.1.2), s.2)) (fun x s => by
      rw [Graupel.Release.End.simulating, fixed_serving, serve_twin C E _ tilt x s.1.1, tracked, watched, PMF.map_comp,
        PMF.map_comp, PMF.map_comp]; rfl) (Graupel.Release.End.listing E g k) p (outset E, .start)
  have b := val_proj (h := answers C E (inside g) k true) (h' := tracked C E (inside g) k) (·.1.1)
    (fun x s => by rw [tracked, watched, PMF.map_comp, PMF.map_comp]; exact (PMF.map_id _).symm)
    (fun o s => fixed (inside g) (spared E k o s) true) p (outset E, .start)
  refine a.trans_le ((tracked_le C E _ k good.1 p).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [fixed_spared', good, and_true]; rfl
end

/-! ## The game with two tables, and the simulated game -/
def paired (new : Bool) := game (LastMessage.End.paired caps engine.toEngine new) Sign.Call.isOra
  fun (d : Near) s => (true, shift d s.1, s.2)
/-- The two phases under the key k, on the oracles of the games. -/
def staged (rest : Sign.Plain → Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output → Prog Sign.Inner Inner.Ans Bool)
    (B : Phase.Caller) (k : Sign.Plain) := phases (early call) (fun d q => rest (shift d k) q) false (B k.given)
def pairing (new : Bool) (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (Sign.hosting caps (twin caps engine.toEngine new) (·.pk)) (k, .start, fun _ => none, fun _ => none) >>=
    fun r => spared engine.toEngine r.2.1 r.1 r.2.2
def listed (k : Sign.Plain) (q : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :=
  q.serve (Graupel.Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk)) ((k, .start, fun _ => none), .start) >>=
    fun r => (Sign.simulated caps engine.toEngine call r.2.1.1).forges r.2.1.1.pk r.1 (Graupel.Release.read r.2)
theorem paired_eq (new B) : (paired new).chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged (pairing new) B) (fun _ => none) true).toReal := by
  refine chance_phases Inner.dist (sample (keys caps)) Sign.Plain.given (fun k => (k, Tries.start, fun _ => none, fun _ => none))
    (Sign.hosting caps (twin caps engine.toEngine new) (·.pk)) (fun o s => spared engine.toEngine s.1 o s.2) _
    (fun (d : Near) s => (shift d s.1, s.2)) (early call) (fun k x hx => ?_) (early_rest _) B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans (congrArg (_ <$> ·) (reading_none call z))
theorem plain_eq (B) : plain.chance B =
    (lazy Inner.dist (sample (keys caps) >>= staged listed B) (fun _ => none) true).toReal := by
  refine (chance_phases Inner.dist
    (sample (unif Mat) >>= fun A => sample (Stock.key.map (image A)) >>= fun T => sample (plains caps (A, T))) Sign.Plain.given
    (fun k => ((k, Tries.start, fun _ => none), Freed.start))
    (Graupel.Release.noting caps (Sign.simulated caps engine.toEngine call) (·.pk))
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) _
    (fun (d : Near) s => ((shift d s.1.1, s.1.2), s.2)) (early call) (fun k x hx => ?_) (early_rest _) B).trans ?_
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))
  rw [Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  rw [PMF.bind_bind]
  rfl
theorem fixed_staged (G : (z : Sign.Inner) → z.Ans) (rest B k) : fixed G (staged rest B k) true =
    upto (heard G) (fun d q => fixed G (rest (shift d k) q) true) (B k.given) := fixed_phases G (fixed_early fun _ => rfl) ..
theorem unseen_nonneg : 0 ≤ unseen := by
  have := most_pos; have := most_lt; have := phi_nonneg
  exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
theorem plain_le (B) : plain.chance B ≤ unseen * (paired true).chance B + Phase.looped.chance B + 1 / 2 ^ 198 := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [plain_eq, paired_eq, Phase.looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le (lazy_le bothLaw _ _ _ _ _ fun g => ?_) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few caps rfl))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_staged ..).trans_le ((upto_split (P := fun _ => True) (Ψ := fun d q => .ofReal unseen *
    fixed (inside g) (pairing true (shift d k) q) true) (fun d q _ => ?_) (leaves_true _)).trans (add_le_add
      (((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)).trans_eq (congrArg _ (fixed_staged ..).symm))
      (fixed_phases g (fixed_early fun z => (yields_outer g z).fixed) ..).ge)))
  refine (fixed_noted caps (Sign.simulated caps engine.toEngine call) (·.pk) _
    (fun o s => (Sign.simulated caps engine.toEngine call s.1.1).forges s.1.1.pk o (Graupel.Release.read s)) (shift d k) _
    ((.start, fun _ => none), .start)).trans_le ((avg_le_avg fun r _ => forges_le caps _ g _ r.1 r.2).trans ((avg_add ..).trans_le
      (add_le_add ((listing_le caps _ (tilts (fun l => (Gamma.capped engine.toEngine _ _ _ _ Head.certified l).imp_left le_of_lt) fine d) g fine.1 q).trans_eq (congrArg _ ?_))
        (looping_le caps _ g _ q))))
  exact (fixed_hosted caps _ _ (twin caps engine.toEngine true) (fun o s => spared engine.toEngine s.1 o s.2) _ _ _).symm

/-! ## From the game that reads the true hash to the forger -/
def forged (B : Phase.Caller) : Key.Mixed Bool := sample (keys caps) >>= fun k => split (fun k q =>
  run (sparing caps engine.toEngine Sign.outer k) caps k.pk (fun o _ => pure (o.getD spare)) q (.start, fun _ => none)) spare B k >>=
    fun f => accepting k.pk (some f)
theorem nma_forged (B) : World.rom.nma65 true (toForger.run B) = (lazy bothLaw (forged B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p =
      (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forged, Core.lazy_sample, Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Sign.Inner) → PMF (Both z)) (p p' : Key.Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (Rejection.gridGaussian caps.bits) >>= fun r => _) _ (fun z => ?_)
    (congrArg (Prog.draw _) (funext fun r => ?_)) fun z => ?_).trans rfl
  · cases z <;> rfl
  · refine congrArg (· >>= _) ((serve_early (LastMessage.toForger caps engine.toEngine) _ _ _ (fun (d : Near) s => (shift d s.1, s.2))
      (ora := early Sign.outer) (fun x hx => ?_) (early_rest _) _).trans ?_)
    · rcases x with z | _ | _ <;> try cases hx
      exact (mm ..).trans (congrArg (_ <$> ·) (reading_none Sign.outer z))
    · refine congrArg (phases _ · spare _) (funext fun d => funext fun q => ?_)
      exact (congrArg (· >>= _) (serve_hosting ..)).trans (bm ..)
  · cases z <;> rfl
theorem upto_leaves {Q α D : Type} {R : Q → Type} {a : (x : Q) → R x} {Φ Ψ : D → Prog Q R α → ℝ≥0∞} {P : α → Prop}
    (h : ∀ d q, Leaves P q → Φ d q ≤ Ψ d q) {p} (l : Leaves P p) : upto a Φ p ≤ upto a Ψ p := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact Hyb.avg_mono _ fun b => ih b (l b)
  | ask y f ih => rcases y with x | d; exacts [ih _ (l _), h _ _ (leaves_erase (l ()))]
theorem paired_le (B) (few : ∀ i, Leaves Hinted (B i)) : (paired false).chance B ≤ World.rom.nma65 true (toForger.run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired_eq, nma_forged, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  refine (fixed_staged ..).trans_le ((upto_leaves (fun d q l => ?_) (few _)).trans
    (le_phases g (fixed_early fun z => (yields_outer g z).fixed) ..))
  refine ((fixed_hosted caps _ _ (twin caps engine.toEngine false) (fun o s => spared engine.toEngine s.1 o s.2) _ _ _).trans_le
    (spared_le caps _ g (shift d k) q l)).trans_eq (congrArg (fixed g · true) (Eq.symm ?_))
  exact Law.bind_assoc ..

/-! ## Reading the true hash in place of fresh values costs one redraw -/
section
open Graupel.Proof.Sign.SetAt hiding boxed kept after left listed room serve_eq proj calls_opens serve_spends worth
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
variable (C : Caps) (E : Engine)
abbrev shifts {σ : Type} (d : Near) (s : Sign.Plain × σ) : Sign.Plain × σ := (shift d s.1, s.2)
def boxed := late (toBox C E) Sign.Call.isOra any false fun (d : Near) s => pure (true, shifts d s)
def pairedAt (new : Bool) : Game Sign.Given (Named InReply Near) Sign.Output := lateOn Inner.dist
  ((fun k => (k.given, k, Tries.start, fun _ => none, fun _ => none)) <$> sample (keys C)) (Sign.hosting C (twin C E new) (·.pk))
  (fun o s => spared E s.1 o s.2) Sign.Call.isOra any shifts
theorem box_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((boxed C E).run B) = (pairedAt C E new).chance B := by
  rw [Core.Anew.game_eq, boxed, box_late (toBox C E) shifts, pairedAt, ← lateOn_via (ν := Inner.dist)
    (ν' := laws Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (SetAt.place z))
    fun p => tools.tables.1 _ _ _ _ SetAt.Both.Ans _ _ SetAt.place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toBox C E).host (Hop.under Inner.Ans (SetAt.box C new)) x s) =
      (SetAt.down C g new s.2 ((boxing C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((Sign.hosting C (twin C E new) (·.pk) x s).via fun z => back z <$> call (SetAt.place z)) =
      (fixed (merged g) ((twin C E new s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : SetAt.Table) (o) (s : (toBox C E).σ × ℕ × Cover) :
      fixed g (((toBox C E).last o s.1).serve (Hop.under Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (tested (Sign.read SetAt.asking s.1.2.2) s.1.1.pk s.1.2.1.mus (s.1.2.2 · = none) o)).map
          fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := SetAt.Both) (V := SetAt.Both.Ans) (proj E) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) (fun _ _ => rfl) fun _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E g new good.2 x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_tested (yields_read' C g new _ t.2.2) _ _ _ _))).trans ?_)
    rw [fixed_route, spared, ((yields_tested (yields_vis _ _) _ _ _ _).map _).fixed, PMF.pure_map]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem near (B) (v : Gains) (bounds : v.Bounds ora B) : Common.Near ((pairedAt C E true).chance B) ((pairedAt C E false).chance B)
    (v.freshX 1 (Sign.own C) C.tries eCell) (v.freshE 1 (Sign.own C) C.tries eCell) := by
  have own : (boxed C E).Own ora SetAt.asks B (Sign.own C) := by
    refine own_late (L := toBox C E) (move := fun d s => pure (true, shifts d s)) (fun s => SetAt.left C E s.2.1) (fun _ k _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (serve_spends C E x s.2 n hx h)) (fun _ _ _ l => l)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold SetAt.left; omega))) B
    show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  have pass := Pass.bounds_layer (L := boxed C E) (none, (keys C).support_nonempty.some, .start, fun _ => none)
    (profile_late (LastMessage.End.profile C E)) own bounds
  have := tools.redraws Bytes Pair Out ((boxed C E).run B) (v.under (max · 1) (Sign.own C)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [box_eq C E true, box_eq C E (!true)] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
theorem paired_at (new B) : (paired new).chance B = (pairedAt caps engine.toEngine new).chance B := late_on
end
end End
theorem ending : Ending := fun B v _ b few => by
  have n := End.near caps engine.toEngine B v b
  rw [← End.paired_at, ← End.paired_at] at n
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le B few) _) le_rfl n)
  have c := End.plain_le B
  have d := Phase.looped_le B v b
  have e := mul_le_mul_of_nonneg_left a End.unseen_nonneg
  linarith
end Graupel.Tamper.Release
