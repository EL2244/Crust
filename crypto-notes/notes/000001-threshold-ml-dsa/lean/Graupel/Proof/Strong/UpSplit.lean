import Graupel.Proof.BindSlot
import Graupel.Proof.Games.Ring.Code
import Graupel.Proof.OneMore.UpSplit
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Strong.Plan
import Graupel.Proof.Top.OutMu
import Graupel.Proof.TwoRowsLimbs
open Common Common.Hop Graupel.OneMore Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text
/-! # Graupel: two signatures with one commitment hash solve MSIS or show a collision of the hash -/
noncomputable section
namespace Graupel.Marked.Up
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.Out.Mu Graupel.OneMore.Up
open Common (Tab avg avg_pure)
open Common (Game Gains Sends onSide)
open Common.Hop (play logger)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
open Common (via_self)
open Graupel.Proof.Text (serve_map map_then then_assoc)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

theorem either_le {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p q : Prog Z V Prop) :
    fixed g ((fun b : Prop => decide b) <$> (p >>= fun a => q >>= fun b => pure (a ∨ b))) true ≤
      fixed g ((fun b : Prop => decide b) <$> p) true + fixed g ((fun b : Prop => decide b) <$> q) true := by
  simp only [fixed_map, map_true, fixed_bind, Hyb.avg_bind', fixed_pure, avg_pure]
  rw [← avg_const (fixed g p) (avg (fixed g q) _), ← Hyb.avg_add]
  refine avg_le_avg fun a _ => ?_
  rw [← avg_const (fixed g q) (indB (decide a)), ← Hyb.avg_add]
  refine avg_le_avg fun b _ => ?_
  by_cases a <;> by_cases b <;> simp [indB, *]
/-- The real game, won by two signatures with one hash. -/
def twin (A : StrongAdversary F T N) : ℝ := (model F T N).adv (.random Oracle.dist) C (twice F T N) A
theorem strong_le (A : StrongAdversary F T N) : forgeStrong F T N C A ≤ fresh F T N C (first F T N A) + twin F T N C A := by
  rw [forgeStrong, fresh, twin, adv_eq, adv_eq, adv_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, fixed_game, fixed_game, fixed_game, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d _ => ?_
  refine le_of_le_of_eq ?_ (congrArg (· + _) (((congrArg (fun p => avg (fixed g p) _) (Text.serve_map ..)).trans
    (congrArg (avg · _) (fixed_map ..))).trans (avg_map ..)).symm)
  rw [← Hyb.avg_add]
  exact avg_le_avg fun r _ => either_le g _ _

/-! ## The game that reads the two points -/
def head48 (o : Out) : Fin 48 → Fin 256 := fun i => o (i.castLE (by decide))
theorem take_head48 (o : Out) : take 48 o = List.ofFn (head48 o) := List.ext_getElem
  (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, head48, List.getElem_take, List.getElem_ofFn]; rfl
def heads : (z : Oracle) → z.Ans → (Fin 48 → Fin 256) | .H _, v => head48 v | _, _ => 0
def begins : Prog Oracle Oracle.Ans (Given E × Conf F T N × Unit) := (fun y => (y.1, y.2, ())) <$> opening F T N C call
def reading (y : Forgery types × Sig) (_ : Conf F T N × Unit) : Prog Oracle Oracle.Ans Bool :=
  recompute ask y.1.origin.key y.1.msg y.1.sig >>= fun a => recompute ask y.1.origin.key y.1.msg y.2 >>= fun b =>
    ask (a.1 ++ w1Encode a.2.1) >>= fun _ => ask (b.1 ++ w1Encode b.2.1) >>= fun _ => pure true
def reader : Game (Given E) (Moves F T N) (Forgery types × Sig) :=
  .on Oracle.dist (begins F T N C) (hosting F T N call (direct F)) (reading F T N)
/-- The two points differ, and their answers begin with the same 48 bytes. -/
def Clash (v : Bytes → Out) (y : Forgery types × Sig) : Prop :=
  let at' (s : Sig) := muOf v y.1.origin.key y.1.msg ++ w1Encode (highOf v y.1.origin.key s)
  at' y.1.sig ≠ at' y.2 ∧ take 48 (v (at' y.1.sig)) = take 48 (v (at' y.2))
theorem clash_le (g : (z : Oracle) → z.Ans) (y s) (lg : Hop.Seen Oracle.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart heads l)) :
    fixed g (pure (decide (Clash (fun x => g (.H x)) y))) true ≤
      fixed g ((fun r => @decide _ (inst r.2)) <$> (reading F T N y s).serve (logger isHO) lg) true := by
  by_cases h : Clash (fun x => g (.H x)) y
  swap; · rw [decide_eq_false h]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  have again (x) : NoDraw (recompute ask y.1.origin.key y.1.msg x) := fun _ _ _ => trivial
  have nd : NoDraw (reading F T N y s) := noDraw_bind (again _) fun _ => noDraw_bind (again _) fun _ _ _ => trivial
  have value (x) : Hop.eval g (recompute ask y.1.origin.key y.1.msg x) = (muOf (fun x => g (.H x)) y.1.origin.key y.1.msg,
    highOf (fun x => g (.H x)) y.1.origin.key x, sampleInBall (g (.H x.ct))) := rfl
  have one (x : Bytes) : asked g (ask x) = [.H x] := rfl
  rw [fixed_map, fixed_eval g (noDraw_serve (r := logger isHO) nd (fun _ _ => fun _ => trivial) lg), PMF.pure_map, eval_logger]
  refine (PMF.coe_le_one ..).trans (le_of_eq (Eq.symm ?_))
  refine (congrArg (PMF.pure · true) (@decide_eq_true _ (inst _) fun apart => h.1 ?_)).trans (PMF.pure_apply_self _)
  have mem (x : Bytes) (hx : Oracle.H x ∈ asked g (reading F T N y s)) : (⟨.H x, g (.H x)⟩ : (z : Oracle) × z.Ans) ∈
      ((asked g (reading F T N y s)).filter isHO).map (fun z => ⟨z, g z⟩) ++ lg :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, rfl⟩, rfl⟩)
  refine Oracle.H.inj (apart _ (mem _ ?_) _ (mem _ ?_) (List.ofFn_injective ((take_head48 _).symm.trans (h.2.trans (take_head48 _))))) <;>
    simp only [reading, asked_bind, value, one, List.mem_append, List.mem_singleton, true_or, or_true]
theorem play_last {Z I Q σ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) {l l' : α → σ → Prog Z V Bool} (A : I → Prog Q R α)
    (u : ∀ a s, fixed g (l a s) true ≤ fixed g (l' a s) true) : fixed g (play f h l A) true ≤ fixed g (play f h l' A) true := by
  rw [(fixes _ _ _ _ _ _ _ ν _ _ _ _).1 g, (fixes _ _ _ _ _ _ _ ν _ _ _ _).1 g]
  exact avg_le_avg fun y _ => avg_le_avg fun r _ => u r.1 r.2
theorem fixed_play (g) (l : α → Conf F T N × Unit → Prog Oracle Oracle.Ans Bool) (B : Threshold.Adversary (scheme F T N) α) :
    fixed g (play (begins F T N C) (hosting F T N call (direct F)) l B) true = avg (unif Key) fun ρ =>
      avg (fixed g (dealAt F T N ρ)) fun d => avg (fixed g ((B (begun F T N C d).1).serve (hosting F T N call (direct F))
        ((begun F T N C d).2, ()))) fun r => fixed g (l r.1 r.2) true := by
  have e : play (begins F T N C) (hosting F T N call (direct F)) l B = deal F T N >>= fun d =>
      (B (begun F T N C d).1).serve (hosting F T N call (direct F)) ((begun F T N C d).2, ()) >>= fun r => l r.1 r.2 := by
    simp only [play, begins, opening, via_self, map_then]; rfl
  rw [e, deal_at, then_assoc]
  refine (bind_true ..).trans (congrArg _ (funext fun ρ => ?_))
  refine (congrArg (· true) (fixed_bind g (dealAt F T N ρ) _)).trans ((bind_true ..).trans (congrArg _ (funext fun d => ?_)))
  exact (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)
theorem twin_le (A : StrongAdversary F T N) : twin F T N C A ≤ advMsis F T N C 2 (both F T N A) +
    ((reader F T N C).logged Move.isOracle isHO fun _ _ l => ¬ Hop.Apart heads l).chance A := by
  have e := logged_chance Oracle.dist (begins F T N C) (hosting F T N call (direct F)) (reading F T N) Move.isOracle isHO
    (fun _ _ l => ¬ Hop.Apart heads l) A
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) e.symm)
  rw [twin, adv_eq, msis_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero]
  refine le_trans ?_ (add_le_add_right (b := fixed g (play (begins F T N C) (hosting F T N call (direct F))
    (fun y _ => pure (decide (Clash (fun x => g (.H x)) y))) A) true) ?_ _)
  swap
  · refine (congrArg (fixed g · true) (play_logged (begins F T N C) (hosting F T N call (direct F))
      (fun y _ => pure (decide (Clash (fun x => g (.H x)) y))) Move.isOracle isHO A).symm).trans_le ?_
    exact play_last g Oracle.dist _ _ A fun a s => clash_le F T N g a s.1 s.2 fun _ => Classical.propDecidable _
  rw [fixed_game, fixed_play]
  refine le_trans ?_ (add_le_add_left (bind_true ..).ge _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  show _ ≤ fixed g (played F T N C (both F T N A) (dealAt F T N ρ) >>= fun r => solving F T N 2 r (g (.expandA ρ))) true + _
  rw [played, then_assoc, fixed_bind, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  unfold both
  erw [Text.serve_map, map_then, fixed_bind, bind_true, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨-, kept⟩ := Key.serve_keeps g (kept_step F T N d.1 g) (leaves_true _) _ ⟨rfl, fun _ _ _ _ _ m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e⟩ r hr
  have ora {δ : Type} (y) : Yields (fixed g : Prog _ _ δ → _) (ask y) (g (.H y)) := fun _ => rfl
  obtain ⟨⟨⟨o, m, x⟩, x'⟩, s⟩ := r
  let v (y : Bytes) : Out := g (.H y)
  let win : Prop := (Fine v o.key m x ∧ (model F T N).Protects s.1.log (strictAt 4) o) ∧ Fine v o.key m x' ∧ x'.ct = x.ct ∧ x' ≠ x
  have one : fixed g ((fun b : Prop => decide b) <$> twice F T N (⟨o, m, x⟩, x') s.1) = .pure (@decide win (propDecidable _)) :=
    ((((yields_accepts (δ := Bool) ora o.key m x).bind (f := fun a => pure (a ∧ (model F T N).Protects s.1.log (strictAt 4) o))
      (.pure _)).bind (f := fun a => accepts ask 55 o.key m x' >>= fun b => pure (a ∧ b ∧ x'.ct = x.ct ∧ x' ≠ x))
      ((yields_accepts ora o.key m x').bind (.pure win))).map fun b : Prop => decide b).fixed
  have two := ((yields_marked (δ := Bool) ora 2 s.1.log.pub.pk (o, m, [x, x'])).map fun y => decide (OneMore.Up.Solves (g (.expandA ρ)) (OneMore.Up.gap y))).fixed
  refine (congrArg (· true) one).trans_le (le_of_le_of_eq ?_ (congrArg (· true + _) two).symm)
  by_cases w : win
  swap; · rw [@decide_eq_false _ (propDecidable _) w]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  obtain ⟨⟨ok, prot⟩, ok', ct, ne⟩ := w
  have key : o.key = d.1.pk := kept.origin F T N prot
  refine (PMF.coe_le_one ..).trans ?_
  by_cases same : highOf v o.key x = highOf v o.key x'
  · refine le_add_right ((congrArg (PMF.pure · true) (decide_eq_true ?_)).trans (PMF.pure_apply_self _)).ge
    rw [show s.1.log.pub = d.1 from kept.1, ← dealt_matrix F T N g ρ d hd]
    rw [key] at ok ok' same
    refine (either (v := v) (pk := d.1.pk) (a := (o, m, [x, x'])) (by simp [ok, ok']) (by simp [ne.symm])).resolve_left fun e => ?_
    simp [boxed, OneMore.Up.marks, same, unpack] at e
  · refine le_add_left ((congrArg (PMF.pure · true) (decide_eq_true ⟨fun e => same ?_, ?_⟩)).trans (PMF.pure_apply_self _)).ge
    · exact Games.encodings.2.1 (List.append_cancel_left e)
    · exact ok.1.2.symm.trans (ct.symm.trans ok'.1.2)

/-! ## Counts -/
theorem calls_direct (p : Secrets) (x : Call E) (u : Unit) : Law.Calls isHO (direct F p x u) (isH x).toNat := by
  rcases x with z | _ | _
  · exact Law.calls_map.2 (calls_call _ (le_of_eq (by cases z <;> rfl)))
  all_goals exact calls_pure _
theorem lower_calls {β : Type} {p : Prog Oracle Oracle.Ans β} {n : ℕ} (u : Law.Calls isHO p n) :
    Law.Calls (onSide isHO) (lower p) n := (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem steps_reader : (reader F T N C).Steps Move.isOracle (onSide isHO) (fun _ => True) (2 ^ 14) := by
  refine Proof.Up.steps_of (fun _ => lower_calls (Law.calls_map.2 (Law.calls_map.2 ?_))) (fun x s hx => lower_calls ?_)
    fun y s => lower_calls ?_
  · rw [via_self]; exact Law.calls_mono (calls_deal F T N) (Nat.zero_le _)
  · obtain ⟨g, u⟩ := s
    rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
    · exact (hx rfl).elim
    · unfold hosting
      dsimp only
      split_ifs
      · refine Law.calls_map.2 ?_
        cases input (g.state i).secrets y
        · exact calls_pure _
        · exact Law.calls_mono (calls_serveBy (calls_direct F _) (calls_step _ _ _) _) (by decide)
      · exact calls_pure _
    · exact calls_pure _
    · exact y.elim
  · have again (x) : Law.Calls isHO (recompute ask y.1.origin.key y.1.msg x) 3 :=
      calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
        calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
    exact calls_le (again _) (fun _ => calls_add (again _) fun _ => calls_add (calls_one _) fun _ => calls_add (m := 0)
      (calls_one _) fun _ => calls_pure _) (by decide)
theorem profile_reader : (reader F T N C).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
theorem spread_reader : Spread (reader F T N C) isHO heads (1 / 2 ^ 384) := fun z z' y' h _ _ => by
  rcases z with y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases h
  have law : (unif Out).map head48 = unif (Fin 48 → Fin 256) :=
    (Text.map_first' (n := 48) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head48 ⁻¹' {heads z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
end Graupel.Marked.Up
namespace Graupel.Marked
open Common.Threshold Graupel.Proof.Hops.Tool Graupel.Marked.Up
theorem split : Split := fun _ F T N C A v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (reader F T N C) Move.isOracle (onSide Out.Mu.isHO) A M sends).1 _ _
    (steps_reader F T N C)
  have clash := (((tools.collides _ _ _ _ (reader F T N C) Move.isOracle Out.Mu.isHO A).2 v 1 (2 ^ 14 * (M + 2))
    (profile_reader F T N C) gains).1 (Fin 48 → Fin 256) heads (1 / 2 ^ 384) (by positivity) (spread_reader F T N C)).1 own
  have a := strong_le F T N C A
  have b := twin_le F T N C A
  exact a.trans ((add_le_add_right (b.trans (add_le_add_right clash _)) _).trans_eq (add_comm ..))
end Graupel.Marked
