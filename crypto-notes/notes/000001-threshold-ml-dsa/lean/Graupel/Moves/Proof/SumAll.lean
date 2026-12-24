import Graupel.Moves.Proof.NoiseVeil
import Graupel.Moves.Proof.SumStages
/-! # Across resharing under adaptive corruption: from the game on sums to one ideal signer -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (Staged blank)
open Graupel.Proof.Up (fixed_still)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_call costs_drawn costs_each costs_via)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (indB_le tangent)
open Graupel.Falls.Sums.Offset (Bad missed missed_le staying)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
variable {L : Line} {S : Source} {E : Evaluator}

/-! ## A program on the box, over the box for sums and over the box for shares -/
section
variable (key : RQ) (p : Prog (Joint L) Joint.Reply Bool)
theorem box_chance (x flood) (C : Caller (Box.Call.Reply (L := L))) : .ofReal ((Box.game x flood).chance C) =
    avg (unif _) fun a => val (shareHost x flood) (fun b _ => indB b) (C ()) ((none, .start, .start x a), fun _ => none) := by
  rw [ofReal_chance, Box.game, play_on, ← avg_true]
  refine (congrArg (avg · _) (lazy_eq_lawWith ..)).trans ((avg_map ..).trans ?_)
  refine (val_bind (drawn Deal.Cell.law) (fun b _ => indB b) ..).trans ((val_map ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => ?_))))
  exact (val_map (drawn Deal.Cell.law) (fun b _ => indB b) _ Prod.fst _).trans (mean_lawWith_serve _ _ _ _ _ fun r => indB r.1.1)
/-- The program with the dealer and the real values of resharing. -/
def veiling : Prog (Ask L) Ask.Reply Bool := sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a =>
  aside Deal.Cell.law (Prod.fst <$> p.serve (toVeil key) (none, .start, .start key a))
theorem val_veiling {σ : Type} (h : (x : Ask L) → σ → PMF (x.Reply × σ)) (u) : val h (fun b _ => indB b) (veiling key p) u =
    avg (unif _) fun a => val (veilHost key h) (fun b _ => indB b) p ((none, .start, .start key a), fun _ => none, u) :=
  (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun _ => (val_aside ..).trans
    ((val_map ..).trans (mean_lawWith_serve _ _ _ _ _ fun r => indB r.1.1)))))
theorem veiling_calls {k n} (c : p.Calls (Joint.is k) n) : (veiling key p).Calls (Ask.is k) n := by
  let o : Ask L ⊕ Deal.Cell L → Bool := Sum.elim (Ask.is k) fun _ => false
  have table {α} (q : Prog (Deal.Cell L) Deal.Cell.Ans α) : (q.via fun z => call (R := Two Ask.Reply Deal.Cell.Ans) (Sum.inr z)).Calls o 0 := by
    induction q with
    | ret a => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  refine .sample_bind fun a => (Prog.Calls.serve (o := o) (k := 1) (fun x T => ?_)
    (Prog.Calls.serve (o' := o) (k := 1) (fun x b => ?_) c _).map _).map.mono (by omega)
  · rcases x with x | z
    · exact (Prog.Calls.call _).map.mono (one_mul _).ge
    · simp only [keeps]; split
      exacts [trivial, (Prog.Calls.sample _ _).map]
  · rcases x with _ | _ | _ | _ <;> simp only [toVeil]
    · split; exacts [(Prog.Calls.call _).map.mono (one_mul _).ge, trivial]
    · split; exacts [(Prog.Calls.call _).map, trivial]
    exacts [table _, table _]
variable (E) in
/-- The program with the simulator of sums. -/
def boxing : Caller (Box.Call.Reply (L := L)) := fun _ => Prod.fst <$> p.serve (toBox E key) (fun _ => ∅, [], fun _ => none)
theorem boxing_chance (x flood) : .ofReal ((Box.game x flood).chance (boxing E key p)) = avg (unif _) fun a =>
    val (boxHost E key x flood) (fun b _ => indB b) p ((fun _ => ∅, [], fun _ => none), (none, .start, .start x a), fun _ => none) :=
  (box_chance ..).trans (congrArg _ (funext fun _ => (val_map ..).trans (mean_lawWith_serve _ _ _ _ _ fun r => indB r.1.1)))
theorem boxing_calls (c : p.Calls (Joint.wild key) 0) : (boxing E key p ()).Calls (fun y => decide ¬ y.Tame key) 0 := by
  refine (Prog.Calls.serve (k := 1) (fun x s => ?_) c _).map
  have free (y : Box.Call L) (h : y.Tame key) : (call (R := Box.Call.Reply) y).Calls (fun y => decide ¬ y.Tame key) 0 :=
    (Prog.Calls.call _).mono (by simp [h])
  rcases x with _ | _ | _ | _ <;> simp only [toBox]
  · refine (free (.gap ..) trivial).bind (b := 0) ?_
    rintro (_ | _)
    · trivial
    · simp only [Option.elim]; split; exacts [fun _ => trivial, trivial]
  · refine (free (.fall _) trivial).bind (b := 0) ?_
    rintro (_ | _); exacts [trivial, fun _ => trivial]
  · exact (free (.deal _) trivial).map
  · exact (Prog.Calls.call _).map.mono (one_mul _).ge
theorem joint_le (dealt : Box.Dealt) (blinded : Box.Blinded) (sized : Sized L) (c : ∀ k, p.Calls (Joint.is k) (2 ^ 60))
    (c' : p.Calls (Joint.wild key) 0) :
    (avg (unif _) fun a => val (veilHost key (realBox E)) (fun b _ => indB b) p ((none, .start, .start key a), fun _ => none, [], fun _ => none)) ≤
      (.ofReal 1.04 * (avg (unif _) fun a => val (flooded E key) (fun b _ => indB b) p
        ((fun _ => ∅, [], fun _ => none), (none, .start, .start 0 a), fun _ => none)) + .ofReal (1 / 2 ^ 250)) ^ (4095 / 4096 : ℝ) := by
  rw [← val_veiling, ← boxing_chance]
  refine (veiled E L _ _ indB (fun k => veiling_calls key p (c k)) indB_le).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
  refine (mul_le_mul_right ((val_veiling key p ..).trans_le ((avg_le_avg fun a _ => gap_le E key indB p none .start _ _ [] _
    (fun c => (sized c).1) (fun _ _ => nofun) nofun).trans_eq (boxing_chance ..).symm)) _).trans ?_
  have h := (dealt L key _ sized).trans (blinded L key _ (boxing_calls (E := E) key p c'))
  have R0 : 0 ≤ (Box.game 0 (some fun _ _ => Deal.flooding)).chance (boxing E key p) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1.03 : ℝ) * (1 / 2 ^ 260) ≤ 1 / 2 ^ 250 := by norm_num
  linarith
end

/-! ## The hop -/
variable (g : (z : Top) → z.Ans engine) (rel : Bool) (B : Public engine → Prog _ (Staged (Call.Reply (L := L)) Change S.Choice) Output)
theorem known_run {κ : Up.Keys engine} (sized : Sized L) (good : ¬ Bad S E 1 κ) (pk : κ.k.pk = κ.table.pk)
    (table : Up.Sums.tableOf g κ.table.toPublic = κ.table) :
    (avg (unif _) fun a => val (flooded E (ringElement κ.x')) (fun b _ => indB b) ((mid L S g E rel κ).run B ())
      ((fun _ => ∅, [], fun _ => none), (none, .start, .start 0 a), fun _ => none)) ≤
      val (staying S g rel).host (staying S g rel).fin ((toSign L E S).run B (blank κ.table.toPublic)) (.inl (false, κ)) := by
  refine (avg_le_avg fun a _ => (val_aside ..).trans_le (sim_le g rel (fun c y hy d a => by_contra fun u => good ⟨c, y, hy, d, a, u⟩)
    (fun c => (sized c).1) pk _ _)).trans_eq ?_
  have e := congrArg (fun t => fill 0 (Table.above t)) table
  rw [← e]
  have ora (z k) : val (split (L := L) (staying S g rel).host) (fun a t => (staying S g rel).fin a t.2.2) (.ask (.inl (.inl (.inl (.ora z)))) k)
      (fun _ => none, fun _ => none, .inl (false, κ)) = val (split (staying S g rel).host) (fun a t => (staying S g rel).fin a t.2.2) (k (g z))
      (fun _ => none, fun _ => none, .inl (false, κ)) :=
    (val_ask ..).trans ((congrArg (avg · _) (staying_ora g rel z ..)).trans (avg_pure ..))
  exact Eq.symm ((val_split ..).trans ((ora ..).trans ((ora ..).trans ((ora ..).trans (val_draw ..)))))
theorem at_table (dealt : Box.Dealt) (blinded : Box.Blinded) (sized : Sized L) {c d : ℝ≥0∞}
    (line : ∀ x ≤ 1, (.ofReal 1.04 * x + .ofReal (1 / 2 ^ 250)) ^ (4095 / 4096 : ℝ) ≤ c * x + d) :
    fixed g (aside (laws Place.law Deal.Cell.law) ((sums L E S rel).play B)) true ≤
      c * fixed g ((After.sign S rel).play ((toSign L E S).run B)) true + fixed g (missed S E 1) true + d := by
  have play : (sums L E S rel).play B = raise ((sums L E S rel).first () >>= fun y =>
      (B y.1).serve (sums L E S rel).host y.2 >>= fun r => (sums L E S rel).last r.1 r.2) := by
    simp only [Game.play, Hop.play, raise_bind, raise_serve]
  have up : Up.Reads g (ground (L := L) g) fun z => call (Sum.inr (Sum.inl z)) := fun _ _ => (lawWith_call ..).trans (PMF.pure_map ..)
  rw [← Hops.Tool.Hyb.avg_ind, fixed_still, ← Hops.Tool.Hyb.avg_ind (fixed g (missed S E 1)), missed, play]
  refine ((val_split ..).trans (val_raise ..)).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + _ + d) (Up.worth_on ..)))
  refine ((val_bind ..).trans ((val_map ..).trans ((val_bind ..).trans (Up.val_via up ..)))).trans_le
    (le_of_le_of_eq (b := avg (fixed g (Two.Up.start engine)) fun κ =>
      c * val (staying S g rel).host (staying S g rel).fin ((toSign L E S).run B (blank κ.table.toPublic)) (.inl (false, κ)) +
      indB (decide (Bad S E 1 κ)) + d) (avg_le_avg fun κ hκ => ?_) ?_)
  · obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
    by_cases bad : Bad S E 1 κ
    · exact (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _).trans (le_add_right (le_add_left (by simp [bad, indB])))
    refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun a _ => ?_) ((joint_le (E := E) (ringElement κ.x') _
      dealt blinded sized (middle_sums g E rel κ B) (middle_tame g E rel κ B)).trans
      ((line _ (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _)).trans
        (add_le_add_left (le_add_right (mul_le_mul_right (known_run g rel B sized bad pk table) _)) _))))
    exact (val_pure ..).trans_le ((real_le g rel (fun c y hy d a => by_contra fun u => bad ⟨c, y, hy, d, a, u⟩) (fun c => (sized c).1)
      pk _ _).trans_eq (Eq.symm (val_aside _ _ _ (fun b _ => indB b) _)))
  · simp only [Common.avg_eq_mean, mean_add, mean_const, mean_mul]
    refine congrArg₂ (c * · + · + d) ?_ ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)).symm
    have first : (staying S g rel).first = (fixed g (Two.Up.start engine)).map fun κ => (blank κ.table.toPublic, .inl (false, κ)) :=
      (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans
        (Functor.map_map ..)))).trans (fixed_map ..)
    exact Eq.symm ((congrArg (avg · _) first).trans (mean_map ..))
theorem smudged_of (dealt : Box.Dealt) (blinded : Box.Blinded) : Smudged := fun S E L ε rel B sized e0 ok => by
  have := @Up.Sums.top_countable engine
  set R := (After.sign S rel).chance ((toSign L E S).run B)
  have R0 : 0 ≤ R := ENNReal.toReal_nonneg
  generalize hY : 1.04 * R + 1 / 2 ^ 250 = Y
  have Y0 : 0 < Y := by rw [← hY]; positivity
  have h := lazy_le (Sign.Top.dist engine) _ _ _ (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * 1.04))
    (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * (1 / 2 ^ 250) + (1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ))) fun g =>
      at_table (E := E) g rel B dealt blinded sized fun x x1 => by
        lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top x1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((tangent (by norm_num) (by norm_num) Y0 (by positivity)).trans_eq (by ring))
  replace h := (congrArg (· true) (Out.lazy_side (Sign.Top.dist engine) (laws Place.law Deal.Cell.law) ((sums L E S rel).play B))).symm.trans_le h
  rw [chance_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ((add_le_add_left (add_le_add_right (missed_le ok) _) _).trans_eq ?_))
  have e' : lazy (Sign.Top.dist engine) ((After.sign S rel).play ((toSign L E S).run B)) (fun _ => none) true = .ofReal R :=
    (ofReal_chance (After.sign S rel) _).symm
  rw [e', ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have e : Y ^ (4095 / 4096 - 1 : ℝ) * (1.04 * R + 1 / 2 ^ 250) = Y ^ (4095 / 4096 : ℝ) := by
    rw [hY, Real.rpow_sub_one Y0.ne']; field_simp
  congr 1; linear_combination 4095 / 4096 * e

theorem paid : Paid := fun S E L d s m => by
  have table {α} (q : Prog (Deal.Cell L) Deal.Cell.Ans α) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) (q.via cell) 0 := by
    induction q with
    | ret a => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  have step (x : Call L) (T t h) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) ((calling E T).serve E T x (t, h))
      (Call.rate d s (35 * d + m) x) := by
    have up (z) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) ((calling (L := L) E T).up z) d := costs_call _ le_rfl
    have one (x) (o : Signer.Call.rate d s m x ≤ m) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) (below (L := L) x) m := costs_call _ o
    rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z | y <;> simp only [Code.serve, Call.rate]
    · exact costs_map (up ..)
    · split_ifs
      swap; · trivial
      refine costs_le (costs_map (one _ le_rfl)) (fun _ => costs_add (up ..) fun _ => costs_map (costs_each fun _ =>
        costs_add (up ..) fun _ => up ..)) ?_
      have := nb.2; nlinarith
    · repeat' split
      any_goals trivial
      refine costs_le (n := m) (costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl))
        (fun _ => costs_add (costs_add (up ..) fun _ => costs_add (up ..) (m := 0) fun _ => trivial) fun _ => costs_add (m := 0)
          (costs_add (costs_each fun _ => up ..) fun _ => costs_map (costs_each fun _ => costs_map (up ..))) fun _ => trivial) (by omega)
    · repeat' split
      any_goals trivial
      exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
    · repeat' split
      any_goals trivial
      exact costs_then (costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl)) (by omega)
    · repeat' split
      any_goals trivial
      exact costs_le (costs_each fun _ => up ..) (fun _ => costs_map (costs_drawn fun _ => costs_add (m := 0) (one _ le_rfl) fun _ =>
        costs_drawn fun _ => costs_drawn fun _ => trivial)) (by omega)
    · split_ifs
      swap; · trivial
      refine costs_map (costs_drawn fun _ => costs_then (n := 0) ?_ zero_le)
      rw [Deal.fall_via]; exact table _
    · split_ifs
      swap; · trivial
      refine costs_map (Whole.costs_elim ?_ fun _ => trivial)
      obtain ⟨c, j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> cases h.string _ <;>
        first | exact costs_call _ zero_le | exact costs_map (costs_call _ le_rfl)
    · exact costs_map (costs_map ((Deal.serve_via T cell (some fun _ => Deal.flooding) y _).symm ▸ table _))
  unfold toSign
  refine After.pays_through (Nat.le_add_left ..) (fun i => ?_) (fun x s => ?_) fun x s => ?_
  · exact costs_le (n := d) (costs_call _ le_rfl) (fun _ => costs_add (n := d) (costs_call _ le_rfl) fun _ =>
      costs_add (n := d) (m := 0) (costs_call _ le_rfl) fun _ => costs_drawn fun _ => trivial) (by omega)
  · exact costs_map (step x _ _ _)
  · exact Whole.costs_ite (fun _ => costs_map (step x _ _ _)) trivial
end Graupel.Reshare.Moves.Sums
