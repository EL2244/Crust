import Graupel.Adaptive.Quantum.Proof.StrongAfter.SmudgeStages
/-! # After influenced keys: from the game on sums with picked points to the ideal signer with its record -/
noncomputable section
namespace Graupel.Falls.Sums.Turned
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Adaptive.After (Source blank)
open Graupel.Falls.Sums.Marked (calls_ret fits_serve val_gives)
open Graupel.Falls.Sums.Offset (Bad val_raise val_lower leaves_via)
open Graupel.Proof.Up (hashOf fixed_still)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Tamper (Change)
open Graupel.Tamper.Strong (okBelow)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
variable (S : Source) (g : (z : Top) → z.Ans engine) (E : Evaluator) (n : ℕ) (κ : Up.Keys engine) (P : Output → Prop)
  (B : Public engine → Prog _ (After.Staged Call.Reply Change S.Choice) Output)

/-- The run over the box, for the first keys κ. -/
def middle : Prog Ask Ask.Reply Bool := (mid S g E n κ P).run B ()
theorem middle_calls {o k} (h : (Offset.middle S g E n true κ B).Calls o k) : (middle S g E n κ P B).Calls o k := by
  have side {γ δ : Type} (f : γ → δ) (p : Over γ) : (aside Place.law (p >>= fun a => pure (f a))).Calls o k ↔
      (p.serve (keeps Place.law) fun _ => none).Calls o k :=
    (calls_ret ..).trans ((congrArg (Prog.Calls o · k) (Law.serve_bind p (fun a => pure (f a)) _)).to_iff.trans
      (calls_ret (fun r : γ × _ => (f r.1, r.2)) ..))
  let L := mid S g E n κ P; let L' := Offset.mid S g E n true κ
  let π : L.σ → L'.σ := Sum.map id fun s => (s.1, s.2.1)
  have e := Out.serve_onto (H := L.host) (h := L'.host) π (fun x s => by
    rcases x with (x | d) | c <;> rcases s with ⟨_ | _, t⟩ | ⟨b, t⟩ <;>
      first | rfl | exact Functor.map_map .. | exact (Functor.map_map ..).trans (Functor.map_map ..))
    (B (blank κ.table.toPublic)) (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
  let out (r : Output × L.σ) : Bool := match r.2 with
    | .inr (true, s) => decide (P r.1) && Marked.verdict g s.1.1.1.table.pk r.1 s.2 | _ => false
  let out' (r : Output × L'.σ) : Bool := match r.2 with
    | .inr (true, s) => Sign.forgesOf (hashOf g) s.1.1.table.pk r.1 s.2.2.freed | _ => false
  have last : (fun r : Output × L.σ => L.last r.1 r.2) = fun r => pure (out r) := by
    funext ⟨a, s⟩; rcases s with _ | ⟨_ | _, s⟩ <;> rfl
  have last' : (fun r : Output × L'.σ => L'.last r.1 r.2) = fun r => pure (out' r) := by
    funext ⟨a, s⟩; rcases s with _ | ⟨_ | _, s⟩ <;> rfl
  have h' : (aside Place.law ((B (blank κ.table.toPublic)).serve L'.host (π (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))) >>=
    fun r => L'.last r.1 r.2)).Calls o k := h
  rw [last'] at h'
  replace h' := (side out' _).1 h'
  erw [← e] at h'
  show (aside Place.law ((B (blank κ.table.toPublic)).serve L.host (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) >>=
    fun r => L.last r.1 r.2)).Calls o k
  rw [last]
  exact (side ..).2 ((side (fun r : Output × L.σ => (r.1, π r.2)) _).1 ((calls_ret ..).2 h'))
/-- Each oracle call gets the value of the table. -/
theorem mid_true (x s) : Leaves (fun r => okBelow (okBelow (Strong.trueSum (hashOf g) κ.table.rho (g (.inr (.a κ.table.rho))))) x r.1)
    ((mid S g E n κ P).host x s) := by
  rcases x with (x | d) | c
  rotate_left
  · exact Leaves.of_forall (fun _ => trivial) _
  · exact Leaves.of_forall (fun _ => trivial) _
  cases x
  case ora z => rcases s with s | s <;> exact Sign.Low.true_of g _ _
  all_goals exact Leaves.of_forall (fun _ => trivial) _
variable {S E n κ}
theorem known_run (n1 : 1 ≤ n) (n2 : n ≤ 128) (good : ¬ Bad S E n κ) (pk : κ.k.pk = κ.table.pk)
    (table : Up.Sums.tableOf g κ.table.toPublic = κ.table) (sound : After.Strong.Sound S B) :
    val (simBox E n (ringElement κ.x')) (fun b _ => indB b) (middle S g E n κ (fun _ => True) B) .start ≤
      val (staying g S).host (staying g S).fin ((After.toSign S E n).run B (blank κ.table.toPublic)) (.inl (false, κ)) := by
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk table.symm
  refine (val_aside ..).trans_le (le_trans ?_ ((sim_le g (fun c y hy d a => by_contra fun u => good ⟨c, y, hy, d, a, u⟩) n1 n2 pk
    (B (blank κ.table.toPublic))).trans_eq ?_))
  · let L := mid S g E n κ fun _ => True
    show Offset.tail _ (fun b _ => indB b) L.host L.last (B (blank κ.table.toPublic)) (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) _ ≤ _
    refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
    refine (val_gives (mid_true S g E n κ fun _ => True) (key ▸ sound _ _ (blank κ.table.toPublic)) _ _ _).trans (avg_le_avg ?_)
    rintro ⟨⟨o, s⟩, u⟩ -
    beta_reduce
    split_ifs with ok
    swap; · exact zero_le
    rcases s with _ | ⟨_ | _, s⟩
    · exact le_rfl
    · exact le_rfl
    · refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
      rw [decide_true, decide_eq_true ok]
  have e := congrArg (fun t => IdealKeygen.fill 0 (Table.above t)) table
  rw [← e]
  have ora (z k) : val (withCoins (staying g S).host) (fun a t => (staying g S).fin a t.2) (.ask (.inl (.inl (.inl (.ora z)))) k)
      (fun _ => none, .inl (false, κ)) = val (withCoins (staying g S).host) (fun a t => (staying g S).fin a t.2) (k (g z))
      (fun _ => none, .inl (false, κ)) :=
    (val_ask ..).trans ((congrArg (avg · _) (staying_ora g z _ _)).trans (avg_pure ..))
  exact Eq.symm ((val_aside ..).trans ((ora ..).trans ((ora ..).trans (ora ..))))
theorem at_table (n1 : 1 ≤ n) (n2 : n ≤ 128) (sound : After.Strong.Sound S B) {c d : ℝ≥0∞}
    (line : ∀ x ≤ 1, (.ofReal 1.04 * x) ^ (4095 / 4096 : ℝ) ≤ c * x + d) :
    fixed g (aside Place.law ((After.Strong.sums S E n).play B)) true ≤
      c * fixed g ((After.Strong.sign S).play ((After.toSign S E n).run B)) true + fixed g (Offset.missed S E n) true + d := by
  have play : (After.Strong.sums S E n).play B = raise ((After.Strong.sums S E n).first () >>= fun y =>
      (B y.1).serve (After.Strong.sums S E n).host y.2 >>= fun r => (After.Strong.sums S E n).last r.1 r.2) := by
    simp only [Game.play, Hop.play, raise_bind, raise_serve]
  rw [← Hops.Tool.Hyb.avg_ind, fixed_still, ← Hops.Tool.Hyb.avg_ind (fixed g (Offset.missed S E n)), Offset.missed, play]
  refine ((val_aside ..).trans (val_raise ..)).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + _ + d) (Up.worth_on ..)))
  refine ((val_bind ..).trans ((val_map ..).trans ((val_map ..).trans ((val_map ..).trans ((val_lower ..).trans ((val_bind ..).trans
    (Up.val_via (reads_plain g) ..))))))).trans_le (le_of_le_of_eq (b := avg (fixed g (Two.Up.start engine)) fun κ =>
      c * val (staying g S).host (staying g S).fin ((After.toSign S E n).run B (blank κ.table.toPublic)) (.inl (false, κ)) +
      indB (decide (Bad S E n κ)) + d) (avg_le_avg fun κ hκ => ?_) ?_)
  · obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
    by_cases bad : Bad S E n κ
    · exact (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _).trans (le_add_right (le_add_left (by simp [bad, indB])))
    refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun a _ => ?_) ((veiled E n (ringElement κ.x') _
      (middle S g E n κ (fun _ => True) B) indB n1 (middle_calls S g E n κ _ B (Offset.middle_falls g true κ B))
      (fun k => middle_calls S g E n κ _ B (Offset.middle_sums g true κ B k)) indB_le).trans
      ((line _ (mean_le_one _ fun r => indB_le _)).trans
        (add_le_add_left (le_add_right (mul_le_mul_right (known_run g B n1 n2 bad pk table sound) _)) _))))
    exact (val_pure ..).trans_le ((real_le g (fun c y hy d a => by_contra fun u => bad ⟨c, y, hy, d, a, u⟩) n1 n2 pk _ _).trans_eq
      (Eq.symm (val_aside _ _ (fun b _ => indB b) _)))
  · simp only [Common.avg_eq_mean, mean_add, mean_const, mean_mul]
    refine congrArg₂ (c * · + · + d) ?_ ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)).symm
    exact Eq.symm ((congrArg (avg · _) (staying_first g)).trans (mean_map ..))
end Graupel.Falls.Sums.Turned
namespace Graupel.Adaptive.After.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Sums Graupel.Proof
set_option exponentiation.threshold 1300 in
theorem smudged : Smudged := fun S E n ε B n1 n2 e0 ok sound => by
  have := @Up.Sums.top_countable engine
  set R := (sign S).chance ((After.toSign S E n).run B)
  have R0 : 0 ≤ R := ENNReal.toReal_nonneg
  have key (Y : ℝ) (Y0 : 0 < Y) : (sums S E n).chance B ≤ ε +
      (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * (1.04 * R) + (1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ)) := by
    have h := lazy_le (Sign.Top.dist engine) _ _ _ (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * 1.04))
      (.ofReal ((1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ))) fun g => Turned.at_table (E := E) g B n1 n2 sound fun x x1 => by
        lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top x1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc _ 1.04]
        exact ENNReal.ofReal_le_ofReal (tangent (by norm_num) (by norm_num) Y0 (by positivity))
    replace h := (congrArg (· true) (Out.lazy_side (Sign.Top.dist engine) Place.law ((sums S E n).play B))).symm.trans_le h
    rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ((add_le_add_left (add_le_add_right (Offset.missed_le ok) _) _).trans_eq ?_))
    have e : lazy (Sign.Top.dist engine) ((sign S).play ((After.toSign S E n).run B)) (fun _ => none) true = .ofReal R :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (congrArg _ (chance_eq (sign S) _).symm)
    rw [e, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rcases R0.eq_or_lt with z | z
  · rw [← z, mul_zero, Real.zero_rpow (by norm_num), add_zero]
    refine le_of_forall_pos_le_add fun δ δ0 => (key (δ ^ (4096 / 4095 : ℝ)) (by positivity)).trans ?_
    rw [← z, ← Real.rpow_mul δ0.le (4096 / 4095) (4095 / 4096)]
    norm_num; linarith
  · refine (key (1.04 * R) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub_one (by positivity)]; field_simp; ring
end Graupel.Adaptive.After.Strong
