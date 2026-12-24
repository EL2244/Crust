import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NamingHidden
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NamingPlant
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NamingEarly
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NamingLate
/-! # Names: run keys of honest pairs and seeds are hidden until their release -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Common.Hop.Key (avg_comm avg_mono ind_le)
variable {G : Setup} {M : ℕ} {α : Type}

set_option exponentiation.threshold 600
theorem veiled_keeps (b : Bool) (x : Ser G) (s : Kept G M) : (veiled b x s).All fun r => r.2.1 = s.1 := by
  have one (n) (r : Rest G) (o : Option (Handle G M)) : (rd n r s o).All fun r => r.2.1 = s.1 := by cases o <;> exact fun _ => rfl
  rcases x with (c | x | ⟨rid, p⟩ | ⟨rid, p⟩ | ⟨x, c⟩ | ⟨x, c⟩ | ⟨x, y, c⟩ | ⟨x, salt, c⟩ | _ | _) | ⟨rid, a, c⟩ | x | z | z
  · exact fun _ => rfl
  · cases x with
    | streams n a => exact one n (.streams a) _
    | bindKey n rid p => exact one n (.bindKey rid p) _
    | bindSeed n u i c => exact one n (.bindSeed u i c) _
    | dither n rid salt i c => exact one n (.dither rid salt i c) _
    | _ => exact fun _ => rfl
  · simp only [veiled]; split
    · cases num M (enter M s.2.rids rid) rid; exacts [rfl, fun _ => rfl]
    · rfl
  · simp only [veiled]; split
    · cases num M (enter M s.2.rids rid) rid; exacts [rfl, rfl]
    · rfl
  · simp only [veiled]; split
    · cases num M (enter M s.2.sown x) x; exacts [rfl, fun _ => rfl]
    · rfl
  · simp only [veiled]; cases num M s.2.sown x; exacts [rfl, rfl]
  · rfl
  · simp only [veiled]; cases num M s.2.sown x; exacts [rfl, fun _ => rfl]
  · rfl
  · rfl
  · simp only [veiled]; split
    · cases num M (enter M s.2.rids rid) rid; exacts [rfl, fun _ => rfl]
    · exact fun _ => rfl
  · rfl
  all_goals exact fun _ => rfl
theorem face_ask (b : Bool) {x : Ser G} (m : x.marked) (s : Kept G M) : face b (.ask x) s = veiled b x s := by
  have one (n) (r : Rest G) (o : Option (Handle G M)) : ((rd n r s o).map Prod.fst).map (·, s) = rd n r s o := by cases o <;> rfl
  rcases x with (c | x | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> try cases m
  · rfl
  · cases x with
    | streams n a => exact one n (.streams a) _
    | bindKey n rid p => exact one n (.bindKey rid p) _
    | bindSeed n u i c => exact one n (.bindSeed u i c) _
    | dither n rid salt i c => exact one n (.dither rid salt i c) _
    | _ => rfl
  · rfl
theorem face_send (b : Bool) {x : Ser G} (m : ¬ x.marked) (s : Kept G M) : face b (.send x) s = veiled b x s := by
  rcases x with (c | x | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> first | rfl | exact absurd rfl m
/-- The verdict, or two equal names. -/
def wide (a : Bool) (s : Kept G M) : Bool := a || decide (¬ Injective s.1)
theorem passed (b : Bool) (f : Names G M) (p : Prog (Ser G) Ser.Ans Bool) : ∀ u T,
    worth (wideLaw G M) (face b) (fun a s => indB (wide a s)) (p.via (pass Ser.marked)) (f, u) T =
      worth (wideLaw G M) (veiled b) (fun a _ => indB (a || decide (¬ Injective f))) p (f, u) T := by
  induction p with
  | ret a => exact fun u T => (worth_ret _ _ _ a (f, u) T).trans (worth_ret _ (veiled b) (fun a _ => indB (a || decide (¬ Injective f))) a (f, u) T).symm
  | draw q k ih => exact fun u T => (worth_draw ..).trans ((congrArg _ (funext fun c => ih c u T)).trans (worth_draw ..).symm)
  | ask x k ih =>
    intro u T
    have e : worth (wideLaw G M) (face b) (fun a s => indB (wide a s)) ((Prog.ask x k).via (pass Ser.marked)) (f, u) T =
        (veiled b x (f, u)).val (wideLaw G M) T fun r T =>
          worth (wideLaw G M) (face b) (fun a s => indB (wide a s)) ((k r.1).via (pass Ser.marked)) r.2 T := by
      show worth _ _ _ ((pass Ser.marked x).bind _) _ _ = _
      by_cases m : x.marked
      · rw [pass, if_pos m, ← face_ask b m]; exact worth_ask ..
      · rw [pass, if_neg m, ← face_send b m]; exact worth_ask ..
    rw [e, worth_ask]
    have same (r : x.Ans × Kept G M) (T) (w : r.2.1 = f) : worth (wideLaw G M) (face b) (fun a s => indB (wide a s)) ((k r.1).via (pass Ser.marked)) r.2 T =
        worth (wideLaw G M) (veiled b) (fun a _ => indB (a || decide (¬ Injective f))) (k r.1) r.2 T := by
      obtain ⟨y, g, u'⟩ := r; cases w; exact ih y u' T
    exact le_antisymm (Op.val_le _ _ (veiled_keeps b x (f, u)) fun r T w => (same r T w).le)
      (Op.val_le _ _ (veiled_keeps b x (f, u)) fun r T w => (same r T w).ge)
theorem worth_le_one {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Op V (R x × σ))
    (φ : α → σ → Bool) (p : Prog Q R α) (s T) : worth μ h (fun a s => indB (φ a s)) p s T ≤ 1 := Key.lv_le_one _ fun _ _ => ind_le _
theorem finite {β : Type} (p : PMF β) {F : β → ℝ≥0∞} (h : ∀ b, F b ≤ 1) : avg p F ≠ ⊤ :=
  (((avg_mono _ h).trans_eq (Key.avg_const ..)).trans_lt ENNReal.one_lt_top).ne
theorem clash {ι : Type} [Fintype ι] [i : Fintype (ι → Dig)] : avg (unif (ι → Dig)) (fun f => indB (decide (¬ Injective f))) ≤
    .ofReal (Fintype.card ι ^ 2 / (2 * Fintype.card Dig)) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  convert Key.clash (H := ι) (N := Dig)
theorem near_names (B : Caller (Ser.Ans (G := G))) (v : Gains) (h : v.Bounds Ser.marked B) (P : Plain B M) :
    Near ((serGame G false).chance B) ((serGame G true).chance B) (v.hideX 1 0 (Fintype.card (Handle G M) / Fintype.card Dig))
      (v.hideE 1 0 (Fintype.card (Handle G M) / Fintype.card Dig) + Fintype.card (Handle G M) ^ 2 / (2 * Fintype.card Dig)) := by
  have near := resists Ser.marked B v h (μ := Fintype.card (Handle G M) / Fintype.card Dig) (by positivity) _ _ (cloak G M) (fun a s => .ret (wide a s)) cloak_ok cloak_hidden
  rw [cloak_chance true _ wide, cloak_chance false _ wide] at near
  simp only [passed] at near
  rw [planted G M B false P, planted G M B true P]
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (finite _ fun _ => worth_le_one ..) (avg_mono _ fun f => ?_))).trans
    (near.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  · by_cases inj : Injective f
    · simp only [inj, not_true, decide_false, Bool.or_false]; exact earlyIs G M B f inj P.cells
    · simp only [inj, not_false_eq_true, decide_true, Bool.or_true]
      exact (worth_le_one ..).trans_eq (Key.avg_const ..).symm
  · rw [add_comm (v.hideE _ _ _), ← add_assoc]
    refine add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) le_rfl
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (finite _ (F := byNumber true B) fun _ => worth_le_one _ _ (fun a _ => a) ..)]
    refine le_trans ?_ (add_le_add le_rfl clash)
    rw [← Key.avg_add]
    refine avg_mono _ fun f => ?_
    by_cases inj : Injective f
    · simp only [inj, not_true, decide_false, Bool.or_false]; exact (lateIs G M B f inj P.cells).trans le_self_add
    · exact (worth_le_one ..).trans (by simp only [inj, not_false_eq_true, decide_true, indB, if_true]; exact le_add_self)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Naming
