import Graupel.Adaptive.Keygen.Proof.Plays.Plan
import Graupel.Adaptive.Keygen.Proof.Step
import Graupel.Keygen.Whole.Proof.Mirrors.Points
import Graupel.Keygen.Whole.Proof.Mirrors.Run
/-! # The layer that plays all parties but h: shared tools -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Message Lists honest lead)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Checks (primeQ)
open Graupel.Release (Entry)
variable {T N : ℕ} {h : Party} {C : Finset Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## The fields after a note and after a message -/
section
variable (T N C) (pad : Moulin.F) (s : Run) (i : Party) (O : Finset Party) (x : Reply) (ι : ℕ) (v : View)
@[simp] theorem note_draws : (s.note T N C i O x).draws = s.draws := by cases x <;> first | rfl | (unfold Run.note; split_ifs <;> rfl)
@[simp] theorem note_held : (s.note T N C i O x).held = s.held := by cases x <;> first | rfl | (unfold Run.note; split_ifs <;> rfl)
@[simp] theorem note_round : (s.note T N C i O x).round = s.round := by cases x <;> first | rfl | (unfold Run.note; split_ifs <;> rfl)
@[simp] theorem note_sent : (s.note T N C i O x).sent = s.sent := by cases x <;> first | rfl | (unfold Run.note; split_ifs <;> rfl)
@[simp] theorem note_vow : (s.note T N C i O x).vow = s.vow := by cases x <;> first | rfl | (unfold Run.note; split_ifs <;> rfl)
@[simp] theorem send_draws : (s.send T N C pad i ι v).2.draws = s.draws := rfl
@[simp] theorem send_given : (s.send T N C pad i ι v).2.given = s.given := rfl
@[simp] theorem send_keys : (s.send T N C pad i ι v).2.keys = s.keys := rfl
@[simp] theorem send_held : (s.send T N C pad i ι v).2.held = s.held := rfl
@[simp] theorem send_round : (s.send T N C pad i ι v).2.round = update s.round i ι := rfl
@[simp] theorem send_sent : (s.send T N C pad i ι v).2.sent = update s.sent i (update (s.sent i) ι (some v)) := rfl
@[simp] theorem send_extra : (s.send T N C pad i ι v).2.extra = s.extra := rfl
@[simp] theorem send_own : (s.send T N C pad i ι v).2.own = s.own := rfl
@[simp] theorem send_handle : (s.send T N C pad i ι v).2.handle = s.handle := rfl
theorem send_vow : (s.send T N C pad i ι v).2.vow = if ι = 30 then update s.vow i (v.check (s.held i) + pad) else s.vow := rfl
theorem send_view : (s.send T N C pad i ι v).2.view i = v := by simp [Run.view]
theorem send_view_other {j : Party} (e : j ≠ i) : (s.send T N C pad i ι v).2.view j = s.view j := by simp [Run.view, update_of_ne e]
end
section
variable {t} {v v' : View} {ι : ℕ} {x : Reply} (e : Takes t v ι x v') (s : Run) (i : Party) (O : Finset Party)
include e
theorem note_given (l : ι ≠ 23) : (s.note T N C i O x).given = s.given := by
  cases e <;> first | rfl | omega | (unfold Run.note; split_ifs <;> rfl)
theorem note_extra (l : ι ≠ 24) : (s.note T N C i O x).extra = s.extra := by
  cases e <;> first | rfl | omega | (unfold Run.note; split_ifs <;> rfl)
theorem note_own (l : ι ≠ 30) : (s.note T N C i O x).own = s.own := by
  cases e <;> first | rfl | omega | (unfold Run.note; split_ifs <;> rfl)
theorem note_handle (l : ι ≠ 31) : (s.note T N C i O x).handle = s.handle ∧ (s.note T N C i O x).keys = s.keys := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | omega
theorem note_given_other {j : Party} (l : j ≠ i) : (s.note T N C i O x).given j = s.given j := by
  cases e <;> first | rfl | exact update_of_ne l .. | (unfold Run.note; split_ifs <;> rfl)
theorem note_own_other {j : Party} (l : j ≠ i) : (s.note T N C i O x).own j = s.own j := by
  cases e <;> first | rfl | exact update_of_ne l .. | (unfold Run.note; split_ifs <;> rfl)
end

/-! ## One step of Game -/
variable (T N C loads) in
/-- The result of a step, once the reply has moved the view to v'. -/
def after (pad : Moulin.F) (s : Run) (i : Party) (x : Reply) (O : Finset Party) (v' : View) : Option (Message ⊕ Secrets) × Run :=
  if ¬ s.Passes T N C loads i O (s.view i) v' (s.round i) then (none, { s with round := update s.round i 0 }) else
  if s.round i = 31 then (some (.inr ((s.note T N C i O x).secrets T N i v')),
    { s.note T N C i O x with round := update (s.note T N C i O x).round i 32 }) else
  (some (.inl ((s.note T N C i O x).send T N C pad i (s.round i + 1) v').1), ((s.note T N C i O x).send T N C pad i (s.round i + 1) v').2)
theorem step_none {s : Run} {i : Party} {x : Reply} (O) {pad} (e : (s.view i).take (s.round i) x = none) :
    s.step T N C loads i x O pad = pure (none, s) := by unfold Run.step; dsimp only; rw [e]; rfl
theorem step_some {s : Run} {i : Party} {x : Reply} (O) {pad p} (e : (s.view i).take (s.round i) x = some p) :
    s.step T N C loads i x O pad = after T N C loads pad s i x O <$> onViews p := by unfold Run.step; dsimp only; rw [e]; rfl
/-- The state of signing after a step with the result o. -/
def stores (g : Config (scheme F T N)) (i : Party) (o : Option (Message ⊕ Secrets)) : Config (scheme F T N) :=
  (o.bind Sum.getRight?).elim g fun p => ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩
theorem answer_reply (i x O pad) (ω : Party → D.Ω) (s g l) : (host T N loads D F c).answer (.reply i x O pad) (ω, s, g, l) =
    if i ∉ honest N (fallen T N F g) then pure (none, ω, s, g, l) else
      (fun y => (y.1.bind Sum.getLeft?, ω, y.2, stores g i y.1, l)) <$> s.step T N (fallen T N F g) loads i x O pad := rfl

/-! ## The calls of the layer under the game with one party -/
section
variable (K : Party × Party → Key) (z : Solo) (g : Config (scheme F T N)) (l : List Entry)
theorem serve_ask (x : Solo.Call T N F) : (ask T N F x).serve (alone T N h F c) (K, z, g, l) =
    (fun r => (r.1, K, r.2)) <$> Solo.answer T N h F K x (z, g, l) := serve_call ..
theorem serve_list (i) : (ask T N F (.list i)).serve (alone T N h F c) (K, z, g, l) = pure (z.list i, K, z, g, l) := serve_ask ..
theorem serve_point (i) : (ask T N F (.point i)).serve (alone T N h F c) (K, z, g, l) =
    pure (if i ∈ fallen T N F g then some (z.point i) else none, K, z, g, l) := serve_ask ..
theorem serve_change (d) : (ask T N F (.change d)).serve (alone T N h F c) (K, z, g, l) =
    pure ((), if z.Ready N h then (K, { z with changed := true }, z.seated T N F K d g, l) else (K, z, g, l)) := by
  rw [serve_ask]; simp only [Solo.answer]; split_ifs <;> rfl
theorem serve_reply (x) : (ask T N F (.reply x)).serve (alone T N h F c) (K, z, g, l) =
    (fun y => (y.1, K, y.2, g, l)) <$> z.step T N h (fallen T N F g) x := (serve_ask ..).trans (Functor.map_map ..)
theorem serve_move (x) : (ask T N F (.move x)).serve (alone T N h F c) (K, z, g, l) = if z.Open T N h F x then
    (fun r => (r.1, K, z, r.2)) <$> signing T N F x (g, l) else pure (refusal T N F x, K, z, g, l) := by
  rw [serve_ask]; simp only [Solo.answer]; split_ifs
  exacts [Functor.map_map .., rfl]
end
/-- Code on the oracles passes through the game with one party. -/
theorem serve_solo {α : Type} (p : Code α) (b : Lone T N F) :
    (p.via (toSolo T N F)).serve (alone T N h F c) b = (·, b) <$> p := by
  rw [serve_via]
  refine Eq.trans (congrArg (Prog.serve · p b) (funext₂ fun z b => ?_)) ((serve_still call p b).trans (by rw [via_self]))
  obtain ⟨K, z', g, l⟩ := b
  rcases z with z | z
  · exact (serve_move ..).trans (if_pos trivial)
  · exact serve_ask ..
theorem played_reply (i x O pad) (k : Desk D) (b : Lone T N F) :
    (playing T N h F loads D (.reply i x O pad) k).serve (alone T N h F c) b = if i ∉ honest N k.fallen then pure ((none, k), b) else
      (fetch T N h F k.run i).serve (alone T N h F c) b >>= fun u =>
        (u.1.step T N k.fallen loads i (if i = h then undealt x else x) O pad) >>= fun y =>
          (fun r => ((r.1.1, { k with run := r.1.2 }), r.2)) <$> (finish T N h F u.1 i x O y).serve (alone T N h F c) u.2 := by
  rw [playing, serve_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [stepping, serve_map, serve_seq, serve_solo, _root_.map_bind, bind_map_left]

/-! ## Lists -/
theorem list_add (v : View) (x y : Point) : v.list (x + y) = v.list x + v.list y := by
  funext l k
  have := Keygen.Whole.Mirror.list_add v 1 x y l k
  rwa [one_smul, ZMod.val_one'' (by decide +kernel), Nat.cast_one, one_mul] at this
theorem list_listed (v : View) (y : Lists) : v.list (listed y) = y := by
  funext l k
  have lt : (y l k).val < Q := (ZMod.val_lt _).trans_le (Nat.le_of_dvd (by decide +kernel) (Keygen.Whole.Mirror.primeQ_dvd l))
  simp only [View.list, listed, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, sum_const_zero, zero_add]
  rw [ZMod.val_cast_of_lt lt, ZMod.natCast_zmod_val]
theorem list_congr {v v' : View} (e : v.weights = v'.weights) : v.list = v'.list := by funext x; unfold View.list; rw [e]

/-! ## The state that the layer keeps -/
section
variable (s : Run) (y : Party → Point) (K : Party × Party → Key) (a : Moulin.F)
@[simp] theorem masked_round : (masked h s y K a).round = s.round := rfl
@[simp] theorem masked_sent : (masked h s y K a).sent = s.sent := rfl
@[simp] theorem masked_extra : (masked h s y K a).extra = s.extra := rfl
@[simp] theorem masked_own : (masked h s y K a).own = s.own := rfl
@[simp] theorem masked_handle : (masked h s y K a).handle = s.handle := rfl
@[simp] theorem masked_view (i) : (masked h s y K a).view i = s.view i := rfl
theorem masked_given : (masked h s y K a).given = update s.given h y := rfl
theorem masked_vow : (masked h s y K a).vow = update s.vow h a := rfl
theorem masked_held : (masked h s y K a).held = update s.held h 0 := rfl
theorem masked_draws : (masked h s y K a).draws = update s.draws h ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl
/-- The points differ in the part from h. -/
theorem masked_points (l : h.val < T) (i : Party) : (masked h s y K a).points T i + s.given h i = s.points T i + y i := by
  have m : h ∈ ({j | j.val < T} : Finset Party) := mem_filter.2 ⟨mem_univ _, l⟩
  unfold Run.points
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ _ m, masked_given, update_self, masked_extra,
    sum_congr rfl fun j hj => congrFun (update_of_ne (ne_of_mem_erase hj) y s.given) i]
  abel
theorem masked_list (l : h.val < T) {i : Party} {v : View} (e : v.list (y i) = v.list (s.given h i)) :
    v.list ((masked h s y K a).points T i) = v.list (s.points T i) := by
  have := congrArg v.list (masked_points s y K a l i)
  rw [list_add, list_add, e] at this
  exact add_right_cancel this
/-- The share that a party stores is the point from h and the share on the layer's state. -/
theorem masked_share (l : h.val < T) {i : Party} (e : (y i).1 = 0) (v : View) : (s.secrets T N i v).share =
    coefficientElement (s.given h i).1 + ((masked h s y K a).secrets T N i v).share := by
  have := congrArg Prod.fst (masked_points s y K a l i)
  rw [Prod.fst_add, Prod.fst_add, e, add_zero] at this
  refine Eq.trans (congrArg coefficientElement (funext fun k => ?_)) (map_add coefficientElement _ _)
  show _ + (s.points T i).1 k = (s.given h i).1 k + (_ + ((masked h s y K a).points T i).1 k)
  rw [← this, Pi.add_apply]; ring
end
theorem mem_honest {j : Party} : j ∈ honest N C ↔ j.val < N ∧ j ∉ C := by simp only [honest, mem_filter, mem_univ, true_and]
theorem lead_honest (fit : Fit T N h) (safe : h ∉ C) : h ∈ honest N C := mem_honest.2 ⟨fit.2.2.trans_le fit.1, safe⟩
/-- The layer runs all tests of the parties but one, the test of h on its own widths. -/
theorem passes_iff (fit : Fit T N h) (safe : h ∉ C) {s : Run} {y K a} (cover : Cover h s y a) {i : Party} (O) (v')
    (l : i ≠ h ∨ s.round i ≠ 25) : (masked h s y K a).Passes T N C loads i O (s.view i) v' (s.round i) ↔
      s.Passes T N C loads i O (s.view i) v' (s.round i) := by
  have lists := cover.lists i
  generalize s.round i = ι at *
  unfold Run.Passes
  split
  · rfl
  · rfl
  · rw [masked_draws, update_of_ne (l.resolve_right (not_not.2 rfl))]
  · rfl
  · rfl
  · rw [masked_list s y K a fit.2.2 (lists rfl)]
  · rfl
  · refine and_congr_right fun echo => ?_
    rw [masked_vow, cover.vow (by rw [show s.sent h 31 = _ from echo h (lead_honest fit safe)]; rfl), update_eq_self]
    rfl
  · rfl
/-- The list that the layer takes before a party lists. -/
theorem fetch_eq {s : Run} {y K a} (cover : Cover h s y a) {z : Solo} (sync : Sync h s z) (i : Party) (K') (g : Config (scheme F T N)) (l) :
    ∃ y', (fetch T N h F (masked h s y K a) i).serve (alone T N h F c) (K', z, g, l) = pure (masked h s y' K a, K', z, g, l) ∧
      Cover h s y' a ∧ (s.round i = 28 → ∀ v, s.sent h 28 = some v → v.list (y' i) = v.list (s.given h i)) := by
  unfold fetch
  by_cases r : s.round i = 28
  swap
  · exact ⟨y, by rw [if_pos (by exact r)]; rfl, cover, fun e => absurd e r⟩
  rw [if_neg (by exact not_not.2 r), serve_map, serve_list, Solo.list, sync.sent 28 (by omega), sync.given]
  rcases e : s.sent h 28 with _ | v
  · exact ⟨y, rfl, cover, fun _ _ => nofun⟩
  refine ⟨update y i (listed (v.list (s.given h i))), ?_, ⟨fun j => ?_, fun n => by simp [e] at n, fun j hj => ?_, cover.vow, cover.vowed⟩, fun _ u hu => ?_⟩
  · simp only [map_pure, Option.map_some, Option.elim_some, masked, update_self, update_idem]
  · rw [update_apply]; split_ifs; exacts [rfl, cover.share j]
  · rw [update_of_ne (by rintro rfl; omega)]; exact cover.lists j hj
  · cases hu; rw [update_self, list_listed]
end Graupel.Adaptive.Keygen.Plays
