import Graupel.Adaptive.Keygen.Proof.Back.Mirrors.Match
/-! # The way back: one answer of the stand-in and of the true code, over any host below -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Mirror
open Classical Finset Function Common Common.Threshold _root_.Graupel.Adaptive.Keygen.One
open Graupel.Keygen.Whole (Names Made Point Padded View Reply Message Stream Halves Public Lead follows handed)
open Graupel.Keygen.Whole.Mirror (Sound TrueCoins rows_congr map_same of_left)
open _root_.Graupel.Adaptive.Keygen.Mirror (Sounds point_same share_eq list_same note_left note_right)
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {P : Public} (U : Under T N F)

/-! ## The host below, with the private streams -/
abbrev Low := ((z : Stream) → Option z.Ans) × U.σ
abbrev low := under U.answer (keeps Stream.dist)
theorem low_keeps (z : After.Call After.ideal F T N ⊕ Stream) (e : ∀ i, z ≠ .inl (.inl (.inl (.corrupt i)))) (w : Low U) :
    ∀ r ∈ (low U z w).support, U.fallen r.2.2 = U.fallen w.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    exact U.keeps z _ (fun i c => e i (congrArg _ c)) _ (lawWith_call U.answer z w.2 ▸ ha)
  · simp only [keeps] at hy
    split at hy
    · rw [mem_lawWith_pure.1 hy]
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
      exact congrArg _ (mem_lawWith_sample.1 ha).2
theorem low_falls (i : Party) (w : Low U) : ∀ r ∈ (lawWith (low U) (pass T N F (.corrupt i)) w).support,
    (r.1.isSome → #(U.fallen w.2) + 1 < T) ∧ U.fallen r.2.2 = if r.1.isSome then insert i (U.fallen w.2) else U.fallen w.2 := by
  intro r hr
  rw [pass, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
  have := U.falls i _ a (lawWith_call U.answer _ w.2 ▸ ha)
  exact ⟨fun c => (this.1.1 c).2, this.2⟩
theorem call_keeps (z : After.Call After.ideal F T N ⊕ Stream) (e : ∀ i, z ≠ .inl (.inl (.inl (.corrupt i)))) (w : Low U) :
    ∀ r ∈ (lawWith (low U) (call z : Below T N F _) w).support, U.fallen r.2.2 = U.fallen w.2 :=
  fun r hr => low_keeps U z e w r (lawWith_call (low U) z w ▸ hr)
theorem relay_keeps (z : Ask) (w : Low U) : ∀ r ∈ (lawWith (low U) (relay T N F P z) w).support, U.fallen r.2.2 = U.fallen w.2 := by
  intro r hr
  rcases z with z | (ω | ω | ω)
  · exact call_keeps U (.inl (.inl (.inl (.oracle z)))) nofun w r hr
  all_goals
    simp only [relay] at hr
    split_ifs at hr
    exacts [by rw [mem_lawWith_pure.1 hr], call_keeps U (.inr _) nofun w r hr]
theorem via_keeps {α : Type} (p : Code α) (w : Low U) :
    ∀ r ∈ (lawWith (low U) (p.via (relay T N F P)) w).support, U.fallen r.2.2 = U.fallen w.2 := by
  rw [lawWith_via]
  exact lawWith_inv (Inv := fun w' : Low U => U.fallen w'.2 = U.fallen w.2) (fun z w' e r hr => (relay_keeps U z w' r hr).trans e) p rfl

/-! ## Views -/
variable (P) in
/-- What a reply to round ι keeps of the view v, and what it brings on a true coin. -/
structure Moves (v : View) (ι : ℕ) (v' : View) : Prop where
  range : 22 ≤ ι ∧ ι ≤ 31
  first : 24 ≤ ι → v'.coin 0 = v.coin 0 ∧ v'.table.A = v.table.A ∧ v'.table.halvesSk = v.table.halvesSk ∧
    v'.table.halvesOk = v.table.halvesOk
  second : 26 ≤ ι → v'.coin 1 = v.coin 1 ∧ v'.bits = v.bits
  third : 28 ≤ ι → v'.coin 2 = v.coin 2 ∧ v'.weights = v.weights
  bits : ι = 25 → v'.coin 1 = P.coin 1 → v'.bits = P.bits
  weights : ι = 27 → v'.coin 2 = P.coin 2 → v'.weights = P.weights
theorem leaves_take {v : View} {ι : ℕ} {x : Reply} {p : Keygen.Whole.Code View} (e : v.take ι x = some p) :
    Leaves (Moves P v ι) ((onViews p).via (relay T N F P)) := by
  have one {α : Type} {Q : View → Prop} (c : Prop) [Decidable c] (a : α) (z : Stream) (g : z.Ans → α) (k : α → View) (yes : c → Q (k a))
      (no : ¬ c → ∀ y, Q (k (g y))) : Leaves Q ((if c then pure a else g <$> call (Sum.inr z) : Below T N F α) >>= fun y => pure (k y)) := by
    split_ifs with u
    exacts [yes u, fun y => no u y]
  unfold View.take at e
  split at e <;> cases e
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact fun _ _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by omega, by omega, by omega, by omega⟩
  · rename_i ω
    exact one (ω = P.coin 1) P.bits (.projection ω) id (fun y => { v with coin := update v.coin 1 ω, bits := y })
      (fun _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by omega, by omega, fun _ _ => rfl, by omega⟩)
      fun u _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by omega, by omega, fun _ c => absurd c u, by omega⟩
  · exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega, by omega⟩
  · rename_i ω
    exact one (ω = P.coin 2) P.weights (.claims ω) id (fun y => { v with coin := update v.coin 2 ω, weights := y })
      (fun _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega, fun _ _ => rfl⟩)
      fun u _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega, fun _ c => absurd c u⟩
  · exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩
  · rename_i ω y
    exact one (ω = P.coin 3) P.factors (.forms ω) id (fun z => { v with coin := update v.coin 3 ω, lists := y, factors := z })
      (fun _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩)
      fun _ _ => ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩
  · exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩
  · exact ⟨by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, by omega, by omega⟩
variable (P) in
/-- The view of round ι has true coins and the drawn matrix and halves, as far as they are open. -/
def True' (ι : ℕ) (v : View) : Prop :=
  TrueCoins P ι v ∧ (24 ≤ ι → v.table.A = P.A ∧ v.table.halvesSk = P.halves.1 ∧ v.table.halvesOk = P.halves.2)
theorem Moves.back {v v' : View} {ι : ℕ} (m : Moves P v ι v') (e : True' P (ι + 1) v') : True' P ι v :=
  ⟨⟨fun l => (m.first l).1.symm.trans (e.1.1 (by omega)), fun l => (m.second l).1.symm.trans (e.1.2.1 (by omega)),
    fun l => (m.third l).1.symm.trans (e.1.2.2 (by omega))⟩, fun l => let ⟨_, a, b, c⟩ := m.first l; let ⟨a', b', c'⟩ := e.2 (by omega)
    ⟨a.symm.trans a', b.symm.trans b', c.symm.trans c'⟩⟩
theorem Moves.sound {v v' : View} {ι : ℕ} (m : Moves P v ι v') (e : True' P (ι + 1) v') (s : Sound P ι v) : Sound P (ι + 1) v' := by
  refine ⟨e.2, fun l => ?_, fun l => ?_⟩
  · by_cases c : ι = 25
    exacts [m.bits c (e.1.2.1 l), (m.second (by omega)).2.trans (s.bits (by omega))]
  · by_cases c : ι = 27
    exacts [m.weights c (e.1.2.2 l), (m.third (by omega)).2.trans (s.weights (by omega))]

/-! ## One step -/
variable (P) in
/-- Party h holds a view that is not true, or it has stopped, or the change was made in a state that fails G. -/
def Doomed (G : Solo → Prop) (s : Solo) : Prop := ¬ True' P s.round s.view ∨ s.round = 0 ∨ s.changed ∧ ¬ G s
/-- The message with the offset. -/
def plus (o : Padded) (y : Option Message × Solo) : Option Message :=
  y.1.map fun m => if y.2.round = 23 then { m with padded := m.padded + o } else m
theorem plus_zero (y) : plus 0 y = y.1 := by
  simp only [plus, add_zero, ite_self, Option.map_id']
variable {L L' : Lead} {W W' : Keygen.Whole.Held} {o : Padded} {φ ε : Party → Point} {C B : Finset Party} {s : Solo} {G : Solo → Prop}
  (hM : Match P L L' W W' o) (hs : Keygen.Mirror.Shift T N h P C L.draw.dealt L'.draw.dealt φ ε)
include hM in
theorem passes_same (X X' : Keygen.Whole.Held) {v : View} {ι : ℕ} (hv : Sound P (ι + 1) v) :
    (Keygen.Mirror.left L φ ε s X).Passes T v ι ↔ (Keygen.Mirror.right L' φ s X').Passes T v ι := by
  unfold Solo.Passes
  split
  · rfl
  · simp only [Keygen.Mirror.left, Keygen.Mirror.right]
    rw [hv.bits le_rfl, hM.projected]
  all_goals rfl
include hM hs in
theorem message_same (sub : B ⊆ C) (X : Keygen.Whole.Held) {v : View} {ι : ℕ} (hv : Sound P ι v) :
    let m := ((Keygen.Mirror.left L φ ε s (W + X)).send T N h B ι v).1
    (if ι = 23 then { m with padded := m.padded + o } else m) = ((Keygen.Mirror.right L' φ s (W' + X)).send T N h B ι v).1 := by
  have share := hM.share ι v X (if h = 0 then 1 else 0) hv
  have points : (fun c => if c ∈ B ∧ c.val < N ∧ c ∉ follows T N h then (Keygen.Mirror.left L φ ε s (W + X)).point c else 0) =
      fun c => if c ∈ B ∧ c.val < N ∧ c ∉ follows T N h then (Keygen.Mirror.right L' φ s (W' + X)).point c else 0 :=
    funext fun c => ite_congr rfl (fun m => point_same hs _ _ (sub m.1)) fun _ => rfl
  unfold Solo.send
  dsimp only
  rw [points]
  by_cases first : ι = 23
  · subst first
    rw [if_pos rfl] at share
    simp only [Keygen.Mirror.left, Keygen.Mirror.right, ← share, if_true, Nat.reduceEqDiff, if_false]
  rw [if_neg first, add_zero] at share
  simp only [Keygen.Mirror.left, Keygen.Mirror.right, share, if_neg first]
  refine ite_congr rfl (fun e => ?_) fun _ => ite_congr rfl (fun e => ?_) fun _ => rfl
  · rw [rows_congr (T' := P.table) (hv.table e.ge), rows_congr (T' := P.table) (hv.table e.ge), hM.rows]
  · rw [hv.bits e.ge, hM.projected]
include hM in
theorem ready_same (X : Keygen.Whole.Held) (hv : Sound P s.round s.view) :
    (Keygen.Mirror.left L φ ε s (W + X)).Ready N h ↔ (Keygen.Mirror.right L' φ s (W' + X)).Ready N h := by
  refine and_congr Iff.rfl (and_congr_right fun (l : s.round = 31) => ?_)
  have := hM.share 31 _ X 0 (l ▸ hv)
  simp only [View.share, Nat.reduceEqDiff, if_false, add_zero, Prod.mk.injEq, true_and] at this
  show s.view.check (W + X) + _ = 0 ↔ s.view.check (W' + X) + _ = 0
  rw [this]
  rfl
theorem view_sound (now : 23 ≤ s.round → (s.sent s.round).isSome) (e : Sounds P s) : Sound P s.round s.view := by
  unfold Solo.view
  rcases a : s.sent s.round with _ | v
  · by_cases l : 23 ≤ s.round
    · have := now l; rw [a] at this; cases this
    · exact ⟨by omega, by omega, by omega⟩
  · exact e _ _ a
include hM hs in
theorem step_alike (sub : B ⊆ C) (e : Sounds P s) (now : 23 ≤ s.round → (s.sent s.round).isSome) (X : Keygen.Whole.Held) (x : Reply)
    (w : Low U) : Coupled (fun y y' => Doomed P G y.1.2 ∨ y.1.1 = plus o y'.1 ∧ y.2 = y'.2 ∧
        ∃ s, Sounds P s ∧ y.1.2 = Keygen.Mirror.right L' φ s (W' + X) ∧ y'.1.2 = Keygen.Mirror.left L φ ε s (W + X)) 1 0
      (lawWith (low U) (((Keygen.Mirror.right L' φ s (W' + X)).step T N h B x).via (relay T N F P)) w)
      (lawWith (low U) (((Keygen.Mirror.left L φ ε s (W + X)).step T N h B x).via (relay T N F P)) w) := by
  by_cases l : s.round = 31
  · rw [step_last (s := Keygen.Mirror.left ..) l, step_last (s := Keygen.Mirror.right ..) l]
    exact Coupled.pure (.inr ⟨rfl, rfl, s, e, rfl, rfl⟩)
  rcases a : s.view.take s.round x with _ | p
  · rw [step_none (s := Keygen.Mirror.left ..) a, step_none (s := Keygen.Mirror.right ..) a]
    exact Coupled.pure (.inr ⟨rfl, rfl, s, e, rfl, rfl⟩)
  rw [step_some (s := Keygen.Mirror.left ..) l a, step_some (s := Keygen.Mirror.right ..) l a, via_map, via_map, lawWith_map, lawWith_map]
  refine map_same _ fun y hy => ?_
  have m := lawWith_leaves (leaves_take (T := T) (N := N) (F := F) (P := P) a) w y hy
  unfold One.after
  by_cases p : (Keygen.Mirror.right L' φ s (W' + X)).Passes T y.1 s.round
  swap
  · rw [if_neg (by exact p)]
    exact .inl (.inr (.inl rfl))
  rw [if_pos (by exact p)]
  by_cases c : True' P (s.round + 1) y.1
  swap
  · exact .inl (.inl (by rw [send_view]; exact c))
  have hv := m.sound c (view_sound now e)
  rw [if_pos (by exact (passes_same hM _ _ hv).2 p), note_right (W' + X), note_left hs sub]
  refine .inr ⟨congrArg some (message_same hM hs sub X hv).symm, rfl,
    (((Keygen.Mirror.right L' φ s 0).note T N h B x).send T N h B (s.round + 1) y.1).2, fun ι u a => ?_, rfl, rfl⟩
  rw [send_sent, note_sent, update_apply] at a
  split_ifs at a with c
  · cases a; exact c ▸ hv
  · exact e _ _ a
end Graupel.Adaptive.Keygen.Back.Mirror
