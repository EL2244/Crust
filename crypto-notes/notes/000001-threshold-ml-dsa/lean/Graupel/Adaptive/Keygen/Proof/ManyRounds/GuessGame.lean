import Graupel.Adaptive.Keygen.Proof.ManyRounds.GuessNames
/-! # Many key generations on real messages: the game with one session, and the reads of other sessions -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Guessing
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Links (Tools)
open Graupel.Keygen.Links.Many (Only Match nameOf ro_eq coupled_map)
open Graupel.Keygen.Whole (Names handed)
open Net (Seat rivals)
open Rounds (Joint Nonces)
variable {T N : ℕ} {J : Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (c : Count) (h : Seat N)

variable (T J F) in
abbrev Low := (Bool × Stage T J F) × Big J.late
abbrev oracles := ro (Wire.Cell.law J.late)
/-- The game with one session over the ideal engine. -/
def game : (x : Wire.Call J.late T N F ⊕ Names) → Low T J F → PMF (Tamper.Named (Wire.Call.Ans J.late T N F) Names x × Low T J F) :=
  under oracles ((Wire.cellHost J.late T N h.party loads F c).ideal N (rivals N h))
variable {loads c h} (b : Bool) (y : Stage T J F) (t : Big J.late)
theorem game_pass (x : Wire.Call J.late T N F) : game loads c h (.inl x) ((b, y), t) =
    (lawWith oracles ((Wire.cellHost J.late T N h.party loads F c).answer x y) t).map fun r => (r.1.1, (b, r.1.2), r.2) :=
  (congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..)
theorem game_cell (x : Wire.Call J.late T N F) (z : Wire.Cell J.late) (f : z.Ans → x.Ans J.late T N F)
    (e : (Wire.cellHost J.late T N h.party loads F c).answer x y = .ask z fun r => .ret (f r, y)) :
    game loads c h (.inl x) ((b, y), t) = (oracles z t).map fun r => (f r.1, (b, y), r.2) := by
  rw [game_pass, e]; exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
theorem game_pure (x : Wire.Call J.late T N F) {a y'} (e : (Wire.cellHost J.late T N h.party loads F c).answer x y = pure (a, y')) :
    game loads c h (.inl x) ((b, y), t) = .pure (a, (b, y'), t) := by
  rw [game_pass, e]; exact PMF.pure_map ..
theorem game_named (σ) : game loads c h (.inr σ) ((true, y), t) = .pure ((), (true, y), t) := PMF.pure_map ..
theorem game_names (σ) : game loads c h (.inr σ) ((false, y), t) = Keygen.Whole.Drawn.law.map fun d => ((), (true, true,
    update y.2.1 h.party { y.2.1 h.party with held := handed N (rivals N h) σ d.whole h.party, round := 22 }, y.2.2), t) :=
  PMF.map_comp (fun d : Keygen.Whole.Drawn => (((), true, true, update y.2.1 h.party { y.2.1 h.party with
    held := handed N (rivals N h) σ d.whole h.party, round := 22 }, y.2.2), t)) ..

variable (L : List Party) (o : Option (Nonces N)) (D : List (Nonces N))
/-- A cell that is open, that shows, or that has the name of another session. -/
def Apart : Wire.Cell J.late → Prop
  | .inr (.inr z) => Wire.Shown L.toFinset z ∨ nameOf z ∈ D ∧ o ≠ some (nameOf z) | _ => True
/-- The game stands still at a, and the tables fit. -/
def Still (a : Bool × Stage T J F) (t : Big J.late) (u : Kept J × Low T J F) : Prop := u.2.1 = a ∧ Tabs (Λ := J.late) L.toFinset o D t u.1 u.2.2
variable {L o D b y}
theorem apart_step (fell : fallen T N F y.2.2.2.1 = L.toFinset) (z t u) (m : Apart L o D z) (e : Still L o D (b, y) t u) :
    Match (fun _ => True) (Still L o D (b, y)) (oracles z t) (under (game loads c h) (reading T J F L) z u) := by
  obtain ⟨s, _, t'⟩ := u
  obtain ⟨rfl, e⟩ := e
  dsimp only at e
  obtain ⟨b', p, w, g, l⟩ := y
  have pass (x : Wire.Call J.late T N F) (z : Wire.Cell J.late) (f : z.Ans → x.Ans J.late T N F) (f' : x.Ans J.late T N F → z.Ans) (i : ∀ a, f' (f a) = a)
      (q : (Wire.cellHost J.late T N h.party loads F c).answer x (b', p, w, g, l) = .ask z fun r => .ret (f r, b', p, w, g, l))
      (k : Match (fun _ => True) (Tabs (Λ := J.late) L.toFinset o D · s ·) (oracles z t) (oracles z t')) :
      Match (fun _ => True) (Still L o D (b, b', p, w, g, l)) (oracles z t) ((lawWith (game loads c h)
        ((fun a => (f' a, s)) <$> (call (Sum.inl x) : Single T J F _)) ((b, b', p, w, g, l), t')).map fun r => (r.1.1, r.1.2, r.2)) := by
    rw [lawWith_map, lawWith_call, game_cell b _ t' x z f q, PMF.map_comp, PMF.map_comp, ← PMF.map_id (oracles z t)]
    exact coupled_map k fun r r' k => ⟨k.1.trans (i _).symm, trivial, rfl, k.2.2⟩
  rcases z with (z | z) | z | z
  · exact pass (.move (.oracle z)) (.inl (.inl z)) id id (fun _ => rfl) (if_pos trivial) (e.both _ (.inl trivial))
  · exact pass (.stream z) (.inl (.inr z)) id id (fun _ => rfl) rfl (e.both _ (.inl trivial))
  · exact pass (.hash z) (.inr (.inl z)) id id (fun _ => rfl) rfl (e.both _ (.inl trivial))
  rcases k : s z with _ | a
  swap
  · simp only [under, reading, k, Option.elim_some]
    rw [show oracles (.inr (.inr z)) t = _ from ro_some (Wire.Cell.law J.late) (e.own z a k).1]
    exact (PMF.pure_map ..).symm ▸ Coupled.pure ⟨rfl, trivial, rfl, e⟩
  by_cases q : Wire.Shown L.toFinset z
  · simp only [under, reading, k, Option.elim_none, if_pos q]
    exact pass (.look z) (.inr (.inr z)) some (·.getD _) (fun _ => rfl) (if_pos (fell ▸ q)) (e.both _ (.inr ⟨z, rfl, k, .inl q⟩))
  have n := m.resolve_left q
  simp only [under, reading, k, Option.elim_none, if_neg q, lawWith_map, lawWith_sample, PMF.map_comp]
  rw [show oracles (.inr (.inr z)) t = _ from ro_none (Wire.Cell.law J.late) (e.fresh (i₁ := inferInstance) (i₂ := inferInstance) k q n.1 n.2).1]
  refine coupled_map (Coupled.refl _) ?_
  rintro v _ rfl
  refine ⟨rfl, trivial, rfl, ?_⟩
  dsimp only [comp]
  exact (e.fresh k q n.1 n.2).2 v
/-- Code of another session, or a shared call, on both sides. -/
theorem apart_run (fell : fallen T N F y.2.2.2.1 = L.toFinset) {α : Type} {P : α → Prop} {p : Wire.Code J.late α} (m : Only (Apart L o D) P p)
    {t s t'} (e : Tabs (Λ := J.late) L.toFinset o D t s t') :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ P r.1 ∧ r'.2.1 = (b, y) ∧ Tabs (Λ := J.late) L.toFinset o D r.2 r'.1.2 r'.2.2) 1 0
      (lawWith oracles p t) (lawWith (game loads c h) (p.serve (reading T J F L) s) ((b, y), t')) := by
  rw [lawWith_serve, ← PMF.map_id (lawWith oracles p t)]
  exact coupled_map (m.run (h' := under (game loads c h) (reading T J F L)) (apart_step fell) (t := (s, (b, y), t')) ⟨rfl, e⟩)
    fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩
end Graupel.Adaptive.Keygen.ManyRounds.Guessing
