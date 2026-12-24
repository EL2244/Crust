import Ml87.Glaze.Centred.Game.Proof.Pool.EarlyLow
-- A copy of `Glaze.Centred.Game.Proof.Pool.EarlySeats` at the constants of ML-DSA-87.
/-! # Seats, coins and late secrets fit together -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Shapes Γ}

def shape (p : Seat Γ) : Shape Γ := ⟨p.set, p.lines, p.own.2.1, min p.step 2⟩
def shapes (s : Up Γ) : Shapes Γ := ⟨fun i id => (s.seats i id).map shape, s.lists⟩
def Shapes.sit (w : Shapes Γ) (i : Party Γ.ρ) (id : B32) (p : Shape Γ) : Shapes Γ :=
  { w with seats := fun i' id' => if i' = i ∧ id' = id then some p else w.seats i' id' }
theorem shapes_sit (s : Up Γ) (i id p) : shapes (s.sit i id p) = (shapes s).sit i id (shape p) := by
  simp only [shapes, Shapes.sit, Up.sit, Shapes.mk.injEq, and_true]
  funext i' id'
  by_cases a : i' = i
  · subst a; by_cases b : id' = id <;> simp [b]
  · simp [a]
theorem sit_same {i id p} (e : w.seats i id = some p) : w.sit i id p = w := by
  obtain ⟨seats, lists⟩ := w
  simp only [Shapes.sit, Shapes.mk.injEq, and_true]
  funext i' id'; split_ifs with c
  · rw [c.1, c.2]; exact e.symm
  · rfl
theorem shapes_late {s : Up Γ} {i id p p'} (e : s.seats i id = some p) (a : p'.set = p.set) (b : p'.lines = p.lines) (c : p'.own = p.own)
    (d : 2 ≤ p.step) (d' : 2 ≤ p'.step) : shapes (s.sit i id p') = shapes s := by
  rw [shapes_sit]; refine sit_same ?_
  simp only [shapes, e, Option.map_some, shape, a, b, c, min_eq_right d, min_eq_right d']
/-- Each seat belongs to an honest member that took its coins, and its secret is made at step 1 and drawn after it. -/
structure Fine (C : Finset (Party Γ.ρ)) (w : Shapes Γ) (c : CoinSt Γ) (s : SecSt Γ) : Prop where
  seat : ∀ i id p, w.seats i id = some p → i ∉ C ∧ i ∈ p.set ∧ ∃ q, c.coins id = some q ∧ q.set = p.set ∧ i ∈ q.taken
  fresh : ∀ i id, (∀ p, w.seats i id = some p → p.step = 0) → s.names (0, id, i) = none ∧ s.made (0, id, i) = none
  made : ∀ i id p, w.seats i id = some p → p.step = 1 → s.names (0, id, i) = none ∧ s.made (0, id, i) = some (0, p.cm)
  shows : Shows s
variable {c c' : CoinSt Γ} {s s' : SecSt Γ} {t : TossSt Γ}
theorem Fine.keep (f : Fine C w c s) (g : Grows c c') (k : Shows s' ∧ Kept s s') : Fine C w c' s' where
  seat i id p e := by
    obtain ⟨a, b, q, e, d, m⟩ := f.seat i id p e
    obtain ⟨q', e', d', m'⟩ := g id q e
    exact ⟨a, b, q', e', d'.trans d, m' m⟩
  fresh i id e := by rw [k.2.1, k.2.2]; exact f.fresh i id e
  made i id p e d := by rw [k.2.1, k.2.2]; exact f.made i id p e d
  shows := k.1
/-- One seat changes, and the secrets change under its name alone. -/
theorem Fine.sit (f : Fine C w c s) {i id p} (seat : i ∉ C ∧ i ∈ p.set ∧ ∃ q, c.coins id = some q ∧ q.set = p.set ∧ i ∈ q.taken)
    (other : ∀ h, h ≠ (id, i) → s'.names (0, h) = s.names (0, h) ∧ s'.made (0, h) = s.made (0, h))
    (fresh : p.step = 0 → s'.names (0, id, i) = none ∧ s'.made (0, id, i) = none)
    (made : p.step = 1 → s'.names (0, id, i) = none ∧ s'.made (0, id, i) = some (0, p.cm)) (J : Shows s') :
    Fine C (w.sit i id p) c s' := by
  refine ⟨fun i' id' p' e => ?_, fun i' id' e => ?_, fun i' id' p' e d => ?_, J⟩ <;> by_cases k : i' = i ∧ id' = id <;>
    simp only [Shapes.sit, k, if_false] at e
  · obtain ⟨rfl, rfl⟩ := k; cases e; exact seat
  · exact f.seat _ _ _ e
  · obtain ⟨rfl, rfl⟩ := k; exact fresh (e p rfl)
  · have := other (id', i') (by rintro ⟨⟩; exact k ⟨rfl, rfl⟩)
    rw [this.1, this.2]; exact f.fresh _ _ e
  · obtain ⟨rfl, rfl⟩ := k; cases e; exact made d
  · have := other (id', i') (by rintro ⟨⟩; exact k ⟨rfl, rfl⟩)
    rw [this.1, this.2]; exact f.made _ _ _ e d
theorem risk_sit {i id} {p : Shape Γ} (m : i ∈ p.set \ C) (lt : p.step < 2) : risk C (w.sit i id p) s t ≤ risk C w s t := by
  refine add_le_add_left (ind_mono fun b => b.imp_right fun b => b.imp_right fun ⟨i', id', p', e, d, o⟩ => ?_) _
  have old {l p''} (e : (w.sit i id p).seats l id' = some p'') (le : 2 ≤ p''.step) : w.seats l id' = some p'' := by
    simp only [Shapes.sit] at e; split_ifs at e
    · cases e; omega
    · exact e
  refine ⟨i', id', p', ?_, ⟨d.1, fun l hl => ?_⟩, o⟩
  · simp only [Shapes.sit] at e; split_ifs at e with k
    · cases e
      obtain ⟨q, e, le, -⟩ := d.2 i m
      simp only [Shapes.sit, k.2, and_self, if_true, Option.mem_def] at e; cases e; omega
    · exact e
  · obtain ⟨q, e, le, same⟩ := d.2 l hl
    exact ⟨q, old e le, le, same⟩
/-- The calls that leave the shapes alone. -/
def Plain : Mid Γ → Prop
  | .ask _ _ (.enter ..) | .ask _ _ (.join ..) | .pool _ _ _ (.pool2 ..) => False
  | _ => True
theorem upper_plain (Qa Qr : ℕ) {x : Mid Γ} (h : Plain x) (s : Up Γ) : Ends (fun r => shapes r.2 = shapes s) (upper C Qa Qr x s) := by
  cases x
  case ideal c x =>
    simp only [upper]
    split_ifs
    · split <;> exact .skip_map fun _ => rfl
    · rfl
  case ask i sent x =>
    simp only [upper]
    split_ifs
    · rfl
    · cases x
      case enter => exact h.elim
      case join => exact h.elim
      case toss id => simp only [asking]; rfl
      case check id y =>
        obtain ⟨n, l, ct, c, o⟩ := y
        simp only [asking]
        generalize s.seats i _ = o
        rcases o with _ | p
        · rfl
        · dsimp only
          split_ifs
          · cases sent l
            · rfl
            · exact .skip fun _ => rfl
          · rfl
      all_goals
        simp only [asking]
        generalize s.seats i _ = o
        rcases o with _ | p
        all_goals (try dsimp only)
        all_goals (try split_ifs)
        all_goals first
          | rfl
          | exact .skip_map fun _ => rfl
          | exact .skip fun _ => .skip fun _ => show shapes _ = _ by split_ifs <;> rfl
  case pool i tr id x =>
    simp only [upper]
    split_ifs
    · rfl
    · rcases e : s.seats i id with _ | p
      · rfl
      · have late {p' : Seat Γ} (a : p'.set = p.set) (b : p'.lines = p.lines) (c : p'.own = p.own) (d : 2 ≤ p.step) (d' : 2 ≤ p'.step) :
            shapes (Up.sit { s with tr := some (s.tr.getD tr) } i id p') = shapes s :=
          shapes_late (s := { s with tr := some (s.tr.getD tr) }) e a b c d d'
        cases x <;> simp only [Option.elim_some, pooling]
        case pool2 => exact h.elim
        case pool4 | pool6 =>
          split_ifs with k
          · exact .skip_map fun _ => late rfl rfl rfl (by omega) (by simp)
          · rfl
        case pool3 | pool5 | pool7 =>
          refine .skip fun _ => ?_
          split_ifs with k <;> repeat first | rfl | exact late rfl rfl rfl (by omega) (by simp) | refine .skip fun _ => ?_
        all_goals rfl
  all_goals first | rfl | exact .skip_map fun _ => rfl

end Glaze.Game.Hybrid.Late
