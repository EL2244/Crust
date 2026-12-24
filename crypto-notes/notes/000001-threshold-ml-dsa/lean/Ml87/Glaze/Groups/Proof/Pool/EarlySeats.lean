import Ml87.Glaze.Groups.Proof.Pool.EarlyLow
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.EarlySeats` for keys on small groups.
/-! # Seats, coins and late secrets fit together -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Outlines Γ}

def outline (p : Seat Γ) : Outline Γ := ⟨p.set, p.lines, p.own.commit, min p.step 2⟩
def outlines (s : Up Γ) : Outlines Γ := ⟨fun i id => (s.seats i id).map outline, s.lists⟩
def Outlines.sit (w : Outlines Γ) (i : Party Γ.ρ) (id : Sid) (p : Outline Γ) : Outlines Γ :=
  { w with seats := fun i' id' => if i' = i ∧ id' = id then some p else w.seats i' id' }
theorem outlines_sit (s : Up Γ) (i id p) : outlines (s.sit i id p) = (outlines s).sit i id (outline p) := by
  simp only [outlines, Outlines.sit, Up.sit, Outlines.mk.injEq, and_true]
  funext i' id'
  by_cases a : i' = i
  · subst a; by_cases b : id' = id <;> simp [b]
  · simp [a]
theorem outlines_same {s : Up Γ} {i id p p'} (e : s.seats i id = some p) (a : outline p' = outline p) : outlines (s.sit i id p') = outlines s := by
  rw [outlines_sit, a]
  simp only [Outlines.sit, outlines, Outlines.mk.injEq, and_true]
  funext i' id'; split_ifs with c
  · rw [c.1, c.2, e]; rfl
  · rfl
/-- Each seat belongs to an honest member of its session, and its secret is made at step 1 and drawn after it. -/
structure Fine (C : Finset (Party Γ.ρ)) (w : Outlines Γ) (c : CoinSt Γ) (s : SecSt Γ) : Prop where
  seat : ∀ i id p, w.seats i id = some p → i ∉ C ∧ i ∈ p.set ∧ ∃ q, c.coins id = some q ∧ q.set = p.set
  fresh : ∀ i id, (∀ p, w.seats i id = some p → p.step = 0) → s.names (id, i) = none ∧ s.made (id, i) = none
  made : ∀ i id p, w.seats i id = some p → p.step = 1 → s.names (id, i) = none ∧ s.made (id, i) = some p.cm
  shows : Shows s
variable {c c' : CoinSt Γ} {s s' : SecSt Γ} {t : TossSt Γ}
theorem Fine.keep (f : Fine C w c s) (g : Grows c.coins c'.coins) (k : Shows s' ∧ Kept s s') : Fine C w c' s' where
  seat i id p e := by
    obtain ⟨a, b, q, e, d⟩ := f.seat i id p e
    obtain ⟨q', e', d'⟩ := g id q e
    exact ⟨a, b, q', e', d'.trans d⟩
  fresh i id e := by rw [k.2.1, k.2.2]; exact f.fresh i id e
  made i id p e d := by rw [k.2.1, k.2.2]; exact f.made i id p e d
  shows := k.1
/-- One seat changes, and the secrets change under its name alone. -/
theorem Fine.sit (f : Fine C w c s) {i id p} (seat : i ∉ C ∧ i ∈ p.set ∧ ∃ q, c.coins id = some q ∧ q.set = p.set)
    (other : ∀ h, h ≠ (id, i) → s'.names h = s.names h ∧ s'.made h = s.made h)
    (fresh : p.step = 0 → s'.names (id, i) = none ∧ s'.made (id, i) = none)
    (made : p.step = 1 → s'.names (id, i) = none ∧ s'.made (id, i) = some p.cm) (J : Shows s') :
    Fine C (w.sit i id p) c s' := by
  refine ⟨fun i' id' p' e => ?_, fun i' id' e => ?_, fun i' id' p' e d => ?_, J⟩ <;> by_cases k : i' = i ∧ id' = id <;>
    simp only [Outlines.sit, k, if_false] at e
  · obtain ⟨rfl, rfl⟩ := k; cases e; exact seat
  · exact f.seat _ _ _ e
  · obtain ⟨rfl, rfl⟩ := k; exact fresh (e p rfl)
  · have := other (id', i') (by rintro ⟨⟩; exact k ⟨rfl, rfl⟩)
    rw [this.1, this.2]; exact f.fresh _ _ e
  · obtain ⟨rfl, rfl⟩ := k; cases e; exact made d
  · have := other (id', i') (by rintro ⟨⟩; exact k ⟨rfl, rfl⟩)
    rw [this.1, this.2]; exact f.made _ _ _ e d
theorem risk_sit {i id} {p : Outline Γ} (m : i ∈ p.set \ C) (lt : p.step < 2) : risk C (w.sit i id p) s t ≤ risk C w s t := by
  refine add_le_add_left (ind_mono fun b => b.imp_right fun b => b.imp_right fun ⟨i', id', p', e, d, o⟩ => ?_) _
  have old {l p''} (e : (w.sit i id p).seats l id' = some p'') (le : 2 ≤ p''.step) : w.seats l id' = some p'' := by
    simp only [Outlines.sit] at e; split_ifs at e
    · cases e; omega
    · exact e
  refine ⟨i', id', p', ?_, ⟨d.1, fun l hl => ?_⟩, o⟩
  · simp only [Outlines.sit] at e; split_ifs at e with k
    · cases e
      obtain ⟨q, e, le, -⟩ := d.2 i m
      simp only [Outlines.sit, k.2, and_self, if_true, Option.mem_def] at e; cases e; omega
    · exact e
  · obtain ⟨q, e, le, same⟩ := d.2 l hl
    exact ⟨q, old e le, le, same⟩
/-- The calls that leave the outlines alone. -/
def Plain : Mid Γ → Prop
  | .ask _ _ (.enter ..) | .ask _ _ (.join ..) | .pool _ _ _ (.toss ..) => False
  | _ => True
variable (ν : PMF (Option Trial))
theorem posting_plain (c x) (s : Up Γ) : Ends (fun r => outlines r.2 = outlines s) (posting ν C c x s) := .skip_map fun _ => rfl
theorem upper_plain (Qa : ℕ) {x : Mid Γ} (h : Plain x) (s : Up Γ) : Ends (fun r => outlines r.2 = outlines s) (upper ν C Qa x s) := by
  cases x
  case ideal c x =>
    simp only [upper]
    split_ifs
    · split
      · exact .skip_map fun _ => rfl
      · cases c; exacts [rfl, .skip_map fun _ => rfl]
      · exact (posting_plain ν _ _ _).map fun _ e => e
    · rfl
  case ask i marked x =>
    simp only [upper]
    split_ifs
    · rfl
    · cases x
      case enter => exact h.elim
      case join => exact h.elim
      case prove id y r =>
        simp only [asking, Ask.pool]
        rcases e : s.seats i id with _ | p
        · rfl
        · dsimp only
          split_ifs
          · refine .skip fun _ => .skip fun _ => ?_
            split_ifs <;> refine .skip fun t => show outlines (ite ..) = _ from ?_ <;> split_ifs <;> exact outlines_same e rfl
          · rfl
      all_goals
        simp only [asking]
        first
          | rfl
          | generalize s.seats i _ = o
            rcases o with _ | p
            all_goals (try dsimp only)
            all_goals (try split_ifs)
            all_goals first
              | rfl
              | exact .skip_map fun _ => rfl
              | exact .skip fun _ => .skip fun _ => rfl
  case pool i tr id x =>
    simp only [upper]
    split_ifs
    · rfl
    · rcases e : s.seats i id with _ | p
      · rfl
      · have late {p' : Seat Γ} (a : p'.set = p.set) (b : p'.lines = p.lines) (c : p'.own = p.own) (d : 2 ≤ p.step) (d' : 2 ≤ p'.step) :
            outlines (Up.sit { s with tr := some (s.tr.getD tr) } i id p') = outlines s :=
          outlines_same (s := { s with tr := some (s.tr.getD tr) }) e (by simp only [outline, a, b, c, min_eq_right d, min_eq_right d'])
        cases x <;> simp only [Option.elim_some, pooling]
        case toss => exact h.elim
        case ready =>
          split_ifs with k
          · refine .skip_map fun o => ?_
            cases o; exacts [rfl, late rfl rfl rfl (by omega) (by simp)]
          · rfl
        case check =>
          split_ifs with k
          · refine .skip fun _ => ?_
            split_ifs; exacts [.skip fun _ => late rfl rfl rfl (by omega) (by simp), rfl]
          · rfl
        case link =>
          refine .skip fun _ => ?_
          split_ifs with k <;> repeat first | rfl | exact late rfl rfl rfl (by omega) (by simp) | refine .skip fun _ => ?_
        all_goals rfl
  all_goals first | rfl | exact .skip_map fun _ => rfl

end Glaze.Game.Joined.Hybrid.Lazy
