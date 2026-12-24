import RobustTables.Proof.Batches.Over.Basic

/-! # Moves that leave streams, items and desks as they are -/
noncomputable section
namespace RobustTables.Batch.Over.Small
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {m m₁ : E.Mem × E.Sim} {f f₁ f₁' : (F.setting C C').Func} {r : Copy Y E} {w : Y.firm.State}

/-- Every value of the left side is related to every value. -/
theorem of_left {R : α → β → Prop} {μ : PMF α} (μ' : PMF β) (h : ∀ a ∈ μ.support, ∀ b, R a b) : Coupled R 1 0 μ μ' := fun G G' _ hG => by
  rw [one_mul, add_zero]
  calc mean μ G = mean μ' (fun _ => mean μ G) := (mean_const _ _).symm
    _ ≤ mean μ' G' := mean_mono μ' fun b _ => mean_le μ fun a ha => hG a b (h a ha b)

/-- The records keep their requests and first passes, and no record is new. -/
structure Keeps (f f₁ : (F.setting C C').Func) : Prop where
  (hid : f₁.hid = f.hid) (known : f₁.known = f.known)
  fresh : ∀ rid, f.records rid = none → f₁.records rid = none
  records : ∀ rid B, f.records rid = some B → ∃ B₁, f₁.records rid = some B₁ ∧ B₁.x = B.x ∧ B₁.req = B.req ∧ (B.first ≠ none → B₁.first = B.first)
  bound : ∀ j m rid, Bound f j m rid → Bound f₁ j m rid
namespace Keeps
variable (K : Keeps f f₁)
include K
theorem knownAt : Over.knownAt f₁ = Over.knownAt f := funext fun P => funext fun rid => by simp only [Over.knownAt, K.known]
theorem up {rid o} (h : Recorded X f rid o) : Recorded X f₁ rid o := by
  obtain ⟨B, t, a, b, d⟩ := h
  obtain ⟨B₁, a₁, x, -⟩ := K.records rid B a
  exact ⟨B₁, t, a₁, x.trans b, d⟩
theorem down {rid o} (h : Recorded X f₁ rid o) : Recorded X f rid o := by
  obtain ⟨B₁, t, a₁, b, d⟩ := h
  rcases a : f.records rid with _ | B
  · cases (K.fresh rid a).symm.trans a₁
  · obtain ⟨B₂, a₂, x, -⟩ := K.records rid B a
    obtain rfl := Option.some.inj (a₂.symm.trans a₁)
    exact ⟨B, t, a, x.symm.trans b, d⟩
end Keeps
theorem Keeps.of_grows (G : Grows f f₁) : Keeps f f₁ := ⟨G.hid, G.known, G.fresh, G.records, G.bound⟩

/-- The relation after a step of the batches. -/
theorem rel_frame (R : Rel X g key c υ ω (s, m, f) (r, w)) (S : Sound X f₁) (T : Twin c f₁ f₁') (K : Keeps f f₁) {σ : p.Party → ℕ} (e : σ = f₁.count) :
    Rel X g key c υ ω ({ s with salts := σ }, m₁, f₁) ({ r with mem := m₁.1, sim := m₁.2, func := f₁', home := { r.home with salts := σ } }, w) where
  linked := by have := R.linked; rwa [← show f₁.hid = f.hid from K.hid] at this
  sim := rfl
  sound := S
  twin := T
  copied := { R.copied with salts := rfl }
  noted := {
    salts := e
    fixed := by have := R.noted.fixed; rwa [← show f₁.known = f.known from K.known] at this
    known := fun h => by
      have := R.noted.known (by rwa [show f₁.known = f.known from K.known] at h)
      rwa [← K.knownAt] at this
    runs := fun j n rid o h => let ⟨a, b, d⟩ := R.noted.runs j n rid o h; ⟨K.up a, K.bound _ _ _ b, d⟩
    has := fun j y h => let ⟨rid, o, a, b⟩ := R.noted.has j y h; ⟨rid, o, K.up a, b⟩
    takers := fun b l h => let ⟨rid, o, a, d⟩ := R.noted.takers b l h; ⟨rid, o, K.up a, d⟩ }
  stocked := {
    made := R.stocked.made
    recorded := fun rid o h => R.stocked.recorded rid o (K.down h)
    values := by have := R.stocked.values; rwa [← K.knownAt] at this }
  fronts := { R.fronts with
    named := fun y n h => by
      obtain ⟨rid, o, a, B, d, z, h₁, h₂, h₃, h₄, h₅, h₆⟩ := R.fronts.named y n h
      obtain ⟨B₁, a₁, -, q, fi⟩ := K.records rid B h₂
      refine ⟨rid, o, a, B₁, d, z, K.up h₁, a₁, (fi (by rw [h₃]; nofun)).trans h₃, h₄, ?_, h₆⟩
      rw [q, show knownAt (F := F) f₁ = _ from K.knownAt]; exact h₅ }
  desks := { R.desks with }
theorem rel_grows (R : Rel X g key c υ ω (s, m, f) (r, w)) (S : Sound X f₁) (T : Twin c f₁ f₁') (G : Grows f f₁) :
    Rel X g key c υ ω (s, m₁, f₁) ({ r with mem := m₁.1, sim := m₁.2, func := f₁' }, w) := by
  have := rel_frame (m₁ := m₁) R S T (.of_grows G) (σ := s.salts) (R.noted.salts.trans G.count.symm)
  rwa [show ({ r.home with salts := s.salts } : Home Y) = r.home by rw [← show r.home.salts = s.salts from R.copied.salts]] at this

theorem move_stage (G : Y.firm.Front) (j b st j' b') : (G.move j b st).stage j' b' = if j' = j ∧ b' = b then st else G.stage j' b' := by
  by_cases e : j' = j
  · subst e; simp [Front.move, update_apply]
  · simp [Front.move, e]
/-- The relation after a lock, which the game of the holders does not see yet. -/
theorem rel_lock {e : Eng E} (R : Rel X g key c υ ω (s, e) (r, w)) {j b} (h : s.front.stage j b = .fresh) (L U) :
    Rel X g key c υ ω ({ s with leaf := L, front := s.front.move j b .locked, under := U }, e)
      ({ r with home := { r.home with front := r.home.front.move j b .locked, leaf := L, under := U } }, w) where
  linked := R.linked
  sim := R.sim
  sound := R.sound
  twin := R.twin
  copied := { R.copied with
    under := rfl, leaf := rfl
    stage := by
      show update r.home.front.stage j (update (r.home.front.stage j) b .locked) = update s.front.stage j (update (s.front.stage j) b .locked)
      rw [show r.home.front.stage = s.front.stage from R.copied.stage] }
  noted := { R.noted with }
  stocked := { R.stocked with }
  fronts := { R.fronts with
    stage := fun j' b' => by
      have old := R.fronts.stage j' b'
      show (_ ∨ _ → _) ∧ (_ ↔ (s.front.move j b .locked).stage j' b' = _) ∧ (_ ↔ (s.front.move j b .locked).stage j' b' = _)
      simp only [move_stage]
      split_ifs with q
      · obtain ⟨rfl, rfl⟩ := q
        have : w.1.stage j' b' = .fresh := old.1 (.inl h)
        simp [this]
      · exact old
    audits := fun j' b' K a q => R.fronts.audits j' b' K a (by
      have q : (s.front.move j b .locked).stage j' b' = .passed := q
      rw [move_stage] at q; split_ifs at q; exact q)
    chose := fun j' b' q => R.fronts.chose j' b' (by
      have q : (s.front.move j b .locked).stage j' b' = .passed := q
      rw [move_stage] at q; split_ifs at q; exact q)
    has := fun j' y q => by
      have old := R.fronts.has j' y q
      have same : (s.front.move j b .locked).stage j' (Y.batch y) = s.front.stage j' (Y.batch y) := by
        rw [move_stage, if_neg]
        rintro ⟨rfl, rfl⟩; exact old.2.2.1 h
      show _ ∧ _ ∧ (s.front.move j b .locked).stage j' (Y.batch y) ≠ _ ∧ (s.front.move j b .locked).stage j' (Y.batch y) ≠ _ ∧
        ∃ n, _ ∧ _ ∧ ∀ a, _ → ((s.front.move j b .locked).stage j' (Y.batch y) = _ ∨ _ → _) ∧ _
      rw [same]; exact old }
  desks := { R.desks with }

end RobustTables.Batch.Over.Small
