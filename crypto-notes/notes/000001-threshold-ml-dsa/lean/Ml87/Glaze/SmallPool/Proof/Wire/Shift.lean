import Ml87.Glaze.Joined.Proof.Wire.Shift
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Script
import Ml87.Glaze.SmallPool.Proof.Wire.Below
-- At the constants of ML-DSA-87.
/-! # A step that moves one run at most, whatever carries its messages

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
open Moulin.Engine (Mode World Crs Moves Outputs)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w w' : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {c : ℕ} {a b : Lane (setup Γ C)} {p : Late Γ}

variable (r s) in
/-- From `w` to `w'` no run but `c` moves, it takes one reply at most, and new runs have taken none. -/
structure Shift (c : Option ℕ) (w w' : World (setup Γ C)) : Prop where
  orderly : Orderly (rules r) s w'
  timed : ∀ a ∈ w'.runs, Timed a
  old : ∀ (c' : ℕ) a, w.runs[c']? = some a → ∃ b, w'.runs[c']? = some b ∧ a.Later b ∧ (∀ σ, Stands (rules r) s σ a → Stands (rules r) s σ b) ∧ (c ≠ some c' → b = a) ∧ past b.dg ≤ past a.dg + 1
  new : ∀ (c' : ℕ) b, w'.runs[c']? = some b → w.runs[c']? = none → b.dg.2 = []
theorem Shift.same {c} (o : Orderly (rules r) s w') (t : ∀ a ∈ w.runs, Timed a) (e : w'.runs = w.runs) : Shift r s c w w' :=
  ⟨o, e ▸ t, fun _ a h => ⟨a, e ▸ h, .refl a, fun _ q => q, fun _ => rfl, by omega⟩, fun _ _ h q => by rw [e, q] at h; cases h⟩
theorem Sat.shift {c' y n u} (h : Sat r s p y a n u) (la : a.Later b) (st : ∀ σ, Stands (rules r) s σ a → Stands (rules r) s σ b) (hw : n.1 < 3 → b = a) (_ : c' = c) : Sat r s p y b n u := by
  obtain ⟨σ, q, e⟩ := h.shares
  obtain ⟨e₁, e₂, e₃, e₄⟩ := kept_later (r := r) (s := s) la h.listed σ
  exact ⟨la.seat.trans h.party, ⟨σ, st σ q, e.trans e₁.symm⟩, h.truth.trans e₂.symm, h.listed.trans e₃, h.count, fun q => hw q ▸ h.waits q, h.heard.trans e₄, h.links⟩
theorem Seated.shift {c} (h : Seated r s z fed w l tab) (m : Shift r s c w w') (ht : ∀ c' ∈ c, ∀ a, w.runs[c']? = some a → past a.dg ∉ Set.Icc 0 2 ∨ a.wait = none) :
    Seated r s z fed w' l tab := by
  have stay {c' : ℕ} {a} (ha : w.runs[c']? = some a) (p : past a.dg ∈ Set.Icc 0 2) {b} (hb : w'.runs[c']? = some b) : b = a := by
    obtain ⟨_, hb', la, -, same, -⟩ := m.old c' a ha
    cases hb.symm.trans hb'
    by_cases e : c = some c'
    · exact la.done ((ht c' e a ha).resolve_left (not_not.2 p))
    · exact same e
  refine ⟨m.orderly, fun c' q => ⟨?_, (h.ready c' q).2⟩, fun y c' q => ?_, h.once, h.free, fun c' b hb q => ?_, h.idle, h.pools⟩
  · obtain ⟨a, ha, u⟩ := (h.ready c' q).1
    obtain ⟨b, hb, -⟩ := m.old c' a ha
    exact ⟨a, stay ha (by rw [u.1]; simp) hb ▸ hb, u⟩
  · obtain ⟨p, a, e, ha, tk, u⟩ := h.seat y c' q
    obtain ⟨b, hb, la, st, -⟩ := m.old c' a ha
    exact ⟨p, b, e, hb, la.task ▸ tk, u.shift la st (fun n => stay ha (by rw [(u.waits n).1]; exact ⟨by omega, by omega⟩) hb) (rfl (a := c'))⟩
  · rcases ha : w.runs[c']? with _ | a
    · have := m.new c' b hb ha; unfold past at q; rw [this] at q; simp at q; omega
    obtain ⟨_, hb', -, -, -, le⟩ := m.old c' a ha
    cases hb.symm.trans hb'
    by_cases p : past a.dg ∈ Set.Icc 0 2
    · exact h.held c' a ha (stay ha p hb ▸ q)
    · exact h.held c' a ha (by simp only [Set.mem_Icc] at p; omega)
/-- A member's call reaches its run. -/
theorem Seated.reached (h : Seated r s z fed w l tab) {y x} {x' : Moulin.Engine.Common (setup Γ C)} {vals : Option (List Moulin.Fp)} (q : z.seat y = some c) (e : l y.1 = some p)
    (hx : (spoken p y.1 y.2)[(fed y).1]? = some x) (m : Shift r s (some c) w w') (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b) (hv : x'.body.vals = said x) (dg : b.dg = (a.dg.1, x' :: a.dg.2))
    (alive : past a.dg ≤ 1 → b.wait ≠ none) (msg : past a.dg = 1 → ∀ σ, Stands (rules r) s σ a → vals = some ((linking a.dg (said x)).map (portion a.dg.1 a.party σ))) :
    Seated r s z (update fed y ((fed y).1 + 1, if isOpen x then vals.map (linksIn · p.order.quartets) else (fed y).2)) w' l tab := by
  obtain ⟨_, _, e', ha', tk, sat⟩ := h.seat y c q
  cases e.symm.trans e'; cases ha.symm.trans ha'
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have shape := (h.tidy e).spoken y.1 y.2
  have n3 : (fed y).1 < 3 := by rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at lt <;> simp at lt <;> omega
  obtain ⟨pa, hw⟩ := sat.waits n3
  obtain ⟨σ, st, eσ⟩ := sat.shares
  have other {c' a'} (n : c' ≠ c) (ha' : w.runs[c']? = some a') : w'.runs[c']? = some a' := let ⟨_, q, _, _, same, _⟩ := m.old c' a' ha'; same (by simpa using n.symm) ▸ q
  refine ⟨m.orderly, fun c' q' => ⟨?_, (h.ready c' q').2⟩, fun y' c' q' => ?_, h.once, fun y' q' => ?_, fun c' b' hb' q' => ?_, h.idle, h.pools⟩
  · obtain ⟨⟨a', ha', v⟩, un⟩ := h.ready c' q'
    exact ⟨a', other (fun n => un y (n ▸ q)) ha', v⟩
  · by_cases n : y' = y
    swap
    · obtain ⟨p', a', e', ha', v⟩ := h.seat y' c' q'
      exact ⟨p', a', e', other (fun m => n (h.once _ _ _ (m ▸ q') q)) ha', by rwa [update_of_ne n]⟩
    subst n; cases q.symm.trans q'
    obtain ⟨_, hb', la, keep, -⟩ := m.old c a ha
    cases hb.symm.trans hb'
    obtain ⟨e₁, e₂, e₃, -⟩ := kept_later (r := r) (s := s) la sat.listed σ
    have len : ((spoken p y'.1 y'.2).take (fed y').1).length = (later a.dg).length := by
      have := length_later sat.listed; rw [List.length_take, min_eq_left sat.count]; omega
    refine ⟨p, b, e, hb, la.task ▸ tk, ?_⟩
    rw [update_self]
    refine ⟨la.seat.trans sat.party, ⟨σ, keep σ st, eσ.trans e₁.symm⟩, sat.truth.trans e₂.symm, sat.listed.trans e₃, lt, fun m => ⟨?_, alive ?_⟩, ?_, ?_⟩
    · rw [dg, past_cons, pa]; rfl
    · dsimp only at m; omega
    · rw [dg, later_cons sat.listed, List.take_add_one, hx, List.map_append, sat.heard.eq_of_length (by rw [List.length_map, len]), hv]; rfl
    · have ord : p.order = order a.dg.1 := by obtain ⟨_, q₁, -, q₂, -⟩ := h.pools _ _ tk; cases e.symm.trans q₁; exact q₂
      have lk := sat.links
      rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨v, o, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at hx <;> rcases n : (fed y').1 with _ | _ | _ | _ <;> rw [n] at hx lk pa <;> cases hx <;>
        first
        | exact lk
        | (simp only [isOpen, msg pa σ st, Option.map_some, linksOf, o, eσ, holding, portion_eq, ord, le_refl, if_true]
           exact congrArg some (Pool.links_in (wanted a.dg) ..))
  · have n : y' ≠ y := by rintro rfl; rw [q] at q'; cases q'
    rw [update_of_ne n]; exact h.free y' q'
  · by_cases n : c' = c
    · exact ⟨y, n ▸ q⟩
    rcases ha' : w.runs[c']? with _ | a'
    · have := m.new c' b' hb' ha'; unfold past at q'; rw [this] at q'; simp at q'; omega
    · exact h.held c' a' ha' (Option.some.inj ((other n ha').symm.trans hb') ▸ q')
attribute [local irreducible] code outputs later in
theorem Seated.closed (h : Seated r s z fed w l tab) (ha : w.runs[c]? = some a) (g : Shut w a) {κ id v} (hk : κ ∈ a.kept) (out : κ.out = some ⟨code (α := Sid × Transcript Γ) (id, v), outputs a.dg⟩)
    (e : l id = some p) {j} (hj : j ∈ a.dg.1.old \ C) : z.seat (id, j) ≠ none ∧ p.vouched j = some v ∧ (fed (id, j)).1 = 3 ∧
      (tab (id, j)).1 = quartetAt ((outputs a.dg).map (portion a.dg.1 j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)))) := by
  obtain ⟨b, hb, rfl, dg, kb⟩ := g j hj
  obtain ⟨κ', kb⟩ := Option.isSome_iff_exists.1 kb
  obtain ⟨c', hb'⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨id₁, p₁, v₁, -, q₁, -, e₁, u₁, f₁, t₁, -, -, -, n₁, l₁, -⟩ := h.ended hb' kb
  have run : w.run a.dg b.party = some b := dg ▸ Moulin.Engine.Redraw.run_self h.world.sane hb fun q => by simp [later, heardIn, q] at l₁
  obtain ⟨id₂, p₂, v₂, -, -, -, -, -, -, -, -, -, o₂, n₂, l₂, -⟩ := h.ended ha hk
  have c₂ : code (id, v) = code (id₂, v₂) := congrArg Moulin.Engine.Results.told (Option.some.inj (out.symm.trans o₂))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₂)
  rw [dg] at l₁ n₁
  have c₁ : code (id₁, v₁) = code (id, v) := List.append_inj_right (Option.some.inj (l₁.symm.trans l₂)) (by rw [(flat_links _).1, (flat_links _).1, n₁, n₂])
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₁)
  cases e.symm.trans e₁
  exact ⟨by rw [q₁]; nofun, u₁, f₁, by rw [t₁, holding, dg, run, Option.bind_some, kb]; rfl⟩
end Glaze.Game.Joined.OnEngine.Squares

namespace Glaze.Game.Joined.OnEngine.Wire.Squares
export OnEngine.Squares (Seated.reached Seated.shift Shift.orderly Shift.timed Shift.new Shift.old Shift Seated.closed Shift.same Sat.shift)
end Glaze.Game.Joined.OnEngine.Wire.Squares
