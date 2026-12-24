import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairRunHeard
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawLog
-- A copy of `MoulinUnaided.Proof.Shared.RedrawPairRunHeard`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}

variable {w w' : World G} {c : ℕ} {a a' : Run G} {e : Option Echo} {r : Common G}
theorem wait_facts (h : Reach ρ S (mode (F := F) ρ S π i u false) w) (ha : w.runs[c]? = some a) {k}
    (hw : a.wait = some (e, k)) : (e = some .one ↔ a.dg.2.length = 1) ∧ ∀ got,
      (∀ m k', Next (k got).run (.inr (m, k')) → m.echo = some .one → a.dg.2 = []) ∧
      ∀ κ, Next (k got).run (.inl (some κ)) → a.dg.2 ≠ [] ∧
        (c = i → a.Leads → ∀ v, κ.σ (.inl v) = u.1 v - cell (a.parts ρ (S a.dg.1) (.ph v.1)) v.2) := by
  obtain ⟨hs, L⟩ := logged h ha
  obtain ⟨m, rfl, hp, ob⟩ := L.wait e k hw
  refine ⟨L.length ▸ hp.1.2.1, fun got => ⟨fun m' k' n e1 => ?_, fun κ n => ?_⟩⟩
  · have := ((ob got).next n).1.2.1.1 e1
    rw [List.length_append, L.length] at this
    exact List.length_eq_zero_iff.1 (by simpa using this)
  · obtain ⟨y₁, h1, y₂, h2, -, -, -, fr⟩ := ((ob got).next n κ rfl).1
    have two := (List.getElem?_eq_some_iff.1 (Option.mem_def.1 h2)).1
    simp only [List.length_append, List.length_singleton] at two
    refine ⟨List.ne_nil_of_length_pos (by rw [← L.length]; omega), fun e l v => ?_⟩
    rw [Option.mem_def, List.getElem?_append_left (by omega)] at h1
    obtain ⟨p, ⟨y, hy, body⟩, rest, -⟩ := L.past 0 y₁.1 y₁.2 h1
    rw [fr u.1 (by simp [freshOf, e, l]), body, rest, p.2.1 (by simp), Run.parts, Run.sums, List.getLast?_eq_head?_reverse,
      List.head?_eq_getElem?, Option.mem_def.1 hy]
    rfl
variable {b b' : Bool} {off : Dealt} (hl : Linked ρ i u u' w w') (t : Redraw.Rel ρ i u u' c a a') (hr : w.Admits c a e r)
include hl t hr
theorem heard_eq : w'.heard (mode (F := F) ρ S π i u' b') a' e r off =
    { w.heard (mode (F := F) ρ S π i u b) a e r off with
      given := if e = some .one then (w.heard (mode (F := F) ρ S π i u b) a e r off).given +
        if Under i a.dg then shift ρ u u' a.dg.1 (some a.party) else 0 else a'.given, wait := a'.wait, kept := a'.kept } := by
  have rd : World.read (π a'.dg.1) w' a' r = World.read (π a.dg.1) w a r := by rw [t.dg]; exact hl.read r t
  simp only [World.heard, hybrid, rd]
  rw [t.same]
  by_cases e1 : e = some .one
  · simp only [if_pos e1, hl.seals (hr.2 _ e1).near, add_assoc]
  · simp only [if_neg e1]
theorem got_eq (held g) : w'.got (mode (F := F) ρ S π i u' b') a' e r held off g =
    { w.got (mode (F := F) ρ S π i u b) a e r held off g with
      given := (w'.heard (mode (F := F) ρ S π i u' b') a' e r off).given } := by
  simp only [World.got, hl.coin, t.dg]
  rw [heard_eq (b := b) hl t hr]
end MoulinUnaided.Engine.Shared.Redraw
