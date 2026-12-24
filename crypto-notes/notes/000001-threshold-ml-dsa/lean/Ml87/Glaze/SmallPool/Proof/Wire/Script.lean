import Ml87.Glaze.Joined.Proof.Wire.Script
import Ml87.Glaze.SmallPool.Proof.Wire.Names
-- At the constants of ML-DSA-87.
/-! # The echoes of a run in their order, and moves of one run

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode Face World Crs Halt Next PartyProg Steps Echo Heard Results Var Quiet Moves next_bind next_quiet next_guard_bind fly_bind_run run_lift_bind)
open Moulin.Engine.Redraw (runAfter runAfter_same)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {a b : Lane (setup Γ C)}
theorem deep_pool {G : Setup} {A} (q : Pool A) (cells) : ∀ m t, Deep (m + 3) (q.rounds (S := G) cells m t)
  | 0, _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩
  | m + 1, _ => ⟨rfl, fun _ => deep_pool q cells m _⟩
theorem deep_layout (t : Moulin.Engine.Task (setup Γ C)) (cells g) : Deep ((pool t).R + 3) ((layout t).run cells g) := by
  rcases run_cases t cells g with e | e <;> rw [e]
  exacts [deep_none _, deep_pool ..]
/-- The echoes of the runs of a task. -/
def echoes (t : Moulin.Engine.Task (setup Γ C)) : List (Option Echo) := echoList ((pool t).R + 3)
theorem length_echoes (t : Moulin.Engine.Task (setup Γ C)) : (echoes t).length = (pool t).R + 10 := by simp [echoes, echoList]
/-- The run is at its place in the order of echoes. -/
structure Timed (a : Lane (setup Γ C)) : Prop where
  wait : ∀ e k, a.wait = some (e, k) → (echoes a.dg.1)[a.dg.2.length]? = some e ∧ ∀ r, Script ((echoes a.dg.1).drop (a.dg.2.length + 1)) (k r).run
  kept : a.kept ≠ none → past a.dg = 7
theorem Timed.after {F : Face (setup Γ C)} {μ : Mode F} {P z} (hk : a.kept = none) (h : Script ((echoes a.dg.1).drop a.dg.2.length) P) (hl : a.dg.2.length ≤ (echoes a.dg.1).length) (hz : Next P z) :
    Timed (runAfter μ a z) := by
  obtain ⟨-, e2, -⟩ := runAfter_same (μ := μ) a z
  rcases hl.eq_or_lt with l | l
  · rw [List.drop_eq_nil_of_le l.ge] at h
    obtain ⟨o, rfl⟩ := h z hz
    refine ⟨fun e k q => ?_, fun _ => by rw [e2, past, l, length_echoes]; push_cast; ring⟩
    rcases o with _ | κ
    · cases q
    · simp only [runAfter] at q; split at q <;> cases q
  · rw [List.drop_eq_getElem_cons l] at h
    obtain rfl | ⟨m, k, rfl, e, n⟩ := h z hz
    · exact ⟨nofun, fun q => absurd hk q⟩
    · exact ⟨fun _ _ q => by cases q; exact ⟨e ▸ List.getElem?_eq_getElem l, n⟩, fun q => absurd hk q⟩
theorem Timed.reply {F : Face (setup Γ C)} {μ : Mode F} {e k x g z} (h : Timed a) (hw : a.wait = some (e, k)) (hb : Took a b x) (hz : Next (k g).run z) : Timed (runAfter μ b z) :=
  Timed.after hb.kept (by rw [hb.dg]; exact (h.wait e k hw).2 g) (by rw [hb.dg]; exact (List.getElem?_eq_some_iff.1 (h.wait e k hw).1).1) hz
theorem timed_start {F : Face (setup Γ C)} {μ : Mode F} {t : Moulin.Engine.Task (setup Γ C)} {j x z} (ht : t.to = none) (hz : Next ((Moulin.Engine.scene (rules r) s t).party j x).run z) :
    Timed (runAfter μ (.fresh j t x) z) ∧ (runAfter μ (.fresh j t x) z).wait ≠ none := by
  have p := script_party (Moulin.Engine.scene (rules r) s t) ht (deep_layout t) j x
  refine ⟨Timed.after rfl p (Nat.zero_le _) hz, ?_⟩
  unfold Moulin.Engine.Scene.party Moulin.Engine.Scene.front at hz
  rw [LawfulMonad.bind_assoc, fly_bind_run] at hz
  cases hz; nofun
theorem Timed.drop (h : Timed a) : Timed { a with wait := none } := ⟨nofun, h.kept⟩
/-- The echo of a waiting run, by its place. -/
theorem Timed.echo {e k} (h : Timed a) (hw : a.wait = some (e, k)) : past a.dg ≤ 6 ∧ e ≠ some .four ∧ e ≠ some .final ∧ (e = some .three ↔ past a.dg = 5) := by
  have q := (h.wait e k hw).1
  have lt := (List.getElem?_eq_some_iff.1 q).1
  rw [length_echoes] at lt
  unfold past
  generalize a.dg.2.length = n at q lt ⊢
  simp only [echoes, echoList] at q
  generalize (pool a.dg.1).R = R at q lt ⊢
  rcases n with _ | _ | _ | n
  iterate 3 cases q; exact ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at q
  by_cases c : n < R + 3
  · rw [List.getElem?_append_left (by simpa using c), List.getElem?_replicate, if_pos c] at q
    cases q; exact ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩
  rw [List.getElem?_append_right (by simpa using c), List.length_replicate] at q
  obtain ⟨i, rfl⟩ : ∃ i, n = R + 3 + i := ⟨n - (R + 3), by omega⟩
  rw [Nat.add_sub_cancel_left] at q
  rcases i with _ | _ | _ | _ | i <;> cases q
  exacts [⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩, ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩, ⟨by omega, nofun, nofun, iff_of_true rfl (by omega)⟩,
    ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩]
end Glaze.Game.Joined.OnEngine.Squares

namespace Glaze.Game.Joined.OnEngine.Wire.Squares
export OnEngine.Squares (Timed.echo deep_layout length_echoes echoes Timed.kept Timed timed_start Timed.after Timed.reply Timed.wait Timed.drop)
end Glaze.Game.Joined.OnEngine.Wire.Squares
