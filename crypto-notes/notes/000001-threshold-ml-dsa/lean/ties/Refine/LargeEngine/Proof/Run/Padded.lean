import Refine.LargeEngine.Proof.Run.Facts
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A place by values stands in the last class or before another such place. -/
theorem last_kind {P : Plan} {r : ℕ} {c : Class} (hc : c ∈ classes P r) (h : c.kind = 2) : ∃ c ∈ (classes P r).getLast?, c.kind = 2 := by
  have kind : ∀ k ρ, ∀ c ∈ groupClasses P r k ρ, c.kind = k := fun k ρ c m => by
    unfold groupClasses at m
    dsimp only at m
    split at m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
    · split at m
      · cases m
      · obtain rfl := List.mem_singleton.1 m; rfl
  have all : ∀ k, ∀ c ∈ [Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P r k), c.kind = k := fun k c m => by
    obtain ⟨ρ, -, m⟩ := List.mem_flatMap.1 m; exact kind k ρ c m
  have e : classes P r = ([Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P r 0) ++ [Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P r 1)) ++
      [Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P r 2) := by
    rw [classes_eq, show List.range 3 = [0, 1, 2] from rfl]; simp only [List.flatMap_cons (x := (_ : ℕ)), List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [e] at hc ⊢
  have m : c ∈ [Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P r 2) := by
    rcases List.mem_append.1 hc with m | m
    · rcases List.mem_append.1 m with m | m <;> have := all _ c m <;> omega
    · exact m
  have ne := List.ne_nil_of_mem m
  rw [List.getLast?_append_of_ne_nil _ ne, List.getLast?_eq_some_getLast ne]
  exact ⟨_, rfl, all 2 _ (List.getLast_mem ne)⟩

theorem padded_holds : Padded := fun s k hP i hi => by
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.1 hi
  obtain ⟨h1, -, -, h2⟩ := (class_ok hc).steps i hi
  have ok := (hP.steps i h1).2.2.2.2
  intro st v
  have e : s.pads k = padsOf k s.round s.view := if_pos (v.imp_right fun ⟨t, w, e⟩ => last_kind hc (by rw [← h2, kindNumber]; erw [e]))
  refine ⟨e, by simp [e, padsOf], ?_⟩
  unfold Party.place
  change match st.kind with | .Gate _ => _ | .Lift .. => _ | .Values .. => _ at ok
  cases g : st.kind <;> simp only [g, reduceCtorEq, exists_false, or_false] at v ok ⊢
  · exact ⟨_, fun pads => by rw [Party.either, if_pos v]⟩
  · have z := ok.2.2.2.2.2.2.2.1.2 v
    exact ⟨_, _, fun pads => by simp only [Party.either, if_pos z]; rfl⟩
  · exact ⟨_, fun pads => rfl⟩

end Refine.LargeEngine
