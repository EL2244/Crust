import Refine.LargeEngine.Proof.OnCheck.Kit
/-! # What the calls keep of each role -/
noncomputable section
namespace Refine.LargeEngine.Checks
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)

variable {P : Plan} {pts : List Vector} {me l : ℕ} {g : Bytes} {c : Proving}

/-- The ring and the test of a role. -/
def key (r : Role) : Ring × ℕ := (r.ring, r.test)
theorem mem_rows {i : ℕ} : i ∈ withRows P ↔ i < P.tests.val.length ∧ (testAt P i).rows.isSome := by simp [withRows]
theorem test_mem {i : ℕ} (h : i < P.tests.val.length) : testAt P i ∈ P.tests.val := by
  rw [testAt, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
theorem tests_iff : (c.map (·.test) = withRows P ∧ ∀ r ∈ c, r.ring = (testAt P r.test).ring) ↔
    c.map key = (withRows P).map fun i => ((testAt P i).ring, i) := by
  constructor
  · rintro ⟨e, h⟩
    rw [← e, List.map_map]
    exact List.map_congr_left fun r hr => Prod.ext (h r hr) rfl
  · intro e
    refine ⟨by simpa [Function.comp_def, key] using congrArg (List.map (·.2)) e, fun r hr => ?_⟩
    obtain ⟨i, -, p⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := key) hr)
    obtain ⟨p, rfl⟩ : (testAt P i).ring = r.ring ∧ i = r.test := Prod.ext_iff.1 p
    exact p.symm
theorem start_each (h : Proving.start P pts me g = some c) : List.Forall₂ (fun i r => ∃ S,
    Sided.start P pts me (testAt P i).ring i g = some S ∧ r = ⟨_, i, S⟩) (withRows P) c :=
  (mapM_some h).imp fun _ _ k => by
    obtain ⟨S, e, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨S, e, rfl⟩
theorem start_key (h : Proving.start P pts me g = some c) : c.map key = (withRows P).map fun i => ((testAt P i).ring, i) := by
  have := start_each h
  generalize withRows P = w at this
  clear h
  induction this with
  | nil => rfl
  | cons p _ ih => obtain ⟨S, -, rfl⟩ := p; simp [key, ih]
theorem level_key : (c.level P pts me l).2.map key = c.map key := by
  rw [Proving.level, List.map_map]
  exact List.map_congr_left fun r _ => by dsimp only [Function.comp]; split <;> rfl
theorem take_cons {r : Role} {v : List Vector} {y} (h : Proving.takeLevel P pts me l g (r :: c) v = some y) :
    if HasLevel P l r then ∃ x z, r.state.takeLevel P pts me l (v.headD none).grid g = some x ∧ c.takeLevel P pts me l g v.tail = some z ∧
      y = (x.1 && z.1, { r with state := x.2 } :: z.2) else ∃ z, c.takeLevel P pts me l g v = some z ∧ y = (z.1, r :: z.2) := by
  rw [Proving.takeLevel] at h
  split <;> rename_i hl
  · rw [if_pos hl] at h
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, e', h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨x, z, e, e', (Option.some.inj h).symm⟩
  · rw [if_neg hl] at h
    obtain ⟨z, e, h⟩ := Option.map_eq_some_iff.1 h
    exact ⟨z, e, h.symm⟩
theorem takeLevel_key : ∀ {c : Proving} {v : List Vector} {y}, c.takeLevel P pts me l g v = some y → y.2.map key = c.map key
  | [], _, _, h => by obtain rfl := Option.some.inj h; rfl
  | r :: c, v, y, h => by
    have := take_cons h
    split at this
    · obtain ⟨x, z, -, e, rfl⟩ := this
      exact congrArg (key r :: ·) (takeLevel_key e)
    · obtain ⟨z, e, rfl⟩ := this
      exact congrArg (key r :: ·) (takeLevel_key e)
theorem level_snoc (r : Role) : Proving.level P pts me (c ++ [r]) l = let (y, z) := (c.level P pts me l, r.state.level P pts me r.test l)
    if HasLevel P l r then (y.1 ++ [some (r.ring, z.1)], y.2 ++ [{ r with state := z.2 }]) else (y.1, y.2 ++ [r]) := by
  unfold Proving.level
  dsimp only
  split <;> simp [*]
theorem form_each {y : List Vector} (h : formPoints P pts me g = some y) : List.Forall₂ (fun i v => ∃ x, v = some ((testAt P i).ring, x) ∧
    if (testAt P i).rows.isSome then formOf P pts me (testAt P i).ring i g = some x else x = sumsOf P pts (testAt P i).ring i g)
    (List.range P.tests.val.length) y :=
  (mapM_some h).imp fun i _ k => by
    obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 k
    refine ⟨x, rfl, ?_⟩
    split <;> rename_i hr
    · rwa [if_pos hr] at e
    · rw [if_neg hr] at e; exact (Option.some.inj e).symm

end Refine.LargeEngine.Checks
