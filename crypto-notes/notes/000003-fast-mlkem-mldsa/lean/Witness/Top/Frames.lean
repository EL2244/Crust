import TCB.Frames
/-! # Programs without a bound on the stack -/
namespace PQ.Frames
open NistP.Edge

def one (body : Code) : Program := ⟨[("fastpq_f_t", ⟨1, 2, body⟩)], []⟩

theorem unbounded : ∀ c ∈ [Code.alloca (.num 8), .scope 1 (.get 0) 1 .unset,
    .call (.get 0) .nil, .set 1 (.fn "g"), .call (.fn "g") (.arg (.fn "h") .nil), .loop (.seq .unset (.alloca (.num 8))) .brk],
    ∀ out d, ¬Fits (one c) out d := by
  intro c m out d h
  obtain ⟨n, e, -⟩ := h.2 _ (List.mem_singleton_self _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> cases e

theorem recursive (out d) : ¬Fits (one (.call (.fn "fastpq_f_t") .nil)) out d := fun h => by
  obtain ⟨n, e, l⟩ := h.2 _ (List.mem_singleton_self _)
  cases e; simp only at l; omega

theorem mutual_recursion (out d) : ¬Fits ⟨[("f", ⟨0, 0, .call (.fn "g") .nil⟩), ("g", ⟨0, 0, .call (.ite (.num 1) (.fn "h") (.fn "f")) .nil⟩)], []⟩ out d :=
  fun h => by
    obtain ⟨n, e, l⟩ := h.2 _ List.mem_cons_self
    obtain ⟨k, e', l'⟩ := h.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases e; cases e'; simp only at l l'; omega

/-- 500 bytes and a routine do not fit in 1 KiB; a name that is not defined has no bound. -/
theorem deep : ¬Below (one (.scope 1 (.num 500) 1 (.call (.fn "g") .nil))) (fun _ => 528) "t" [("f", 1)] := fun ⟨d, h, k⟩ => by
  obtain ⟨n, e, l⟩ := h.2 _ (List.mem_singleton_self _)
  have a : d "fastpq_f_t" ≤ 1024 := (k _ (List.mem_singleton_self _)).2
  have := h.1 "g"
  cases e; simp only at l this; omega

theorem missing : ¬Below (one .unset) (fun _ => 528) "t" [("g", 1)] := fun ⟨_, _, k⟩ =>
  absurd (k _ (List.mem_singleton_self _)).1 (by decide +kernel)

end PQ.Frames
