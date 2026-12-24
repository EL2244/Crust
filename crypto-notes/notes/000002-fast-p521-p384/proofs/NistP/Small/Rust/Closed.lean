import NistP.Small.Rust.Watch
/-! # The statements on time and on what is left, with the public key and the signature taken as secret -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Taint NistP.Small.Rust

variable (b : Build) (cpu a n : ℕ)
/-- From the stack on, or (Rust, which leaves a copy of the result among its local objects) from the work area on. -/
def since (stacked : Bool) : ℕ := results (b.D cpu) a + if stacked then 0 else 8 * stack a + bytes a
/-- As the first part of `Watched`, under machines whose output may depend on the secrets; only the status is known. -/
def Closed (stacked : Bool) (P : Program) : Prop :=
  ∀ X, Machine X "fastp_machine" false → Alike P X (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (since b cpu a stacked) (told (b.D cpu) a n .kept)
def closing (stacked : Bool) (P : Program) : Step.Job :=
  Step.alike P "fastp_machine" false (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (since b cpu a stacked) (toldAt (b.D cpu) a n .kept (inputs (b.D cpu) a n))
theorem closed {b cpu a n st P} (ha : a = 0 ∨ a = 2 ∨ a = 1 ∨ a = 5) (h : Step.Walks P [closing b cpu a n st P]) : Closed b cpu a n st P := by
  refine fun _ => h.alike (.head _) fun r hr o h1 h2 _ => ?_
  unfold toldAt at hr; unfold told
  split
  · rw [if_pos ‹_›] at hr; cases List.mem_singleton.1 hr; simp at h1 ⊢; omega
  · rw [if_neg ‹_›] at hr
    rcases ha with rfl | rfl | rfl | rfl <;> simp at hr ⊢ <;> rcases hr with rfl | rfl <;> simp at h1 h2 <;> omega
/-- public_key, and sign on digests of 0, 64 and 128 bytes. -/
def some' (cpu : ℕ) : List (ℕ × ℕ × ℕ) := [(cpu, 0, 0), (cpu, 2, 0), (cpu, 2, 64), (cpu, 2, 128)]
theorem allClosed {b : Build} {u st P} (h : Step.All (some' u) P fun x P => [closing b x.1 x.2.1 x.2.2 st P]) : ∀ x ∈ some' u, Closed b x.1 x.2.1 x.2.2 st (P x) :=
  fun x hx => closed (by simp only [some', List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp) (h x hx)
/-- With ecdh and ecdh_prepared. -/
def six (cpu : ℕ) : List (ℕ × ℕ × ℕ) := some' cpu ++ [(cpu, 1, 0), (cpu, 5, 0)]
theorem sixClosed {b : Build} {u st P} (h : Step.All (six u) P fun x P => [closing b x.1 x.2.1 x.2.2 st P]) : ∀ x ∈ six u, Closed b x.1 x.2.1 x.2.2 st (P x) :=
  fun x hx => closed (by simp only [six, some', List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (h x hx)

end NistP.Small.Watch
