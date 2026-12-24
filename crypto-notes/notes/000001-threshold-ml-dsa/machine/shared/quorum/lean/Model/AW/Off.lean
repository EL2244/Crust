import Model.AW.Upto
import Model.PM.End
/-! Programs that ask no point of Lk run alike on tables that agree off Lk. -/
namespace E2E.AW
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT
variable {α β : Type}

theorem Off.bind {T : Prog Bytes Y α} (h : Off T) {f : α → Prog Bytes Y β} (e : ∀ a, Off (f a)) : Off (T.bind f) := by
  induction T with
  | ret a => exact e a
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem Off.le {T : Prog Bytes Y α} (h : Off T) (f g : α × Table Bytes Y → Rat) : ∀ τ ρ : Table Bytes Y, (∀ x, ¬ Lk x → look τ x = look ρ x) →
    (∀ a τ' ρ', (∀ x, ¬ Lk x → look τ' x = look ρ' x) → (∀ x, Lk x → look τ' x = look τ x) → f (a, τ') ≤ g (a, ρ')) →
    (T.run (lazy (univ Y)) τ).E f ≤ (T.run (lazy (univ Y)) ρ).E g := by
  induction T with
  | ret a => intro τ ρ c e; simp only [run, E_pure]; exact e a _ _ c fun _ _ => rfl
  | coin d k ih => intro τ ρ c e; simp only [run, E_bind]; exact E_mono _ fun b => ih b (h b) τ ρ c e
  | ask x k ih =>
    intro τ ρ c e
    simp only [run, E_bind, lazy, c x h.1]; split
    · simp only [E_pure]; exact ih _ (h.2 _) τ ρ c e
    · simp only [E_map]
      refine E_mono _ fun y => ih y (h.2 y) _ _ (fun z q => by simp only [look, c z q]) fun a τ' ρ' p q => e a τ' ρ' p fun z w => ?_
      rw [q z w]; exact if_neg fun v : x = z => h.1 (v ▸ w)
theorem off_of {T : Prog Bytes Y α} (h : Asks (fun x => x.length ≠ 52) T) : Off T := by
  induction T with
  | ret a => trivial
  | ask x k ih => exact ⟨fun z => h.1 z.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem use_lk {u : Nat} (hu : u < 8) {k : List FP} (l : k.length = 10) {x} (m : x ∈ usePts u k) : Lk x := by
  have s : (six k).length = 50 := by unfold six; rw [length_flat _ _ 5 fun _ => by simp [tab], l]
  unfold usePts tab at m
  split at m <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 m <;> simp only [Lk, encRespPt, partPt, List.length_append, List.length_cons, s, List.cons_append,
    List.headD_cons, List.length_nil, true_and] <;> omega
theorem g_off (ψ j) : ¬ Lk (gPt ψ j) := fun h => absurd h.2 (by simp [gPt])

end E2E.AW
