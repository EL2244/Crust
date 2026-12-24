import Common.Hops.Statement.Reduction
import Common.Tools.Prog
import Quantum.Lift.Proof.Layers
/-! # A wider group of answers, and codes by type -/
noncomputable section
namespace Common.Hop.Widen
open Classical Function Quantum Quantum.Unrolled
variable {Q α : Type} {R : Q → Type} {S : Regs} (G : Type) [Fintype G] [AddCommGroup G]

theorem shift_beside (l : Finset (Fin S.K)) (v : S.X → S.V) (ψ : S.Basis → ℂ) :
    shift (S := wider G S) l (fun x => (v x, 0)) (Unrolled.beside (split G) 0 ψ) = Unrolled.beside (split G) 0 (shift l v ψ) := by
  funext z
  have a : (fun i => (if i ∈ l then z.2.1 i - (v (z.1 i), 0) else z.2.1 i).2) = fun i => (z.2.1 i).2 :=
    funext fun i => by split <;> simp
  have b : (fun i => (if i ∈ l then z.2.1 i - (v (z.1 i), 0) else z.2.1 i).1) =
      fun i => if i ∈ l then (z.2.1 i).1 - v (z.1 i) else (z.2.1 i).1 := funext fun i => by split <;> simp
  simp only [shift, Unrolled.beside, split, Equiv.coe_fn_mk, a, b]
  congr
theorem shadow_pad (t : Tree S Q R α) (ψ : S.Basis → ℂ) : (pad G t).shadow (Unrolled.beside (split G) 0 ψ) = t.shadow ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r ψ)
  | act m op k ih => simp only [pad, Tree.shadow, born_widen, widen_mulVec, ih]
  | layer l f k ih =>
    have e : every (S := wider G S) (fun x => (fun v => (v, (0 : G))) <$> f x) = (fun v x => (v x, (0 : G))) <$> every f := by
      unfold every
      rw [each_map (fun n => f ((Fintype.equivFin S.X).symm n)) fun _ v => (v, (0 : G))]
      exact (Functor.map_map ..).trans (Functor.map_map (fun v x => v (Fintype.equivFin S.X x)) (fun v x => (v x, (0 : G)))
        (each _ fun n => f ((Fintype.equivFin S.X).symm n))).symm
    rw [pad, Tree.shadow, Tree.shadow, e]
    exact (Law.map_bind ..).trans (congrArg _ (funext fun v => (congrArg _ (shift_beside G l v ψ)).trans (ih _)))
theorem caps_pad {o o' : Q → Bool} {enc : (x : Q) → R x → S.V} {t : Tree S Q R α} {q d h : ℕ} (c : t.Caps o' (Once o enc) q d h) :
    Tree.Caps (S := wider G S) o' (Once o fun x r => (enc x r, 0)) (pad G t) q d h := by
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r)⟩
  | act m op k ih => exact ⟨widen_keeps (split G) c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, c.2.1, c.2.2.1, ih c.2.2.2⟩
    obtain ⟨y, hy, e⟩ := c.1 x
    exact ⟨y, hy, by beta_reduce; rw [e]; rfl⟩
theorem shadow_padded {I : Type} (A : Quantum.Attacker I Q R α) : (padded G A).shadow = A.shadow :=
  funext fun _ => shadow_pad G _ _
theorem usual_padded {I : Type} {A : Quantum.Attacker I Q R α} {o enc q d h} (c : A.Usual o enc q d h) :
    (padded G A).Usual o (fun x r => (enc x r, 0)) q d h := ⟨(mass_beside _ 0 _).trans c.1, fun i => caps_pad G (c.2 i)⟩
theorem widens : Widens := fun _ _ _ G _ _ _ A => ⟨shadow_padded G A, fun _ _ _ _ _ => usual_padded G⟩

/-- A code that is one to one on each type of at most M values. -/
def tiny (M : ℕ) (β : Type) : β → Fin (M + 1) := if h : Nonempty (β ↪ Fin (M + 1)) then h.some else fun _ => 0
theorem tiny_injective {M N : ℕ} {β : Type} (h : Nonempty (β ↪ Fin N)) (l : N ≤ M) : Injective (tiny M β) := by
  have : Nonempty (β ↪ Fin (M + 1)) := ⟨h.some.trans (Fin.castLEEmb (by omega))⟩
  rw [tiny, dif_pos this]; exact this.some.injective
theorem usually : Usually := fun _ _ _ R A o q d h ⟨M, hM⟩ c => by
  have u := Lifting.unrolls _ _ (Fin (M + 1)) _ R A o o (fun x => tiny M (R x)) 1 q d h
    (fun x hx => tiny_injective (hM x hx) le_rfl) c
  exact ⟨Fin (M + 1), inferInstance, inferInstance, tiny M, fun x hx => tiny_injective (hM x hx) le_rfl, by simpa [Attacker.Usual] using u.1, u.2⟩
theorem small_of_uniform {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {kinds : List Type} (u : Uniform ν kinds) :
    Small (fun _ => true) V := ⟨(kinds.map Nat.card).sum, fun z _ => by
  obtain ⟨i, -⟩ := u.1 z
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (u.2 z))⟩
end Common.Hop.Widen
