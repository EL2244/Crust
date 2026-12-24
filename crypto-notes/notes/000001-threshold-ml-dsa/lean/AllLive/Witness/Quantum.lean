import AllLive.Witness.Won
import AllLive.Statement.Quantum
import Common.Hops.Proof.Basic
/-! # A quantum adversary meets the caps and wins with a positive chance -/
noncomputable section
namespace AllLive.Witness
open Classical Common Common.Hop Quantum
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit

section
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {S : Regs} {o : Q → Bool}
theorem shadow_after (p : Prog Q R α) (ψ) : (after p .ret : Tree S Q R α).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem caps_after {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) (ok q d) : (after p .ret : Tree S Q R α).Caps o ok q d n := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
theorem path_keeps {g : (z : Z) → V z} (still : ∀ x s, o x → ∃ v, Path g (h x s) (v, s)) {q : Prog Q R β}
    (hq : Law.Calls (!o ·) q 0) (s : σ) : ∃ a, Path g (q.serve h s) (a, s) := by
  induction q with
  | ret a => exact ⟨a, rfl⟩
  | draw μ k ih => obtain ⟨x, hx⟩ := μ.support_nonempty; obtain ⟨a, e⟩ := ih x (hq x hx); exact ⟨a, x, hx, e⟩
  | ask x k ih =>
    have : o x := by have := hq.1; cases e : o x <;> simp_all
    obtain ⟨v, e⟩ := still x s this
    obtain ⟨a, e'⟩ := ih v (by simpa using hq.2 v)
    exact ⟨a, path_bind_iff.2 ⟨_, e, e'⟩⟩
/-- Calls of oracles before a run keep its chance positive. -/
theorem pos_before (full : ∀ z v, v ∈ (ν z).support) (still : ∀ g x s, o x → ∃ v, Path g (h x s) (v, s)) {q : Prog Q R β}
    (hq : Law.Calls (!o ·) q 0) {A : I → Prog Q R α} (p : 0 < (Game.on ν f h l).chance A) :
    0 < (Game.on ν f h l).chance fun i => q >>= fun _ => A i := by
  obtain ⟨g, y, r, a, b, c⟩ : ∃ g, Ending g f h l A true := by
    by_contra n; exact p.ne' (chance_zero fun g e => n ⟨g, e⟩)
  obtain ⟨v, e⟩ := path_keeps (still g) hq y.2
  exact chance_pos (fun z => full z _) ⟨y, r, a, (Law.serve_bind ..).symm ▸ path_bind_iff.2 ⟨_, e, b⟩, c⟩
end
theorem wonQuantum : WonQuantum := by
  intro r hr k
  obtain ⟨c, w⟩ := won r hr k
  have e : (querier r).shadow = fun i => every (S := bit) (ask r) >>= fun _ => forger r i :=
    funext fun i => congrArg _ (funext fun _ => shadow_after ..)
  have z : Law.Calls (!Sum.isLeft ·) (every (S := bit) (ask r)) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩)
  refine ⟨⟨?_, fun i => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 1).le, le_rfl, caps_after (c.1 i) ..⟩⟩,
    fun d h c => absurd ((Finset.card_fin 1).symm.trans_le (c.2 fun _ => none).2.1) (by decide),
    fun i => e ▸ calls_le z (fun _ => c.2 i) le_rfl, e ▸ pos_before (o := Sum.isLeft) (fun z v => ?_) (fun g x s hx => ?_) z w⟩
  · show ∑ z : (Fin 1 → Bool) × (Fin 1 → Fin 2) × Unit, ‖(if z.2.1 0 = 0 then if z.1 0 then 3 / 5 else 4 / 5 else 0 : ℂ)‖ ^ 2 = 1
    simp only [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    norm_num [Fin.sum_univ_two]
  · rcases z with y | x
    · exact PMF.mem_support_uniformOfFintype _
    · cases x with
      | deal _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
      | _ => exact PMF.mem_support_uniformOfFintype _
  · rcases x with z | x
    · exact ⟨_, rfl⟩
    · cases hx
end AllLive.Witness
