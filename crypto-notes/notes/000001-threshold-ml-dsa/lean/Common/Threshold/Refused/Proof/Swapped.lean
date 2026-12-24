import Common.Threshold.Refused.Main
import Common.Hops.Game
/-! # The swap in one step, for classical and quantum adversaries -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
theorem alike_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} {p p' : Prog Q R α} (h : Alike p p') (n : ℕ) :
    Law.Calls o p n ↔ Law.Calls o p' n := by
  induction h generalizing n with
  | ret a => exact Iff.rfl
  | ask x _ ih => exact and_congr_right fun _ => forall_congr' fun r => ih r _
  | map q f _ ih =>
    simp only [Law.Calls, PMF.support_map, Set.forall_mem_image]
    exact forall₂_congr fun b hb => ih b hb n
  | sure b k => simp [Law.Calls]
  | split q f k => simp only [Law.Calls, PMF.mem_support_bind_iff]; exact ⟨fun h b hb c hc => h c ⟨b, hb, hc⟩, fun h c ⟨b, hb, hc⟩ => h b hb c hc⟩
  | symm _ ih => exact (ih n).symm
  | trans _ _ ih ih' => exact (ih n).trans (ih' n)
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S}
theorem static_deaf {f} (step : ∀ i run x, S.step i run (voided x) = S.step i run x) : (Model.static (S := S) f).Deaf :=
  ⟨step, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
theorem swap_law {kind : Move S → Bool} (k : ∀ i run y, kind (.step i run (voided y)) = kind (.step i run y))
    {A : Adversary S α} {n x} (u : Law.Calls kind (A x) n) : Law.Calls kind (S.swap.run A x) n :=
  (((swap_counts τ O α RO S).1 A x).1 kind n k).1 u
theorem swap_prog {kind : Move S → Bool} (k : ∀ i run y, kind (.step i run (voided y)) = kind (.step i run y))
    {A : Adversary S α} {n x} (u : (A x).Calls kind n) : (S.swap.run A x).Calls kind n :=
  (((swap_counts τ O α RO S).1 A x).1 kind n k).2 u
theorem swap_oracles {A : Adversary S α} {n} (u : ∀ x, Law.Calls Move.isOracle (A x) n) (x) :
    Law.Calls Move.isOracle (S.swap.run A x) n := swap_law (fun _ _ _ => rfl) (u x)
theorem swap_sends {A : Adversary S α} {n} (u : Sends Move.isOracle A n) : Sends Move.isOracle (S.swap.run A) n :=
  fun x => swap_law (fun _ _ _ => rfl) (u x)
/-- The two games are one program. -/
theorem swap_game (ok : M.Deaf) (C) (win : Goal S α) (A) : M.game C win.voided A = M.game C win (S.swap.run A) := by
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine congrArg (S.setup >>= ·) (funext fun d => ?_)
  have := Proof.swap_serve ok (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  rw [Proof.voided_start] at this
  rw [Proof.swap_run, serve_map, this, bind_map_left, bind_map_left]
  rfl
section
variable {B : Quantum.Attacker _ (Move S) Move.Reply α} {j q d h : ℕ}
theorem swap_caps (u : B.Caps Move.isOracle j q d h) : (B.inside S.swap).Caps Move.isOracle j q d h :=
  ((swap_counts τ O α RO S).2 B j q d h u).1
theorem swap_sends_quantum (u : B.Caps Move.isOracle j q d h) {n} (m : Sends Move.isOracle B.shadow n) :
    Sends Move.isOracle (B.inside S.swap).shadow n :=
  fun x => (alike_calls (((swap_counts τ O α RO S).2 B j q d h u).2.1 x) n).1 (swap_sends m x)
theorem swap_quantum (deaf : M.Deaf) (u : B.Caps Move.isOracle j q d h) (E C) (win : Goal S α) :
    M.adv E C win.voided B.shadow = M.adv E C win (B.inside S.swap).shadow :=
  (swap_exact τ O α RO S M deaf E C win _).trans
    (Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (((swap_counts τ O α RO S).2 B j q d h u).2.1 _)) _ _) _) _)
end
end Common.Threshold.Refused
