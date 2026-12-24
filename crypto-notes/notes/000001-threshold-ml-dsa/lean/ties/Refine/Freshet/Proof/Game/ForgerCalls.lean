import Refine.Freshet.Proof.Game.Count
/-! # The calls of the forger of identity keys -/
noncomputable section
namespace Refine.Freshet.Code
open Common Rust freshet Spec Classical Function
open _root_.Freshet
variable [Lock] {Y : Setting}

/-- A step of the model's game calls H once for a call of the adversary, and at most four times for a vote. -/
theorem step_hashes {o : Views.Point Y.St → Bool} {w : ℕ} (H : ∀ b, (Views.hashH (St := Y.St) b).Calls o w)
    (G : ∀ z, (Views.hashG z).Calls o 0) (a : Rho × Mat) (y : Views.Move Y.St) (m : Views.State Y.St) :
    (Views.step Y.St a y m).Calls o (weigh w 0 0 (4 * w) y) := by
  have E {n : ℕ} {α : Type} {f : Fin n → Views.O Y.St α} (h : ∀ j, (f j).Calls o 0) : (each n f).Calls o 0 := .each h
  cases y <;> unfold Views.step <;> dsimp only
  · exact (H _).map
  · exact (G _).map
  · exact .ite (.sample_bind fun _ => .sample_bind fun _ => trivial) trivial
  · exact .ite (.sample_bind fun _ => .sample_bind fun _ => trivial) trivial
  · exact .ite (.bind (b := 0) (G _) fun _ => trivial) trivial
  · exact .ite (.sample_bind fun _ => trivial) trivial
  · split
    · refine .ite (.mono (a := 0 + (0 + (0 + (0 + 0)))) ?_ (Nat.zero_le _)) trivial
      exact .bind (G _) fun _ => .bind (G _) fun _ => .bind (E fun _ => G _) fun _ => .bind (G _) fun _ => trivial
    · trivial
  · split
    · split
      · split
        · refine .ite (.mono (a := 0 + (0 + 0 + (0 + (2 * w + (2 * w + (0 + (0 + (0 + 0)))))))) ?_
            (by simp only [weigh]; omega)) trivial
          exact .bind (G _) fun _ => .bind (.bind (E fun _ => .bind (b := 0) (G _) fun _ => trivial) fun _ => trivial) fun _ =>
            .ite (.bind (G _) fun _ => .bind (.digest H _ _) fun _ => .bind (.challengeOf H _ _) fun _ =>
              .bind (E fun _ => G _) fun _ => .bind (G _) fun _ => .bind (G _) fun _ => trivial) trivial
        · trivial
      · trivial
    · trivial
theorem forger_counts (ok : Y.Ok) (base : Oracles) {A : Adversary Y} {k qH qG qA : ℕ} (hk : Y.K.Calls k) (h : Counted A qH qG qA)
    (i : Party Y) (pk : Bytes) :
    (toForger base A i pk).Calls (·.isLeft) (callsH Y k qH qA + 4 * qA) ∧ (toForger base A i pk).Calls (·.isRight) qA := by
  have key (o : Bytes ⊕ Bytes → Bool) (β : Bool) (wS c : ℕ) (hH : ∀ b, o (.inl b) = β) (hS : ∀ b, (o (.inr b)).toNat ≤ wS)
      (h₀ : β.toNat * k ≤ wS) (h₁ : 4 * β.toNat + wS ≤ c) (h₂ : (Y.s.n * k + 4) * β.toNat + 4 * β.toNat ≤ c) :
      (toForger base A i pk).Calls o (1 * (Y.s.n * (β.toNat * k) + (β.toNat * qH + (0 * qG + c * qA) + Y.s.n * (β.toNat * k) + 0))) := by
    let o' : (Bytes ⊕ Bytes) ⊕ Views.GIn Y.St → Bool := Sum.elim o fun _ => false
    have hash {α : Type} {p : P α} (hp : p.Calls (fun _ => true) k) :
        (p.via fun b => (call (Sum.inl (Sum.inl b)) : Forging Y Out)).Calls o' (β.toNat * k) :=
      Prog.Calls.via (fun b => (Prog.Calls.call _).mono (by simp [o', hH])) hp
    refine Prog.Calls.map (Prog.Calls.serve (o := o') (fun c T => ?_) ?_ _)
    · rcases c with c | z
      · exact ((Prog.Calls.call c).mono (by simp [o'])).map
      · simp only [keeps]; split
        · trivial
        · exact (Prog.Calls.sample _ _).map
    refine .sample_bind fun a => (Prog.Calls.each fun _ => hash hk.1).bind fun ks => Prog.Calls.bind ?_ fun _ => trivial
    refine Weighs.run (wE := 0) (wV := 4 * β.toNat) (wS := wS) ⟨fun y m => ?_, fun x m => ?_, hk, by omega, by omega, by omega⟩
      base a _ h _
    · rw [← one_mul (weigh ..)]
      refine Prog.Calls.via (o := fun | .h _ => β | .g _ => false) (fun z => ?_)
        (step_hashes (fun _ => .call _) (fun _ => .call_zero rfl _) a y m)
      cases z <;> exact (Prog.Calls.call _).mono (by simp [o', hH])
    · exact (Prog.Calls.ite (o := o') ((Prog.Calls.call _).mono (hS x.2)) ((hash (hk.2.1 ..)).mono h₀)).map
  have n1 : k ≤ Y.s.n * k := Nat.le_mul_of_pos_left _ (by have := ok.1.1; omega)
  refine ⟨(key _ true k (Y.s.n * k + 8) (fun _ => rfl) (fun _ => Nat.zero_le _) (by simp) (by simp; omega) (by simp)).mono ?_,
    (key _ false 1 1 (fun _ => rfl) (fun _ => le_rfl) (by simp) (by simp) (by simp)).mono (by simp)⟩
  unfold callsH
  simp only [Bool.toNat_true]
  ring_nf; omega

end Refine.Freshet.Code
