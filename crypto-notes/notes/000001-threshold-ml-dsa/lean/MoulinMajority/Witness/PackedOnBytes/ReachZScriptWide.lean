import MoulinMajority.Proof.LinkFindEmptyWide
open Moulin
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5.Script
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Linking.Core MoulinMajority.Linking.Empty
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S]

def makeSizes (j : ℕ) : ℕ := [5764, 5758, 4540, 31, 12, 6, 6, 2, 84, 40, 20, 8, 2].getD j 0
theorem halves5 (j : ℕ) : halves 22 5 j = [21, 10, 5, 2, 1].getD j 0 := by rcases j with _ | _ | _ | _ | _ | j <;> rfl
theorem halves4 (j : ℕ) : halves 22 4 j = [21, 10, 5, 2].getD j 0 := by rcases j with _ | _ | _ | _ | j <;> rfl
theorem wide_need (c : Prop) (w) : Wide (need c : Program S Unit) w := by unfold need; split_ifs; exacts [.done, .fail]
theorem wide_keyTest (r : Row) (c : ℕ → Num S) (x : ℕ → S) (h : ∀ i, (c i).g = 22) :
    Wide (keyTest r c x) fun j => [2, 84, 40, 20, 8, 2].getD j 0 := by
  unfold keyTest
  refine wide_bind (deep_tell ..) ((wide_tell ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => ?_
  dsimp only
  refine wide_bind (n := 4) (deep_all (by omega) fun _ => deep_map (deep_rounds 4 _ (by simp [Num.segments, h])) fun _ _ => trivial)
    ((wide_all (w := fun _ => halves 22 4) fun n => wide_map ((wide_rounds 4 _ (by simp [Num.segments, h])).mono fun j => by
      simp [Num.segments, h])).mono fun j => ?_) fun _ _ => (wide_masked ..).mono fun j => by rcases j with _ | j <;> simp [once]
  rw [halves4]; rcases j with _ | _ | _ | _ | j <;> simp
theorem wide_trits (n : ℕ) (a : ℕ → S) : Wide (trits n a) fun j => [n, n].getD j 0 := by
  unfold trits
  refine wide_bind (deep_times ..) ((wide_masked ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => ?_
  refine wide_bind (deep_tell ..) ((wide_tell ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => ?_
  exact wide_bind (deep_need _) (wide_need _ _) fun _ _ => .done
attribute [local irreducible] trits in
theorem wide_making (r : Row) (kept e : ℕ → S) : Wide (keygenProgram r kept e) makeSizes := by
  unfold keygenProgram
  dsimp only
  have gate (c : ℕ) (b : ℕ → S) : Deep Any (do
      let p ← paired 22 b
      let lt ← Num.less ⟨22, b, p⟩ P
      pure (p, (← revealBits 1 fun _ => lt) 0) : Program S _) 7 ∧ Wide (do
      let p ← paired 22 b
      let lt ← Num.less ⟨22, b, p⟩ P
      pure (p, (← revealBits 1 fun _ => lt) 0) : Program S _) fun j => [22, 21, 10, 5, 2, 1, 1].getD j 0 := by
    refine ⟨deep_bind (n := 1) (m := 6) (deep_times ..) fun _ _ => deep_bind (n := 5) (m := 1) (deep_less 22 _ _ P le_rfl) fun _ _ =>
      deep_bind (m := 0) (deep_good ..) fun _ _ => Deep.done trivial, ?_⟩
    refine wide_bind (deep_times ..) ((wide_masked ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => ?_
    refine wide_bind (deep_less 22 _ _ P le_rfl) ((wide_less 22 _ _ _ le_rfl).mono fun j => ?_) fun _ _ => ?_
    · rw [halves5]; rcases j with _ | _ | _ | _ | _ | j <;> simp
    refine wide_bind (deep_good ..) (wide_bind (deep_tell ..) ((wide_tell ..).mono fun j => ?_) fun _ _ =>
      wide_bind (deep_need _) (wide_need _ _) fun _ _ => .done) fun _ _ => .done
    rcases j with _ | j <;> simp [once]
  have gr (s : ℕ → S) : Wide (gram r s) fun j => [128, 1].getD j 0 := by
    unfold gram
    refine wide_bind (deep_masked ..) ((wide_masked ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => ?_
    exact wide_bind (deep_masked ..) ((wide_masked ..).mono fun j => by rcases j with _ | j <;> simp [once]) fun _ _ => .done
  refine wide_bind (n := max (2 + max 1 2) 7) (deep_par (deep_bind (deep_trits ..) fun _ _ =>
      deep_par (deep_masked ..) (deep_gram ..)) (deep_all (by omega) fun c => (gate c _).1))
    ((wide_par (w := fun j => [5632, 5632, 4480, 1].getD j 0) (wide_bind (deep_trits ..) ((wide_trits ..).mono fun j => ?_) fun _ _ =>
      (wide_par (wide_masked ..) (gr _)).mono fun j => ?_) (wide_all fun c => (gate c _).2)).mono fun j => ?_) fun x _ => ?_
  · rcases j with _ | _ | j <;> simp
  · rcases j with _ | _ | j <;> simp [once]
  · rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [once, makeSizes]
  · refine wide_bind (deep_need _) (wide_need _ _) fun _ _ => ?_
    refine wide_bind (deep_keyTest _ _ _ fun _ => rfl) ((wide_keyTest _ _ _ fun _ => rfl).mono fun j => ?_) fun _ _ => .done
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [makeSizes]
end MoulinMajority.ByteMove.PkWit.R5.Script
