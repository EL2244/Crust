import Common.Tools.Ring
import Graupel.Turns.Whole.Proof.JoinTry
/-! Graupel with tokens, from ideal pads to stored shares: the sums below are the sums of the members' values. -/
open Common
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps Name)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {w w' w'' : World C S} {r n : ℕ} {i : Fin 56}
  {W W' : Content S} {a : At S} {x y : Input S} {j k : Graupel.Party} {u v : Pads} {h₀ : Option (Commit.Handle (seals C E))}

theorem last_value (f : Graupel.Party → Pads) (m : j ∈ x.hon G.R) (e : ∀ k ∈ (x.hon G.R).erase j, ∃ r u, w.sent x k = some (r, u) ∧
    w.memo x k = some (u - f k)) : ∑ k ∈ x.hon G.R, f k + w.rest G.R x j = w.last G.R x j (f j) := by
  have : ∑ k ∈ (x.hon G.R).erase j, (w.memo x k).getD 0 = ∑ k ∈ (x.hon G.R).erase j, (((w.sent x k).getD 0).2 - f k) :=
    sum_congr rfl fun k o => by obtain ⟨r, u, a, b⟩ := e k o; rw [a, b]; rfl
  rw [World.last, Late.rest, this, ← add_sum_erase _ f m]
  simp only [sum_sub_distrib]; abel
abbrev member (x : Moment) (b : S.Block) (k : Graupel.Party) : At S := ⟨x.who k, k, x.τ.2, b, 0⟩
theorem summed_eq (r : ℕ) (x : Moment) (b : S.Block) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) :
    G.summed r x m k v = ∑ j ∈ x.set \ G.R.bad r, G.noise (member x b j) m k v :=
  Up.Sums.sum_hon (S := G.R.at r) fun j => G.noise (member x b j) m k v
theorem shown_eq (r f) (x : Moment) (α) (e : x.k = position x.τ.2) :
    ((G.shown r f x α).1, 0) = ∑ j ∈ x.set \ G.R.bad r, G.onW (member x (S.eval G.T α) j) x.set (f j) ∧
    (G.shown r f x α).2.1 = ∑ j ∈ x.set \ G.R.bad r, modq (G.y (member x (S.eval G.T α) j) x.set (f j)).1 := by
  have img := map_sum (ι := Graupel.Party) (AddMonoidHom.mk' (fun v => Common.image G.T.A (halves v)) fun a b => Hops.Core.image_add G.T.A (halves a) (halves b))
  simp only [shown, summed_eq r x (S.eval G.T α), e]
  refine ⟨Prod.ext (by rw [Prod.fst_sum]; exact img ..) (by rw [Prod.snd_sum]; simp [onW]), funext fun i => ?_⟩
  simp only [modq, halves, y, Finset.sum_apply, Int.cast_sum]; rfl
theorem lead_mem {P bad : Finset Graupel.Party} (u : j ∈ P \ bad) : (P \ bad).min.getD 0 ∈ P \ bad := by
  obtain ⟨k, e⟩ := min_of_mem u
  rw [e]; exact mem_of_min e
theorem told_eq (h : Up.Tokens.Kept (Value S)) (m : G.Matches w W i h) (agree : ∀ j ∈ W.hon G.R, ∀ j' ∈ W.hon G.R,
      (member h.x (S.eval G.T h.α) j).ctL G.T (h.name, h.c) = (member h.x (S.eval G.T h.α) j').ctL G.T (h.name, h.c)) :
    (0, G.told h, 0) = ∑ j ∈ W.hon G.R, G.onL (member h.x (S.eval G.T h.α) j) W (h.name, h.c) (h.y.2.2 j) := by
  have lead : h.ctL (G.R.at h.y.2.1) G.T = (member h.x (S.eval G.T h.α) ((W.hon G.R).min.getD 0)).ctL G.T (h.name, h.c) := by
    rw [Up.Tokens.Kept.ctL, show h.x.k = position h.x.τ.2 by rw [m.2.2.1, m.2.1], m.1, m.2.2.2.2.2.2.2.1]; rfl
  rw [told, summed_eq _ h.x (S.eval G.T h.α), lead, m.1, m.2.2.2.2.2.2.2.1]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, onL, sum_const_zero, Finset.sum_apply, Int.cast_sum, true_and, and_true]
  exact sum_congr rfl fun j u => by rw [agree j u _ (lead_mem u)]; rfl
/-- A signer's share of the lock reads the halves c1, and the halves c0 only if it is the least signer. -/
theorem ofLock_lead {P bad : Finset Graupel.Party} {f m} {c : Graupel.Party → Fin 5 → S.Ct} (u : j ∈ P \ bad)
    (e : ∀ k, (c j k).2 = (c ((P \ bad).min.getD 0) k).2) : ofLock S P f m (c ((P \ bad).min.getD 0)) j = ofLock S P f m (c j) j := by
  have one (k) : S.phaseShare P f (c ((P \ bad).min.getD 0) k) j = S.phaseShare P f (c j k) j := by
    unfold Up.Setup.phaseShare
    split_ifs with l
    · have : (P \ bad).min = (j : WithTop Graupel.Party) :=
        le_antisymm (min_le u) (Finset.le_min fun k hk => WithTop.coe_le_coe.2 (l.2 (mem_sdiff.1 hk).1))
      rw [this]; rfl
    · rw [e]
  funext π; simp only [ofLock, one]
theorem closed_eq (h : Up.Tokens.Kept (Value S)) (m : G.Matches w W i h) (l' : Fin P4)
    (agree : ∀ j ∈ W.hon G.R, ∀ j' ∈ W.hon G.R, ∀ k, ((member h.x (S.eval G.T h.α) j).switched G.T (h.name, h.c) l' k).2 =
      ((member h.x (S.eval G.T h.α) j').switched G.T (h.name, h.c) l' k).2) :
    (0, 0, G.closed h l', 0) = ∑ j ∈ W.hon G.R, G.onLock (member h.x (S.eval G.T h.α) j) W (h.name, h.c) l' (h.y.2.2 j) := by
  obtain ⟨⟨τ, no, k, P, who, _, _, _, _⟩, α, name, c, tk, y, r, f⟩ := h
  obtain ⟨rfl, rfl, rfl, -, -, -, -, rfl, -, -, ht⟩ := m
  simp only [closed, summed_eq _ _ (S.eval G.T α), Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, onLock, sum_const_zero, true_and,
    and_true, sum_add_distrib]
  refine congrArg₂ _ (funext fun π => ?_) (sum_congr rfl fun j u => congrArg _ (ht j u))
  rw [Finset.sum_apply]
  unfold spread; split_ifs
  · simp only [Finset.sum_apply, Int.cast_sum]
    exact sum_congr rfl fun j u => congrArg (fun v => ((noisy S (2 ^ 11) .lock v _ _ : ℤ) : Lock.Symbol))
      ((ofLock_lead (c := fun j => (member ⟨_, no, _, _, who, _, _, _, _⟩ (S.eval G.T α) j).switched G.T (name, c) l') u
        (agree j u _ (lead_mem u))).trans (rfl : ofLock S _ f _ _ j = ofLock S _ (fun _ => f j) _ _ j))
  · simp
theorem raisedAt_add (g : Fin 9) (a b : Vec 5 Fq) : raisedAt g (a + b) = raisedAt g a + raisedAt g b := by
  unfold Up.Tokens.raisedAt
  rw [← Pi.single_add]; congr 1; funext i
  simp only [Pi.add_apply]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, ← mul_add, mul_comm q, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]
theorem fineAt_add (g : Fin 9) (a b : Vec 5 ℤ) : fineAt g (a + b) = fineAt g a + fineAt g b := by
  unfold Up.Tokens.fineAt
  rw [← Pi.single_add]; congr 1; funext i
  simp only [Pi.add_apply, Int.cast_add]
theorem responded_eq (h : Up.Tokens.Kept (Value S)) (m : G.Matches w W i h) :
    (0, 0, 0, G.responded h) = ∑ j ∈ W.hon G.R, G.onZ (member h.x (S.eval G.T h.α) j) W (h.name, h.c) (h.y.2.2 j) := by
  obtain ⟨⟨τ, no, k, P, who, _, _, _, _⟩, α, name, c, tk, y, r, f⟩ := h
  obtain ⟨rfl, rfl, rfl, -, -, -, hy, rfl, -, rfl, -⟩ := m
  dsimp only at hy; subst hy
  have up (g) := map_sum (ι := Graupel.Party) (AddMonoidHom.mk' (raisedAt g) (raisedAt_add g))
  have fine (g) := map_sum (ι := Graupel.Party) (AddMonoidHom.mk' (fineAt g) (fineAt_add g))
  simp only [responded, summed_eq _ _ (S.eval G.T α), Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, onZ, sum_const_zero, true_and]
  split_ifs
  · rw [sum_smul, scale_sum, ← sum_add_distrib]; exact up ..
  · rw [sum_add_distrib]; exact congrArg₂ _ (up ..) (fine ..)
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
