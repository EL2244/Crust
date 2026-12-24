import Graupel.Witness.Resharing.Move
/-! # Graupel across resharing: after a move to a committee with corrupt members -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings Model.game
variable {S : Finset Party} {r : L.Place}

theorem FairL.pos (h : FairL C S r) (p : ℕ) : 0 < L.t p := (h.fits.2 p).1
theorem Scene.total_low' (s : Scene F) (h : FairL C s.S s.r) : Low (L.t s.r) s.total := low_sum fun _ _ => low_curve (h.pos _) _ _
theorem Scene.secretL (s : Scene F) (h : FairL C s.S s.r) : ∑ j ∈ s.S, lagrange s.S j • shares s.κ s.a j = ringElement s.κ.ok :=
  (low_dealt (h.pos 0) (ringElement s.κ.ok) s.a s.S h.many 0).trans
    (add_eq_left.2 (sum_eq_zero fun _ _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (s.a _)))
theorem Scene.total_zeroL (s : Scene F) (h : FairL C s.S s.r) :
    s.total 0 = (ringElement s.κ.ok, ∑ j ∈ s.S, fun l => (blind (s.blinds j l) : ZQ)) := by
  simp only [Scene.total, Scene.dealt, curve_zero, ← s.secretL h]
  exact Prod.ext Prod.fst_sum Prod.snd_sum
theorem listOf_zero (table p) : listOf table 0 p = p.2 := funext fun _ => by simp [listOf]
/-- After an honest move with short errors, each honest new party holds its share under one name. -/
theorem EndedL.holds {s : Scene F} {w : Conf F} (h : FairL C s.S s.r) (e : EndedL C g s 0 w)
    (short : Short s.κ ∨ ∀ z, g (.inr z) = fun _ _ => 128)
    (most : #s.S ≤ 121) (i : Party) (v : i.val < L.n s.r) (hi : (s.r, i) ∉ C) :
    let l := marked (·.val < L.n s.r) fun j => s.list g (point j)
    w.log.Noted (s.r, i) 0 (.key s.κ.table.pk) ∧ Core.held (w.state (s.r, i)).1 = some ⟨⟨i, L.t s.r, L.n s.r, s.κ.table,
      s.name l, (s.total (point i)).1, 0⟩, fun _ => .idle, fun _ => none⟩ ∧ (w.state (s.r, i)).1.seat = (s.r, i) ∧
      (w.state (s.r, i)).1.table = s.κ.table ∧ ∀ j : Party, j ≠ i → j.val < L.n s.r →
        (w.state (s.r, i)).2.1.held j = F.prf (s.key (newNo i) (newNo j)) (.stored s.rid (min i j) (max i j)) := by
  intro l
  have zero : (marked (·.val < L.n s.r) fun j => s.list g (point j) + (0 : Party → Values) j) =
      marked (·.val < L.n s.r) fun j => s.list g (point j) :=
    funext fun j => by unfold marked; split_ifs <;> simp
  have := e.new i v hi
  rw [zero] at this
  have small (l' : Fin 40) : |(listOf s.κ.table (s.weights g) (s.total 0) l').valMinAbs| < 2 ^ 85 := by
    rw [s.total_zeroL h]
    rcases short with short | flat
    swap
    · have few : (#s.S : ℤ) ≤ 121 := by exact_mod_cast most
      have one : Near (121 * (541 * 2 ^ 69)) ((∑ j ∈ s.S, fun l => (blind (s.blinds j l) : ZQ) : Values) l') := by
        rw [Finset.sum_apply]
        exact (near_sum fun j _ => ⟨_, rfl, blind_le _⟩).mono (by nlinarith)
      have none : s.weights g = 0 := funext₂ fun _ _ => by rw [Scene.weights, flat]; exact sub_self (128 : ℤ)
      rw [none, listOf_zero]
      exact one.size.trans_lt (by norm_num)
    exact list_small short (fun l j => by have := (g (.inr (s.rid, marked (·.val < L.n s.r) s.bytes)) l j).2
                                          simp only [Scene.weights, abs_le]; omega) most _ _
  obtain ⟨a1, -, -, a4, a5, a6, a7⟩ := (if_pos ⟨marked_pos v, ((s.total_low' h).lists (h.pos _) s.κ.table (s.weights g)).passes
    (h.fits.2 s.r).2.1 (h.fits.2 s.r).2.2 (fun j x => by rw [marked_pos x]; rfl) small⟩).mp this
  exact ⟨a1, a4, a5, a6, a7⟩
end Graupel.Reshare.Control
