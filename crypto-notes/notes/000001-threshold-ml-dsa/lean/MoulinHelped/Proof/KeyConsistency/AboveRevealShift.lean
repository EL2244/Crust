import MoulinHelped.Proof.KeyConsistency.AbovePass
import MoulinHelped.Proof.KeyConsistency.AboveRevealSame
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}
namespace Key

theorem ofP_nth_zero : ofP (nth (0 : Omega)) = 0 := by
  funext i; simp [ofP, nth]

theorem reveal_shift : ∀ (x : Move G) (z : Upst G) (a n : ℕ → Omega) (m : ℕ), Upst.Inv g z → z.2.2 = false →
    RevealsAt g x z m → n m = 0 → ∀ r ∈ (upStep g x (z.plant a)).support, r.2.shift n = (z.plant a).shift n := by
  intro x z a n m hz hl h hn r hr
  obtain ⟨y, rfl⟩ := reveal_after hz hl h
  obtain ⟨no, I, v, hp, hk, hmk, -, D, hD, hDr⟩ := revealed_rid h
  obtain ⟨hw, -, tg⟩ := after_step (g := g) World.ideal y (z.plant a).1 (z.plant a).2 r hr
  rw [newDig_plant] at tg
  rw [shift_plant]
  have hnd : (z.1.committed.map (·.1)).Nodup := hz.1.passed.1
  funext no' j
  rcases e : z.1.committed[no']? with _ | ⟨I', v'⟩
  · have er : r.2.1.committed[no']? = none := by rw [hw, passed_plant_get, e]; rfl
    simp only [Upst.shift, e, er]
  · obtain ⟨v'', er⟩ : ∃ v'', r.2.1.committed[no']? = some (I', v'') := by
      rw [hw, passed_plant_get, e]; exact ⟨_, rfl⟩
    have hkn : r.2.keyNo no' = z.keyNo no' := by
      rw [← keyNo_plant z a no']; unfold Upst.keyNo; rw [hw]
    rcases hI' : I'.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · by_cases hno : no' = no
      · subst hno
        have h0 : n (z.keyNo no') = 0 := by rw [hk, hn]
        simp only [Upst.shift, e, er, hI', hkn, h0, ofP_nth_zero, smul_zero, Pi.single_zero, ite_self]
      · have hne : I' ≠ I := by
          intro hII
          subst hII
          apply hno
          obtain ⟨h1l, h1e⟩ := List.getElem?_eq_some_iff.1 e
          obtain ⟨h2l, h2e⟩ := List.getElem?_eq_some_iff.1 hp
          have hh : (z.1.committed.map (·.1))[no']'(by simpa using h1l) = (z.1.committed.map (·.1))[no]'(by simpa using h2l) := by
            simp [h1e, h2e]
          exact (hnd.getElem_inj_iff).1 hh
        have ft : r.2.2.1.firstTag I' = z.2.1.firstTag I' := by
          rcases tg with t | ⟨D', e', hD', t⟩
          · exact firstTag_of_same t I'
          · rw [hD, Option.some.injEq] at hD'
            subst hD'
            exact firstTag_of_push t (by rw [hDr]; intro hh; exact hne (Option.some.inj hh).symm)
        have hpend : r.2.Pending no' ↔ z.Pending no' := by
          simp only [Upst.Pending, e, er, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro hp' I'' v''' ⟨rfl, rfl⟩; rw [← ft]; exact hp' I' v'' ⟨rfl, rfl⟩
          · rintro hp' I'' v''' ⟨rfl, rfl⟩; rw [ft]; exact hp' I' v' ⟨rfl, rfl⟩
        simp only [Upst.shift, e, er, hI', hkn, hpend]
    · simp only [Upst.shift, e, er, hI']
    · simp only [Upst.shift, e, er, hI']
end Key
end MoulinHelped
