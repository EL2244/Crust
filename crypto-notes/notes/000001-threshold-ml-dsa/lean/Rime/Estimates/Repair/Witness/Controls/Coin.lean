import Rime.Estimates.Repair.Witness.Controls.Step
import Rime.Estimates.Witness.Live.KeyRest
import Rime.Estimates.Witness.Live.KeyWin
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Live (Toy toyWorld toySeed p0 e2)
open Rime.Estimates.Live (Good rowW)
def lastOne : Coin := fun b => if b = Fin.last 95 then 1 else 0
theorem before_play2 {y : Toy} (T : Signer y.G) : ∀ x ∈ play2 T, Before x.1 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · trivial
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; trivial
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; trivial
variable [M : Caps]
theorem coin_toy {y : Toy} (hy : y.Fit) (T : Signer y.G) {i j : Party y.G} (hi : Honest i) (hj : ¬ Honest j) :
    ∃ g : Table T, (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s m e p j d, s.description = some p ∧
      (let pid := g (.h (.description p)); let g' := update g (.h (.coin pid j (e j).1.coin)) d
       let d₀ := g (.h (.coin pid j (e j).1.coin))
       (∀ b : Fin 95, d b.castSucc = d₀ b.castSucc) ∧ d (Fin.last 95) ≠ d₀ (Fin.last 95) ∧ Reach g l s ∧ Reach g' l s ∧
       (∃ x q t s', (some (.three x q t), s') ∈ (fixed g (answer (.step m (.two e)) s)).support) ∧
       ∀ o ∈ (fixed g' (answer (.step m (.two e)) s)).support, Refused (.step m (.two e)) o.1) := by
  let sess := fun x => (T.law x).support_nonempty.some
  have r := reach_of (goes2 (T := T) (cd := fun _ _ _ => 0) (sess := sess) (fips := fun _ => 0) hy fun _ _ => rfl)
  have k := stage_get (fun i => some (in2 y i)) hi
  have ne : lastOne (Fin.last 95) ≠ 0 := by simp [lastOne]
  refine ⟨toyTable T sess fun _ => 0, toyTable_support T sess _ fun x => (T.law x).support_nonempty.some_mem, _, _, _, e2 y, p0 y, j,
    lastOne, rfl, fun b => if_neg (Fin.castSucc_lt_last b).ne, ne, r, r.recoin hj (before_play2 T) _,
    ⟨_, _, _, passes_step _ rfl k (val_two hy (fun _ => rfl) i)⟩, refused_step _ rfl k (val_two_differs _ _ _ _ _ _ _ _ _ _ j ?_)⟩
  rw [update_of_ne (a := Ora.h (.description (p0 y))) (by simp), update_self]
  exact fun e => ne (congrFun e _)
attribute [local irreducible] keyCheck in
theorem coinEnds {ρ : Row} (h : Good ρ) (C : Finset (Fin ρ.n)) (i j : Fin ρ.n) (hi : i ∉ C) (hj : j ∈ C) (coin) :
    CoinEnds (W := rowW ρ C i coin) :=
  coin_toy (y := rowToy ρ C i (rowF ρ coin)) (h.fit C i coin) (Masked.signer ρ _) (i := i) (j := j) hi (not_not.2 hj)
end Rime.Estimates.Repair.Control
