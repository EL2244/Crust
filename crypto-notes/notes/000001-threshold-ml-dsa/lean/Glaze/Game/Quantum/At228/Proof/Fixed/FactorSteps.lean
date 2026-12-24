import Glaze.Game.Quantum.At228.Proof.Fixed.FactorOps
import Glaze.Game.Proof.Fixed.FactorControl
import Glaze.Game.Quantum.At228.Proof.Fixed.FactorCoins
import Glaze.Game.Proof.Fixed.FactorSteps
/-! # Each step of a party runs over units as with the draws -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Draws Only Tied Wp)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Fixed.Factor
export Glaze.Game.Fixed.Factor (Begins Cells Ends Inv Keyed Seen Units claims drawing law_serve operating passing see units wp_control wp_outer)
end Glaze.Game.At228.Fixed.Factor
noncomputable section
namespace Glaze.Game.At228.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening}
  {C : Finset (Party Γ.ρ)} {J : Finset (B32 × ℕ)} {Qa run : ℕ} {A : Mat} {c₀ : Cells D}

variable (i C J Qa A c₀) in
/-- What holds between the calls of a step, where `c` is the state over the check. -/
def Near (c : (scheme Γ).State) (s : D.Store × Low Γ) (s' : (Seen × Low Γ) × Units D) : Prop :=
  s'.1 = (see s.1, s.2) ∧ c.1.1.2 = A ∧ Keyed i c.2.2.key ∧ Inv C J Qa i c.2.2.key c₀ (claims c.2.1) s.1 s.2.2.1 s'.2
theorem near_call (hi : i ∉ C) (y c s s') (ready : Begins J Qa y c) (h : Near i C J Qa A c₀ c s s') :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ c', Ends y c r.1 c' ∧ Near i C J Qa A c₀ c' r.2 r'.2)
      (under (low bad i os) (passing D i run) y s) (under (units D A) (outside bad i os run) y s') := by
  obtain ⟨t, l⟩ := s; obtain ⟨_, u⟩ := s'; obtain ⟨rfl, rfl, keyed, inv⟩ := h
  rcases y with y | ⟨sent, x, s⟩
  · simp only [under, passing, outside, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r hr => ⟨rfl, c, rfl, rfl, rfl, keyed, inv.grows (low_grows y l (.refl _) r hr)⟩
  obtain ⟨rfl, room⟩ := ready
  have run := (wp_control (i := i) (run := run) (k := s.1.1) (l := s.1.2.1) room).tied
    (h := under (mid bad i os s.1.2.2.pair sent) (D.operate s.1.1 i))
    (h' := under (under (units D s.1.1.1.2) (drawing (mid bad i os s.1.2.2.pair sent))) (operating i s.1.1))
    (Rel := fun G a b => b.1 = (a.1.1, see a.1.2) ∧ b.2.1 = a.2 ∧ a.1.1.key = s.1.2.2.key ∧
      Inv C J Qa i s.1.2.2.key c₀ G a.1.2 a.2.2.2.1 b.2.2) (s := ((s.1.2.2, t), s.2, l)) (t := ((s.1.2.2, see t), (s.2, l), u))
    (fun x G ⟨⟨v, t⟩, m⟩ ⟨_, _, u⟩ ready ⟨e₁, e₂, key, inv⟩ => by
      cases e₁; cases e₂
      refine Coupled.map ((runs hi (key ▸ keyed) x ready m u (key ▸ inv)).imp fun r r' ⟨e, e', key', inv⟩ => ?_)
      exact ⟨by rw [e'], _, rfl, by rw [e'], e, key'.trans key, key ▸ inv⟩) ⟨rfl, rfl, rfl, inv⟩
  rw [under, under]
  simp only [passing, outside, inside, Draws.inner, lawWith_map, law_serve, PMF.map_comp]
  refine Coupled.map (run.imp ?_)
  rintro ⟨r, ⟨v, t⟩, m⟩ ⟨_, _, _, u⟩ ⟨e₁, G, post, e₂, e₃, key, inv⟩
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl, _, rfl, rfl, rfl, key ▸ keyed, key ▸ ⟨inv.base, fun _ _ _ _ q => inv.holds _ _ _ _ (post _ _ _ _ q), inv.others⟩⟩
theorem near_step (hi : i ∉ C) {x} {s : State₂ Γ} (room : ∀ id S B, x = .inr (.pool1 id S B) → (id, B) ∈ J ∧ ∑ p ∈ J, p.2 * Γ.ρ.K ≤ Qa)
    {a b} (h : Near i C J Qa A c₀ s.1 a b) : Tied (fun r r' => r.1 = r'.1 ∧ Near i C J Qa A c₀ r.1.2.1 r.2 r'.2)
      (lawWith (under (low bad i os) (passing D i run)) (outer i x s) a) (lawWith (under (units D A) (outside bad i os run)) (outer i x s) b) :=
  ((wp_outer room).tied (near_call hi) h).imp fun _ _ ⟨e, _, e', n⟩ => ⟨e, e' ▸ n⟩

end Glaze.Game.At228.Fixed.Factor
