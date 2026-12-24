import Ogive.Witness.Statement
import AllLive.Witness.Won
import Common.Tools.Ring
/-! # The games can be won -/
noncomputable section
namespace Ogive.Witness
open Classical Common Common.Hop Function
open Finset hiding image
open Shared.Games.Roster.Core.Wit
open AllLive.Witness (Can muAt path_true)
variable {f : Form} {Γ : Setting}

theorem can_accepts {g : (z : Ora f Γ) → z.Ans} {k : PK} {msg : Bytes} {s : Sig} {P : Prop → Prop} (w1 : Vec 6 (ZMod 16))
    (hw : (fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (g (.inl s.ct))) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = w1)
    (hz : size (centred s.z) < 524288 - 196) (hc : s.ct = take 48 (g (.inl (muAt (fun y => g (.inl y)) k msg ++ w1Encode w1))))
    (hh : weight s.h ≤ 55) (hP : ∀ p : Prop, p → P p) : Can g (accepts fips 55 k msg s) P := by
  subst hw
  unfold accepts verify recompute digest fips
  exact .bind (.bind (.bind (.bind (.call (.bind (.call (.pure (.bind (.call (.pure (.bind (.call (.pure (.pure
    (hP _ ⟨⟨hz, hc⟩, hh⟩)))))))))))))))
def anyAnswer (z : Ora f Γ) : z.Ans := z.law.support_nonempty.some
theorem any_mem (z : Ora f Γ) : anyAnswer z ∈ z.law.support := Set.Nonempty.some_mem _
theorem zero_wins (g : (z : Ora f Γ) → z.Ans) (a : Rho × Mat) :
    Can g (wins Unopened (.of a 0) [] ([], ⟨take 48 (g (.inl (muAt (fun y => g (.inl y)) (.of a 0) [] ++ w1Encode 0))), 0, fun _ => false⟩)) (· = true) := by
  refine .map (can_accepts 0 ?_ ?_ (by simp only []) ?_ fun p hp => decide_eq_true ⟨hp, by simp [Unopened]⟩)
  · funext i; simp [PK.of, high_form, Mat.app, ringMul, scale, useHint_form, decompose_form, modpm]
  · simp [size, centred]
  · simp [weight]
theorem image_zero' (A : Mat) : image A 0 = 0 := by funext n; simp [Common.image, Mat.app, ringMul, modq]
theorem wins_eval (g : (z : Ora f Γ) → z.Ans) (a : Rho × Mat) {b}
    (h : Shared.Games.Lifted.OneH.Live.Path g (wins Unopened (.of a 0) []
      ([], ⟨take 48 (g (.inl (muAt (fun y => g (.inl y)) (.of a 0) [] ++ w1Encode 0))), 0, fun _ => false⟩)) b) : b = true := by
  have nd (o : Forgery) : NoDraw (wins (f := f) (Γ := Γ) Unopened (.of a 0) [] o) := by
    unfold wins accepts verify recompute digest fips
    exact fun _ _ _ _ => trivial
  have := path_iff.1 (path_true (zero_wins g a))
  rw [fixed_eval g (nd _)] at this
  have h' := path_iff.1 h
  rw [fixed_eval g (nd _)] at h'
  exact ((PMF.mem_support_pure_iff ..).1 h').trans ((PMF.mem_support_pure_iff ..).1 this).symm
attribute [local irreducible] wins
theorem won : Won := by
  intro Γ h0
  refine ⟨fun ok => chance_one fun g => ?_, fun slots ok => chance_one fun g => ?_⟩
  · have z : update (0 : Γ.Party → Pair) Γ.u 0 = 0 := update_eq_self ..
    have c : Three.Checked (0 : Γ.Party → Pair) := fun S _ g => by simpa [Three.triple] using ok
    rintro ⟨_, y, ⟨a, -, x, hx, rfl⟩, run, fin⟩
    rw [h0] at hx; obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    obtain ⟨_, h1, h2⟩ := path_bind_iff.1 run
    obtain ⟨⟨_, _⟩, h1, rfl⟩ := path_map_iff.1 h1
    simp only [Three.answer, Three.State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, c, decide_true, if_true] at h1
    cases h1; cases h2
    simp only [Option.elim_some, Three.vector, Pi.zero_apply, sum_const_zero, image_zero'] at fin
    exact Bool.noConfusion (wins_eval g a fin)
  · have z : update (fun _ : Fin 2 => (0 : Pair)) (Pairs.hidden Γ) 0 = 0 := update_eq_self ..
    rintro ⟨_, y, ⟨a, -, x, hx, rfl⟩, run, fin⟩
    rw [h0] at hx; obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    obtain ⟨_, h1, h2⟩ := path_bind_iff.1 run
    obtain ⟨⟨_, _⟩, h1, rfl⟩ := path_map_iff.1 h1
    simp only [Pairs.answer, Pairs.State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, Pi.zero_apply, ok, implies_true,
      decide_true, if_true] at h1
    cases h1; cases h2
    have v : Pairs.vector a.2 0 = 0 := by simp [Pairs.vector, image_zero']
    simp only [Option.elim_some, v] at fin
    exact Bool.noConfusion (wins_eval (f := .pairs slots) g a fin)
end Ogive.Witness
