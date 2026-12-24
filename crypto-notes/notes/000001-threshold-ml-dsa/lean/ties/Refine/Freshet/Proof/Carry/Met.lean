import Refine.Freshet.Proof.Carry.Met.Relay
import Refine.Freshet.Proof.Carry.Model
/-! # Marks meet only if hashes collide or one is all zeros or all ones -/
noncomputable section
namespace Refine.Freshet.Whole.Met
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}

omit [Lock] in
theorem calls_each {Q α β : Type} {V : Q → Type} {o : Q → Bool} {p : PMF α} {n m : ℕ} {f : (Fin n → α) → Prog Q V β}
    (h : (each n (fun _ => sample p) >>= f).Calls o m) (v : Fin n → α) : (f v).Calls o m := by
  induction n with
  | zero => exact Subsingleton.elim v _ ▸ h
  | succ n ih =>
    simp only [each, LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at h
    simpa using ih (f := fun r => f (Fin.cons (v 0) r)) (h (v 0)) (Fin.tail v)
/-- The calls of the oracles in one move of the model's game. -/
theorem host_calls (a : Rho × Mat) (y : Dealing.Move Y.G) (m : Dealing.State Y.G) :
    ((Dealing.host a y m).via (Dealing.below fun _ => ())).Calls (fun _ => true) (if y.isHash then 1 else Y.G.perMove + 4) := by
  obtain ⟨le, one, rest⟩ := Dealing.Joint.moveCalls Y.G
  have via {n} (h : (Dealing.host a y m).Calls Sum.isLeft n) :
      ((Dealing.host a y m).via (Dealing.below fun _ => ())).Calls (fun _ => true) n := by
    simpa using Prog.Calls.via (k := 1) (o' := fun _ => true) (g := Dealing.below fun _ => ()) (fun
      | .inl _ => .call_one _
      | .inr _ => trivial) h
  refine via ?_
  split
  · rename_i c
    cases y <;> first | exact (one a _ m).of_le fun _ _ => rfl | cases c
  · rename_i c
    obtain ⟨h₁, h₂, -⟩ := rest a y m
    rw [if_neg c] at h₁ h₂
    refine ((h₁.or h₂).of_le fun x hx => ?_).mono (by omega)
    rcases x with z | _
    · cases z <;> rfl
    · cases hx
theorem played_calls (E) {A : Adversary Y} {q n u : ℕ} (h : Counted A q n u) :
    (played E A).Calls (fun _ => true) (hashes Y q n + moves Y n * (Y.G.perMove + 4)) := by
  refine .sample_bind fun a => .bind_le (a := Y.s.n * 0) (.each fun _ => .sample _ _) (fun k => .bind_le (b := 0)
    (a := hashes Y q n + moves Y n * (Y.G.perMove + 4)) ?_ (fun _ => trivial) le_rfl) (le_of_eq (Nat.zero_add _))
  obtain ⟨h₁, h₂⟩ := (counts E h).1 (a, fun _ => ())
  have := Prog.Calls.serve_two (host_calls a) (calls_each h₁ k).of_map (calls_each h₂ k).of_map .empty
  rw [serve_via, one_mul, mul_comm] at this
  convert this using 2
  funext c m
  rcases c with y | ⟨i, b⟩
  · exact (serve_call (fun y m => (Dealing.host a y m).via (Dealing.below fun _ => ())) y m).symm
  · rfl
end Refine.Freshet.Whole.Met

namespace Refine.Freshet.Whole
open Common _root_.Freshet Met
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}
theorem met_le (ok : Y.Ok) (E) {A : Adversary Y} {q n u : ℕ} (h : Counted A q n u) : whole ((fun e => e.t.met) <$> played E A) ≤
    (((hashes Y q n + moves Y n * (Y.G.perMove + 4) : ℕ) : ℝ≥0∞) + 1) ^ 2 / 2 ^ 512 := by
  have hp := (played_calls E h).law
  generalize hashes Y q n + moves Y n * (Y.G.perMove + 4) = N at hp ⊢
  have meet := ro_birthday Point.law markOf (γ := 1 / 2 ^ 512) (fun x z w ne => by
    rcases e : markOf z w with b | z'
    · exact mark_mass x b
    · exact mean_le _ fun v _ => (ind_neg fun q => ne ((mark_inr q).trans (mark_inr e).symm)).trans_le zero_le)
    (played E A) (s₀ := 0) hp (fun _ => none) (by simp [Tab.size, Tab.dom])
  have named (b : Bytes) := ro_rare Point.law (W := fun z v => markOf z v = .inl b) (fun z => mark_mass z _) (played E A) hp fun _ => none
  rw [whole_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]
  show mean (lawWith (ro Point.law) _ fun _ => none) (fun r => ind r.1) ≤ _
  rw [mean_lawWith_map]
  refine (mean_ind_mono _ (E' := fun r => Collide r.2 ∨ Named r.2 (Refine.RangeKeys.Spec.zeros 64) ∨ Named r.2 Spec.plain) fun r hr => ?_).trans
    ((mean_ind_or_le ..).trans ((add_le_add meet ((mean_ind_or_le ..).trans (add_le_add (named _) (named _)))).trans ?_))
  · simp only [played, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, -, ks, -, x, hx, rfl⟩ := hr
    exact finish_met ok _ E A _ _ x hx
  · rw [ind_neg (by simp), ind_neg (by simp), ind_neg (by simp), div_eq_mul_inv (_ ^ 2), one_div]
    calc _ = ((N : ℝ≥0∞) ^ 2 + 2 * N) * (2 ^ 512)⁻¹ := by push_cast; ring
      _ ≤ _ := by
        gcongr
        rw [add_sq, mul_one]
        exact le_self_add

end Refine.Freshet.Whole
