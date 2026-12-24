import Graupel.Moves.Quantum.Proof.CountImitate
/-! # Across resharing with calls in superposition: the counts of the two lower layers -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Proof.Whole (sided byMark)
open Graupel.Adaptive.After (rate leaves_through)
open Wide.Steady.Count (funded_imitate profile_imitate)
open Sums.Steady.Count (funded_toSign profile_toSign)

theorem profiles : Profiles := fun S E L F => ⟨profile_imitate L S F, profile_toSign L E S⟩
theorem imitated : Imitated := fun S _ L F B m sends => by
  have one (d s g) : Owns (Wide.Steady.imitate L S F) (Wide.Steady.steady S) (sided (rate (Sums.Steady.Count.rate d s g) g) 0) B
      (3 * d + ((37 * d + 256 * s + 3 * g + 17025 * 0) * m + 0)) :=
    let ⟨_, _, h⟩ := funded_imitate L S F d s g 0
    h.owns sends (by rintro ((x | _) | _) h; exacts [(if_neg h).le, show g ≤ _ by omega, show g ≤ _ by omega])
  have mark (x : Sums.Call L) : (Sums.Steady.looks x).toNat ≤ Sums.Steady.Count.rate 1 1 0 x ∧
      (!Sums.Steady.looks x).toNat ≤ Sums.Steady.Count.rate 0 0 1 x := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y
    case deal => cases y <;> exact ⟨le_rfl, le_rfl⟩
    all_goals exact ⟨le_rfl, le_rfl⟩
  exact ⟨(one 1 1 0).own (by rintro (((x | _) | _) | _); exacts [(mark x).1, le_rfl, le_rfl, le_rfl]) (by omega),
    (one 0 0 1).own (by rintro (((x | _) | _) | _); exacts [(mark x).2, le_rfl, le_rfl, le_rfl]) (by omega)⟩
theorem paid : Paid := fun S E L B m _ sends => by
  have one (d s g) : Owns (Sums.Steady.toSign L E S) (middle S) (sided (rate (Signer.Call.rate d s g) g) 0) B
      (3 * d + ((35 * d + g + 128 * s + 256 * 0) * m + 0)) :=
    let ⟨_, _, h⟩ := funded_toSign L E S d s g 0
    h.owns sends (by
      rintro ((x | _) | _) h
      exacts [by cases x <;> first | exact absurd rfl h | exact (if_neg h).le | rfl, le_rfl, le_rfl])
  exact ⟨(one 1 0 0).own (by
      rintro (((x | _) | _) | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega),
    (one 0 1 1).own (by
      rintro (((x | _) | _) | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl, le_rfl, le_rfl]) (by omega)⟩

/-! ## A layer U above the two layers -/
namespace Count
variable {I Q α : Type} {R : Q → Type} {S : Source} {E : Evaluator} {L : Line} (F : Primitives E)
  {U : Layer I R α (Sign.Public engine) (Wide.Asked E L S) Sign.Output} {o : Q → Bool}
theorem profile_below {c : ℕ → ℕ} (h : U.Profile o (Wide.Steady.steady S) c) (mono : Monotone c) :
    ((U.comp (Wide.Steady.imitate L S F)).comp (Sums.Steady.toSign L E S)).Profile o (After.Steady.lowest S) fun k => c (max k 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp h (profiles S E L F).1) (profiles S E L F).2) fun k => mono (by omega)
/-- Below the layers an oracle call weighs 1, a string nothing, another message g and a private call e. -/
theorem owns_below {A n g e} (l : e ≤ 1) (h : Owns U o (sided (byMark (Wide.Steady.steady S) 2 (142 + 3 * g + 18049 * e)) e) A n) :
    Owns ((U.comp (Wide.Steady.imitate L S F)).comp (Sums.Steady.toSign L E S)) o (sided (rate (Signer.Call.rate 1 0 g) g) e) A (n + 6) := by
  obtain ⟨_, _, a⟩ := funded_imitate L S F 1 e (35 * 1 + g + 128 * 0 + 256 * e) e
  obtain ⟨_, _, b⟩ := funded_toSign L E S 1 0 g e
  rw [show n + 6 = 3 * 1 + (3 * 1 + (n + 0) + 0) by omega]
  refine (h.comp ⟨a.first, fun x s k n v u => a.host x s k n v (le_trans (Nat.add_le_add_left ?_ _) u), a.last⟩).comp b
  rcases x with (x | _) | _
  · show ite _ _ _ ≤ ite (Wide.Steady.looks x = true) _ _
    split_ifs <;> omega
  all_goals show 35 * 1 + g + 128 * 0 + 256 * e ≤ 142 + 3 * g + 18049 * e; omega
attribute [local irreducible] Leaves in
/-- The two layers pass the output on. -/
theorem hinted_below {B : Wide.Asker L S E} (h : ∀ i, Leaves Key.Hinted (B i)) (i) :
    Leaves Key.Hinted ((Sums.Steady.toSign L E S).run ((Wide.Steady.imitate L S F).run B) i) :=
  have b (i) : Leaves Key.Hinted ((Wide.Steady.imitate L S F).run B i) := leaves_through (fun _ => id) nofun h i
  leaves_through (fun _ => id) nofun b i
end Count
end Graupel.Reshare.Moves.Steady
