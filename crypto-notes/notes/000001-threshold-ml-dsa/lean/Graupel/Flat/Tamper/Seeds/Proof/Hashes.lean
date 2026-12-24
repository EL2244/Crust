import Graupel.Flat.Tamper.Proof.OuterRun
import Graupel.Flat.Tamper.Seeds.Proof.Steps
/-! # Flat Graupel with a tied seed: the search for a collision lists no table and no sharing -/
noncomputable section
namespace Graupel.Flat.Tamper.Seeds
open Classical Function Common Common.Threshold
open Graupel.Turns.Crew (Only)
open Graupel.Proof.Commit (leaves_bind leaves_map leaves_then)
open Graupel.Flat.Tamper.Outward
variable {E : Evaluator} {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}
theorem serve_kept {P : Q → Prop} {J : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} (keep : ∀ x s, P x → J s → Leaves (J ·.2) (h x s))
    {p : Prog Q R α} (only : Only P p) : ∀ s, J s → Leaves (J ·.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun s u b => ih b (only b) s u
  | ask x k ih => exact fun s u => leaves_bind (keep x s only.1 u) fun r v => ih r.1 (only.2 _) r.2 v
/-- The list holds no table and no sharing. -/
def Clean (l : List (HashInput E)) : Prop := ∀ y ∈ l, Plain (.hash y)
theorem found_clean (G) (F : Primitives E) (T N C) (B : Keygen.Adversary G F T N) :
    Leaves (fun o => ∀ x ∈ o, Plain (.hash x.1) ∧ Plain (.hash x.2)) ((toCollision G F T N C).run B ()) := by
  unfold toCollision
  dsimp only
  rw [replaying_eq]
  refine Proof.Hops.Keygen.leaves_fmap (Proof.Text.leaves_serve
    (P := fun o : Option (HashInput E × HashInput E) => ∀ x ∈ o, Plain (.hash x.1) ∧ Plain (.hash x.2)) ?_ _ _)
  refine leaves_bind (P := fun y => Clean y.2.2.2.2.2) (leaves_then (P := fun y => y.2.2.2 = []) (leaves_map _ fun _ => rfl)
    fun y e => by rw [e]; nofun) fun y u => leaves_bind (serve_kept (P := fun _ => True) (J := fun s => Clean s.2.2.2.2)
      (fun x s _ u => ?_) (Turns.Crew.only_true _) _ u) fun r v => ?_
  · rcases x with (x | d) | c <;> unfold Outward.both <;> dsimp only <;> split_ifs <;> try exact u
    · refine leaves_then (P := fun r => Clean r.2.2.2) ?_ fun _ v => v
      obtain ⟨_, _, ⟨w, s⟩, κ, l⟩ := s
      rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
      · exact leaves_map _ fun _ => u
      · unfold Outside.host hosting
        dsimp only
        split_ifs
        swap; · exact u
        refine leaves_then (P := fun r => Clean r.2.2) ?_ fun _ v => v
        cases input (s i).secrets x with
        | none => exact u
        | some y =>
          refine leaves_then (serve_kept (J := Clean) (fun z l p v => ?_) (plain_step (s i) n y) l u) fun _ v => v
          rcases z with z | z | _
          exacts [leaves_map _ fun _ => v, fun y m => (List.mem_cons.1 m).elim (· ▸ p) (v y), leaves_map _ fun _ => v]
      · exact u
      · exact x.elim
    · exact leaves_map _ fun _ => u
    · exact leaves_map _ fun _ => u
  · obtain ⟨a, _, _ | b, s⟩ := r
    · nofun
    refine leaves_then (P := fun o => ∀ x ∈ o, Plain (.hash x.1) ∧ Plain (.hash x.2)) (fun x m => ?_) fun o u => by cases b; nofun; exact u
    have := List.mem_product.1 (List.mem_of_find?_eq_some m)
    exact ⟨v _ this.1, v _ this.2⟩
theorem hashes : Hashes := fun f E F => by
  refine ⟨rfl, fun G T N C B => le_of_eq (congrArg odds ?_)⟩
  have same {x : HashInput E} (h : Plain (.hash x)) : (rehashed f F).hash x = F.hash x := by
    cases x <;> first | rfl | exact h.elim
  have := found_clean G (rehashed f F) T N C B
  generalize (toCollision G (rehashed f F) T N C).run B () = p at this
  induction p with
  | ret o => exact congrArg Prog.ret (decide_eq_decide.2 (exists_congr fun x => and_congr_right fun m => by
      rw [same (this x m).1, same (this x m).2]))
  | draw q k ih => exact congrArg _ (funext fun b => ih b (this b))
  | ask z k ih => exact z.elim
end Graupel.Flat.Tamper.Seeds
