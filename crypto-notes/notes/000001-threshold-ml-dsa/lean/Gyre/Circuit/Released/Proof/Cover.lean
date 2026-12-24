import Gyre.Circuit.Released.Proof.Top
/-! # A win in the strong box game is a win when only finished attempts count -/
noncomputable section
namespace Gyre.Circuit.Released
open Common hiding law
open Classical
open Gyre.Online (Closed valid law_ret law_bind law_sample)
open LowerBounds.Exact (law)
open scoped ENNReal
variable {len : ℕ} {ρ : Type}
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run

theorem serve_state {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ σ' : Type} (f : σ → σ')
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → σ' → Prog Q' R' (R x × σ'))
    (e : ∀ x s, h' x (f s) = (h x s).bind fun r => .ret (r.1, f r.2)) (p : Prog Q R α) (s : σ) :
    p.serve h' (f s) = (p.serve h s).bind fun r => .ret (r.1, f r.2) := by
  induction p generalizing s with
  | ret a => rfl
  | draw κ k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h' x (f s)).bind _ = ((h x s).bind _).bind _
    rw [e, Law.bind_assoc, Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)
def forget (s : List (Attempt len) × Log) : List (Attempt len) × Online.Log := (s.1, s.2.map (·.2))
theorem same_answers (prep : (Fin len → Fq) → Circ Fq (Option ρ)) (sg : ρ → Bytes → List (List Fq) × Option Sig)
    (x : Call) (s : List (Attempt len) × Log) :
    respond (Q := Empty) (R := fun _ => Unit) prep (fun r m (log : Online.Log) => pure ((sg r m).1, (m, (sg r m).2) :: log)) x
      (forget s) = (signing prep sg x s).bind fun r => .ret (r.1, forget r.2) := by
  obtain ⟨as, log⟩ := s
  cases x with
  | start => rfl
  | step j => simp only [signing, respond, forget]; split <;> simp_all [pure, Prog.bind]
  | message j m =>
    simp only [signing, respond, forget]
    split
    · split
      · split_ifs <;> rfl
      · rfl
    · rfl
  | disclose j => simp only [signing, respond, forget]; split <;> simp_all [pure, Prog.bind]
variable (H : Bytes → Out) (prep : (Fin len → Fq) → Circ Fq (Option ρ)) (sg : ρ → Bytes → List (List Fq) × Option Sig)
  (pk : PK) (p : Prog Call (fun _ => List Fq) (Bytes × Sig))
theorem strong_eq :
    mean (law (p.serve (respond prep fun r m (log : Online.Log) => pure ((sg r m).1, (m, (sg r m).2) :: log)) ([], []) >>=
      fun r => Reduce.last H true pk r.1 r.2.2)) ind =
    mean (law (p.serve (signing prep sg) ([], []))) fun z => valid H pk z.1 * ind ((z.1.1, some z.1.2) ∉ z.2.2.map (·.2)) := by
  have e := serve_state forget _ _ (same_answers prep sg) p ([], [])
  have e' : (p.serve (respond prep fun r m (log : Online.Log) => pure ((sg r m).1, (m, (sg r m).2) :: log)) ([], []) >>=
      fun r => Reduce.last H true pk r.1 r.2.2 : Closed Prop) =
      p.serve (signing prep sg) ([], []) >>= closing H pk fun z => (z.1.1, some z.1.2) ∉ z.2.2.map (·.2) := by
    refine (congrArg (Prog.bind · _) e).trans ((Law.bind_assoc _ _ _).trans (congrArg _ (funext fun r => ?_)))
    simp [Prog.bind, Reduce.last, closing, forget]
  rw [e', verdict]
theorem unlogged_le (z : (Bytes × Sig) × List (Attempt len) × Log) :
    valid H pk z.1 * ind ((z.1.1, some z.1.2) ∉ z.2.2.map (·.2)) ≤ valid H pk z.1 * ind (¬ Given z.2.1 z.2.2 z.1.1 z.1.2) :=
  mul_le_mul_right (ind_mono fun hz ⟨_, h, _⟩ => hz (List.mem_map.2 ⟨_, h, rfl⟩)) _
theorem cover_keyed :
    mean (law (p.serve (respond prep fun r m (log : Online.Log) => pure ((sg r m).1, (m, (sg r m).2) :: log)) ([], []) >>=
      fun r => Reduce.last H true pk r.1 r.2.2)) ind ≤
    mean (law (p.serve (signing prep sg) ([], []))) fun z => valid H pk z.1 * ind (¬ Given z.2.1 z.2.2 z.1.1 z.1.2) :=
  (strong_eq H prep sg pk p).trans_le (mean_mono _ fun z _ => unlogged_le H pk z)
theorem covers_box : Covers := fun H E 𝒜 => by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  show law (Circuit.game H E true 𝒜) True ≤ law (game H E 𝒜) True
  rw [game_eq, Reduce.game_eq, ← mean_ind_true, law_bind, law_sample, mean_bind]
  refine mean_mono _ fun κ _ => ?_
  cases (keyPrepare κ).run.2 with
  | none => exact ((congrArg (mean · ind) (law_ret _)).trans ((mean_pure _ _).trans (ind_neg id))).le
  | some k =>
    simp only [Option.elim, Reduce.rest, keyed]
    generalize (keyFinish E k).run.2 = x
    exact cover_keyed H (prepare (E x.1)) (completion H (x.1, E x.1) x.2 k.s1) _ _
end Gyre.Circuit.Released
