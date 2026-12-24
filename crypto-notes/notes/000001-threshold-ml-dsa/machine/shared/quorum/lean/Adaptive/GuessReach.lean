import Adaptive.Guess
import Oracle.GenBaseA
/-! The families with which a play can end. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Classical
open E2E (Y)
variable {Q σ C τ F : Type} {W : Num → Com} {D : Num → Prop}

def Reached (W : Num → Com) (D : Num → Prop) (V : Num → Com) : Prop :=
  fixed V = fixed W ∧ ∀ d, (V d).bad.length ≤ (W d).f ∧ (W d).bad ⊆ (V d).bad ∧ (¬ D d → (V d).bad = (W d).bad)
theorem reached (cmd : C → Option (Cmd Q)) (st : St Q σ C τ) (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) : ∀ s : State σ τ, A.Budget (outside D) 0 →
    Reached W D s.1 → LazyTools.Rets (fun r => Reached W D r.2.1) (A.via (adaptive cmd st) s) := by
  induction A with
  | ret o => exact fun _ _ h => h
  | coin d k ih => exact fun s b h x hx => ih x s (b x hx) h
  | ask c k ih =>
    intro s b h
    have n : ∀ a s', Reached W D s'.1 → LazyTools.Rets (fun r => Reached W D r.2.1) ((k a).via (adaptive cmd st) s') :=
      fun a s' => ih a s' ((b.2 a).mono (Nat.sub_le ..))
    cases c with
    | base c =>
      simp only [Prog.via, adaptive]
      split
      · rw [Orc.map_bind']; exact LazyTools.rets_bind _ fun r => n _ (s.1, r.2) h
      · exact n _ s h
    | corrupt p =>
      have i : D p.1 := Classical.byContradiction fun z => by have := b.1; simp [outside, z] at this
      simp only [Prog.via, adaptive, Prog.bind]
      split
      · next f =>
        refine n _ (corruption s.1 p, _) ⟨h.1, fun d => ⟨?_, fun j z => ?_, fun z => ?_⟩⟩
        · show (if d = p.1 then p.2 :: (s.1 d).bad else (s.1 d).bad).length ≤ _
          split
          · next e => subst e; exact Nat.le_trans f.2 (Nat.le_of_eq (congrArg (fun x => (x (fun _ => []) p.1).f) h.1))
          · exact (h.2 d).1
        · show j ∈ if d = p.1 then p.2 :: (s.1 d).bad else (s.1 d).bad
          split
          · exact List.mem_cons_of_mem _ ((h.2 d).2.1 z)
          · exact (h.2 d).2.1 z
        · show (if d = p.1 then p.2 :: (s.1 d).bad else (s.1 d).bad) = _
          rw [if_neg fun e : d = p.1 => z (e ▸ i)]; exact (h.2 d).2.2 z
      · exact n _ s h
/-- The same premise for the meaning of a quantum adversary. -/
theorem outside_den {G : Reg XQ Y} (up : Cmd XQ → C) (A : QP G (Adaptive C) (Ans ⊕ Loot σ) F) (h : A.Budget (outside D) 0 0) :
    (A.den (asLate up)).Budget (outside D) 0 := by
  have b : ∀ t v, (A.born t v).Budget (outside D) 0 := fun t => by
    induction A with
    | ret o => exact fun _ => trivial
    | ask q k ih => exact fun v => ⟨h.1, fun a => by have := h.2 a; rw [Nat.zero_sub] at this ⊢; exact ih a this v⟩
    | coin d k ih => exact fun v b hb => ih b (h b hb) v
    | meas I k ih => exact fun v o _ => ih o (h o) _
    | qry u k ih => exact fun v => ih h.2 _
  unfold QP.den
  generalize readAll G.y0 G.pts = U
  induction U with
  | ret x => exact b _ _
  | coin d k ih => exact fun x _ => ih x
  | ask p k ih =>
    rw [asLate, Prog.bind]
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    rcases a with (y | l) | l
    · exact ih y
    · exact fun b _ => b.elim
    · exact fun b _ => b.elim
end Threshold.Moulin.Guess
