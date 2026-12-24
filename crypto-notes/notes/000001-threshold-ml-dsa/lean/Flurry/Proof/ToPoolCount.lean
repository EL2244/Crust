import Flurry.Proof.BaseFrame
import Common.Prog
import Common.Oracle
import Common.OracleGames.Proof.CountLaw
import Common.Basic
import Common.MLDSA
import Common.Dist
import Common.Hardness
/-! # The player of the pool makes at most one early call for each Reveal -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
variable {G : Setting} {Q Q' Z σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem serve_marked {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, Law.Calls o' (h x s) (o x).toNat) (p : Prog Q R α) : ∀ n s, Law.Calls o p n → Law.Calls o' (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n s hn b hb => ih b n s (hn b hb)
  | ask x k ih =>
    intro n s hn
    exact Law.calls_mono (calls_add (e x s) fun r => ih r.1 _ r.2 (hn.2 r.1)) (by have := hn.1; omega)
theorem law_calls {o : Q → Bool} {p : Prog Q R α} : ∀ {n}, p.Calls o n → Law.Calls o p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun hn b _ => ih b (hn b)
  | ask x k ih => exact fun hn => ⟨hn.1, fun r => ih r (hn.2 r)⟩
theorem aside_calls {o : Z → Bool} {p : Prog (Z ⊕ Own G) (Over G V) α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside Own.law p) n := by
  refine Law.calls_map.2 (serve_marked ?_ p n _ h)
  rintro (z | z) T
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [keeps]; cases T z; exacts [fun _ _ => trivial, trivial]
section
variable {o : Z → Bool}
theorem front {p : Act σ (Over G V) α} {f : α → Act σ (Over G V) β} {o : Z ⊕ Own G → Bool} {n : ℕ} (h : ACalls o p 0)
    (h' : ∀ a, ACalls o (f a) n) : ACalls o (p >>= f) n := (graded_calls o).front h h'
theorem own_none (x : Own G) : Law.Calls (Sum.elim o fun _ => false) (own (V := V) x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem pair_none (m : Mem G) (i j x) : ACalls (σ := σ) (Sum.elim o fun _ => false) (byPair (V := V) m i j x) 0 :=
  .up (by split_ifs <;> exact own_none _)
theorem each_none {n : ℕ} {f : Fin n → Act σ (Over G V) α} {o : Z ⊕ Own G → Bool} (h : ∀ i, ACalls o (f i) 0) :
    ACalls o (each n f) 0 := ACalls.each h
theorem base_none (m : Mem G) (k r u) : ACalls (σ := σ) (Sum.elim o fun _ => false) (baseOf (V := V) m k r u) 0 :=
  front (each_none fun _ => .ite _ (pair_none _ _ _ _) (.pure _)) fun _ => .pure _
theorem turns_none (k : Key G) : ACalls (σ := σ) (Sum.elim o fun _ => false) (turnsOf (V := V) k) 0 := .map (.up (own_none _)) _
theorem spins_none (k : Request G) : ACalls (σ := σ) (Sum.elim o fun _ => false) (spinsOf (V := V) k) 0 :=
  .map (.up (own_none _)) _
theorem readH_none (x : GIn G) (K) : Law.Calls (Sum.elim o fun _ => false) (readG (V := V) x K) 0 := by
  cases x with
  | commit st sd => rw [readG]; cases K.cells (st, sd); exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial]
  | _ => exact own_none _
end
abbrev early : (Bytes ⊕ Pool.Call (Slot G)) ⊕ Own G → Bool := Sum.elim Pool.isEarly fun _ => false
theorem readF_none (A : Mat) (y) (K : Kept G) : Law.Calls early (readH (pooled (G := G) A).h y K) 0 := by
  rw [readH]; cases K.set y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem early_parts (A : Mat) (m : Mem G) :
    Parts (fun n _ p => ACalls early p n) (sim A (pooled A)) ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ m where
  h x := calls_H (readH_none x)
  f y := calls_fips (readF_none A y)
  offer _ _ := front (.sample _) fun _ => front (each_none fun _ => .ite _ (pair_none _ _ _ _) (.sample _)) fun _ =>
    front (.modify _) fun _ => .pure _
  «open» _ _ := front (.sample _) fun _ => .ite _
    (front (turns_none _) fun _ => front .get fun _ => front (each_none fun _ => .ite _ (.up (own_none _)) (.pure _)) fun _ =>
      front (.act fun _ => Law.calls_map.2 (calls_sample _)) fun _ => front (.modify _) fun _ => .pure _)
    (front (.sample _) fun _ => front (.modify _) fun _ => .pure _)
  keep _ _ _ _ _ := front (base_none _ _ _ _) fun _ => front (.modify _) fun _ => pair_none _ _ _ _
  enter _ _ _ _ _ _ := front (base_none _ _ _ _) fun _ => front .get fun _ => front (pair_none _ _ _ _) fun _ => front (.test _) fun _ =>
    front (.modify _) fun _ => .sample _
  commit _ := front (.sample _) fun _ => front (.modify _) fun _ => .pure _
  reveal _ _ _ _ := front (.sample _) fun _ => front (spins_none _) fun _ => .ite _
    (.mono (front (.test _) fun _ => front .get fun _ => front (.need _) fun _ =>
      front (each_none fun _ => .ite _ (.up (own_none _)) (front .get fun _ => .pure _)) fun _ => front (.sample _) fun _ =>
      front .get fun _ => front (.up (readF_none A _ _)) fun _ => front (.act fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ =>
      front (.modify _) fun _ => front (.need _) fun _ => front (.modify _) fun _ => .pure _) (Nat.zero_le 1))
    (ACalls.bind (a := 1) (b := 0) (.act fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => front (.modify _) fun _ => .pure _)
  answer _ _ _ _ _ _ _ := front .get fun _ => front (.test _) fun _ => front (each_none fun _ => .ite _ (pair_none _ _ _ _) (.pure _)) fun _ => front (turns_none _) fun _ =>
    front .get fun _ => .ite _ (.pure _) (front (.sample _) fun _ => front (.set _) fun _ => .pure _)
  give _ _ _ := pair_none _ _ _ _
  take _ _ _ _ := front (pair_none _ _ _ _) fun _ => .pure _
theorem early_calls (𝒜 : Attacker G) (W : Forgery G → Prop → Read → Mem G → Kept G → Prop) (v : ℕ)
    (h : ∀ rho A, (𝒜 rho A).Calls Call.isReveal v) (A : Mat) : Law.Calls Pool.isEarly (simulate A (pooled A) 𝒜 W) v := by
  refine aside_calls fun rho _ => ?_
  show Law.Calls early ((𝒜 rho A).serve _ _ >>= _) (v + (7 * 0 + 0))
  refine calls_add (serve_marked (fun x s => ?_) _ v _ (law_calls (h rho A))) fun r =>
    calls_add (reading_calls (c := sim A (pooled A)) (readF_none A) A W rho r.1 r.2.2) fun _ => trivial
  refine Law.calls_mono (step_calls rho A x s ((early_parts A s.1).guard (graded_calls _))) ?_
  cases x <;> simp [Costs.step, Call.isReveal]
end Flurry.ToPool
