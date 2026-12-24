import Ml87.Glaze.Game.Proof.Pool.SimFrameTill
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Game.Proof.Pool.SimScoreTools` at the constants of ML-DSA-87.
/-! # Tools for the step Score: replays, loops on two sides, and shifted shares -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section Replay
variable {Z α β : Type} {V : Z → Type}
theorem grows_trans {T T' T'' : Tab V} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
theorem ro_grows {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, old⟩ := mem_ro ν hr
  rw [e]
  refine ⟨fun y v h => ?_, update_self ..⟩
  by_cases c : y = z
  · subst c; rw [update_self, old v h]
  · rwa [update_of_ne c]
/-- A program with no draw gives the same value again, on any table that holds what the first run left. -/
theorem replay (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (hp : NoDraw p) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support,
    Grows T r.2 ∧ ∀ T', Grows r.2 T' → lawWith (ro ν) p T' = .pure (r.1, T') := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨.refl _, fun _ _ => rfl⟩
  | draw l k ih => exact hp.elim
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨g, e⟩ := ro_grows hy
    obtain ⟨g', again⟩ := ih y.1 (hp _) _ r hb
    refine ⟨grows_trans g g', fun T' h => ?_⟩
    show (ro ν x T').bind _ = _
    rw [ro_some ν (h _ _ (g' _ _ e)), PMF.pure_bind]
    exact again T' h
/-- The program draws nothing. -/
structure Sure (p : Prog Z V α) : Prop where (out : NoDraw p)
theorem Sure.pure (a : α) : Sure (pure a : Prog Z V α) := ⟨trivial⟩
theorem Sure.bind {c : Prog Z V α} {f : α → Prog Z V β} (hc : Sure c) (hf : ∀ a, Sure (f a)) : Sure (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact hc.out.elim
  | ask x k ih => exact ⟨fun r => (ih r ⟨hc.out r⟩).out⟩
theorem Sure.map {c : Prog Z V α} (f : α → β) (hc : Sure c) : Sure (f <$> c) := hc.bind fun _ => .pure _
theorem Sure.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Sure (f i)) : Sure (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
end Replay

section Loops
variable {Q Q' α β σ τ A : Type} {R : Q → Type} {R' : Q' → Type}
theorem coupled_self (p : PMF α) : Coupled (fun a b => a = b ∧ a ∈ p.support) 1 0 p p := fun F F' _ h => by
  simpa using mean_mono p fun a ha => h a a ⟨rfl, ha⟩
/-- Two loops, on states that are images of one state which only grows. -/
theorem coupled_loop {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} (e : A → σ) (e' : A → τ)
    {Le : A → A → Prop} (refl : ∀ a, Le a a) (trans : ∀ a b c, Le a b → Le b c → Le a c) {n : ℕ} {f : Fin n → Prog Q R α}
    {f' : Fin n → Prog Q' R' β} {P : Fin n → α → β → A → Prop} (mono : ∀ i x y a b, Le a b → P i x y a → P i x y b)
    (step : ∀ i a, Coupled (fun r r' => ∃ b, r.2 = e b ∧ r'.2 = e' b ∧ Le a b ∧ P i r.1 r'.1 b) 1 0
      (lawWith h (f i) (e a)) (lawWith h' (f' i) (e' a))) (a : A) :
    Coupled (fun r r' => ∃ b, r.2 = e b ∧ r'.2 = e' b ∧ Le a b ∧ ∀ i, P i (r.1 i) (r'.1 i) b) 1 0
      (lawWith h (each n f) (e a)) (lawWith h' (each n f') (e' a)) := by
  induction n generalizing a with
  | zero => exact Coupled.pure ⟨a, rfl, rfl, refl a, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine Coupled.bind' (step 0 a) ?_
    rintro ⟨x, _⟩ ⟨y, _⟩ ⟨b, rfl, rfl, le, p⟩
    rw [lawWith_seq, lawWith_seq]
    refine Coupled.bind' (ih (P := fun i => P i.succ) (fun i => mono i.succ) (fun i => step i.succ) b) ?_
    rintro ⟨v, _⟩ ⟨w, _⟩ ⟨c, rfl, rfl, le', p'⟩
    exact Coupled.pure ⟨c, rfl, rfl, trans _ _ _ le le', fun i => Fin.cases (mono 0 _ _ _ _ le' p) p' i⟩
end Loops

variable {Γ : Setting}
theorem given_map {α β : Type} (p : PMF α) (f : α → β) (test : β → Prop) :
    given (p.map f) test = (given p fun x => test (f x)).map f := by
  have e : (p.map f).toOuterMeasure {x | test x} = p.toOuterMeasure {x | test (f x)} := PMF.toOuterMeasure_map_apply ..
  by_cases h : p.toOuterMeasure {x | test (f x)} = 0
  · rw [given_of_null h, given_of_null (e.trans h)]
  refine ext_mean fun φ => (ENNReal.mul_right_inj h (event_ne_top _ _)).1 ?_
  rw [mean_map, mul_mean_given, ← e, mul_mean_given, mean_map]
/-- A shift with sum zero keeps the distribution of the shares. -/
theorem sharing_shift (S : Finset (Party Γ.ρ)) {m : Party Γ.ρ → Score} (zero : ∑ l ∈ S, m l = 0) :
    (sharing S).map (· + m) = sharing S := by
  show ((Γ.row #S).coin.bind _).map _ = (Γ.row #S).coin.bind _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun E => ?_)
  have := given_map (Common.unif (Party Γ.ρ → Score)) (· + m) fun u => ∑ l ∈ S, u l = E.1
  simp only [Pi.add_apply, sum_add_distrib, zero, add_zero] at this
  rw [← this]
  exact congrArg (given · _) (unif_map_equiv (Equiv.addRight m))
theorem moved_sum (C : Finset (Party Γ.ρ)) (u : Up Γ) (id : B32) {S : Finset (Party Γ.ρ)} (some : (S \ C).Nonempty) (n : ℕ) :
    ∑ l ∈ S, moved C u id S n l = 0 := by
  obtain ⟨j, hj⟩ := min_of_nonempty some
  simp only [moved]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 sdiff_subset, sum_sub_distrib, hj]
  simp only [WithTop.coe_inj, sum_ite_eq, if_pos (mem_of_min hj), sub_self]
theorem number_inj {b : ℕ} {m n : Fin Γ.ρ.K} (h : number b m = number b n) : m = n := Fin.ext (Nat.add_left_cancel h)
theorem number_lt {b B : ℕ} (h : b < B) (n : Fin Γ.ρ.K) : number b n < B * Γ.ρ.K :=
  calc b * Γ.ρ.K + n < (b + 1) * Γ.ρ.K := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left n.2 _
    _ ≤ _ := Nat.mul_le_mul_right _ h

end Glaze.Game.Hybrid.Scoring
