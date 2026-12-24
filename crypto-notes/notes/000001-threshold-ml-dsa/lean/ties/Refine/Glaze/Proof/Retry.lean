import Refine.Glaze.Proof.Base
import Refine.Glaze.Statement.Parts.Rotation
/-! # Loops that try until a value is kept -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open ControlFlow
variable {α γ σ : Type}

theorem tried_shift (t : ℕ → Option (α × ℕ)) (n i : ℕ) : tried t (n + 1) i = (t i).bind fun x => tried t n x.2 := by
  induction n with
  | zero => simp only [tried]; cases h : t i <;> simp [h]
  | succ n ih =>
    rw [tried, ih]
    cases h : t i <;> simp [tried]
/-- One turn of retry. -/
theorem retry_eq (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (i : ℕ) :
    retry t keep i = (t i).bind fun x => if keep x.1 then some x else retry t keep x.2 := by
  cases e : t i with
  | none =>
    rw [retry, dif_neg, Option.bind_none]
    rintro ⟨n, x, hx, -⟩
    cases n with
    | zero => simp [tried, e] at hx
    | succ n => simp [tried_shift, e] at hx
  | some y =>
    rw [Option.bind_some]
    have sh (n : ℕ) : tried t (n + 1) i = tried t n y.2 := by rw [tried_shift, e]; rfl
    split
    · rename_i k
      have h : ∃ n, ∃ x ∈ tried t n i >>= t, keep x.1 := ⟨0, y, by simp [tried, e], k⟩
      have z : Nat.find h = 0 := (Nat.find_eq_zero h).2 ⟨y, by simp [tried, e], k⟩
      rw [retry, dif_pos h, z]; simp [tried, e]
    · rename_i k
      unfold retry
      by_cases h : ∃ n, ∃ x ∈ tried t n y.2 >>= t, keep x.1
      · have h' : ∃ n, ∃ x ∈ tried t n i >>= t, keep x.1 := by
          obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by rwa [sh]⟩
        have z : Nat.find h' = Nat.find h + 1 := by
          rw [Nat.find_eq_iff]
          refine ⟨by rw [sh]; exact Nat.find_spec h, fun n hn => ?_⟩
          cases n with
          | zero => simpa [tried, e] using k
          | succ n => rw [sh]; exact Nat.find_min h (by omega)
        rw [dif_pos h, dif_pos h', z, sh]
      · rw [dif_neg h, dif_neg]
        rintro ⟨n, hn⟩
        cases n with
        | zero => exact k (by simpa [tried, e] using hn)
        | succ n => exact h ⟨n, by rwa [sh] at hn⟩
/-- A kept value is that of some try. -/
theorem retry_mem {t : ℕ → Option (α × ℕ)} {keep : α → Prop} {i x} (h : retry t keep i = some x) :
    keep x.1 ∧ ∃ j, t j = some x := by
  unfold retry at h
  split at h
  · rename_i e
    obtain ⟨y, hy, k⟩ := Nat.find_spec e
    rw [Option.mem_def, h] at hy
    cases hy
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨k, j, hj⟩
  · cases h
/-- A loop that never returns a value runs without end, if no turn panics. -/
theorem loop_div' (body : σ → Result (ControlFlow σ γ)) (I : σ → Prop)
    (h : ∀ x, I x → body x = .div ∨ body x ⦃ r => ∃ x', r = cont x' ∧ I x' ⦄) (x : σ) (hx : I x) : loop body x = .div := by
  have : ∀ x, I x → dspec (loop body x) fun _ => False := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) fun _ => False) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y fun _ => False) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      rcases h x hx with e | e
      · simp only [e, bind_div]; exact .div _
      · obtain ⟨r, e, x', rfl, hx'⟩ := spec_imp_exists e
        simp only [e, bind_ok]
        exact ih x' hx'
  have d := this x hx
  generalize loop body x = m at d
  cases d with
  | ret a => exact a.elim
  | div => rfl
/-- A loop whose turns make one try each, and end the loop if it is kept. -/
theorem Runs.retry (body : σ → Result (ControlFlow σ γ)) (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (At : σ → ℕ → Prop)
    (post : γ → α × ℕ → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hs : ∀ s j, At s j → Runs (body s) (t j) fun r x =>
      (keep x.1 → ∃ y, r = done y ∧ post y x) ∧ (¬ keep x.1 → ∃ s', r = cont s' ∧ At s' x.2)) :
    Runs (loop body s) (Glaze.retry t keep i) post := by
  cases e : Glaze.retry t keep i with
  | none =>
    refine loop_div' body (fun s => ∃ j, At s j ∧ Glaze.retry t keep j = none) ?_ s ⟨i, h0, e⟩
    rintro s ⟨j, h1, h2⟩
    have := hs s j h1
    rw [retry_eq] at h2
    cases e' : t j with
    | none => rw [e'] at this; exact .inl this
    | some x =>
      rw [e'] at this h2
      rw [Option.bind_some] at h2
      have k : ¬ keep x.1 := fun k => by simp [k] at h2
      rw [if_neg k] at h2
      refine .inr (spec_mono this fun r hr => ?_)
      obtain ⟨s', rfl, h⟩ := hr.2 k
      exact ⟨s', rfl, x.2, h, h2⟩
  | some y =>
    have key : ∀ n s i, At s i → tried t n i >>= t = Option.some y → keep y.1 →
        (∀ m < n, ¬ ∃ x ∈ tried t m i >>= t, keep x.1) → loop body s ⦃ r => post r y ⦄ := by
      intro n
      induction n with
      | zero =>
        intro s i h1 h2 k _
        have := hs s i h1
        rw [show t i = Option.some y by simpa [tried] using h2] at this
        rw [loop_turn]
        refine spec_bind this fun r hr => ?_
        obtain ⟨z, rfl, hz⟩ := hr.1 k
        simpa using hz
      | succ n ih =>
        intro s i h1 h2 k lo
        have := hs s i h1
        cases e' : t i with
        | none => simp [tried_shift, e'] at h2
        | some x =>
          have sh (n : ℕ) : tried t (n + 1) i = tried t n x.2 := by rw [tried_shift, e']; rfl
          have k' : ¬ keep x.1 := fun k' => lo 0 (by omega) ⟨x, by simp [tried, e'], k'⟩
          rw [e'] at this
          rw [loop_turn]
          refine spec_bind this fun r hr => ?_
          obtain ⟨s', rfl, h⟩ := hr.2 k'
          exact ih s' x.2 h (by rwa [sh] at h2) k fun m hm => by rw [← sh]; exact lo (m + 1) (by omega)
    have k := (retry_mem e).1
    unfold Glaze.retry at e
    split at e
    · rename_i h
      exact key _ s i h0 e k fun m hm => Nat.find_min h hm
    · cases e

end Refine.Glaze
