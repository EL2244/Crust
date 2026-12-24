import Ml87.Glaze.Centred.Game.Proof.Pool.Flat
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Glaze.Centred.Game.Proof.Pool.CountsTools` at the constants of ML-DSA-87.
/-! # Rules for what a program pays, and what `control` pays -/
noncomputable section
namespace Glaze.Game.Hybrid.Count
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
variable {Γ : Setting}

section Rules
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {a b n : ℕ}
theorem ret (x : α) : Paid c (pure x : Prog Q R α) n := trivial
theorem draw (p : PMF α) : Paid c (sample p : Prog Q R α) n := fun _ _ => trivial
theorem one (x : Q) (h : c x ≤ n) : Paid c (call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem seq {p : Prog Q R α} {f : α → Prog Q R β} (a b : ℕ) (le : a + b ≤ n) (hp : Paid c p a) (hf : ∀ x, Paid c (f x) b) :
    Paid c (p >>= f) n := (hp.bind hf).mono le
/-- The first part is free. -/
theorem free {p : Prog Q R α} {f : α → Prog Q R β} (hp : Paid c p 0) (hf : ∀ x, Paid c (f x) n) : Paid c (p >>= f) n :=
  seq 0 n (by omega) hp hf
/-- The second part is free. -/
theorem rest {p : Prog Q R α} {f : α → Prog Q R β} (hp : Paid c p n) (hf : ∀ x, Paid c (f x) 0) : Paid c (p >>= f) n :=
  seq n 0 (by omega) hp hf
theorem map {p : Prog Q R α} {f : α → β} (hp : Paid c p n) : Paid c (f <$> p) n := rest (f := fun x => pure (f x)) hp fun _ => trivial
theorem loop {m : ℕ} {f : Fin m → Prog Q R α} (hf : ∀ i, Paid c (f i) a) : Paid c (each m f) (m * a) := by
  induction m with
  | zero => trivial
  | succ m ih => exact seq a (m * a) (by ring_nf; rfl) (hf 0) fun _ => rest (ih fun i => hf i.succ) fun _ => trivial
theorem loop_le {m : ℕ} {f : Fin m → Prog Q R α} (M a : ℕ) (hm : m ≤ M) (le : M * a ≤ n) (hf : ∀ i, Paid c (f i) a) :
    Paid c (each m f) n := (loop hf).mono ((Nat.mul_le_mul_right a hm).trans le)
theorem loop_free {m : ℕ} {f : Fin m → Prog Q R α} (hf : ∀ i, Paid c (f i) 0) : Paid c (each m f) 0 := loop hf
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hN : Γ.ρ.N ≤ 25) (a : ℕ) (le : 25 * a ≤ n)
    (hf : ∀ l, Paid c (f l) a) : Paid c (forMembers S d f) n :=
  loop_le 25 a hN le fun l => by split; exacts [hf l, trivial]
theorem members_free {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hf : ∀ l, Paid c (f l) 0) :
    Paid c (forMembers S d f) 0 := loop_free fun l => by split; exacts [hf l, trivial]
theorem elim {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (hp : Paid c p n) (hf : ∀ x, Paid c (f x) n) :
    Paid c (o.elim p f) n := by cases o; exacts [hp, hf _]
/-- A host that answers each call within its price. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Paid c' (h x s) (c x)) {p : Prog Q R α} (hp : Paid c p n) (s : σ) :
    Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (hp y hy) s
  | ask x k ih => have := hp.1; exact seq (c x) (n - c x) (by omega) (hh x s) fun r => ih r.1 (hp.2 r.1) r.2
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Paid c' (g x) (c x)) {p : Prog Q R α} (hp : Paid c p n) :
    Paid c' (p.via g) n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (hp y hy)
  | ask x k ih => have := hp.1; exact seq (c x) (n - c x) (by omega) (hg x) fun r => ih r (hp.2 r)
/-- Two counts give a price for two classes of calls. -/
theorem two {o : Q → Bool} {p : Prog Q R α} (k k' : ℕ) (h : Law.Calls o p a) (h' : Law.Calls (!o ·) p b) :
    Paid (fun x => if o x then k else k') p (k * a + k' * b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x f ih =>
    have e := h.1; have e' := h'.1
    have i := fun r => ih r (h.2 r) (h'.2 r)
    cases hx : o x <;> simp only [hx, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at e e' i
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      exact ⟨by simp [hx, mul_add, ← add_assoc], fun r => (i r).mono (by simp [hx, mul_add, ← add_assoc])⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      exact ⟨by simp only [hx, mul_add, if_true]; omega, fun r => (i r).mono (by simp only [hx, mul_add, if_true, Nat.add_sub_cancel]; omega)⟩
theorem calls {o : Q → Bool} {p : Prog Q R α} (e : ∀ x, c x = (o x).toNat) (h : Paid c p n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy)
  | ask x f ih => exact ⟨e x ▸ h.1, fun r => ih r (e x ▸ h.2 r)⟩
variable {hash : Bytes → Prog Q R Out} (hh : ∀ x, Paid c (hash x) a)
include hh
theorem digested (k : PK) (m : Bytes) : Paid c (digest hash k m) (2 * a) :=
  seq a a (by omega) (hh _) fun _ => rest (hh _) fun _ => trivial
theorem accepted (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) : Paid c (accepts hash ω k m s) (4 * a) :=
  rest (seq (3 * a) a (by omega) (seq (2 * a) a (by omega) (digested hh k m) fun _ => rest (hh _) fun _ => trivial)
    fun _ => rest (hh _) fun _ => trivial) fun _ => trivial
end Rules

theorem rows_le {ρ : Row} (h : ρ ∈ rows) : ρ.N ≤ 25 ∧ ρ.K ≤ 388 := by revert ρ; decide +kernel
theorem sized_le (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) : Γ.ρ.N ≤ 25 ∧ ∀ r, (Γ.row r).K ≤ 388 :=
  ⟨(rows_le row).1, fun r => (rows_le (sized r)).2⟩

/-- Prices of the operations: `m` for a mask, `h` for another oracle, `s` for a score, `v` for a check and `u` for the rest. -/
def weight (m h s v u : ℕ) : Op Γ → ℕ
  | .ora (.mask ..) => m | .hash _ | .ora _ => h | .score .. => s | .check .. => v | _ => u
variable {m h s v u : ℕ}
theorem steered (t : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Paid (weight (Γ := Γ) m h s v u) (steer t k mu x) (128 * h) :=
  seq (64 * h) (64 * h) (by omega) (loop fun _ => one _ le_rfl) fun _ => rest (loop fun _ => map (one _ le_rfl)) fun _ => trivial
theorem controlled (hN : Γ.ρ.N ≤ 25) (hK : ∀ r, (Γ.row r).K ≤ 388) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ)
    (l : Ledger Γ) : Paid (weight m h s v u) (control k i run x l) (59391 * h + 388 * s + 25 * v + u) := by
  have hash (x) : Paid (weight (Γ := Γ) m h s v u) (op (.hash x)) h := one _ le_rfl
  rcases x with t | x
  · cases t <;> trivial
  cases x with
  | join id S B =>
    rw [control]; split
    · exact seq u 0 (by omega) (one _ le_rfl) fun _ => by split <;> trivial
    · trivial
  | ready id =>
    rw [control]; split
    · exact seq u 0 (by omega) (one _ le_rfl) fun _ => trivial
    · trivial
  | commit id b =>
    rw [control]; split
    · split
      · exact seq u 0 (by omega) (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | reveal id b cms sums =>
    rw [control]; split
    · split
      · exact seq (2 * h) (h + u) (by omega) (digested hash _ _) fun _ => seq h u le_rfl (one _ le_rfl) fun _ =>
          rest (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | score id b seeds =>
    rw [control]; split
    · split
      · refine seq (25 * h) (2 * h + 388 * (153 * h + s)) (by omega) (members hN h le_rfl fun _ => one _ le_rfl) fun _ => ?_
        split
        · refine seq _ _ le_rfl (digested hash _ _) fun _ => rest (loop_le 388 (153 * h + s) (hK _) le_rfl fun _ => ?_) fun _ => trivial
          exact seq (25 * h) (128 * h + s) (by omega) (members hN h le_rfl fun _ => one _ le_rfl) fun _ =>
            seq _ _ le_rfl (steered ..) fun _ => map (elim trivial fun _ => one _ le_rfl)
        · trivial
      · trivial
    · trivial
  | prove id b n os =>
    rw [control]; split
    · split
      · split
        · split
          · exact seq u 0 (by omega) (one _ le_rfl) fun _ => by split <;> trivial
          · trivial
        · trivial
      · trivial
    · trivial
  | answer id b =>
    rw [control]; split
    · split
      · refine seq (25 * v) u (by omega) (members hN v le_rfl fun _ => one _ le_rfl) fun _ => ?_
        split
        · exact rest (one _ le_rfl) fun _ => trivial
        · trivial
      · trivial
    · trivial

end Glaze.Game.Hybrid.Count
