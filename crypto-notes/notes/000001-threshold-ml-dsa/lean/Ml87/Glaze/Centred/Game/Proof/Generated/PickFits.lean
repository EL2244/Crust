import Ml87.Glaze.Centred.Game.Statement.Extract
import Ml87.Glaze.Centred.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Centred.Game.Proof.Generated.PickFits` at the constants of ML-DSA-87.
/-! # Rules for costs that rest on an invariant, and the calls of the argument -/
noncomputable section
namespace Glaze.Game.Generated.Pick
open Common hiding Vec
open Function Classical Hybrid Hybrid.Count
variable {Γ : Setting}

section Rules
variable {Q Q' α β δ σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path whose answers meet `ok`, the calls cost at most `n` and the result meets `P`. -/
def Fits (ok : (x : Q) → R x → Prop) (c : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw l k, n, P => ∀ b ∈ l.support, Fits ok c (k b) n P
  | .ask x k, n, P => c x ≤ n ∧ ∀ r, ok x r → Fits ok c (k r) (n - c x) P
variable {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {c : Q → ℕ} {c' : Q' → ℕ} {p : Prog Q R α} {a b n : ℕ} {P P' : α → Prop}
namespace Fits
theorem mono (h : Fits ok c p a P) (le : a ≤ b) (i : ∀ x, P x → P' x) : Fits ok c p b P' := by
  induction p generalizing a b with
  | ret x => exact i x h
  | draw l k ih => exact fun y hy => ih y (h y hy) le
  | ask x k ih => exact ⟨h.1.trans le, fun r hr => ih r (h.2 r hr) (by omega)⟩
theorem ret {x : α} (h : P x) : Fits ok c (pure x) n P := h
theorem seq {f : α → Prog Q R β} {P' : β → Prop} (a b : ℕ) (le : a + b ≤ n) (hp : Fits ok c p a P) (hf : ∀ x, P x → Fits ok c (f x) b P') :
    Fits ok c (p >>= f) n P' := by
  induction p generalizing a n with
  | ret x => exact (hf x hp).mono (by omega) fun _ => id
  | draw l k ih => exact fun y hy => ih y a le (hp y hy)
  | ask x k ih => have := hp.1; exact ⟨by omega, fun r hr => ih r _ (by omega) (hp.2 r hr)⟩
theorem map {f : α → β} {P' : β → Prop} (hp : Fits ok c p n P) (i : ∀ x, P x → P' (f x)) : Fits ok c (f <$> p) n P' :=
  seq (f := fun x => pure (f x)) n 0 le_rfl hp i
theorem one (x : Q) (h : c x ≤ n) : Fits ok c (call x) n (ok x) := ⟨h, fun _ => id⟩
theorem draw (l : PMF α) : Fits ok c (sample l : Prog Q R α) n (· ∈ l.support) := fun _ => id
theorem of_paid (h : Paid c p n) (all : ∀ x, P x) : Fits ok c p n P := by
  induction p generalizing n with
  | ret x => exact all x
  | draw l k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r)⟩
theorem paid (h : Fits (fun _ _ => True) c p n P) : Paid c p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
/-- A first part whose result does not matter. -/
theorem after {f : α → Prog Q R β} {P' : β → Prop} (a b : ℕ) (le : a + b ≤ n) (hp : Paid c p a) (hf : ∀ x, Fits ok c (f x) b P') :
    Fits ok c (p >>= f) n P' := seq (P := fun _ => True) a b le (of_paid hp fun _ => trivial) fun x _ => hf x
theorem mapped {f : α → β} {P' : β → Prop} (hp : Paid c p n) (i : ∀ x, P' (f x)) : Fits ok c (f <$> p) n P' :=
  (of_paid (P := fun _ => True) hp fun _ => trivial).map fun x _ => i x
/-- A host that keeps an invariant, answers within the price and gives answers that meet `ok`. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hh : ∀ x s, I s → Fits ok' c' (h x s) (c x) fun r => ok x r.1 ∧ I r.2) (hp : Fits ok c p n P) {s : σ} (hs : I s) :
    Fits ok' c' (p.serve h s) n fun r => P r.1 ∧ I r.2 := by
  induction p generalizing n s with
  | ret x => exact ⟨hp, hs⟩
  | draw l k ih => exact fun y hy => ih y (hp y hy) hs
  | ask x k ih => have := hp.1; exact seq (c x) (n - c x) (by omega) (hh x s hs) fun r hr => ih r.1 (hp.2 r.1 hr.1) hr.2
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Fits ok' c' (g x) (c x) (ok x)) (hp : Fits ok c p n P) : Fits ok' c' (p.via g) n P := by
  induction p generalizing n with
  | ret x => exact hp
  | draw l k ih => exact fun y hy => ih y (hp y hy)
  | ask x k ih => have := hp.1; exact seq (c x) (n - c x) (by omega) (hg x) fun r hr => ih r (hp.2 r hr)
end Fits
theorem paid_zero (p : Prog Q R α) : Paid (fun _ => 0) p 0 := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y _ => ih y
  | ask x k ih => exact ⟨le_rfl, ih⟩
variable {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Paid c (node l r) 1)
include hn
theorem grow_paid (d x) : Paid c (HashTree.grow node d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    have := Nat.two_pow_pos d
    exact seq (2 ^ d - 1) (2 ^ d - 1 + 1) (by omega) (ih _) fun _ => seq _ _ le_rfl (ih _) fun _ => rest (hn _ _) fun _ => trivial
theorem climb_paid (d p x s) : Paid c (HashTree.climb node d p x s) d := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact seq d 1 le_rfl (ih _ _) fun _ => elim trivial fun _ => map (by split <;> exact hn _ _)
end Rules

/-! ## The argument -/
theorem asked (z : Ora₃ Γ) : Paid (fun _ => 1) (ora₃ z) 1 := one _ le_rfl
theorem node_paid (l r) : Paid (fun _ => 1) (ora₃ (Γ := Γ) (.node l r)) 1 := asked _
theorem tree_paid (l r) : Paid (fun _ => 1) (ora₃ (Γ := Γ) (.tree l r)) 1 := asked _
theorem work_paid (t : Start Γ) (q v) (tries n : ℕ) : Paid (fun _ => 1) (work t q v tries n) tries := by
  induction tries generalizing n with
  | zero => trivial
  | succ k ih => exact seq 1 k (by omega) (asked _) fun _ => by split; exacts [trivial, ih _]
attribute [local irreducible] HashTree.grow HashTree.climb each work
theorem commit_paid (x : Sealed) (b : Name Γ) : Paid (fun _ => 1) (x.commit b) 16385 :=
  seq (8192 * 1) (2 ^ 13 - 1 + 2) (by norm_num) (loop fun _ => asked _) fun _ => seq _ _ le_rfl (grow_paid node_paid ..) fun _ =>
    seq 1 1 le_rfl (asked _) fun _ => rest (asked _) fun _ => trivial
/-- Fewer than `2¹⁶` attempts, with at least three in a block. -/
def Slim (B : Shape) : Prop := B.size < 2 ^ 16 ∧ 3 * B.blocks ≤ B.size
variable {B : Shape} (small : Slim B)
include small in
theorem depth_le : depth B ≤ 17 := Nat.clog_le_of_le_pow (by have := small.1; have := small.2; omega)
include small in
theorem pool_paid (id i e) : Paid (fun _ => 1) (commitPool (Γ := Γ) id i B e) (3 * 2 ^ 27) := by
  have := Nat.pow_le_pow_right two_pos (depth_le small)
  have := small.1; have := small.2
  exact seq (B.blocks * 16385) (B.size * 1 + (2 ^ depth B - 1)) (by omega) (loop fun _ => free (draw _) fun _ => map (commit_paid ..)) fun _ =>
    seq _ _ le_rfl (loop fun _ => free (draw _) fun _ => map (asked _)) fun _ => rest (grow_paid tree_paid ..) fun _ => trivial
theorem prove_paid (m : Made) (id) (i : Party Γ.ρ) (s r) : Paid (fun _ => 1) (m.prove id i s r) (2 ^ 21) := by
  unfold Made.prove; dsimp only; split
  · refine elim trivial fun _ => rest ?_ fun _ => trivial
    exact seq 1 (1 + 2 ^ 20) (by norm_num) (asked _) fun _ => seq _ _ le_rfl (asked _) fun _ => free (draw _) fun _ =>
      rest (work_paid ..) fun _ => trivial
  · trivial
theorem proof_paid (π : Proof) (b : Name Γ) (s d x) : Paid (fun _ => 1) (π.check b s d x) (8192 * 14 + 5) :=
  seq 1 (8192 * 14 + 4) (by norm_num) (asked _) fun _ => seq 1 (8192 * 14 + 3) (by norm_num) (asked _) fun _ =>
    seq 1 (8192 * 14 + 2) (by norm_num) (asked _) fun _ => seq 1 (8192 * 14 + 1) (by norm_num) (asked _) fun _ =>
    seq 1 (8192 * 14) (by norm_num) (asked _) fun _ => rest (loop fun _ => elim trivial fun _ =>
      seq 1 13 le_rfl (asked _) fun _ => climb_paid node_paid ..) fun _ => trivial
include small in
theorem check_paid (o : Opening) (r : Root Γ) (s) : Paid (fun _ => 1) (o.check r B s) (2 ^ 17) := by
  have := depth_le small
  exact seq 1 (depth B + (depth B + (8192 * 14 + 5))) (by omega) (asked _) fun _ => seq _ _ le_rfl (climb_paid tree_paid ..) fun _ =>
    seq _ _ le_rfl (climb_paid tree_paid ..) fun _ => rest (proof_paid ..) fun _ => trivial

end Glaze.Game.Generated.Pick
