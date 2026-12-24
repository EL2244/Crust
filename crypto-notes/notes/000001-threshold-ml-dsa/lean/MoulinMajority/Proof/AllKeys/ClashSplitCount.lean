import Moulin.Proof.Chain.TopBuilt
import Moulin.Proof.Gauss.Core.Guard
import Moulin.Proof.Signer.Whole.TopClash
import MoulinMajority.Proof.AllKeys.Plan
open Common.Hop Shared.Gauss MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common.Hop (calls_add calls_pure calls_one)
variable (C : Caps)

def poolH : (x : IdealSigner.Call) → List KeyState → Box.X (x.Reply × List KeyState)
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then IdealSigner.answer C (step C) (.under κ (.use u)) l
      else pure (Option.none, l)
  | x, l => IdealSigner.answer C (step C) x l
theorem pooledBy_host (last : Box.Output → List KeyState → Box.X Bool) : (pooledBy C last).host = fun x s => lower (poolH C x s) := rfl

def total (l : List KeyState) : ℕ := (l.map fun k => k.tries.mus.length).sum
def leftH (l : List KeyState) : ℕ := 34 * (C.opens - total l) + 7

theorem spends_leaves' {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {P : α → Prop}
    {P' : α → ℕ → Prop} (h : Law.Calls c p k) (l : Leaves P p) (hk : k ≤ n) (i : ∀ a m, P a → n - k ≤ m → P' a m) :
    Law.Spends c p n P' := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b) hk i
  | ask x f ih => exact ⟨h.1.trans hk, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right hk _) fun a m ha hm =>
      i a m ha (by have := h.1; omega)⟩
theorem spends_lower' {β Z : Type} {V : Z → Type} {m : Z → Bool} {P : β → ℕ → Prop} {p : Prog Z V β} {n : ℕ}
    (h : Law.Spends m p n P) : Law.Spends (onSide m) (lower p) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lower' {β Z : Type} {V : Z → Type} {m : Z → Bool} {p : Prog Z V β} {n : ℕ}
    (h : Law.Calls m p n) : Law.Calls (onSide m) (lower p) n := by
  induction p generalizing n with
  | ret => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem total_set (l : List KeyState) (κ : ℕ) (k k' : KeyState) (h : l[κ]? = some k) :
    total (l.set κ k') + k.tries.mus.length = total l + k'.tries.mus.length := by
  induction l generalizing κ with
  | nil => simp at h
  | cons a l ih =>
    cases κ with
    | zero => simp at h; subst h; simp [total]; omega
    | succ κ => simp at h; have := ih κ h; simp [total] at this ⊢; omega

theorem calls_hash : ∀ y, Law.Calls Up.watched (call (Box.Ora.h y) : Box.X Out) 1 := fun _ => calls_one _
theorem spends_pure {Q α : Type} {R : Q → Type} {c : Q → Bool} {a : α} {n : ℕ} {P : α → ℕ → Prop} (h : P a n) :
    Law.Spends c (pure a : Prog Q R α) n P := h
attribute [local irreducible] pickOffset digest
theorem use_spends (r : Row) (s : Pair) (pk : PK) (u : IdealSigner.Use) (t : Attempts) (n : ℕ)
    (P : Option (u.Value × Attempts) → ℕ → Prop) (h0 : ∀ m, n ≤ m → P Option.none m)
    (h1 : ∀ v t', t'.mus = t.mus → ∀ m, n ≤ m → P (some (v, t')) m)
    (h2 : (∃ no i m W, u = .commit no i m W) → ∀ v t', t'.mus.length = t.mus.length + 1 → 34 ≤ n ∧
      ∀ m, n - 34 ≤ m → P (some (v, t')) m) :
    Law.Spends Up.watched (use C (fun y => (call (Box.Ora.h y) : Box.X Out)) r s pk u t) n P := by
  cases u with
  | block no a =>
    simp only [use]
    split_ifs
    · refine spends_leaves' (k := 0) (P := fun o => ∃ v t', o = some (v, t') ∧ t'.mus = t.mus)
        (fun _ _ _ _ => trivial) (fun _ _ => ⟨_, _, rfl, rfl⟩) (Nat.zero_le _) fun o m ⟨v, t', e, et⟩ hm => ?_
      subst e; exact h1 v t' et m (by omega)
    · exact spends_pure (h0 n le_rfl)
  | commit no i m W =>
    simp only [use]
    split
    · split_ifs
      · have hn := (h2 ⟨no, i, m, W, rfl⟩ 0 { t with mus := [] :: t.mus } rfl).1
        refine spends_leaves' (k := 34) (P := fun o => ∃ v t', o = some (v, t') ∧ t'.mus.length = t.mus.length + 1) ?_
          ?_ hn fun o m' ⟨v, t', e, et⟩ hm => ?_
        · exact calls_add (n := 2) (m := 32) (Chain.calls_digest calls_hash pk m) fun mu =>
            calls_add (m := 0) (Chain.calls_steer calls_hash r pk.A mu _) fun _ => calls_pure _
        · dsimp only
          exact Core.Mix.leaves_any _ fun mu => Core.Mix.leaves_any _ fun _ => ⟨_, _, rfl, List.length_cons ..⟩
        · subst e; exact (h2 ⟨no, i, m, W, rfl⟩ v t' et).2 m' hm
      · exact spends_pure (h0 n le_rfl)
    · exact spends_pure (h0 n le_rfl)
  | test no i c =>
    simp only [use]
    split
    · exact spends_pure (h1 _ _ (by rfl) n le_rfl)
    · exact spends_pure (h0 n le_rfl)
  | release no i =>
    simp only [use]
    split
    · split_ifs
      all_goals first | exact spends_pure (h1 _ _ (by rfl) n le_rfl) | exact spends_pure (h0 n le_rfl)
    · exact spends_pure (h0 n le_rfl)
end MoulinMajority.AllKeys
