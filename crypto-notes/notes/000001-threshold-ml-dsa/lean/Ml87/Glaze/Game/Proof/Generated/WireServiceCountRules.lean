import Ml87.Glaze.Game.Proof.Generated.WireServiceDefs
import Ml87.Glaze.Game.Proof.Generated.AllViews
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `Glaze.Game.Proof.Generated.WireServiceCountRules` at the constants of ML-DSA-87.
/-! # Counts of calls with a budget that passes on to the result -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the program makes at most `n` marked calls, and its result meets `P` at a count within what is left. -/
def Owes (o : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => ∃ m ≤ n, P a m
  | .draw _ k, n, P => ∀ b, Owes o (k b) n P
  | .ask x k, n, P => (o x).toNat ≤ n ∧ ∀ r, Owes o (k r) (n - (o x).toNat) P
variable {o : Q → Bool} {o' : Q' → Bool} {p : Prog Q R α} {n n' k : ℕ} {P P' : α → ℕ → Prop}
namespace Owes
/-- A part of the budget that the program leaves alone. -/
theorem frame (h : Owes o p n P) (le : n + k ≤ n') (i : ∀ a m, P a m → ∃ m' ≤ m + k, P' a m') : Owes o p n' P' := by
  induction p generalizing n n' with
  | ret a => obtain ⟨m, l, h⟩ := h; obtain ⟨m', l', h'⟩ := i a m h; exact ⟨m', by omega, h'⟩
  | draw l f ih => exact fun b => ih b (h b) le
  | ask x f ih => have := h.1; exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
theorem mono (h : Owes o p n P) (le : n ≤ n') : Owes o p n' P := h.frame (k := 0) le fun _ m h => ⟨m, le_rfl, h⟩
theorem within (h : Owes o p n P) (i : ∀ a m, P a m → P' a m) : Owes o p n P' := h.frame (k := 0) le_rfl fun a m h => ⟨m, le_rfl, i a m h⟩
theorem ret {a : α} {m : ℕ} (h : P a m) (le : m ≤ n) : Owes o (pure a : Prog Q R α) n P := ⟨m, le, h⟩
theorem seq {f : α → Prog Q R β} {P' : β → ℕ → Prop} (h : Owes o p n P) (hf : ∀ a m, P a m → Owes o (f a) m P') : Owes o (p >>= f) n P' := by
  induction p generalizing n with
  | ret a => obtain ⟨m, l, h⟩ := h; exact (hf a m h).mono l
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} {P' : β → ℕ → Prop} (h : Owes o p n P) (i : ∀ a m, P a m → P' (f a) m) : Owes o (f <$> p) n P' :=
  h.seq (f := fun a => pure (f a)) fun a m h => ret (i a m h) le_rfl
theorem of_leaves {L : α → Prop} (hc : p.Calls o k) (hl : Leaves L p) (le : k + n ≤ n') : Owes o p n' fun a m => L a ∧ m = n := by
  induction p generalizing k n' with
  | ret a => exact ⟨n, by omega, hl, rfl⟩
  | draw l f ih => exact fun b => ih b (hc b) (hl b) le
  | ask x f ih => have := hc.1; exact ⟨by omega, fun r => ih r (hc.2 r) (hl r) (by omega)⟩
/-- A first part with at most `k` marked calls, whose result does not matter. -/
theorem after {f : α → Prog Q R β} {P' : β → ℕ → Prop} (k n : ℕ) (le : k + n ≤ n') (hc : p.Calls o k) (hf : ∀ a, Owes o (f a) n P') :
    Owes o (p >>= f) n' P' := (of_leaves hc (Views.any p) le).seq fun a _ h => h.2 ▸ hf a
theorem free {f : α → Prog Q R β} {P' : β → ℕ → Prop} (hc : p.Calls o 0) (hf : ∀ a, Owes o (f a) n P') : Owes o (p >>= f) n P' :=
  after 0 n (by omega) hc hf
theorem mapped {f : α → β} {P' : β → ℕ → Prop} (hc : p.Calls o 0) {m : ℕ} (le : m ≤ n) (i : ∀ a, P' (f a) m) : Owes o (f <$> p) n P' :=
  free (f := fun a => pure (f a)) hc fun a => ret (i a) le
theorem branch {a : Prop} [Decidable a] {p' : Prog Q R α} (h : a → Owes o p n P) (h' : ¬ a → Owes o p' n P) : Owes o (if a then p else p') n P := by
  split
  exacts [h ‹_›, h' ‹_›]
/-- A host that makes at most one marked call for a marked call, and none for another. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat) (hp : Owes o p n P) (s : σ) :
    Owes o' (p.serve h s) n fun r => P r.1 := by
  induction p generalizing n s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => have := hp.1; exact after (o x).toNat (n - (o x).toNat) (by omega) (hh x s) fun r => ih r.1 (hp.2 r.1) r.2
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' (o x).toNat) (hp : Owes o p n P) : Owes o' (p.via g) n P := by
  induction p generalizing n with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => have := hp.1; exact after (o x).toNat (n - (o x).toNat) (by omega) (hg x) fun r => ih r (hp.2 r)
/-- A host whose state holds the budget. -/
theorem kept {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → ℕ → Prop} (hh : ∀ x s m, I s m → Owes o' (h x s) m fun r => I r.2)
    (p : Prog Q R α) {s : σ} (hs : I s n) : Owes o' (p.serve h s) n fun r => I r.2 := by
  induction p generalizing n s with
  | ret a => exact ⟨n, le_rfl, hs⟩
  | draw l f ih => exact fun b => ih b hs
  | ask x f ih => exact (hh x s n hs).seq fun r m hr => ih r.1 hr
theorem calls (h : Owes o p n P) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Owes

/-! ## Programs with no marked call -/
theorem bind₀ {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o n) : (p >>= f).Calls o n := hp.bind_le hf (by omega)
theorem each₀ {N : ℕ} {f : Fin N → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) : (each N f).Calls o n := (Prog.Calls.each hf).mono (by omega)
theorem across₀ {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) : (across f).Calls o n := (each₀ fun _ => hf _).map
theorem elim₀ {x : Option β} {f : β → Prog Q R α} (hp : p.Calls o n) (hf : ∀ b, (f b).Calls o n) : (x.elim p f).Calls o n := by
  cases x
  exacts [hp, hf _]
theorem via₀ {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' 0) (p : Prog Q R α) : (p.via g).Calls o' n :=
  (Prog.Calls.via (k := 0) (fun x => (hg x).mono (Nat.zero_le _)) (Prog.Calls.none p 0)).mono (by omega)
theorem closed₀ (c : Prog Empty Nil α) : (closed c : Prog Q R α).Calls o n := via₀ (fun x => x.elim) c
/-- A loop in which one pass at most makes a marked call. -/
theorem each₁ {N : ℕ} {f : Fin N → Prog Q R α} (l : Fin N) (hl : (f l).Calls o 1) (hf : ∀ i ≠ l, (f i).Calls o 0) : (each N f).Calls o 1 := by
  induction N with
  | zero => exact l.elim0
  | succ N ih =>
    rw [each_succ]
    refine Fin.cases (motive := fun l => (f l).Calls o 1 → (∀ i ≠ l, (f i).Calls o 0) → _) (fun hl hf => ?_) (fun l hl hf => ?_) l hl hf
    · exact hl.bind_le (b := 0) (fun _ => bind₀ (each₀ fun i => hf _ (Fin.succ_ne_zero i)) fun _ => trivial) le_rfl
    · exact bind₀ (hf 0 (Fin.succ_ne_zero l).symm) fun _ =>
        (ih l hl fun i e => hf _ fun c => e (Fin.succ_injective _ c)).bind_le (b := 0) (fun _ => trivial) le_rfl

end Glaze.Game.Generated.WireService
