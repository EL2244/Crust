import IncrementalProofs.InteractiveError
import IncrementalProofs.SumcheckChain
/-! Families of runs with common coins: each prescribed message is the answer to a query computed
from the coins; message and coin counts. -/
open Classical
namespace IncrementalProofs
/-- the spaces of messages: K, tables and pairs, each with its own addition and scaling -/
inductive MsgSpace (K : Type) [Field K] : ∀ (M : Type) [AddCommGroup M] [Module K M], Prop
  | base : MsgSpace K K
  | pi (ι M : Type) [AddCommGroup M] [Module K M] : MsgSpace K M → MsgSpace K (ι → M)
  | prod (M M' : Type) [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] :
      MsgSpace K M → MsgSpace K M' → MsgSpace K (M × M')
attribute [class] MsgSpace
instance (K : Type) [Field K] : MsgSpace K K := .base
instance (K ι M : Type) [Field K] [AddCommGroup M] [Module K M] [h : MsgSpace K M] : MsgSpace K (ι → M) :=
  .pi ι M h
instance (K M M' : Type) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    [h : MsgSpace K M] [h' : MsgSpace K M'] : MsgSpace K (M × M') := .prod M M' h h'
namespace Frag
variable {I α β : Type}
/-- One fragment for each start i. For all coins (common to all i) the messages m i pass every check,
each family i ↦ m i lies in the class Cls, and the family of outputs satisfies post. -/
inductive Fam (Cls : ∀ M : Type, (I → M) → Prop) (post : (I → α) → Prop) : (I → Frag α) → Prop
  | ret (a : I → α) : post a → Fam Cls post (fun i => ret (a i))
  | msg (M : Type) (k : I → M → Frag α) (m : I → M) : Cls M m → Fam Cls post (fun i => k i (m i)) →
      Fam Cls post (fun i => msg M (k i))
  | coin (C : Type) [Fintype C] [Nonempty C] (k : I → C → Frag α) :
      (∀ c, Fam Cls post (fun i => k i c)) → Fam Cls post (fun i => coin C (k i))
variable {Cls Cls' : ∀ M : Type, (I → M) → Prop}
theorem Fam.bind {P : (I → α) → Prop} {P' : (I → β) → Prop} {f : I → Frag α} {g : I → α → Frag β}
    (h : Fam Cls P f) (hg : ∀ a, P a → Fam Cls P' (fun i => g i (a i))) :
    Fam Cls P' (fun i => (f i).bind (g i)) := by
  induction h with
  | ret a h => exact hg a h
  | msg M k m h _ ih => exact .msg M (fun i x => (k i x).bind (g i)) m h ih
  | coin C k _ ih => exact .coin C (fun i x => (k i x).bind (g i)) ih
theorem Fam.check {P : (I → α) → Prop} {f : I → Frag α} {p : I → Prop} (hp : ∀ i, p i)
    (h : Fam Cls P f) : Fam Cls P (fun i => check (p i) (f i)) := by
  simpa [Frag.check, hp] using h
theorem Fam.mono {P P' : (I → α) → Prop} {f : I → Frag α} (hc : ∀ M m, Cls M m → Cls' M m)
    (hp : ∀ a, P a → P' a) (h : Fam Cls P f) : Fam Cls' P' f := by
  induction h with
  | ret a h => exact .ret a (hp a h)
  | msg M k m h _ ih => exact .msg M k m (hc _ _ h) ih
  | coin C k _ ih => exact .coin C k ih

/-- at most a messages and κ coins on EVERY path -/
def Cnt : Frag α → ℕ → ℕ → Prop
  | ret _, _, _ => True
  | rej, _, _ => True
  | msg _ k, a, κ => 0 < a ∧ ∀ m, Cnt (k m) (a-1) κ
  | @coin _ _ _ _ k, a, κ => 0 < κ ∧ ∀ c, Cnt (k c) a (κ-1)
theorem Cnt.mono : ∀ {f : Frag α} {a κ a' κ'}, Cnt f a κ → a ≤ a' → κ ≤ κ' → Cnt f a' κ'
  | ret _, _, _, _, _, _, _, _ => trivial
  | rej, _, _, _, _, _, _, _ => trivial
  | msg _ _, _, _, _, _, h, _, _ => ⟨by have := h.1; omega, fun m => (h.2 m).mono (by omega) ‹_›⟩
  | @coin _ _ _ _ _, _, _, _, _, h, _, _ =>
      ⟨by have := h.1; omega, fun m => (h.2 m).mono ‹_› (by omega)⟩
theorem Cnt.bind {g : α → Frag β} {b μ} (hg : ∀ x, Cnt (g x) b μ) :
    ∀ {f : Frag α} {a κ}, Cnt f a κ → Cnt (f.bind g) (a+b) (κ+μ)
  | ret x, _, _, _ => (hg x).mono (by omega) (by omega)
  | rej, _, _, _ => trivial
  | msg _ _, _, _, h => ⟨by have := h.1; omega,
      fun m => (Cnt.bind hg (h.2 m)).mono (by have := h.1; omega) le_rfl⟩
  | @coin _ _ _ _ _, _, _, h => ⟨by have := h.1; omega,
      fun m => (Cnt.bind hg (h.2 m)).mono le_rfl (by have := h.1; omega)⟩
theorem Cnt.msg' {M} {k : M → Frag α} {a κ} (h : ∀ m, Cnt (k m) a κ) : Cnt (msg M k) (a+1) κ :=
  ⟨Nat.succ_pos _, h⟩
theorem Cnt.coin' {C} [Fintype C] [Nonempty C] {k : C → Frag α} {a κ} (h : ∀ c, Cnt (k c) a κ) :
    Cnt (coin C k) a (κ+1) := ⟨Nat.succ_pos _, h⟩
theorem Cnt.check {p : Prop} {f : Frag α} {a κ} (h : Cnt f a κ) : Cnt (check p f) a κ := by
  unfold Frag.check; split
  · exact h
  · trivial
theorem Cnt.coins : ∀ {f : Frag α} {a κ}, Cnt f a κ → Coins f κ
  | ret _, _, _, _ => trivial
  | rej, _, _, _ => trivial
  | msg _ _, _, _, h => fun m => (h.2 m).coins
  | @coin _ _ _ _ _, _, 0, h => absurd h.1 (lt_irrefl _)
  | @coin _ _ _ _ _, _, _+1, h => fun m => (h.2 m).coins
end Frag

end IncrementalProofs
