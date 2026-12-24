import MoulinCores.Proof.Hash.Mid
import MoulinCores.Proof.Reader.Keeps

/-! # Code that never asks for a verdict under another challenge -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
variable {p : Profile} {α β σ : Type} (N : Counts) (g : Bytes → Out) (k : Public)

/-- Beside `g` and `mid`, the late signer would stop no call of the code, and each result meets `Φ` with the last state. -/
def Runs (Φ : α → Logged p → Prop) : Code p α → Logged p → Prop
  | .ret a, s => Φ a s
  | .draw _ f, s => ∀ b, Runs Φ (f b) s
  | .ask (.inl x) f, s => Runs Φ (f (g x)) s
  | .ask (.inr x) f, s => ¬ Stops x s.1 ∧ ∀ r ∈ (mid N g k x s).support, Runs Φ (f r.1) r.2

variable {N g k}
namespace Runs
theorem mono {Φ Φ' : α → Logged p → Prop} (h' : ∀ a s, Φ a s → Φ' a s) {c : Code p α} {s} (h : Runs N g k Φ c s) : Runs N g k Φ' c s := by
  induction c generalizing s with
  | ret a => exact h' _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => cases x with
    | inl x => exact ih _ h
    | inr x => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
theorem keeps {P : α → Seen p → Prop} {Φ : α → Logged p → Prop} {c : Code p α} {s} (h' : Keeps N P c s.1.seen) (h : Runs N g k Φ c s) :
    Runs N g k (fun a s => P a s.1.seen ∧ Φ a s) c s := by
  induction c generalizing s with
  | ret a => exact ⟨h', h⟩
  | draw q f ih => exact fun b => ih b (h' b) (h b)
  | ask x f ih => cases x with
    | inl x => exact ih _ (h' _) h
    | inr x => exact ⟨h.1, fun r hr => ih _ (by rw [mid_seen N g k h'.1 r hr]; exact h'.2 _) (h.2 r hr)⟩
theorem seq_iff {Φ : β → Logged p → Prop} (c : Code p α) (f : α → Code p β) (s) :
    Runs N g k Φ (c >>= f) s ↔ Runs N g k (fun a s => Runs N g k Φ (f a) s) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q f ih => exact forall_congr' fun b => ih b s
  | ask x f ih => cases x with
    | inl x => exact ih _ s
    | inr x => exact and_congr_right' (forall_congr' fun r => imp_congr_right fun _ => ih r.1 _)
theorem map_iff {Φ : β → Logged p → Prop} (c : Code p α) (f : α → β) (s) :
    Runs N g k Φ (f <$> c) s ↔ Runs N g k (fun a s => Φ (f a) s) c s := seq_iff c _ s
theorem pure_iff {Φ : α → Logged p → Prop} (a : α) (s) : Runs N g k Φ (pure a) s ↔ Φ a s := Iff.rfl
theorem hash_iff {Φ : Out → Logged p → Prop} (x : Bytes) (s) : Runs N g k Φ (hash x) s ↔ Φ (g x) s := Iff.rfl
theorem vault_iff {x : Ask p} {Φ : x.Reply → Logged p → Prop} (s) :
    Runs N g k Φ (vault x) s ↔ ¬ Stops x s.1 ∧ ∀ r ∈ (mid N g k x s).support, Φ r.1 r.2 := Iff.rfl
theorem ite_iff {Φ : α → Logged p → Prop} (c : Prop) [Decidable c] (a b : Code p α) (s) :
    Runs N g k Φ (if c then a else b) s ↔ (c → Runs N g k Φ a s) ∧ (¬ c → Runs N g k Φ b s) := by
  split_ifs with h <;> simp [h]
/-- A quiet call that is no verdict. -/
theorem quiet {x : Ask p} {Φ : x.Reply → Logged p → Prop} {s} (hx : ¬ x.SetsArc) (go : ¬ Stops x s.1) (h : ∀ r s', Quiet s s' → Φ r s') :
    Runs N g k Φ (vault x) s := ⟨go, fun r hr => h _ _ (mid_quiet N g k hx s r hr)⟩
theorem serve {Q : Type} {R : Q → Type} (I : σ → Logged p → Prop) (h : (x : Q) → σ → Code p (R x × σ))
    (step : ∀ x t s, I t s → Runs N g k (fun o s => I o.2 s) (h x t) s) (A : Prog Q R α) (t : σ) (s) (i : I t s) :
    Runs N g k (fun o s => I o.2 s) (A.serve h t) s := by
  induction A generalizing t s with
  | ret a => exact i
  | draw q f ih => exact fun b => ih b t s i
  | ask x f ih => exact (seq_iff _ _ _).2 ((step x t s i).mono fun o s i => ih o.1 o.2 s i)
theorem ends {Φ : α → Logged p → Prop} {c : Code p α} {s} (h : Runs N g k Φ c s) :
    ∀ r ∈ (lawWith (withHash g (mid N g k)) c s).support, Φ r.1 r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw q f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hr
  | ask x f ih =>
    intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases x with
    | inl x => obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; exact ih _ h r hr
    | inr x => exact ih _ (h.2 b hb) r hr
theorem late {key : Key} (good : GoodKey key) {Φ : α → Logged p → Prop} {c : Code p α} {s} (h : Runs N g key.pub Φ c s)
    (hs : Counted N s) : lawWith (withHash g (lateHost N g key)) c s = lawWith (withHash g (mid N g key.pub)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b (h b) hs)
  | ask x f ih =>
    cases x with
    | inl x => simp only [lawWith, withHash, PMF.pure_bind]; exact ih _ h hs
    | inr x =>
      simp only [lawWith, withHash, lateHost_eq N g good x s h.1 (hs.room N)]
      exact bind_congr_support _ fun r hr => ih _ (h.2 r hr) (hs.step N g _ x r hr)
end Runs

end MoulinCores.Hash
