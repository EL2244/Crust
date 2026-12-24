import Common.Tools.Law
import Common.Tools.Prog
import LowerBounds.Exact.Statement
/-! # Programs whose calls and results meet given tests on all paths that can occur -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Common

variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-- On each path, with draws in their supports and any answers, all calls meet `P` and the result meets `post`. -/
def Safe (P : Q → Prop) (post : α → Prop) : Prog Q R α → Prop
  | .ret a => post a
  | .draw p k => ∀ b ∈ p.support, Safe P post (k b)
  | .ask x k => P x ∧ ∀ r, Safe P post (k r)

namespace Safe
variable {P P₁ : Q → Prop} {P' : Q' → Prop} {P'' : Q'' → Prop} {post post₁ : α → Prop}
theorem pure {a : α} (h : post a) : Safe (R := R) P post (Pure.pure a) := h
theorem mono {p : Prog Q R α} (h : Safe P post p) (hP : ∀ x, P x → P₁ x) (hp : ∀ a, post a → post₁ a) : Safe P₁ post₁ p := by
  induction p with
  | ret a => exact hp a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨hP x h.1, fun r => ih r (h.2 r)⟩
theorem weaken {p : Prog Q R α} (h : Safe P post p) (hp : ∀ a, post a → post₁ a) : Safe P post₁ p := h.mono (fun _ h => h) hp
theorem and {p : Prog Q R α} (h : Safe P post p) (h' : Safe P₁ post₁ p) : Safe P (fun a => post a ∧ post₁ a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem trivial (p : Prog Q R α) : Safe (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => exact True.intro
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨True.intro, ih⟩
theorem bind {mid : β → Prop} {p : Prog Q R β} {f : β → Prog Q R α} (h : Safe P mid p) (hf : ∀ b, mid b → Safe P post (f b)) :
    Safe P post (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {p : Prog Q R β} {f : β → Prog Q R α} (h : Safe P (fun _ => True) p) (hf : ∀ b, Safe P post (f b)) :
    Safe P post (p >>= f) := h.bind fun b _ => hf b
theorem map {p : Prog Q R β} {f : β → α} (h : Safe P (fun b => post (f b)) p) : Safe P post (f <$> p) :=
  bind h fun _ hb => hb
theorem call {x : Q} {post : R x → Prop} (h : P x) (hp : ∀ r, post r) : Safe P post (call x) := ⟨h, hp⟩
theorem sample {l : PMF α} (h : ∀ a ∈ l.support, post a) : Safe (R := R) P post (sample l) := h
theorem ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (h : c → Safe P post p) (h' : ¬ c → Safe P post p') :
    Safe P post (if c then p else p') := by split <;> simp_all
theorem via {p : Prog Q R α} {k : (x : Q) → Prog Q' R' (R x)} (h : Safe P post p)
    (hk : ∀ x, P x → Safe P' (fun _ => True) (k x)) : Safe P' post (p.via k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact bind (hk x h.1) fun r _ => ih r (h.2 r)
theorem serve {I : σ → Prop} {p : Prog Q R α} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Safe P post p)
    (hk : ∀ x s, P x → I s → Safe P' (fun r => I r.2) (k x s)) {s : σ} (hs : I s) :
    Safe P' (fun r => post r.1 ∧ I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l f ih => exact fun b hb => ih b (h b hb) hs
  | ask x f ih => exact bind (hk x s h.1 hs) fun r hr => ih r.1 (h.2 r.1) hr
theorem serve₂ {I : σ → τ → Prop} {p : Prog Q R α} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {g : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} (h : Safe P post p)
    (hk : ∀ x s t, P x → I s t → Safe P'' (fun r => I r.1.2 r.2) ((k x s).serve g t)) {s : σ} {t : τ} (hs : I s t) :
    Safe P'' (fun r => post r.1.1 ∧ I r.1.2 r.2) ((p.serve k s).serve g t) := by
  induction p generalizing s t with
  | ret a => exact ⟨h, hs⟩
  | draw l f ih => exact fun b hb => ih b (h b hb) hs
  | ask x f ih =>
    show Safe _ _ (((k x s) >>= fun r => (f r.1).serve k r.2).serve g t)
    rw [serve_seq]
    exact bind (hk x s t h.1 hs) fun r hr => ih r.1.1 (h.2 r.1.1) hr
theorem lawWith {p : Prog Q R α} (h : Safe P post p) (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    ∀ r ∈ (lawWith g p s).support, post r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hl) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (h.2 _) _ r hb
theorem law {P : Empty → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Safe P post p) :
    ∀ r ∈ (LowerBounds.Exact.law p).support, post r := by
  intro r hr
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact h.lawWith _ s y hy
end Safe
end ExactSeeds.SlotBatch.Joined.Proof
