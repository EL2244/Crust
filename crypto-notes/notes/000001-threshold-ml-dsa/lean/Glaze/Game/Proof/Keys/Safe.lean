import Glaze.Game.Proof.Keys.Plan
/-! # Programs whose calls and results meet tests, if the answers meet a test -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Function Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each call meets `ok` and the result meets `post`, on all paths whose answers meet `ans`. -/
def Safe (ok : Q → Prop) (ans : (x : Q) → R x → Prop) (post : α → Prop) : Prog Q R α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Safe ok ans post (k b)
  | .ask x k => ok x ∧ ∀ r, ans x r → Safe ok ans post (k r)
namespace Safe
variable {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {ok' : Q' → Prop} {ans' : (x : Q') → R' x → Prop} {P P' : α → Prop} {S : β → Prop}
  {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : Safe ok ans P p) (hf : ∀ a, P a → Safe ok ans S (f a)) : Safe ok ans S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r a => ih r (h.2 r a)⟩
theorem mono (h : Safe ok ans P p) (i : ∀ a, P a → P' a) : Safe ok ans P' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r a => ih r (h.2 r a)⟩
theorem map {f : α → β} (h : Safe ok ans (fun a => S (f a)) p) : Safe ok ans S (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun _ a => a
theorem ite {c : Prop} {i : Decidable c} {p p' : Prog Q R α} (h : c → Safe ok ans P p) (h' : ¬ c → Safe ok ans P p') :
    Safe ok ans P (@_root_.ite _ c i p p') := by
  split_ifs with e
  exacts [h e, h' e]
theorem all (h : ∀ x, ok x) (p : Prog Q R α) : Safe ok ans (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, fun r _ => ih r⟩
theorem mapM {ι : Type} {f : ι → Prog Q R β} : ∀ l : List ι, (∀ j ∈ l, Safe ok ans (fun _ => True) (f j)) → Safe ok ans (fun _ => True) (l.mapM f)
  | [], _ => trivial
  | j :: l, h => by
    rw [List.mapM_cons]
    exact (h j (.head _)).bind fun _ _ => (mapM l fun i m => h i (.tail _ m)).bind fun _ _ => trivial
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hh : ∀ x s, ok x → I s → Safe ok' ans' (fun r => ans x r.1 ∧ I r.2) (h x s)) (hp : Safe ok ans P p) {s : σ} (hs : I s) :
    Safe ok' ans' (fun r => P r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact (hh x s hp.1 hs).bind fun r a => ih r.1 (hp.2 r.1 a.1) a.2
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, ok x → Safe ok' ans' (ans x) (h x)) (hp : Safe ok ans P p) :
    Safe ok' ans' P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hh x hp.1).bind fun r a => ih r (hp.2 r a)
theorem only (h : Safe ok (fun _ _ => True) P p) : Only ok p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
end Safe

/-- Each result of a program of the engine's kind meets the test. -/
def Gives (P : α → Prop) : Coin.Prog Q R α → Prop
  | .ret a => P a
  | .coin _ k => ∀ i, Gives P (k i)
  | .ask _ k => ∀ r, Gives P (k r)
namespace Gives
variable {P : α → Prop} {S : β → Prop} {p : Coin.Prog Q R α}
theorem bind {f : α → Coin.Prog Q R β} (h : Gives P p) (hf : ∀ a, P a → Gives S (f a)) : Gives S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | coin n k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem map {f : α → β} (h : Gives (fun a => S (f a)) p) : Gives S (f <$> p) := h.bind (f := fun a => pure (f a)) fun _ a => a
theorem mono {P' : α → Prop} (h : Gives P p) (i : ∀ a, P a → P' a) : Gives P' p := by
  induction p with
  | ret a => exact i a h
  | coin n k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem ite {c : Prop} {i : Decidable c} {p p' : Coin.Prog Q R α} (h : c → Gives P p) (h' : ¬ c → Gives P p') :
    Gives P (@_root_.ite _ c i p p') := by
  split_ifs with e
  exacts [h e, h' e]
theorem all (p : Coin.Prog Q R α) : Gives (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ih
theorem safe (h : Gives P p) : Safe (fun _ => True) (fun _ _ => True) P (ofCoins p) := by
  induction p with
  | ret a => exact h
  | coin n k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r _ => ih r (h r)⟩
end Gives

end Glaze.Game.OnKeys
