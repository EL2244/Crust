import SeedEngine.Keyed.Proof.Base
import SeedEngine.Keyed.Proof.Decode
/-! Conditions along all paths of a program under a host. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {O C C' Q α β σ τ : Type} {RO : O → Type} {RC : C → Type} {RC' : C' → Type} {R : Q → Type}

/-- Under the host h each result and last state meet the condition. -/
def Hp (h : (c : O) → σ → PMF (RO c × σ)) : Prog O RO α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw _ k, s, P => ∀ b, Hp h (k b) s P
  | .ask y k, s, P => ∀ r ∈ (h y s).support, Hp h (k r.1) r.2 P

/-- The same with calls of a second family, each of which meets ok at the state of the host. -/
def Wp (h : (c : O) → σ → PMF (RO c × σ)) (ok : σ → C → Prop) : Prog (O ⊕ C) (Two RO RC) α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw _ k, s, P => ∀ b, Wp h ok (k b) s P
  | .ask (.inl y) k, s, P => ∀ r ∈ (h y s).support, Wp h ok (k r.1) r.2 P
  | .ask (.inr y) k, s, P => ok s y ∧ ∀ a, Wp h ok (k a) s P

variable {h : (c : O) → σ → PMF (RO c × σ)} {ok : σ → C → Prop} {ok' : σ → C' → Prop}

namespace Hp
theorem mono {p : Prog O RO α} {s : σ} {P P' : α → σ → Prop} (a : Hp h p s P) (i : ∀ x t, P x t → P' x t) : Hp h p s P' := by
  induction p generalizing s with
  | ret x => exact i _ _ a
  | draw l k ih => exact fun b => ih b (a b)
  | ask y k ih => exact fun r hr => ih _ (a r hr)

theorem call_seq {y : O} {f : RO y → Prog O RO α} {s : σ} {P : α → σ → Prop} (a : ∀ r ∈ (h y s).support, Hp h (f r.1) r.2 P) :
    Hp h (call y >>= f) s P := a

/-- A preorder that each answer of the host respects holds along a run, beside any condition on results. -/
theorem of_leaves {Le : σ → σ → Prop} (refl : ∀ s, Le s s) (trans : ∀ s t u, Le s t → Le t u → Le s u)
    (up : ∀ y s, ∀ r ∈ (h y s).support, Le s r.2) {p : Prog O RO α} {P : α → Prop} (a : Common.Leaves P p) (s : σ) :
    Hp h p s fun x t => P x ∧ Le s t := by
  induction p generalizing s with
  | ret x => exact ⟨a, refl s⟩
  | draw l k ih => exact fun b => ih b (a b) s
  | ask y k ih => exact fun r hr => (ih r.1 (a r.1) r.2).mono fun x t e => ⟨e.1, trans _ _ _ (up y s r hr) e.2⟩
end Hp

namespace Wp
theorem mono {p : Prog (O ⊕ C) (Two RO RC) α} {s : σ} {P P' : α → σ → Prop} (a : Wp h ok p s P) (i : ∀ x t, P x t → P' x t) :
    Wp h ok p s P' := by
  induction p generalizing s with
  | ret x => exact i _ _ a
  | draw l k ih => exact fun b => ih b (a b)
  | ask y k ih =>
    cases y with
    | inl y => exact fun r hr => ih _ (a r hr)
    | inr y => exact ⟨a.1, fun x => ih _ (a.2 x)⟩

theorem bind {p : Prog (O ⊕ C) (Two RO RC) α} {f : α → Prog (O ⊕ C) (Two RO RC) β} {s : σ} {P : α → σ → Prop}
    {P' : β → σ → Prop} (a : Wp h ok p s P) (b : ∀ x t, P x t → Wp h ok (f x) t P') : Wp h ok (p >>= f) s P' := by
  induction p generalizing s with
  | ret x => exact b _ _ a
  | draw l k ih => exact fun y => ih y (a y)
  | ask y k ih =>
    cases y with
    | inl y => exact fun r hr => ih _ (a r hr)
    | inr y => exact ⟨a.1, fun x => ih _ (a.2 x)⟩

theorem map {p : Prog (O ⊕ C) (Two RO RC) α} {f : α → β} {s : σ} {P : α → σ → Prop} {P' : β → σ → Prop}
    (a : Wp h ok p s P) (b : ∀ x t, P x t → P' (f x) t) : Wp h ok (f <$> p) s P' := bind a b

theorem pure {a : α} {s : σ} {P : α → σ → Prop} (e : P a s) : Wp h ok (Pure.pure a : Prog (O ⊕ C) (Two RO RC) α) s P := e

theorem left {p : Prog O RO α} {s : σ} {P : α → σ → Prop} (a : Hp h p s P) :
    Wp h ok (p.via fun z => call (R := Two RO RC) (.inl z)) s P := by
  induction p generalizing s with
  | ret x => exact a
  | draw l k ih => exact fun b => ih b (a b)
  | ask y k ih => exact fun r hr => ih _ (a r hr)

theorem via {g : (c : O ⊕ C) → Prog (O ⊕ C') (Two RO RC') (Two RO RC c)}
    (gl : ∀ z, g (.inl z) = call (R := Two RO RC') (.inl z)) (gr : ∀ y s, ok s y → Wp h ok' (g (.inr y)) s fun _ t => t = s)
    {p : Prog (O ⊕ C) (Two RO RC) α} {s : σ} {P : α → σ → Prop} (a : Wp h ok p s P) : Wp h ok' (p.via g) s P := by
  induction p generalizing s with
  | ret x => exact a
  | draw l k ih => exact fun b => ih b (a b)
  | ask y k ih =>
    cases y with
    | inl y =>
      show Wp h ok' (g (.inl y) >>= fun r => (k r).via g) s P
      rw [gl]
      exact fun r hr => ih _ (a r hr)
    | inr y => exact bind (gr y s a.1) fun x t e => e ▸ ih _ (a.2 x)

theorem serve {k : (x : Q) → τ → Prog (O ⊕ C) (Two RO RC) (R x × τ)} {I : σ → τ → Prop}
    (e : ∀ x s t, I s t → Wp h ok (k x t) s fun r s' => I s' r.2) (p : Prog Q R α) {s : σ} {t : τ} (i : I s t) :
    Wp h ok (p.serve k t) s fun _ _ => True := by
  induction p generalizing s t with
  | ret x => trivial
  | draw l f ih => exact fun b => ih b i
  | ask x f ih => exact bind (e x s t i) fun r s' j => ih r.1 j

theorem owned {L W : Type} {Y : L → Type} {Owns : σ → W → L → Prop} {p : Prog (O ⊕ W × L) (Two RO fun y => Y y.2) α} {s : σ}
    {P : α → σ → Prop} (a : Wp h (fun s (y : W × L) => Owns s y.1 y.2) p s P) : Owned h Owns p s := by
  induction p generalizing s with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (a b)
  | ask y k ih =>
    cases y with
    | inl y => exact fun r hr => ih _ (a r hr)
    | inr y => exact ⟨a.1, fun x => ih _ (a.2 x)⟩
end Wp

end SeedEngine.Keyed.Proof
