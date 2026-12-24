import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraBase
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

def GoodThen {Q : Type} {R : Q → Type} {α : Type} (c b : Q → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw d k, n, P => ∀ x ∈ d.support, GoodThen c b (k x) n P
  | .ask q k, n, P => (c q = true ∧ n = 0) ∨ (b q = false ∧ ∀ r, GoodThen c b (k r) (n - (c q).toNat) P)

section
variable {Q : Type} {R : Q → Type} {α β : Type} {c b : Q → Bool}
theorem good_mono {p : Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (h : GoodThen c b p n P) (u : ∀ a m, P a m → P' a m) :
    GoodThen c b p n P' := by
  induction p generalizing n with
  | ret a => exact u a n h
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => rcases h with h | ⟨hb, h⟩; exacts [.inl h, .inr ⟨hb, fun r => ih r (h r)⟩]
theorem good_bind {p : Prog Q R α} {F : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : GoodThen c b p n fun a m => GoodThen c b (F a) m P) : GoodThen c b (p.bind F) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw d k ih => exact fun x hx => ih x (h x hx)
  | ask q k ih => rcases h with h | ⟨hb, h⟩; exacts [.inl h, .inr ⟨hb, fun r => ih r (h r)⟩]
theorem good_map {p : Prog Q R α} (f : α → β) {n : ℕ} {P : β → ℕ → Prop} (h : GoodThen c b p n fun a m => P (f a) m) :
    GoodThen c b (f <$> p) n P :=
  good_bind (good_mono h fun _ _ e => e)
theorem calls_of_good {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (hc : Law.Calls c p n) (h : GoodThen c b p n P) :
    Law.Calls b p 0 := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun x hx => ih x (hc x hx) (h x hx)
  | ask q k ih =>
    rcases h with ⟨hq, rfl⟩ | ⟨hb, h⟩
    · exact absurd hc.1 (by simp [hq])
    · exact ⟨by simp [hb], fun r => by simpa [hb] using ih r (hc.2 r) (h r)⟩
end

def HostGood {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (ok : Q → Prop)
    (I : σ → Prop) (μ : σ → ℕ) (c b : Q' → Bool) : Prop :=
  ∀ y s, ok y → I s → GoodThen c b (h y s) (μ s) fun r m => I r.2 ∧ μ r.2 = m

theorem good_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (y : Q) → σ → Prog Q' R' (R y × σ)}
    {ok : Q → Prop} {I : σ → Prop} {μ : σ → ℕ} {c b : Q' → Bool} (H : HostGood h ok I μ c b) :
    ∀ (p : Prog Q R α) (s : σ), AsksOnly ok p → I s → GoodThen c b (p.serve h s) (μ s) fun r m => I r.2 ∧ μ r.2 = m := by
  intro p
  induction p with
  | ret a => intro s _ hI; exact ⟨hI, rfl⟩
  | draw d k ih => intro s hp hI; exact fun x _ => ih x s (hp x) hI
  | ask y k ih =>
    intro s hp hI
    exact good_bind (good_mono (H y s hp.1 hI) fun r m ⟨hr, e⟩ => e ▸ ih r.1 r.2 (hp.2 r.1) hr)

theorem good_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (φ : Q → Q') (e : ∀ q, R' (φ q) = R q)
    {c b : Q → Bool} {c' b' : Q' → Bool} (hc : ∀ q, c' (φ q) = c q) (hb : ∀ q, b' (φ q) = b q)
    (ρ : (q : Q) → Prog Q' R' (R q)) (hρ : ∀ q, ρ q = Prog.ask (φ q) fun r => Prog.ret (cast (e q) r)) :
    ∀ (p : Prog Q R α) {n : ℕ} {P : α → ℕ → Prop}, GoodThen c b p n P → GoodThen c' b' (p.via ρ) n P := by
  intro p
  induction p with
  | ret a => intro n P h; exact h
  | draw d k ih => intro n P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n P h
    show GoodThen c' b' ((ρ q).bind fun r => (k r).via ρ) n P
    rw [hρ q]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨(hc q).trans h1, h2⟩
    · exact .inr ⟨(hb q).trans h1, fun r => by rw [hc q]; exact ih _ (h2 _)⟩
end Refine.MoulinMajorityFull
