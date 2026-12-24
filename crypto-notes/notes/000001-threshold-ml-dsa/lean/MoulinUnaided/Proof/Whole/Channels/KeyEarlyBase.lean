import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Channels.KeyPlan
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
variable {Q σ α β ι : Type} {R : Q → Type} {H : Bytes → Out} {h : (x : Q) → σ → M (R x × σ)}

variable (H h) in
def Ends' (p : Coin.Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop := ∀ o ∈ (distM H (p.serve h s)).support, P o.1 o.2
namespace Ends'
variable {p : Coin.Prog Q R α} {s : σ} {P P' : α → σ → Prop}
theorem mono (hp : Ends' H h p s P) (hP : ∀ a s', P a s' → P' a s') : Ends' H h p s P' := fun o ho => hP _ _ (hp o ho)
theorem pure {a : α} (ha : P a s) : Ends' H h (Pure.pure a) s P := fun o ho => by
  obtain rfl : o = (a, s) := (PMF.mem_support_pure_iff _ _).1 ho
  exact ha
theorem bind {k : α → Coin.Prog Q R β} {P : β → σ → Prop} (hp : Ends' H h p s fun a s' => Ends' H h (k a) s' P) :
    Ends' H h (p >>= k) s P := fun o ho => by
  rw [serve_bind, lawM_bind] at ho
  obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  exact hp r hr o ho
theorem bind' {k : α → Coin.Prog Q R β} {P' : β → σ → Prop} (hp : Ends' H h p s P) (hk : ∀ a s', P a s' → Ends' H h (k a) s' P') :
    Ends' H h (p >>= k) s P' := bind (hp.mono hk)
theorem map {k : α → β} {P : β → σ → Prop} (hp : Ends' H h p s fun a s' => P (k a) s') : Ends' H h (k <$> p) s P :=
  bind (hp.mono fun _ _ ha => pure ha)
theorem call {x : Q} {P : R x → σ → Prop} (hx : ∀ o ∈ (distM H (h x s)).support, P o.1 o.2) : Ends' H h (Coin.call x) s P := by
  intro o ho
  have e : (Coin.call x : Coin.Prog Q R (R x)).serve h s = h x s := bind_pure (h x s)
  exact hx o (e ▸ ho)
theorem ite {c : Prop} [Decidable c] {p' : Coin.Prog Q R α} (h1 : c → Ends' H h p s P) (h2 : ¬ c → Ends' H h p' s P) :
    Ends' H h (if c then p else p') s P := by
  split_ifs with hc
  · exact h1 hc
  · exact h2 hc
theorem keeps {I : σ → Prop} (hI : ∀ x s, I s → ∀ o ∈ (distM H (h x s)).support, I o.2) (p : Coin.Prog Q R α) :
    ∀ {s}, I s → Ends' H h p s fun _ => I := by
  induction p with
  | ret a => exact fun hs => pure hs
  | coin n k ih =>
    intro s hs o ho
    obtain ⟨i, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih i hs o ho
  | ask x k ih => exact fun hs => bind (p := Coin.call x) ((call (hI x _ hs)).mono fun a _ hs' => ih a hs')
variable {Rel : σ → σ → Prop} {I : σ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'')
include refl trans
theorem each {n : ℕ} {p : Fin n → Coin.Prog Q R β} {P : Fin n → β → σ → Prop} (stay : ∀ i b s s', P i b s → Rel s s' → P i b s')
    (hp : ∀ i s, I s → Ends' H h (p i) s fun b s' => I s' ∧ Rel s s' ∧ P i b s') :
    ∀ {s}, I s → Ends' H h (Common.each n p) s fun v s' => I s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' := by
  induction n with
  | zero => exact fun hs => pure ⟨hs, refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro s hs
    refine (hp 0 s hs).bind' fun a s1 h1 => (ih (fun i => stay i.succ) (fun i => hp i.succ) h1.1).bind' fun v s2 h2 => pure ?_
    exact ⟨h2.1, trans _ _ _ h1.2.1 h2.2.1, fun i => Fin.cases (stay 0 a s1 s2 h1.2.2 h2.2.1) h2.2.2 i⟩
theorem family [Fintype ι] {p : ι → Coin.Prog Q R β} {P : ι → β → σ → Prop} (stay : ∀ i b s s', P i b s → Rel s s' → P i b s')
    (hp : ∀ i s, I s → Ends' H h (p i) s fun b s' => I s' ∧ Rel s s' ∧ P i b s') (hs : I s) :
    Ends' H h (Moulin.Engine.family p) s fun v s' => I s' ∧ Rel s s' ∧ ∀ i, P i (v i) s' :=
  map ((each refl trans (P := fun i => P ((Fintype.equivFin ι).symm i)) (fun _ => stay _) (fun _ => hp _) hs).mono
    fun v s' hv => ⟨hv.1, hv.2.1, fun i => by simpa using hv.2.2 (Fintype.equivFin ι i)⟩)
end Ends'

variable {G : Setup} {T : Kinds} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}

theorem lost_serve (hL : Lawful' H g) (p : Coin.Prog B.Q₀ B.R₀ α) {z} (hz : g.lost z) : Ends' H B.answer p z fun _ => g.lost :=
  .keeps (fun x z hz => hL.stays x z hz) p hz
end MoulinUnaided.Whole.Pairwise
