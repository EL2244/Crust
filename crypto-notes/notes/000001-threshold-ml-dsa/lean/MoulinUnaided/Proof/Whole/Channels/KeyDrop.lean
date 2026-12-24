import Common.Laws
import MoulinUnaided.Whole.Pairwise.Prf
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Guess
open Classical Finset
variable {α β γ σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

def Spend (mark : (x : Q) → R x → Prop) : Coin.Prog Q R β → ℕ → (β → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .coin _ k, n, P => ∀ i, Spend mark (k i) n P
  | .ask x k, n, P => ∀ r, (mark x r → 0 < n ∧ Spend mark (k r) (n - 1) P) ∧ (¬ mark x r → Spend mark (k r) n P)
variable {mark : (x : Q) → R x → Prop} {mark' : (x : Q') → R' x → Prop}
theorem Spend.bind {p : Coin.Prog Q R β} {k : β → Coin.Prog Q R γ} {n : ℕ} {P : β → ℕ → Prop} {P' : γ → ℕ → Prop} (hp : Spend mark p n P)
    (hk : ∀ a m, P a m → Spend mark (k a) m P') : Spend mark (p >>= k) n P' := by
  induction p generalizing n with
  | ret a => exact hk a n hp
  | coin c q ih => exact fun i => ih i (hp i)
  | ask x q ih => exact fun r => ⟨fun h => ⟨((hp r).1 h).1, ih r ((hp r).1 h).2⟩, fun h => ih r ((hp r).2 h)⟩
theorem Spend.mono {p : Coin.Prog Q R β} {n : ℕ} {P P' : β → ℕ → Prop} (hp : Spend mark p n P) (h : ∀ a m, P a m → P' a m) :
    Spend mark p n P' := by
  rw [← bind_pure p]; exact hp.bind h
theorem Spend.serve {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)}
    (hh : ∀ x s n, (∀ r, mark x r → 0 < n) → Spend mark' (h x s) n fun r m => m = if mark x r.1 then n - 1 else n)
    {p : Coin.Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} (hp : Spend mark p n P) (s : σ) :
    Spend mark' (p.serve h s) n fun r m => P r.1 m := by
  induction p generalizing n s with
  | ret a => exact hp
  | coin c q ih => exact fun i => ih i (hp i) s
  | ask x q ih =>
    refine (hh x s n fun r hr => ((hp r).1 hr).1).bind fun r m hm => ih r.1 ?_ r.2
    rw [hm]
    split_ifs with o
    exacts [((hp _).1 o).2, (hp _).2 o]
def Calm (mark : (x : Q) → R x → Prop) (S : β → Prop) : Coin.Prog Q R β → Prop
  | .ret a => S a
  | .coin _ k => ∀ i, Calm mark S (k i)
  | .ask x k => (∀ r, ¬ mark x r) ∧ ∀ r, Calm mark S (k r)
theorem Calm.spend {S : β → Prop} {p : Coin.Prog Q R β} (hp : Calm mark S p) (n : ℕ) : Spend mark p n fun a m => m = n ∧ S a := by
  induction p with
  | ret a => exact ⟨rfl, hp⟩
  | coin c q ih => exact fun i => ih i (hp i)
  | ask x q ih => exact fun r => ⟨fun h => absurd h (hp.1 r), fun _ => ih r (hp.2 r)⟩
theorem Calm.bind {S : γ → Prop} {p : Coin.Prog Q R β} {k : β → Coin.Prog Q R γ} (hp : Calm mark (fun _ => True) p)
    (hk : ∀ a, Calm mark S (k a)) : Calm mark S (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | coin c q ih => exact fun i => ih i (hp i)
  | ask x q ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Calm.map {S : γ → Prop} {p : Coin.Prog Q R β} {k : β → γ} (hp : Calm mark (fun _ => True) p) (hk : ∀ a, S (k a)) :
    Calm mark S (k <$> p) := hp.bind hk
theorem Calm.pure {S : β → Prop} {a : β} (h : S a) : Calm mark S (Pure.pure a : Coin.Prog Q R β) := h
theorem Calm.each {n : ℕ} {p : Fin n → Coin.Prog Q R β} (hp : ∀ i, Calm mark (fun _ => True) (p i)) :
    Calm mark (fun _ => True) (Common.each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hp 0).bind fun _ => (ih fun i => hp i.succ).bind fun _ => trivial
theorem Calm.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R β} (hp : ∀ i, Calm mark (fun _ => True) (p i)) :
    Calm mark (fun _ => True) (Moulin.Engine.family p) := (Calm.each fun _ => hp _).map fun _ => trivial
theorem Calm.call {x : Q} (hx : ∀ r, ¬ mark x r) : Calm mark (fun _ => True) (Coin.call x : Coin.Prog Q R _) := ⟨hx, fun _ => trivial⟩
theorem Calm.unif [Fintype β] [Nonempty β] : Calm mark (fun _ => True) (Coin.unif β : Coin.Prog Q R β) := fun _ => trivial

theorem spend_allM {ι : Type} (p : ι → Coin.Prog Q R Bool) {b : ℕ}
    (hp : ∀ i, Spend mark (p i) b fun r m => m = if r then b else b - 1) (l : List ι) :
    Spend mark (l.allM p) b fun r m => m = if r then b else b - 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (hp i).bind fun r m hm => by cases r; exacts [hm, hm ▸ ih]
end MoulinUnaided.Whole.Pairwise.Guess
