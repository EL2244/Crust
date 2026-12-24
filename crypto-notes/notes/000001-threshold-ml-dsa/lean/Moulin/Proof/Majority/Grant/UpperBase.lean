import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.WholeCalls
import Moulin.Proof.Majority.Roster.FourTally
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
open Common Common.Coin MoulinUnaided.Whole.Parts.Layouts
noncomputable section
namespace Moulin.Proof.Tally
open Shared.Games Common
open Common (Layer)
variable {I Q I' Q' N N' α α' β σ : Type} {R : Q → Type} {R' : Q' → Type}
  {n : (x : Q) → R x → N → N} {n' : (x : Q') → R' x → N' → N'} {m : N} {m' : N'}

theorem Tallies.serves {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} {p : Common.Prog Q R β} {P} {J : σ → N → N' → Prop} (hp : Tallies n p m P)
    (hh : ∀ x s m m', J s m m' → Tallies n' (h x s) m' fun r o => J r.2 (n x r.1 m) o) {s} (j : J s m m') :
    Tallies n' (p.serve h s) m' fun r o => ∃ m, P r.1 m ∧ J r.2 m o := by
  induction p generalizing s m m' with
  | ret b => exact ⟨m, hp, j⟩
  | draw q k ih => exact fun b => ih b (hp b) j
  | ask x k ih => exact (hh x s m m' j).bind fun r _ e => ih r.1 (hp r.1) e
theorem Tallies.layer (L : Layer I R α I' R' α') (J : L.σ → N → N' → Prop) {A : I → Common.Prog Q R α} {P P'} (hA : ∀ i, Tallies n (A i) m P)
    (first : ∀ j, Tallies (below n') (L.first j) m' fun y o => J y.2 m o)
    (host : ∀ x s m m', J s m m' → Tallies (below n') (L.host x s) m' fun r o => J r.2 (n x r.1 m) o)
    (last : ∀ a s m m', P a m → J s m m' → Tallies (below n') (L.last a s) m' P') (j) : Tallies n' (L.run A j) m' P' :=
  .aside _ ((first j).bind fun y _ e => ((hA y.1).serves host e).bind fun r _ ⟨_, a, b⟩ => last r.1 r.2 _ _ a b)
end Moulin.Proof.Tally

namespace Moulin.Proof.Taken.Grant
open Shared.Games Common
open Common (Layer)
open Moulin.Proof.Tally (Tallies)
variable {I Q I' Q' Z E E' α α' β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

def Asks (S : Q → Prop) : Common.Prog Q R β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks S (k b)
  | .ask x k => S x ∧ ∀ r, Asks S (k r)
variable {S : Q → Prop} {S' : Q' → Prop}
theorem Asks.pure (b : β) : Asks S (Pure.pure b : Common.Prog Q R β) := trivial
theorem Asks.call {x : Q} (h : S x) : Asks S (Common.call x : Common.Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Asks.sample (q : PMF β) : Asks S (Common.sample q : Common.Prog Q R β) := fun _ => trivial
theorem Asks.bind {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} (h : Asks S p) (hf : ∀ b, Asks S (f b)) : Asks S (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.map {p : Common.Prog Q R β} {f : β → γ} (h : Asks S p) : Asks S (f <$> p) := h.bind fun _ => trivial
theorem Asks.ite {p p' : Common.Prog Q R β} {c : Prop} {i : Decidable c} (h : c → Asks S p) (h' : ¬ c → Asks S p') :
    Asks S (if c then p else p') := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Asks.all (h : ∀ x, S x) (p : Common.Prog Q R β) : Asks S p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
theorem Asks.serve {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} {p : Common.Prog Q R β} (hp : Asks S p)
    (hh : ∀ x s, S x → Asks S' (h x s)) (s) : Asks S' (p.serve h s) := by
  induction p generalizing s with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hh x s hp.1).bind fun r => ih r.1 (hp.2 r.1) r.2
theorem Asks.via {f : (x : Q) → Common.Prog Q' R' (R x)} {p : Common.Prog Q R β} (hp : Asks S p) (hf : ∀ x, S x → Asks S' (f x)) :
    Asks S' (p.via f) := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hf x hp.1).bind fun r => ih r (hp.2 r)

def Coins (S : Q → Prop) (p : Coin.Prog Q R β) : Prop := Asks S (ofCoins p)
theorem Coins.pure (b : β) : Coins S (Pure.pure b : Coin.Prog Q R β) := trivial
theorem Coins.call {x : Q} (h : S x) : Coins S (Coin.call x : Coin.Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem Coins.unif (β : Type) [Fintype β] [Nonempty β] : Coins S (Coin.unif β : Coin.Prog Q R β) := fun _ => trivial
theorem Coins.bind {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (h : Coins S p) (hf : ∀ b, Coins S (f b)) :
    Coins S (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | coin q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Coins.map {p : Coin.Prog Q R β} {f : β → γ} (h : Coins S p) : Coins S (f <$> p) := h.bind fun _ => trivial
theorem Coins.ite {p p' : Coin.Prog Q R β} {c : Prop} {i : Decidable c} (h : c → Coins S p) (h' : ¬ c → Coins S p') :
    Coins S (if c then p else p') := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Coins.of_cnt {c : Q → Bool} {p : Coin.Prog Q R β} (h : Cnt c p 0) (hc : ∀ x, ¬ c x → S x) : Coins S p := by
  induction p with
  | ret b => trivial
  | coin q k ih => exact fun b => ih b (h b (PMF.mem_support_uniformOfFintype _))
  | ask x k ih =>
    have hx : ¬ c x := fun e => by simpa [e] using h.1
    exact ⟨hc x hx, fun r => ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..))⟩
open Classical in
theorem Coins.cnt {p : Coin.Prog Q R β} (h : Coins S p) : Cnt (fun x => decide (¬ S x)) p 0 := by
  induction p with
  | ret b => trivial
  | coin q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => Law.calls_mono (ih r (h.2 r)) (Nat.zero_le _)⟩
theorem Coins.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R β} (h : ∀ i, Coins S (p i)) :
    Coins S (Engine.family p) := .of_cnt (.family fun i => (h i).cnt) fun _ e => by simpa using e
theorem Coins.allM {f : α → Coin.Prog Q R Bool} (h : ∀ a, Coins S (f a)) (l : List α) : Coins S (l.allM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun | true => ih | false => trivial

abbrev adds (note : Q → List E) : (x : Q) → R x → List E → List E := fun x _ m => note x ++ m
end Moulin.Proof.Taken.Grant
