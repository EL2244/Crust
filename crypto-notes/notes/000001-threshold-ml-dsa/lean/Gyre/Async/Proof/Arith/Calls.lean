import Gyre.Async.Proof.Arith.Base1
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Top
open Classical

variable {α β : Type} {n : ℕ}

def opHash : Op Fq → Bool
  | .hash _ => true
  | _ => false
def NoHash (c : Circ Fq α) : Prop := c.Calls opHash 0

theorem NoHash.pure (a : α) : NoHash (Pure.pure a : Circ Fq α) := trivial
theorem NoHash.bind {c : Circ Fq α} {f : α → Circ Fq β} (hc : NoHash c) (hf : ∀ a, NoHash (f a)) :
    NoHash (c >>= f) := Calls.bind (m := 0) (m' := 0) hc fun a _ => hf a
theorem NoHash.fresh (n : ℕ) : NoHash (Arith.fresh n) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.reveal (v : Fin n → Fq) : NoHash (Arith.reveal v) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.multiply (x y l : Fin n → Fq) : NoHash (Arith.multiply x y l) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.product (x y : Fin n → Fq) : NoHash (Arith.product x y) :=
  (NoHash.fresh n).bind fun l => (NoHash.multiply x y l).bind fun _ => NoHash.pure _
theorem NoHash.differ (u b : Vec 6 Fq) : NoHash (Arith.differ u b) := (NoHash.product u b).bind fun _ => NoHash.pure _

def Within (m : ℕ) (I : α → Prop) (p : Coin.P α) : Prop := p.Calls (fun _ => true) m ∧ ∀ a, Leaf p a → I a

theorem Within.pure {I : α → Prop} {a : α} (h : I a) : Within 0 I (Pure.pure a) :=
  ⟨trivial, fun _ hb => (leaf_pure.1 hb) ▸ h⟩
theorem Within.bind {m m' : ℕ} {I : α → Prop} {J : β → Prop} {p : Coin.P α} {f : α → Coin.P β} (hp : Within m I p)
    (hf : ∀ a, I a → Within m' J (f a)) : Within (m + m') J (p >>= f) :=
  ⟨Calls.bind hp.1 fun a ha => (hf a (hp.2 a ha)).1, fun b hb => by
    obtain ⟨a, ha, hab⟩ := leaf_bind.1 hb
    exact (hf a (hp.2 a ha)).2 b hab⟩
theorem Within.mono {m m' : ℕ} {I : α → Prop} {p : Coin.P α} (hp : Within m I p) (h : m ≤ m') : Within m' I p :=
  ⟨Calls.mono hp.1 h, hp.2⟩
theorem Within.map {m : ℕ} {I : α → Prop} {J : β → Prop} {p : Coin.P α} {f : α → β} (hp : Within m I p)
    (hf : ∀ a, I a → J (f a)) : Within m J (f <$> p) := by
  rw [map_def]
  exact hp.bind (m' := 0) fun a ha => Within.pure (hf a ha)
theorem Within.of_noAsk {p : Coin.P α} (hp : NoAsk p) : Within 0 (fun _ => True) p := ⟨hp, fun _ _ => trivial⟩
theorem Within.hash (s : St) (x : Bytes) : Within 1 (fun _ => True) (s.hash x) := by
  refine ⟨?_, fun _ _ => trivial⟩
  unfold St.hash
  cases s.set x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial

end Gyre.Async.Arith.Top
