import Gyre.Async.Statement.Circuit.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

instance : Fact (Nat.Prime q) := ⟨by norm_num⟩

@[simp] theorem pure_def (a : α) : (pure a : Coin.Prog Q R α) = .ret a := rfl
@[simp] theorem ret_bind (a : α) (f : α → Coin.Prog Q R β) : (Coin.Prog.ret a >>= f) = f a := rfl
@[simp] theorem coin_bind (n : ℕ) (k : Fin (n + 1) → Coin.Prog Q R α) (f : α → Coin.Prog Q R β) :
    (Prog.coin n k >>= f) = .coin n fun i => k i >>= f := rfl
@[simp] theorem ask_bind (x : Q) (k : R x → Coin.Prog Q R α) (f : α → Coin.Prog Q R β) :
    (Coin.Prog.ask x k >>= f) = .ask x fun r => k r >>= f := rfl
instance : LawfulMonad (Coin.Prog Q R) := LawfulMonad.mk' _
  (id_map := fun p => by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
    | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p f g => by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
    | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih))
theorem map_def (f : α → β) (p : Coin.Prog Q R α) : f <$> p = p >>= fun a => pure (f a) := rfl
@[simp] theorem call_bind (x : Q) (f : R x → Coin.Prog Q R β) : (Coin.call x >>= f) = .ask x f := rfl
@[simp] theorem serve_ret (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (Coin.Prog.ret a : Coin.Prog Q R α).serve h s = .ret (a, s) := rfl
@[simp] theorem serve_coin (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (n : ℕ) (k : Fin (n + 1) → Coin.Prog Q R α) (s : σ) :
    (Prog.coin n k).serve h s = .coin n fun i => (k i).serve h s := rfl
@[simp] theorem serve_ask (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (x : Q) (k : R x → Coin.Prog Q R α) (s : σ) :
    (Coin.Prog.ask x k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 := rfl

inductive Leaf : Coin.Prog Q R α → α → Prop
  | ret (a : α) : Leaf (.ret a) a
  | coin {n : ℕ} {k : Fin (n + 1) → Coin.Prog Q R α} {a : α} (i : Fin (n + 1)) : Leaf (k i) a → Leaf (.coin n k) a
  | ask {x : Q} {k : R x → Coin.Prog Q R α} {a : α} (r : R x) : Leaf (k r) a → Leaf (.ask x k) a
@[simp] theorem leaf_pure {a b : α} : Leaf (.ret a : Coin.Prog Q R α) b ↔ b = a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .ret _⟩
theorem Base.leaf_coin {n : ℕ} {k : Fin (n + 1) → Coin.Prog Q R α} {a : α} : Leaf (.coin n k) a ↔ ∃ i, Leaf (k i) a :=
  ⟨fun h => by cases h with | coin i h => exact ⟨i, h⟩, fun ⟨i, h⟩ => .coin i h⟩
theorem Base.leaf_ask {x : Q} {k : R x → Coin.Prog Q R α} {a : α} : Leaf (.ask x k) a ↔ ∃ r, Leaf (k r) a :=
  ⟨fun h => by cases h with | ask r h => exact ⟨r, h⟩, fun ⟨r, h⟩ => .ask r h⟩
theorem leaf_bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {b : β} : Leaf (p >>= f) b ↔ ∃ a, Leaf p a ∧ Leaf (f a) b := by
  induction p with
  | ret a => simp
  | coin n k ih =>
    simp only [coin_bind, Base.leaf_coin, ih]
    exact ⟨fun ⟨i, a, h, h'⟩ => ⟨a, ⟨i, h⟩, h'⟩, fun ⟨a, ⟨i, h⟩, h'⟩ => ⟨i, a, h, h'⟩⟩
  | ask x k ih =>
    simp only [ask_bind, Base.leaf_ask, ih]
    exact ⟨fun ⟨i, a, h, h'⟩ => ⟨a, ⟨i, h⟩, h'⟩, fun ⟨a, ⟨i, h⟩, h'⟩ => ⟨i, a, h, h'⟩⟩
theorem leaf_map {p : Coin.Prog Q R α} {f : α → β} {b : β} : Leaf (f <$> p) b ↔ ∃ a, Leaf p a ∧ b = f a := by
  simp only [map_def, leaf_bind, pure_def, leaf_pure]
theorem leaf_box {lo : ℤ} {w : ℕ} {v : Vec n Fq} (h : Leaf (box n lo w) v) :
    ∀ i, ∃ m : ℤ, lo ≤ m ∧ m ≤ lo + w ∧ v i = m := by
  obtain ⟨a, -, rfl⟩ := leaf_map.1 h
  intro i
  have := (a i).isLt
  exact ⟨lo + (a i).val, by omega, by omega, rfl⟩
theorem Calls.mono {p : Coin.Prog Q R α} {c : Q → Bool} {m m' : ℕ} (h : p.Calls c m) (hm : m ≤ m') : p.Calls c m' := by
  induction p generalizing m m' with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (h i) hm
  | ask x k ih => exact ⟨h.1.trans hm, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hm _)⟩
theorem Calls.bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {c : Q → Bool} {m m' : ℕ} (hp : p.Calls c m)
    (hf : ∀ a, Leaf p a → (f a).Calls c m') : (p >>= f).Calls c (m + m') := by
  induction p generalizing m with
  | ret a => exact Calls.mono (hf a (.ret a)) (Nat.le_add_left _ _)
  | coin n k ih => exact fun i => ih i (hp i) fun a h => hf a (.coin i h)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have h1 := hp.1
    exact Calls.mono (ih r (hp.2 r) fun a h => hf a (.ask r h)) (by omega)
def NoAsk (p : Coin.Prog Q R α) : Prop := p.Calls (fun _ => true) 0
theorem NoAsk.pure (a : α) : NoAsk (Pure.pure a : Coin.Prog Q R α) := trivial
theorem NoAsk.unif (β : Type) [Fintype β] [Nonempty β] : NoAsk (Coin.unif β : Coin.Prog Q R β) := fun _ => trivial
theorem Base.noAsk_bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} (hp : NoAsk p) (hf : ∀ a, Leaf p a → NoAsk (f a)) :
    NoAsk (p >>= f) := Calls.bind (m := 0) (m' := 0) hp hf
theorem NoAsk.bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} (hp : NoAsk p) (hf : ∀ a, NoAsk (f a)) : NoAsk (p >>= f) :=
  Base.noAsk_bind hp fun a _ => hf a
theorem NoAsk.map {p : Coin.Prog Q R α} (f : α → β) (hp : NoAsk p) : NoAsk (f <$> p) := hp.bind fun _ => .pure _
theorem NoAsk.box (n : ℕ) (lo : ℤ) (w : ℕ) : NoAsk (Arith.box n lo w) := (NoAsk.unif _).map _

end Gyre.Async.Arith
