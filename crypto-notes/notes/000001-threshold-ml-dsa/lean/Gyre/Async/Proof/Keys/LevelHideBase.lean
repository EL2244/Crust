import Gyre.Async.Statement.Game.Ideal
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {α β : Type} {n : ℕ}
attribute [local irreducible] prepare finish Coin.unif box

theorem bind_leaf {Q : Type} {R : Q → Type} {p : Coin.Prog Q R α} {f g : α → Coin.Prog Q R β}
    (h : ∀ a, Arith.Leaf p a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a (.ret a)
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i fun a ha => h a (.coin i ha))
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext fun r => ih r fun a ha => h a (.ask r ha))

def home : (x : Call) → Coin.P x.Reply := fun x => match x with | .hash x => Coin.call x | .step _ | .message .. => pure []
theorem lift_home (p : Coin.P α) : lift home p = p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext ih)

def fresh : Coin.P Blank := box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 => Coin.unif Omega >>= fun ω => pure ⟨s1, s2, ω⟩
def put (g : Many) (κ : ℕ) (b : Blank) : Many := { g with blank := Function.update g.blank κ b }
theorem get_none {g : Many} {κ : ℕ} (h : g.blank κ = none) : g.get κ = fresh >>= fun b => pure (b, put g κ b) := by
  simp only [Many.get, h, fresh, bind_assoc, pure_bind, put]
theorem get_some {g : Many} {κ : ℕ} {b : Blank} (h : g.blank κ = some b) : g.get κ = pure (b, g) := by
  simp only [Many.get, h]
theorem get_put (g : Many) (κ : ℕ) (b : Blank) : (put g κ b).get κ = pure (b, put g κ b) :=
  get_some (Function.update_self ..)
theorem leaf_get {g : Many} {κ : ℕ} {z : Blank × Many} (h : Arith.Leaf (g.get κ) z) : z.2 = put g κ z.1 ∧
    (z.2 = g ∨ g.blank κ = none) := by
  cases e : g.blank κ with
  | none =>
    rw [get_none e] at h
    obtain ⟨b, -, hb⟩ := leaf_bind.1 h
    rw [leaf_pure.1 hb]
    exact ⟨rfl, .inr rfl⟩
  | some b =>
    rw [get_some e] at h
    rw [leaf_pure.1 h]
    exact ⟨by simp only [put, ← e, Function.update_eq_self], .inl rfl⟩
theorem get_other (g : Many) {κ κ' : ℕ} (h : κ' ≠ κ) (b : Blank) :
    (put g κ b).get κ' = g.get κ' >>= fun z => pure (z.1, put z.2 κ b) := by
  have e : (put g κ b).blank κ' = g.blank κ' := Function.update_of_ne h ..
  cases e' : g.blank κ' with
  | none =>
    rw [get_none (e.trans e'), get_none e', bind_assoc]
    exact bind_congr fun b' => by simp only [pure_bind, put, Function.update_comm h]
  | some b' => rw [get_some (e.trans e'), get_some e', pure_bind]

variable (u : Public) (mix : Mix)
abbrev own := many home u mix none
def more (g : Many) : Many := { g with count := g.count + 1 }
def padded (y : Vec 6 Fq) (x : Vec 5 Fq) : Vec 6 Fq := fun i => y i + if 256 ≤ i.1 then nth x (i - 256) else 0
def entered (g : Many) (κ : ℕ) : Many := if κ ∉ g.order then { g with order := g.order ++ [κ] } else g
def begun (new : Prop) (g : Many) (κ : ℕ) (b : Blank) : Many :=
  if new then { g with st := Function.update g.st κ ⟨fun _ => prepare (b.key u).A, [], fun _ => none⟩ } else g
theorem own_hash (x g) : own u mix (.hash x) g = Coin.call x >>= fun o => pure (o, g) := rfl
theorem own_none {g : Many} (h : mix g.count = none) (κ c l x) :
    own u mix (.commit κ c l x) g = Coin.unif (Vec 6 Fq) >>= fun y => pure (y, more g) := by
  simp only [many, Nat.add_sub_cancel, h]; rfl
theorem own_some {g : Many} {p} (h : mix g.count = some p) (κ c l x) : own u mix (.commit κ c l x) g =
    p >>= fun y => (more g).get κ >>= fun z => pure (padded y (x + l • z.1.chunk c), z.2) := by
  simp only [many, Nat.add_sub_cancel, h, lift_home]; rfl
theorem own_omega (κ g) : own u mix (.omega κ) g =
    (entered g κ).get κ >>= fun z => pure (z.1.ω, begun u (κ ∉ g.order) z.2 κ z.1) := by
  simp only [many, Many.passed, Option.filter_none, Option.map_none, lift_home, entered, begun]
  by_cases h : κ ∉ g.order
  · simp only [if_pos h]
  · simp only [if_neg h]
theorem own_tee (κ g) : own u mix (.tee κ) g = pure (((g.known κ).map fun b => (b.key u).t).getD 0, g) := rfl
theorem own_step (κ i g) : own u mix (.step κ i) g =
    (g.st κ).step i >>= fun y => pure (y.1, { g with st := Function.update g.st κ y.2 }) := by
  simp only [many, Many.passed, Option.filter_none, Option.map_none, Option.isSome_none, lift_home]; rfl
def told (b : Blank) (s : St) (i : ℕ) (m : Bytes) : Coin.P (List Fq × St) :=
  Coin.call (pkEncode (b.key u).rho (b.key u).t) >>= fun o =>
    Arith.respond (take 64 o) (fun s r mu => pure (finish (b.key u).A (b.key u).t b.s1 r mu, s)) (.message i m) s
theorem own_message (κ i m g) : own u mix (.message κ i m) g = (g.known κ).elim (pure ([], g)) fun b =>
    told u b (g.st κ) i m >>= fun y => pure (y.1, { g with st := Function.update g.st κ y.2 }) := by
  simp only [many, Many.passed, Option.filter_none, Option.map_none, Option.isSome_none, lift_home]; rfl
end Gyre.Async.Game.Level
