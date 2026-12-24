import Refine.Frazil.Statement.Items
import Refine.Frazil.Statement.View
import Rust.Frazil.Funs.Stock
/-! # Items in memory and their marks

Section 8 of specs/frazil.md. Memory is the list of held batches. A spent attempt or kit leaves an empty place, and a spent
coin the value false. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Common (Bytes)

/-- The vector with f applied at place i, if there is such a place. -/
def alter {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (f : α → α) : alloc.vec.Vec α := .from (v.val.modify i f) (by simpa using v.property)
/-- A batch after a new mark on attempt or kit i. No mark spends the item. -/
def attemptTo (k : Option Mark) (i : ℕ) (h : Held) : Held :=
  { h with attempts := alter h.attempts i (·.bind fun a => k.map fun k => { a with mark := k }) }
def kitTo (k : Option Mark) (i : ℕ) (h : Held) : Held := { h with kits := alter h.kits i (·.bind fun a => k.map fun k => (a.1, k)) }
def coinSpent (i : ℕ) (h : Held) : Held := { h with coins := alter h.coins i fun _ => false }
/-- The held attempts, kits and coins of a batch. -/
def counts (h : Held) : List ℕ := [h.attempts.val.countP (·.isSome), h.kits.val.countP (·.isSome), h.coins.val.count true]

abbrev Store := List Held
namespace Store
variable (m : Store)
/-- The first batch whose last digest begins with these bytes. -/
def batch (first : Bytes) : Option ℕ := m.findIdx? fun h => first <+: bytes h.digest.val
def held (first : Bytes) : Option Held := (m.batch first).bind (m[·]?)
/-- A held attempt or kit with its batch, and its mark. -/
def attempt (x : Ident) : Option (Ready × Held) := (m.held x.1).bind fun h => h.attempts.val[x.2]?.join.map (·, h)
def kit (x : Ident) : Option ((items.Kit × Mark) × Held) := (m.held x.1).bind fun h => h.kits.val[x.2]?.join.map (·, h)
def attemptMark (x : Ident) : Option Mark := (m.attempt x).map (·.1.mark)
def kitMark (x : Ident) : Option Mark := (m.kit x).map (·.1.2)
def FreeCoin (x : Ident) : Prop := ∃ h ∈ m.held x.1, h.coins.val[x.2]? = some true
/-- Changes the batch that these bytes name. -/
def change (first : Bytes) (f : Held → Held) : Store := (m.batch first).elim m (m.modify · f)
def markAttempt (x : Ident) (k : Option Mark) : Store := m.change x.1 (attemptTo k x.2)
def markKit (x : Ident) (k : Option Mark) : Store := m.change x.1 (kitTo k x.2)
/-- Spends an attempt (kind 0), a kit (1), a coin (2) or all items (3) of batch number b. -/
def spend (b kind i : ℕ) : Store := match kind with
  | 0 => m.modify b (attemptTo none i)
  | 1 => m.modify b (kitTo none i)
  | 2 => m.modify b (coinSpent i)
  | _ => m.eraseIdx b
/-- The batch of each of these items names the signers S, or none. -/
def Serve (l : List Ident) (S : ℕ) : Prop := ∀ x ∈ l, ∀ h ∈ m.held x.1, h.signers.val = 0 ∨ h.signers.val = S
/-- Drops the batches that hold nothing. -/
def sweep : Store := m.filter fun h => counts h ≠ [0, 0, 0]
end Store

/-- An attempt has its commitment unless it waits for it, and it holds its kit in two rounds. -/
structure FitReady (p : Profile) (a : Ready) : Prop where
  data : FitAttempt p a.data
  kit : if Three p then a.kit = none else ∃ k ∈ a.kit, FitKit p 0 k
  w : if a.mark = .Sent then a.w.val = [] else Sized 1536 (2 ^ 14) a.w.val
structure FitHeld (p : Profile) (h : Held) : Prop where
  turn : h.turn.val < p.n.val
  attempts : h.attempts.val.length ≤ 128 ∧ ∀ a, some a ∈ h.attempts.val → FitReady p a
  kits : h.kits.val.length ≤ (if Three p then 512 else 0) ∧ ∀ k, some k ∈ h.kits.val → FitKit p (cells p) k.1
  coins : h.coins.val.length ≤ 128
  steps : Sized (ifTwo p (52 * p.n.val)) (M₀ p) h.steps.val.val
  signers : if Naming p then Quorum p h.signers.val else h.signers.val = 0
def FitStock (p : Profile) (m : Store) : Prop := m.length ≤ 64 ∧ ∀ h ∈ m, FitHeld p h

/-- **The calls of stock.rs compute these steps,** on all memory. -/
def Stocks : Prop := stock.Stock.Insts.CoreDefaultDefault.default ⦃ s => s.val = [] ⦄ ∧ ∀ s : stock.Stock, let m : Store := s.val
  (∀ first : Slice U8, first.val.length ≤ 64 → stock.Stock.batch s first ⦃ r => r.map (·.val) = m.batch (bytes first.val) ⦄) ∧
  (∀ x, stock.Stock.attempt s x ⦃ r => r = m.attempt (ident x) ⦄ ∧ stock.Stock.kit s x ⦃ r => r = m.kit (ident x) ⦄ ∧
    stock.Stock.kit_mark s x ⦃ r => r = m.kitMark (ident x) ⦄ ∧ ∀ k,
    stock.Stock.mark_attempt s x k ⦃ r => r.val = m.markAttempt (ident x) k ⦄ ∧ stock.Stock.mark_kit s x k ⦃ r => r.val = m.markKit (ident x) k ⦄) ∧
  (∀ b : Usize, ∀ h ∈ m[b.val]?, stock.Stock.count s b ⦃ r => nats r.val = counts h ⦄ ∧
    ∀ (kind : U8) (i : Usize), stock.Stock.spend s b kind i ⦃ r => r.val = m.spend b.val kind.val i.val ⦄) ∧
  stock.Stock.sweep s ⦃ r => r.val = m.sweep ⦄ ∧
  ∀ (l : Slice view.Name) S, sealed.serve s l S ⦃ r => (r = true ↔ m.Serve (l.val.map ident) S.val) ⦄

end Refine.Frazil
