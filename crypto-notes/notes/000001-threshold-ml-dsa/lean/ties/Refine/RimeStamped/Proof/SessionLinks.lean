import Refine.RimeStamped.Proof.SessionBase
import Refine.RimeStamped.Proof.Content
/-! # The states of a session as values of the model -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (g : Group (G φ κ)) (a : Held (G φ κ))
def IsOffer (o : session.Offer) (hd : Dig) : Prop := Owns g a o.owner ∧ dig o.hd = hd
/-- The cores of the first m nonces. -/
def AreCores (m : ℕ) (l : List arith.Pair) (y : Fin ρ.K → Pair) : Prop :=
  l.length = m ∧ ∀ k : Fin ρ.K, k.val < m → ∃ x, l[k.val]? = some x ∧ IsPair (2 ^ 21) x (y k)
/-- The first parts of the first m nonces with their free parts. -/
def AreSums (m : ℕ) (l : List Poly) (y : Fin ρ.K → Vec 7 ℤ) : Prop := l.length = 7 * m ∧ In (-(2 ^ 22)) (2 ^ 22 + 1) l ∧
  ∀ k : Fin ρ.K, k.val < m → ∀ i : Fin (7 * 256), coef l (1792 * k + i) = y k i
structure IsToken (x : once.Token) (k : Stamped.Token ρ (φ.world87 κ)) : Prop where
  (owner : Owns g a x.owner) (hd : dig x.hd = k.u) (tk : dig x.tk = k.tau) (set : IsSet x.s k.S.1) (mem : a.i ∈ k.S.1)
  (cores : AreCores ρ.K x.cores.val k.body.x) (sums : AreSums ρ.K x.sums.val fun j => (k.body.x j).1 + (k.body.g j).1)
  (columns : AreColumns 7 ρ.m x.columns.val fun j => modq (k.body.r j).1)
def IsDrawn (x : once.Drawn) (k : Stamped.Token ρ (φ.world87 κ)) : Prop := IsToken g a x.x k ∧ seed x.sd = k.sd ∧ dig x.cm = k.cm
def IsBound (x : once.Bound) (k : Stamped.Token ρ (φ.world87 κ)) (c : Stamped.Batch ρ) : Prop :=
  IsToken g a x.x k ∧ bytes x.listed.val = listedBytes k.S c
structure IsAsked (x : once.Asked) (k : Stamped.Token ρ (φ.world87 κ)) (c : Stamped.Batch ρ) (y : Asked ρ) : Prop where
  (bound : IsBound g a x.b k c) (content : IsContent O g k.S c y x.c) (opens : Opens O g c y k.S) (passes : Passes O g k.S c y)
  (ctx : bytes x.ctx.val = y.ctx) (msg : bytes x.msg.val = y.msg) (short : y.ctx.length ≤ 189) (most : y.msg.length ≤ ρ.most)
end Rime.Mldsa87.StampedTie
