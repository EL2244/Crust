import Model.AR.Hot
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

structure SealStep (x : SB K) (z : RW K) (y : SB K) (v : RW K) : Prop where
  same : Same y v
  grow : Grow x y
  sound : Sound y
  right : v = { z with x := v.x }
  tau : y.1.τ = x.1.τ
def Cls (b : ISt K) (a n : KN K) : Prop := (b.root n).1 = (b.root a).1
def seedPos : KN K → Option Nat | .der _ (.seed _ _ a) => some a | _ => none
def Secret (a : KN K) : Prop := isVal a = true ∨ a.opens = some .seed ∨ a.opens = some .run
structure VtagOut (x : SB K) (z : RW K) (h : Nat) (c : KCall K) (y : SB K) (v : RW K) : Prop where
  names : y.1.names = x.1.names
  pend : y.1.pend = x.1.pend ∧ v.x.1.pend = z.x.1.pend
  link : y.1.link = x.1.link
  priv : ∀ k u, look y.1.priv k = some u → look x.1.priv k = some u ∨ k = (x.1.name h, c)
  sent : (valAt y.1 (x.1.name h) c).isSome
  vk : ∀ th i w ids l, (look y.1.opened (.vk th i w ids l)).isSome ↔
    (look x.1.opened (.vk th i w ids l)).isSome ∨ .vk th i w ids l ∈ dueAt x.1 (x.1.name h, c)
  opened : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome ∨
    ∃ e ∈ x.1.pend, e.sk ∈ dueAt x.1 (x.1.name h, c) ∧ ∃ a ∈ e.hs, Cls x.1 a n
structure VkeyOut (x : SB K) (z : RW K) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat)) (k : Nat) (y : SB K) (v : RW K) : Prop where
  idx : k = x.1.names.length
  names : y.1.names = x.1.names ++ [y.1.name k]
  name : ∃ r : List (Id × KN K), r.length = l.length ∧ (∀ e ∈ (l.map fun u => (u.1, x.1.name u.2)).zip r, CompN y th i w e.1 e.2) ∧
    y.1.name k = .vk th i w (r.map (·.1)) (r.map (·.2))
  priv : ∀ a u, look y.1.priv a = some u → look x.1.priv a = some u ∨ (Hot y a.1 ∧ ∃ j, a.2 = .vtag j i th w)
  pend : y.1.pend = x.1.pend ∧ v.x.1.pend = z.x.1.pend
  link : y.1.link = x.1.link
  opened : ∀ n, look y.1.opened n = look x.1.opened n ∨
    (look x.1.opened n = none ∧ (n.opens = some .tag ∨ (n = y.1.name k ∧ n ∉ x.1.names)))
structure SealOut (x : SB K) (n : KN K) (m : Inner) (l : List (KN K)) (y : SB K) : Prop where
  names : y.1.names = x.1.names
  priv : y.1.priv = x.1.priv
  vk : ∀ th i w ids u, look y.1.opened (.vk th i w ids u) = look x.1.opened (.vk th i w ids u)
  pend : (y.1.pend = x.1.pend ∧ (look x.1.opened n = none → ∃ d ∈ x.1.pend, d.sk = n ∧ d.hs = l)) ∨
    (look x.1.opened n = none ∧ (∀ d ∈ x.1.pend, d.sk = n → d.m = m → d.hs ≠ l) ∧ ∃ a b, y.1.pend = ⟨n, m, l, a, b⟩ :: x.1.pend)
structure SealV (x : SB K) (n : KN K) (m : Inner) (l : List (KN K)) (y : SB K) : Prop extends SealOut x n m l y where
  new : y.1.pend = x.1.pend ∨ ∀ d ∈ x.1.pend, d.sk ≠ n
  link : y.1.link = x.1.link
  opened : ∀ u, (look y.1.opened u).isSome → (look x.1.opened u).isSome ∨ ((look x.1.opened n).isSome ∧ ∃ a ∈ l, Cls x.1 a u)
structure SealF (x : SB K) (n : KN K) (m : Inner) (l : List (KN K)) (y : SB K) : Prop extends SealOut x n m l y where
  link : ∀ e ∈ y.1.link, e ∈ x.1.link ∨ ∃ (o : Pend K) (k : Nat) (a : KN K), x.1.oldest n = some o ∧ o.hs[k]? = some a ∧
    l[k]? = some e.1 ∧ a ≠ e.1 ∧ e.2.1 = (x.1.root a).1 ∧ y.1.pend ≠ x.1.pend
  keep : ∀ e ∈ x.1.link, e ∈ y.1.link
  opened : ∀ u, (look y.1.opened u).isSome → (look x.1.opened u).isSome ∨ ((look x.1.opened n).isSome ∧ ∃ a ∈ l, Cls x.1 a u) ∨
    ∃ (o : Pend K) (k : Nat) (a b : KN K), x.1.oldest n = some o ∧ o.hs[k]? = some a ∧ l[k]? = some b ∧ a ≠ b ∧ y.1.pend ≠ x.1.pend ∧
      (Cls x.1 a u ∨ Cls x.1 b u) ∧
      ((look x.1.opened a).isSome ∨ (look x.1.opened b).isSome ∨ (look x.1.link b).isSome ∨ ∃ e ∈ x.1.link, e.2.1 = b)

end E2E.AR
