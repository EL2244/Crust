import HashSignerSecurity.Base
/-! The classical forgery game with random functions, for an abstract signer that grinds its digest. A try is a pair (randomizer, counter),
and a second function Z8 gives the bits that must vanish. There is no coin, and messages are encoded by address. -/
open Finset BigOperators
namespace HashSigs.OracleWorlds
structure Ty where
  (U Seed K P O M R C Msg Ad Sec Val Out Dig Zs : Type)
/-- HashSigs.Abs with digests of their own type; pick = the signer's search among tries whose randomiser is in its table -/
structure AbsDig (t : Ty) extends Graph t.Ad t.Sec t.Val t.Out where
  top : t.Ad
  hid : (t.Ad → t.Out) → t.Ad ⊕ t.Sec → Prop
  hit : (t.Ad → t.Out) → t.Ad → t.Out → Prop
  isF : t.Sec → Prop
  sel : t.Dig → Set t.Sec
  leaf : t.Sec → t.Ad
  zero : t.Zs → Prop
  pick : (t.O → t.R) → (t.R × t.C → t.Zs) → Option (t.R × t.C)
  pick_own : ∀ T f x, pick T f = some x → ∃ o, x.1 = T o
  pick_congr : ∀ T f g, (∀ o c, f (T o, c) = g (T o, c)) → pick T f = pick T g
  sel_F : ∀ D s, s ∈ sel D → isF s
  leaf_kids : ∀ s, isF s → kids (leaf s) = [.inr s]
  hid_F : ∀ V s, isF s → hid V (.inr s)
  hid_single : ∀ V T c, c ∈ kids T → hid V c → kids T = [c]
  hid_up : ∀ V T, hid V (.inl T) → ∃ c ∈ kids T, hid V c ∧ ∀ s, c = .inr s → ¬ isF s
  hid_congr : ∀ V V', (∀ T, ¬ hid V (.inl T) → V' T = V T) → hid V' = hid V
  hit_congr : ∀ V V' T, (∀ T, ¬ hid V (.inl T) → V' T = V T) → ¬ hid V (.inl T) → hit V' T = hit V T
  top_open : ∀ V c, c ∈ kids top → ¬ hid V c
  hit_top : ∀ V o, hit V top o ↔ o = V top
  hit_edge : ∀ V T c o, c ∈ kids T → hid V c → (hit V T o ↔ tr o = tr (V T))
namespace AbsDig
variable {t : Ty} (A : AbsDig t) (V : t.Ad → t.Out) (S : t.Sec → t.Val) (ev : t.Ad → List t.Val → t.Out → Prop)
def Inner : Prop := ∃ T M o, ev T M o ∧ A.hit V T o ∧ ¬ A.hid V (.inl T) ∧ M.length = (A.kids T).length ∧ M ≠ A.msg V S T
def EdgeChain : Prop := ∃ T z o, ev T [z] o ∧ A.hit V T o ∧ ¬ A.hid V (.inl T) ∧ ∃ c ∈ A.kids T, A.hid V c ∧ ∀ s, c = .inr s → ¬ A.isF s
def Leaves (D : t.Dig) : Prop := ∀ s ∈ A.sel D, ∃ z o, ev (A.leaf s) [z] o ∧ A.hit V (A.leaf s) o
def Desc (D : t.Dig) : Prop := A.Inner V S ev ∨ A.EdgeChain V ev ∨ A.Leaves V ev D
open Classical in
noncomputable def view (Op : Set t.Sec) : (t.Ad → Option t.Out) × (t.Sec → Option t.Val) :=
  (fun T => if A.hid V (.inl T) then none else some (V T), fun s => if A.hid V (.inr s) ∧ s ∉ Op then none else some (S s))
noncomputable def cov [Fintype t.Dig] {Q : ℕ} (L : Fin Q → t.Dig) : ℝ := pr fun D => ∀ s ∈ A.sel D, ∃ j, s ∈ A.sel (L j)
end AbsDig
variable (t : Ty)
abbrev PtKeys := t.P × (t.R × t.C) × t.M
inductive Qry
  | pub (u : t.U) | sign (u : t.U) (m : t.M) | corrupt (u : t.U)
  | evH (x : t.P × t.Ad × t.Msg) | ev8 (x : PtKeys t)
  | b11 (s : t.Seed) | b9 (k : t.K) | b12 (k : t.K)
abbrev View := (t.Ad → Option t.Out) × (t.Sec → Option t.Val)
inductive Ans
  | pub (p : t.P) (w : View t) | sig (p : t.P) (w : View t) (r : t.R × t.C) (D : t.Dig) | seed (s : t.Seed)
  | out (o : t.Out) | dig (D : t.Dig) (z : t.Zs) | keys (k : t.K × t.K × t.P) | secs (S : t.Sec → t.Val) | rs (f : t.O × t.M → t.R)
abbrev World := (t.U → t.Seed) × (t.Seed → t.K × t.K × t.P) × (t.K → t.Sec → t.Val) ×
  (t.K → t.O × t.M → t.R) × (t.P × t.Ad × t.Msg → t.Out) × (PtKeys t → t.Dig) × (PtKeys t → t.Zs)
variable {t}
def Qry.isEval : Qry t → Bool
  | .pub _ | .sign .. | .corrupt _ => false
  | _ => true
namespace World
variable (w : World t)
def seed := w.1
def B11 := w.2.1
def B9 := w.2.2.1
def B12 := w.2.2.2.1
def H := w.2.2.2.2.1
def H8 := w.2.2.2.2.2.1
def Z8 := w.2.2.2.2.2.2
def P (u : t.U) : t.P := (w.B11 (w.seed u)).2.2
def S (u : t.U) : t.Sec → t.Val := w.B9 (w.B11 (w.seed u)).1
def R (u : t.U) : t.O × t.M → t.R := w.B12 (w.B11 (w.seed u)).2.1
end World
variable (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)
def tabW (w : World t) (u : t.U) : t.Ad → t.Out := A.tab (fun T M => w.H (w.P u, T, mk T M)) (w.S u)
noncomputable def real (w : World t) : Qry t → Ans t
  | .pub u => .pub (w.P u) (A.view (tabW A mk w u) (w.S u) ∅)
  | .sign u m => match A.pick (fun o => w.R u (o, m)) fun r => w.Z8 (w.P u, r, m) with
      | none => .pub (w.P u) (A.view (tabW A mk w u) (w.S u) ∅)
      | some r => .sig (w.P u) (A.view (tabW A mk w u) (w.S u) (A.sel (w.H8 (w.P u, r, m)))) r (w.H8 (w.P u, r, m))
  | .corrupt u => .seed (w.seed u)
  | .evH x => .out (w.H x)
  | .ev8 x => .dig (w.H8 x) (w.Z8 x)
  | .b11 s => .keys (w.B11 s)
  | .b9 k => .secs (w.B9 k)
  | .b12 k => .rs (w.B12 k)
def Win {α : Type} (w : World t) (θ : List (Qry t × α)) : Prop :=
  ∃ u m, ¬ asked θ (.corrupt u) ∧ ¬ asked θ (.sign u m) ∧
    ((∃ p M, p ≠ w.P u ∧ asked θ (.evH (p, A.top, M)) ∧ w.H (p, A.top, M) = tabW A mk w u A.top) ∨
     ∃ r, asked θ (.ev8 (w.P u, r, m)) ∧ A.zero (w.Z8 (w.P u, r, m)) ∧
       A.Desc (tabW A mk w u) (w.S u) (fun T M o => asked θ (.evH (w.P u, T, mk T M)) ∧ w.H (w.P u, T, mk T M) = o) (w.H8 (w.P u, r, m)))
def WinQ {α : Type} (Q : t.U → ℕ) (w : World t) (θ : List (Qry t × α)) : Prop :=
  ∃ u m, Set.ncard {m | asked θ (.sign u m)} ≤ Q u ∧ ¬ asked θ (.corrupt u) ∧ ¬ asked θ (.sign u m) ∧
    ((∃ p M, p ≠ w.P u ∧ asked θ (.evH (p, A.top, M)) ∧ w.H (p, A.top, M) = tabW A mk w u A.top) ∨
     ∃ r, asked θ (.ev8 (w.P u, r, m)) ∧ A.zero (w.Z8 (w.P u, r, m)) ∧
       A.Desc (tabW A mk w u) (w.S u) (fun T M o => asked θ (.evH (w.P u, T, mk T M)) ∧ w.H (w.P u, T, mk T M) = o) (w.H8 (w.P u, r, m)))
/-- At most c evaluations and Q u messages signed by key u in n steps, whatever the answers. -/
def Budget {α : Type} (adv : List (Qry t × α) → Qry t) (n c : ℕ) (Q : t.U → ℕ) : Prop :=
  ∀ ans, (run adv ans n).countP (fun e => e.1.isEval) ≤ c ∧ ∀ u, Set.ncard {m | asked (run adv ans n) (.sign u m)} ≤ Q u
end HashSigs.OracleWorlds
