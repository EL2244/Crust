import HashSignerSecurity.ForgeryGame
import HashSignerSecurity.RomLens
/-! The ideal world of the forgery bound: independent cells, the ideal oracle, bad events. -/
open Finset BigOperators Classical
namespace HashSigs.OracleWorlds
@[ext] structure Om (t : Ty) (Q : t.U → ℕ) where
  seed : t.U → t.Seed
  B11 : t.Seed → t.K × t.K × t.P
  B9 : t.K → t.Sec → t.Val
  B12 : t.K → t.O × t.M → t.R
  H : t.P × t.Ad × t.Msg → t.Out
  H8 : PtKeys t → t.Dig
  Z8 : PtKeys t → t.Zs
  k1 : t.U → t.K
  k2 : t.U → t.K
  p : t.U → t.P
  S : t.U → t.Sec → t.Val
  R : t.U → t.O × t.M → t.R
  V : t.U → t.Ad → t.Out
  L : (u : t.U) → Fin (Q u) → t.Dig
variable {t : Ty} {Q : t.U → ℕ}
abbrev Hist (t : Ty) := List (Qry t × Ans t)
def Om.world (ω : Om t Q) : World t := (ω.seed, ω.B11, ω.B9, ω.B12, ω.H, ω.H8, ω.Z8)
def cor (θ : Hist t) (u : t.U) : Prop := asked θ (.corrupt u)
noncomputable def ins {α : Type} (l : List α) (x : α) : List α := if x ∈ l then l else l ++ [x]
/-- The new points signed by u before its corruption, oldest first. -/
noncomputable def lst : Hist t → t.U → List ((t.R × t.C) × t.M)
  | [], _ => []
  | (.sign u' m, .sig _ _ r _) :: θ, u => if u' = u ∧ ¬ cor θ u then ins (lst θ u) (r, m) else lst θ u
  | _ :: θ, u => lst θ u
variable [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)
def covd (ω : Om t Q) (u : t.U) (s : t.Sec) : Prop := ∃ j, s ∈ A.sel (ω.L u j)
/-- Hidden cell of key u when the whole list is opened. -/
def hidc (ω : Om t Q) (u : t.U) (c : t.Ad ⊕ t.Sec) : Prop :=
  A.hid (ω.V u) c ∧ ∀ s, c = .inr s → ¬ covd A ω u s
def ptH (ω : Om t Q) (i : t.U × t.Ad) : t.P × t.Ad × t.Msg :=
  (ω.p i.1, i.2, mk i.2 (A.msg (ω.V i.1) (ω.S i.1) i.2))
def listedAt (ω : Om t Q) (θ : Hist t) (i : Σ u, Fin (Q u)) (x : PtKeys t) : Prop :=
  (lst θ i.1)[i.2.1]? = some x.2 ∧ ω.p i.1 = x.1
noncomputable def h8 (ω : Om t Q) (θ : Hist t) := ovr (listedAt ω θ) (fun i => ω.L i.1 i.2) ω.H8
noncomputable def sigD (ω : Om t Q) (θ : Hist t) (u : t.U) (r : t.R × t.C) (m : t.M) : t.Dig :=
  if cor θ u then h8 ω θ (ω.p u, r, m)
  else if h : ∃ j : Fin (Q u), (ins (lst θ u) (r, m))[j.1]? = some (r, m) then ω.L u h.choose
  else Classical.arbitrary _
def pk (ω : Om t Q) (u : t.U) (m : t.M) := A.pick (fun o => ω.R u (o, m)) fun r => ω.Z8 (ω.p u, r, m)
noncomputable def ideal (ω : Om t Q) (θ : Hist t) : Qry t → Ans t
  | .pub u => .pub (ω.p u) (A.view (ω.V u) (ω.S u) ∅)
  | .sign u m => match pk A ω u m with
      | none => .pub (ω.p u) (A.view (ω.V u) (ω.S u) ∅)
      | some r => .sig (ω.p u) (A.view (ω.V u) (ω.S u) {s | s ∈ A.sel (sigD ω θ u r m) ∧ (cor θ u ∨ covd A ω u s)}) r (sigD ω θ u r m)
  | .corrupt u => .seed (ω.seed u)
  | .evH x => .out (ovr (fun i x => (cor θ i.1 ∨ ∀ c ∈ A.kids i.2, ¬ hidc A ω i.1 c) ∧ ptH A mk ω i = x)
      (fun i => ω.V i.1 i.2) ω.H x)
  | .ev8 x => .dig (h8 ω θ x) (ω.Z8 x)
  | .b11 s => .keys (ovr (fun u s => cor θ u ∧ ω.seed u = s) (fun u => (ω.k1 u, ω.k2 u, ω.p u)) ω.B11 s)
  | .b9 k => .secs (ovr (fun u k => cor θ u ∧ ω.k1 u = k) ω.S ω.B9 k)
  | .b12 k => .rs (ovr (fun u k => cor θ u ∧ ω.k2 u = k) ω.R ω.B12 k)

def Good (ω : Om t Q) : Prop :=
  Function.Injective ω.seed ∧ Function.Injective ω.k1 ∧ Function.Injective ω.k2 ∧
  Function.Injective ω.p ∧ Function.Injective fun u => ω.V u A.top

def bad1 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b11 (ω.seed u)
def bad2 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b9 (ω.k1 u)
def bad3 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b12 (ω.k2 u)
def bad4 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.O × t.M,
  (¬ cor θ i.1 ∧ ¬ asked θ (.sign i.1 i.2.2)) ∧
  (Function.Injective ω.p ∧ ∃ c, q = .ev8 (ω.p i.1, (ω.R i.1 i.2, c), i.2.2))
def bad5 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Ad,
  (¬ cor θ i.1 ∧ hidc A ω i.1 (.inl i.2)) ∧ (Function.Injective ω.p ∧
    ∃ T, A.kids T = [.inl i.2] ∧ q = .evH (ω.p i.1, T, mk T [A.tr (ω.V i.1 i.2)]))
def bad6 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Sec,
  (¬ cor θ i.1 ∧ hidc A ω i.1 (.inr i.2)) ∧ (Function.Injective ω.p ∧
    ∃ T, A.kids T = [.inr i.2] ∧ q = .evH (ω.p i.1, T, mk T [ω.S i.1 i.2]))
def bad7 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ x,
  ¬ asked θ (.evH x) ∧ (q = .evH x ∧ Function.Injective ω.p ∧
    ((x.2.1 = A.top ∧ ∃ u, ω.H x = ω.V u A.top) ∨
     (x.2.1 ≠ A.top ∧ ∃ u, ω.p u = x.1 ∧ A.hit (ω.V u) x.2.1 (ω.H x))))
def bad8 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ x,
  (¬ asked θ (.ev8 x) ∧ ∀ u, ω.p u = x.1 → ¬ cor θ u ∧ ¬ asked θ (.sign u x.2.2)) ∧ (q = .ev8 x ∧ Function.Injective ω.p ∧ A.zero (ω.Z8 x) ∧
    ∃ u, ω.p u = x.1 ∧ ∀ s ∈ A.sel (ω.H8 x), covd A ω u s)
def badAt (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop :=
  bad1 ω θ q ∨ bad2 ω θ q ∨ bad3 ω θ q ∨ bad4 ω θ q ∨ bad5 A mk ω θ q ∨ bad6 A mk ω θ q ∨
  bad7 A ω θ q ∨ bad8 A ω θ q
def Bad (adv : Hist t → Qry t) (n : ℕ) (ω : Om t Q) : Prop :=
  ∃ j < n, badAt A mk ω (run adv (ideal A mk ω) j) (adv (run adv (ideal A mk ω) j))

/-- Overwrite the backgrounds at honest points; the extra cells keep the overwritten values. -/
noncomputable def psi (θ : Hist t) (ω : Om t Q) : Om t Q where
  seed := ω.seed
  B11 := ovr (fun u s => ω.seed u = s) (fun u => (ω.k1 u, ω.k2 u, ω.p u)) ω.B11
  B9 := ovr (fun u k => ω.k1 u = k) ω.S ω.B9
  B12 := ovr (fun u k => ω.k2 u = k) ω.R ω.B12
  H := ovr (fun i x => ptH A mk ω i = x) (fun i => ω.V i.1 i.2) ω.H
  H8 := h8 ω θ
  Z8 := ω.Z8
  k1 u := (ω.B11 (ω.seed u)).1
  k2 u := (ω.B11 (ω.seed u)).2.1
  p u := (ω.B11 (ω.seed u)).2.2
  S u := ω.B9 (ω.k1 u)
  R u := ω.B12 (ω.k2 u)
  V u T := ω.H (ptH A mk ω (u, T))
  L u j := match (lst θ u)[j.1]? with
    | some y => ω.H8 (ω.p u, y)
    | none => ω.L u j

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
set_option synthInstance.maxSize 2000 in
instance : Finite (Om t Q) := Finite.of_injective
  (fun ω : Om t Q => (ω.world, ω.k1, ω.k2, ω.p, ω.S, ω.R, ω.V, ω.L)) (by
    intro a b h
    simp only [Om.world, Prod.mk.injEq] at h
    ext1 <;> tauto)
noncomputable instance : Fintype (Om t Q) := Fintype.ofFinite _
instance : Nonempty (Om t Q) := ⟨by constructor <;> exact Classical.arbitrary _⟩

/-- The draws are good except with small chance. -/
def PartGood (Q : t.U → ℕ) : Prop := pr (fun ω : Om t Q => ¬ Good A ω) ≤
  crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)
end HashSigs.OracleWorlds
