import LargeTables.Proof.Engine.Plan
import LargeTables.Proof.Rings.Wide
import LargeTables.Proof.Rings.Fill

/-! Shifts of the hidden table on a fixed state: the change of drafts that a base change asks for, and the pads that go with it. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting
variable {G : Setting}
/-- A table as a tuple. -/
def Table.tuple : G.Table ≃ (G.Dg → G.Streams) × (Fin 3 → G.Dg → G.H → G.H → G.Mac) × (Bool → G.Dg → G.H → G.H → G.Ver → G.Mac) ×
    (G.Dg → Sym2 G.H → (ρ : G.Rg) → G.Value ρ → G.V ρ) × (G.Dg → Sym2 G.H → Fin G.top → (ρ : G.Rg) → Fin 14 → G.Λ ρ) × (G.Dg → Sym2 G.H → G.Ver) where
  toFun t := (t.deal, t.mac, t.list, t.pad, t.level, t.blind)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option synthInstance.maxSize 4096 in
instance : AddCommGroup G.Table := Table.tuple.addCommGroup
/-- The change is zero on all known streams. -/
structure Table.Hidden (C C' : Finset G.H) (s : G.Table) : Prop where
  deal : ∀ g k, ¬ Disjoint (G.members k) C' → s.deal g k = 0
  mac : ∀ u g j l, j ∈ C ∨ l ∈ C → s.mac u g j l = 0
  list : ∀ u g j l, j ∈ C ∨ l ∈ C → s.list u g j l = 0
  pad : ∀ g a, (∃ j ∈ a, j ∈ C) → s.pad g a = 0 ∧ s.level g a = 0 ∧ s.blind g a = 0
/-- Pads among the parties outside C that cancel a at each of them but l₀. -/
def solve {β : Type} [AddCommGroup β] (C : Finset G.H) (l₀ : G.H) (a : G.H → β) (e : Sym2 G.H) : β :=
  ∑ j ∈ Cᶜ.erase l₀, if e = s(j, l₀) then signed j l₀ (-a j) else 0
namespace Program
variable (P : G.Program) {ρ : G.Rg}
abbrev Givens (G : Setting) := (ρ : G.Rg) → G.Wire ρ → G.P ρ
/-- The change of points under a change D of drafts and e of given points. -/
def moved (D : G.Drafts) (e : Givens G) : G.Pts := fun ρ => fun
  | .prog x => match P.role ρ x with
    | .idle | .known _ => 0
    | .stored _ | .carried .. => e ρ x
    | .parity ρ' l h => h ▸ (G.down ρ' l).red (D.1 ρ' (.seed l))
    | _ => D.1 ρ (.prog x)
  | .root _ | .iota _ => 0
  | x => D.1 ρ x
/-- The wire is read by some step. -/
def Used : G.Held ρ → Prop | .prog _ => True | x => P.slice x ≠ 0
def Same (y y' : G.Pts) : Prop := ∀ ρ x, P.Used x → y ρ x = y' ρ x
end Program
end Setting

namespace Engine
open Setting Program
variable {G : Setting} (C C' : Finset G.H) (z : Pub G) (rid : G.Dg)
/-- The program of a name. -/
def Pub.prog (Pr : G.Program) : Prop := ∀ j, ∀ p ∈ z.past rid j, p.L.prog = Pr
/-- The last snapshot of a name with the program Pr. -/
def Pub.last (Pr : G.Program) : Snap G := ⟨z.known.getD (fun _ => Classical.arbitrary _) Pr, z.past rid, z.Good⟩
/-- j has sent the message after k replies under the digest g after i public replies. -/
def Pub.Sent (k i : ℕ) (g : G.Dg) (j : G.H) : Prop := ∃ p ∈ z.past rid j, k ≤ p.L.taken ∧ p.digest i = g
/-- All honest parties have sent it under one digest. -/
def Pub.Full (k i : ℕ) : Prop := ∃ g, ∀ l ∉ C, z.Sent rid k i g l
/-- The view and the weights of the test of form of a party that has taken k replies, if there is one. -/
def Pub.view (k : ℕ) : G.Seen × G.Coins :=
  if h : ∃ p : Past G, (∃ j, z.past rid j = some p) ∧ k ≤ p.L.taken then (h.choose.L.seen, h.choose.L.formCoins) else ([], 0)
/-- The view of j. -/
def Pub.seenAt (j : G.H) : G.Seen := ((z.past rid j).map (·.L.seen)).getD []
def Pub.openedAt (j : G.H) : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide := ((z.past rid j).map (·.L.opened)).getD 0

variable (Pr : G.Program) (y : G.H → G.Pts) (B : G.H → G.Drafts) (e : G.H → Givens G)
/-- The change of the term of j at a level. -/
def levelGap (D : G.H → G.Drafts) (v : G.Seen) (i : ℕ) (j : G.H) (ρ : G.Rg) (m : Fin 14) : G.Λ ρ :=
  (Pr.levelTerm j (y j + Pr.moved (D j) (e j)) v i ρ m).getD 0 - (Pr.levelTerm j (y j) v i ρ m).getD 0
/-- The base change with the change of the masks of levels. -/
def masked (j : G.H) : G.Drafts := (fun ρ => fun
  | .level i n t => if z.Full C rid (Pr.depth + 1 + i) (i + 1) then (G.kind ρ).fill univ C' (fun s => (G.kind ρ).whole.repr
      (∑ m with G.nodeAt m = (n, s), ∑ l ∈ Cᶜ, levelGap Pr y e B (z.view rid (Pr.depth + 1 + i)).1 i l ρ m) t) 0 j else 0
  | x => (B j).1 ρ x, (B j).2)
/-- The whole change of drafts, with that of b_y. -/
def full (j : G.H) : G.Drafts := let D := masked C C' z rid Pr y B e j
  (fun ρ => fun
    | .form t => -(G.kind ρ).whole.repr (Pr.formPoint j (Pr.moved D (e j)) (z.view rid (Pr.depth + 1 + Pr.height + 1)).2 ρ) t
    | x => D.1 ρ x, D.2)
/-- The change of the term of j at a value, on its last points. -/
def valueGap (D : G.H → G.Drafts) (j : G.H) (ρ : G.Rg) (v : G.Value ρ) : G.V ρ := ((Pr.value ρ v).map fun u =>
  (Pr.valued j (D j) (y j + Pr.moved (D j) (e j)) (Pr.round u.wire) ρ v).getD 0 - (Pr.valued j 0 (y j) (Pr.round u.wire) ρ v).getD 0).getD 0
def blindGap (D : G.H → G.Drafts) (j : G.H) : G.Ver := fun ρ => if ρ ∈ Pr.rings then
  Pr.blindTerm j (y j + Pr.moved (D j) (e j)) (z.seenAt rid j) (z.openedAt rid j) ρ - Pr.blindTerm j (y j) (z.seenAt rid j) (z.openedAt rid j) ρ else 0
/-- An honest party that has not sent under g, or else l₁. -/
def spare (k i : ℕ) (g : G.Dg) (l₁ : G.H) : G.H := if h : ∃ l ∉ C, ¬ z.Sent rid k i g l then h.choose else l₁
/-- **The shift of the table** on the name. l₁ is an honest party, and the one that completes Blind if there is one. -/
def shiftOf (δ : G.H → G.Priv) (l₁ : G.H) : G.Table := let D := full C C' z rid Pr y B e; let K := Pr.depth + 1 + Pr.height
  { deal := Pi.single rid (epsilon fun u : G.Streams => (∀ k, ¬ Disjoint (G.members k) C' → u k = 0) ∧
      ∀ j, Pr.list rid j (u, δ j) = 0 ∧ Pr.Agree (Pr.draft rid j (u, δ j)) (D j))
    mac := 0
    list := 0
    pad := Pi.single rid (solve C l₁ (valueGap Pr y e D))
    level g a i := solve C (spare C z rid (Pr.depth + 1 + i) (i + 1) g l₁)
      (fun j => if z.Sent rid (Pr.depth + 1 + i) (i + 1) g j then levelGap Pr y e D (z.seenAt rid j) i j else 0) a
    blind g := solve C (spare C z rid (K + 2) (Pr.height + 2) g l₁)
      fun j => if z.Sent rid (K + 2) (Pr.height + 2) g j then blindGap z rid Pr y e D j else 0 }
/-- What the base change must meet. -/
structure Ground (δ : G.H → G.Priv) : Prop where
  zero : ∀ j ∈ C', B j = 0 ∧ δ j = 0 ∧ e j = 0
  words : Pr.Words B δ
  clean : ∀ j ρ, (∀ i n t, (B j).1 ρ (.level i n t) = 0) ∧ (∀ t, (B j).1 ρ (.form t) = 0) ∧ ∀ t, (B j).2.1 ρ (.opened t) = 0
  given : ∀ ρ x, (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (e · ρ x)
  /-- Covers move with their forms, and the changes at a value cancel. -/
  veiled : ∀ j ∉ C, ∀ r, Pr.veiled (B j) (y j + Pr.moved (B j) (e j)) r = Pr.veiled 0 (y j) r
  lifted : ∀ j ∉ C, ∀ r, Pr.lifted (B j) (y j + Pr.moved (B j) (e j)) r = Pr.lifted 0 (y j) r
  valued : ∑ j ∈ Cᶜ, valueGap Pr y e B j = 0
/-- The table s agrees with s₀ on the labels of the name. -/
structure Meets (s s₀ : G.Table) : Prop where
  deal : s.deal rid = s₀.deal rid
  pad : s.pad rid = s₀.pad rid
  mac : s.mac = 0 ∧ s.list = 0
  late : ∀ j, ∀ p ∈ z.past rid j, ∀ i ≤ p.trail.length, s.level (p.digest i) = s₀.level (p.digest i) ∧ s.blind (p.digest i) = s₀.blind (p.digest i)
/-- From the mode a to the mode b private values move by δ and given points by e. -/
def Modes (a b : Bool) (δ : G.H → G.Priv) : Prop := ∀ j, ∀ p ∈ z.past rid j,
  (p.as C' b j).priv = (p.as C' a j).priv + δ j ∧ (p.as C' b j).given = (p.as C' a j).given + e j
/-- The values of the change. -/
def slid (D : G.H → G.Drafts) : G.Slotted := through univ fun j => Pr.moved (D j) (e j)
end Engine
end LargeTables
