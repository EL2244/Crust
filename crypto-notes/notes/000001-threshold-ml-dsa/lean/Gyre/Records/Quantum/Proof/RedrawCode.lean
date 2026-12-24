import Gyre.Records.Quantum.Proof.RedrawHost
import Gyre.Records.Quantum.Proof.Walk
/-! # Honest code in games 2 and 3, as one run under one host

Honest code runs against the ideal service and the tables and keeps the list of its digests. Run on matched tables, it gives equal answers. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The list after a read: a digest joins it. -/
def logOf : (x : In p π) → x.Out → Log p π → Log p π
  | .hash y, d, l => (y, d) :: l
  | _, _, l => l
variable (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
/-- The ideal service and the tables, with the book and the list, as one host on the tables. -/
def hostL : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Tabs p π (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr x, s => (fun v => (v, s.1, logOf x v s.2)) <$> look z ν True False inlaid m x
theorem inside_hostL (c : Code p π α) (l : Log p π) : inside z ν inlaid m (logged c l) =
    (fun y => ((y.1, y.2.2), y.2.1)) <$> c.serve (hostL z ν inlaid m) (m.book, l) := by
  unfold inside logged
  rw [serve_serve_pair]
  refine serve_swap _ _ (fun x l b => ?_) c l m.book
  rcases x with x | x
  · simp only [use, serve_map, serve_call, Functor.map_map, hostL]
  · cases x <;> simp only [ask, hash, serve_map, serve_call, Functor.map_map, hostL, logOf]
/-- The same, for the law on drawn tables. -/
theorem lawWith_inside (c : Code p π α) (l : Log p π) (U : Part p π) :
    lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U =
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) c ((m.book, l), U)).map fun r => (((r.1, r.2.1.2), r.2.1.1), r.2.2) := by
  rw [inside_hostL, lawWith_map, lawWith_serve_eq, PMF.map_comp]; rfl

/-- What the ideal service gives. A verification of an honest signer passes only on a signed text, only a signature adds to
the signed texts, and a slot opens a ciphertext to the key of its link or by its own secret key. -/
def ServPost : (x : Service p.N π) → Book p.N π → x.Reply × Book p.N π → Prop
  | .verify i m _, b, r => r.2 = b ∧ (r.1 → i ∈ p.C ∨ (i, m) ∈ b.signed)
  | .sign i m, b, r => r.2.signed = b.signed ∨ r.2.signed = (i, m) :: b.signed
  | .decaps a c, b, r => r.2 = b ∧ r.1 = opensAt z a c
  | _, b, r => r.2.signed = b.signed
theorem path_service (x : Service p.N π) (b : Book p.N π) :
    Path (fun _ => False) (fun _ _ => True) (ServPost z x b)
      (service (Q := Late.In (kinds p π) ⊕ Side p π) (R := Two Late.In.Out Side.Out) p.C True True z x b) := by
  cases x with
  | enrol i vk =>
    unfold service serveWith; dsimp only; rw [Path.pure_iff]; unfold ServPost; dsimp only; split <;> rfl
  | sign i m =>
    unfold service serveWith; dsimp only; split
    · exact .inl rfl
    · exact (Path.closed _).map fun _ _ => .inr rfl
  | verify i m sg =>
    refine ⟨rfl, fun h => ?_⟩
    by_cases hi : i ∈ p.C
    · exact .inl hi
    · simp only [hi, if_false] at h; exact .inr (h.2 trivial)
  | key => rfl
  | link => rfl
  | wrap a ek =>
    unfold service serveWith; dsimp only; split
    · rfl
    · split
      · rfl
      · exact (Path.closed _).map fun _ _ => rfl
  | decaps l c =>
    unfold service serveWith ServPost opensAt; dsimp only
    cases uniformKey True z l c <;> exact ⟨rfl, rfl⟩

theorem suffix_logOf (y : In p π) (v : y.Out) (l : Log p π) : l <:+ logOf y v l := by
  cases y <;> first | exact List.suffix_refl _ | exact List.suffix_cons _ _
/-- One call under the host: the service leaves the tables and the list, and a read leaves the book. -/
theorem hostL_cases (x : Service p.N π ⊕ In p π) (u : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (under (ro law₂) (hostL z ν inlaid m) x u).support, match x, r with
      | .inl y, r => ServPost z y u.1.1 (r.1, r.2.1.1) ∧ r.2.1.2 = u.1.2 ∧ r.2.2 = u.2
      | .inr y, r => r.2.1 = (u.1.1, logOf y r.1 u.1.2) ∧ (r.1, r.2.2) ∈ (lawWith (ro law₂) (look z ν True False inlaid m y) u.2).support := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | x
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have := Path.holds (Inv := (· = u.2)) (fun _ _ f => f.elim) (path_service z x u.1.1) rfl w hw
    exact ⟨this.1, rfl, this.2⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨rfl, hw⟩
/-- The list only grows. -/
theorem hostL_grows (x : Service p.N π ⊕ In p π) (u : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (under (ro law₂) (hostL z ν inlaid m) x u).support, u.1.2 <:+ r.2.1.2 := by
  intro r hr
  have := hostL_cases z ν inlaid m x u r hr
  rcases x with x | x
  · rw [this.2.1]
  · rw [this.1]; exact suffix_logOf _ _ _
theorem run_grows (c : Code p π α) (u : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, u.1.2 <:+ r.2.1.2 :=
  lawWith_inv (Inv := fun v => u.1.2 <:+ v.1.2) (fun x v h r hr => h.trans (hostL_grows z ν inlaid m x v r hr)) c (List.suffix_refl _)

variable {m} {m' : Mem p π} (hd : m.dealt = m'.dealt) (ho : m.opened = m'.opened)
include hd ho
/-- One call of honest code in games 2 and 3. -/
theorem hostL_couples (x : Service p.N π ⊕ In p π) (s : Book p.N π × Log p π) {U U' : Part p π} (h : Matches m' U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ True ∧ r.2.1 = r'.2.1 ∧ Matches m' r.2.2 r'.2.2) 1 0
      (under (ro law₂) (hostL z ν False m) x (s, U)) (under (ro law₂) (hostL z ν True m') x (s, U')) := by
  rcases x with y | y
  · unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((Path.couples (ok := fun _ => False) (Rel := fun V V' => V = U ∧ V' = U')
      (fun _ _ _ f _ => f.elim) (path_service z y s.1) ⟨rfl, rfl⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨r, V⟩ ⟨r', V'⟩ ⟨e1, -, rfl, rfl⟩
    dsimp only at e1 ⊢
    subst e1
    exact ⟨rfl, trivial, rfl, h⟩
  · unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((look_couples z ν hd ho True y h).mono ?_ le_rfl le_rfl)
    rintro ⟨v, V⟩ ⟨v', V'⟩ ⟨e1, hV⟩
    dsimp only at e1 hV ⊢
    subst e1
    exact ⟨rfl, trivial, rfl, hV⟩
/-- A run of honest code in games 2 and 3, from matched tables. -/
theorem run_couples (c : Code p π α) (s : Book p.N π × Log p π) {U U' : Part p π} (h : Matches m' U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Matches m' r.2.2 r'.2.2) 1 0
      (lawWith (under (ro law₂) (hostL z ν False m)) c (s, U)) (lawWith (under (ro law₂) (hostL z ν True m')) c (s, U')) := by
  refine (Path.couples (Rel := fun u u' => u.1 = u'.1 ∧ Matches m' u.2 u'.2) (ans := fun _ _ => True)
    (fun x u u' _ hu => ?_) (path_all c) (s := (s, U)) (t := (s, U')) ⟨rfl, h⟩).mono (fun _ _ h => ⟨h.1, h.2.2⟩) le_rfl le_rfl
  obtain ⟨s, V⟩ := u; obtain ⟨_, V'⟩ := u'
  obtain ⟨⟨⟩, hV⟩ := hu
  exact hostL_couples z ν hd ho x s hV
theorem inside_couples (hb : m.book = m'.book) (c : Code p π α) (l : Log p π) {U U' : Part p π} (h : Matches m' U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Matches m' r.2 r'.2) 1 0
      (lawWith (ro law₂) (inside z ν False m (logged c l)) U) (lawWith (ro law₂) (inside z ν True m' (logged c l)) U') := by
  rw [lawWith_inside, lawWith_inside, ← hb]
  refine Coupled.map ((run_couples z ν hd ho c _ h).mono ?_ le_rfl le_rfl)
  rintro ⟨a, ⟨b, l'⟩, V⟩ ⟨a', ⟨b', l''⟩, V'⟩ ⟨⟨⟩, ⟨⟩, hV⟩
  exact ⟨rfl, hV⟩
end Gyre.Records.Typed.Lifted.Redraw
