import HashSignerSecurity.GroundDigestBound
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

/-- For each target set, a value off it (any value if the set is everything). -/
abbrev Cz (Out : Type) := (Y : Set Out) → {o : Out // o ∉ Y ∨ Y = Set.univ}
@[ext] structure Ex (t : Ty) where
  Hp : t.U → (t.R × t.C) × t.M → t.Dig
  Zp : t.U → (t.R × t.C) × t.M → t.Zs
  cH : t.P × t.Ad × t.Msg → Cz t.Out
  c8 : PtKeys t → Cz (t.Zs × t.Dig)
abbrev Oq (t : Ty) (Q : t.U → ℕ) := Om t Q × Ex t
def pt8 (ω : Om t Q) (i : t.U × (t.R × t.C) × t.M) : PtKeys t := (ω.p i.1, i.2)
/-- x is a try of key i.1, whose randomiser is in the table of a released message -/
def own (ω : Om t Q) (r8 : t.U → t.M → Prop) (i : t.U × (t.R × t.C) × t.M) (x : PtKeys t) : Prop :=
  ((∃ o, ω.R i.1 (o, i.2.2) = i.2.1.1) ∧ r8 i.1 i.2.2) ∧ pt8 ω i = x
/-- Common shape of the oracles of all worlds. -/
noncomputable def gen (ω : Om t Q) (zp : t.U → (t.R × t.C) × t.M → t.Zs) (rB : t.U → Prop) (rH : t.U × t.Ad → Prop)
    (r8 : t.U → t.M → Prop) (bH : t.P × t.Ad × t.Msg → t.Out)
    (b8 : PtKeys t → t.Zs × t.Dig) (hp : t.U → (t.R × t.C) × t.M → t.Dig) : Qry t → Ans t
  | .pub u => .pub (ω.p u) (A.view (ω.V u) (ω.S u) ∅)
  | .sign u m => match A.pick (fun o => ω.R u (o, m)) fun r => zp u (r, m) with
      | none => .pub (ω.p u) (A.view (ω.V u) (ω.S u) ∅)
      | some r => .sig (ω.p u) (A.view (ω.V u) (ω.S u) (A.sel (hp u (r, m)))) r (hp u (r, m))
  | .corrupt u => .seed (ω.seed u)
  | .evH x => .out (ovr (fun i x => rH i ∧ ptH A mk ω i = x) (fun i => ω.V i.1 i.2) bH x)
  | .ev8 x => .dig (ovr (own ω r8) (fun i => hp i.1 i.2) (fun x => (b8 x).2) x) (ovr (own ω r8) (fun i => zp i.1 i.2) (fun x => (b8 x).1) x)
  | .b11 s => .keys (ovr (fun u s => rB u ∧ ω.seed u = s) (fun u => (ω.k1 u, ω.k2 u, ω.p u)) ω.B11 s)
  | .b9 k => .secs (ovr (fun u k => rB u ∧ ω.k1 u = k) ω.S ω.B9 k)
  | .b12 k => .rs (ovr (fun u k => rB u ∧ ω.k2 u = k) ω.R ω.B12 k)
def pq (ω : Oq t Q) (u : t.U) (m : t.M) := A.pick (fun o => ω.1.R u (o, m)) fun r => ω.2.Zp u (r, m)
def sgd (θ : Hist t) (u : t.U) (m : t.M) : Prop := cor θ u ∨ asked θ (.sign u m)
def Om.b8 (ω : Om t Q) (x : PtKeys t) : t.Zs × t.Dig := (ω.Z8 x, ω.H8 x)
noncomputable def ans0 (ω : Oq t Q) (_ : Hist t) : Qry t → Ans t :=
  gen A mk ω.1 ω.2.Zp (fun _ => True) (fun _ => True) (fun _ _ => True) ω.1.H ω.1.b8 ω.2.Hp
noncomputable def ans1 (ω : Oq t Q) (θ : Hist t) : Qry t → Ans t :=
  gen A mk ω.1 ω.2.Zp (cor θ) (fun _ => True) (sgd θ) ω.1.H ω.1.b8 ω.2.Hp
noncomputable def stp (R : t.U → t.M → Option (t.R × t.C)) (θ : Hist t) (u : t.U) (l : List ((t.R × t.C) × t.M)) :
    Qry t → List ((t.R × t.C) × t.M)
  | .sign u' m => if u' = u ∧ ¬ cor θ u then (R u m).elim l fun r => ins l (r, m) else l
  | _ => l
noncomputable def lstR (R : t.U → t.M → Option (t.R × t.C)) : Hist t → t.U → List ((t.R × t.C) × t.M)
  | [], _ => []
  | e :: θ, u => stp R θ u (lstR R θ u) e.1
noncomputable def hpl (ω : Oq t Q) (l : t.U → List ((t.R × t.C) × t.M)) (u : t.U) : (t.R × t.C) × t.M → t.Dig :=
  ovr (fun (j : Fin (Q u)) y => (l u)[j.1]? = some y) (ω.1.L u) (ω.2.Hp u)
/-- World 1 with lists. -/
noncomputable def ansL (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Ans t :=
  gen A mk ω.1 ω.2.Zp (cor θ) (fun _ => True) (sgd θ) ω.1.H ω.1.b8
    (hpl ω fun u => stp (pq A ω) θ u (lstR (pq A ω) θ u) q) q
def gone (ω : Oq t Q) (θ : Hist t) (u : t.U) : Prop := cor θ u ∨ Q u < (lstR (pq A ω) θ u).length
def YH (ω : Om t Q) (x : t.P × t.Ad × t.Msg) : Set t.Out :=
  {o | (x.2.1 = A.top ∧ ∃ u, o = ω.V u A.top) ∨
    (x.2.1 ≠ A.top ∧ ∃ u, ω.p u = x.1 ∧ ¬ A.hid (ω.V u) (.inl x.2.1) ∧ A.hit (ω.V u) x.2.1 o)}
def Y8 (ω : Om t Q) (x : PtKeys t) : Set (t.Zs × t.Dig) :=
  {o | A.zero o.1 ∧ ∃ u, ω.p u = x.1 ∧ ∀ s ∈ A.sel o.2, covd A ω u s}
noncomputable def ans2 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Ans t :=
  gen A mk ω.1 ω.2.Zp (cor θ) (fun i => gone A ω θ i.1 ∨ ∀ c ∈ A.kids i.2, ¬ hidc A ω.1 i.1 c) (sgd θ)
    (fun x => (ω.2.cH x (YH A ω.1 x)).1) (fun x => (ω.2.c8 x (Y8 A ω.1 x)).1)
    (hpl ω fun u => stp (pq A ω) θ u (lstR (pq A ω) θ u) q) q
def S1 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop :=
  bad1 ω.1 θ q ∨ bad2 ω.1 θ q ∨ bad3 ω.1 θ q ∨ bad4 ω.1 θ q
def s5 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Ad,
  (¬ gone A ω θ i.1 ∧ hidc A ω.1 i.1 (.inl i.2)) ∧ (Injective ω.1.p ∧
    ∃ T, A.kids T = [.inl i.2] ∧ q = .evH (ω.1.p i.1, T, mk T [A.tr (ω.1.V i.1 i.2)]))
def s6 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Sec,
  (¬ gone A ω θ i.1 ∧ hidc A ω.1 i.1 (.inr i.2)) ∧ (Injective ω.1.p ∧
    ∃ T, A.kids T = [.inr i.2] ∧ q = .evH (ω.1.p i.1, T, mk T [ω.1.S i.1 i.2]))
def s7 (ω : Oq t Q) (_ : Hist t) (q : Qry t) : Prop :=
  ∃ x, True ∧ (q = .evH x ∧ Injective ω.1.p ∧ ω.1.H x ∈ YH A ω.1 x)
def s8 (ω : Oq t Q) (_ : Hist t) (q : Qry t) : Prop :=
  ∃ x, True ∧ (q = .ev8 x ∧ Injective ω.1.p ∧ ω.1.b8 x ∈ Y8 A ω.1 x)
def S2 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop :=
  s5 A mk ω θ q ∨ s6 A mk ω θ q ∨ s7 A ω θ q ∨ s8 A ω θ q
/-- No classical query of the history lies in S. -/
def Clean (S : Hist t → Qry t → Prop) (θ : Hist t) : Prop := ∀ η q a, (q, a) :: η <:+ θ → ¬ S η q
/-- Key u signs at most Q u messages. -/
def InQ (Q : t.U → ℕ) (θ : Hist t) : Prop := ∀ u, Set.ncard {m | asked θ (.sign u m)} ≤ Q u
noncomputable def allH (ω : Om t Q) := ovr (fun i x => True ∧ ptH A mk ω i = x) (fun i => ω.V i.1 i.2) ω.H
/-- The winning event read in world 1; it does not read H' or the lists. -/
def E1 (ω : Om t Q) (θ : Hist t) : Prop :=
  Good A ω ∧ ∃ u m, Set.ncard {m | asked θ (.sign u m)} ≤ Q u ∧ ¬ cor θ u ∧
    ((∃ p M, p ≠ ω.p u ∧ asked θ (.evH (p, A.top, M)) ∧ allH A mk ω (p, A.top, M) = ω.V u A.top) ∨
     ∃ r, asked θ (.ev8 (ω.p u, r, m)) ∧ A.zero (ω.Z8 (ω.p u, r, m)) ∧
       A.Desc (ω.V u) (ω.S u) (fun T M o => asked θ (.evH (ω.p u, T, mk T M)) ∧ allH A mk ω (ω.p u, T, mk T M) = o)
         (ω.H8 (ω.p u, r, m)))
abbrev hon (ω : Om t Q) := own ω fun _ _ => True
/-- World 0 as a point of the real space. -/
noncomputable def psi0 (ω : Oq t Q) : Oq t Q :=
  ({psi A mk [] ω.1 with H8 := ovr (hon ω.1) (fun i => ω.2.Hp i.1 i.2) ω.1.H8, Z8 := ovr (hon ω.1) (fun i => ω.2.Zp i.1 i.2) ω.1.Z8},
   {ω.2 with Hp := fun u y => if ∃ o, ω.1.R u (o, y.2) = y.1.1 then ω.1.H8 (pt8 ω.1 (u, y)) else ω.2.Hp u y
             Zp := fun u y => if ∃ o, ω.1.R u (o, y.2) = y.1.1 then ω.1.Z8 (pt8 ω.1 (u, y)) else ω.2.Zp u y})
/-- Swap H' at the listed points with the list entries. -/
noncomputable def phi (θ : Hist t) (ω : Oq t Q) : Oq t Q :=
  ({ω.1 with L := fun u j => match (lstR (pq A ω) θ u)[j.1]? with
      | some y => ω.2.Hp u y
      | none => ω.1.L u j},
   {ω.2 with Hp := hpl ω (lstR (pq A ω) θ)})
noncomputable def sw {Out : Type} (Y : Set Out) (g : Out × Cz Out) : Out × Cz Out :=
  if h : g.1 ∈ Y then g else ((g.2 Y).1, update g.2 Y ⟨g.1, Or.inl h⟩)
theorem sw_sw {Out : Type} (Y : Set Out) (g : Out × Cz Out) : sw Y (sw Y g) = g := by
  by_cases h : g.1 ∈ Y
  · simp [sw, h]
  · have : (g.2 Y).1 ∉ Y := (g.2 Y).2.resolve_right fun e => h (by rw [e]; trivial)
    simp [sw, h, this]
/-- Marks: an unmarked background value is swapped with the value off the target. -/
noncomputable def theta (ω : Oq t Q) : Oq t Q :=
  ({ω.1 with H := fun x => (sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x)).1
             H8 := fun x => (sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x)).1.2
             Z8 := fun x => (sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x)).1.1},
   {ω.2 with cH := fun x => (sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x)).2
             c8 := fun x => (sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x)).2})
theorem theta_inv : Involutive (theta (Q := Q) A) := fun ω => by
  refine Prod.ext (Om.ext rfl rfl rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl) (Ex.ext rfl rfl ?_ ?_) <;> funext x
  · exact congrArg Prod.fst (sw_sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x))
  · exact congrArg (·.1.2) (sw_sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x))
  · exact congrArg (·.1.1) (sw_sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x))
  · exact congrArg Prod.snd (sw_sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x))
  · exact congrArg Prod.snd (sw_sw (Y8 A ω.1 x) (ω.1.b8 x, ω.2.c8 x))

def _root_.HashSigs.Lens.fst {Ω W : Type} (l : Lens Ω W) (E : Type) : Lens (Ω × E) W :=
  ⟨fun ω => l.get ω.1, fun ω v => (l.set ω.1 v, ω.2), fun _ _ => l.gs _ _, fun _ _ => by simp [l.sg]⟩
/-- A family of hidden cells that accounts for the set S with weight wt. -/
structure _root_.HashSigs.Fam {Ω Q A : Type} (ans : Ω → List (Q × A) → Q → A) (ev : Q → Prop)
    (S : Ω → List (Q × A) → Q → Prop) (wt : Ω → Q → ℝ) where
  W : Type
  ι : Type
  [fW : Fintype W]
  [nW : Nonempty W]
  [fι : Fintype ι]
  l : ι → Lens Ω W
  hid : Ω → List (Q × A) → ι → Prop
  tgt : Ω → Q → ι → W → Prop
  hS : ∀ ω θ q, S ω θ q → ∃ i, hid ω θ i ∧ tgt ω q i ((l i).get ω)
  ha : ∀ ω e θ i, hid ω (e :: θ) i → hid ω θ i
  he : ∀ ω q a θ i, ev q → hid ω θ i → hid ω ((q, a) :: θ) i
  hb : ∀ ω q a θ i v, hid ω ((q, a) :: θ) i → ans ((l i).set ω v) θ q = ans ω θ q
  hc : ∀ ω θ i v, hid ω θ i → hid ((l i).set ω v) θ i
  hd : ∀ ω q i v x, tgt ω q i x → tgt ((l i).set ω v) q i x
  hw : ∀ ω θ q, ∑ i, pr (fun v => hid ω θ i ∧ tgt ω q i v) ≤ wt ω q

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
set_option synthInstance.maxSize 2000 in
instance : Finite (Ex t) := Finite.of_injective (fun e : Ex t => (e.Hp, e.Zp, e.cH, e.c8)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext1 <;> tauto)
noncomputable instance : Fintype (Ex t) := Fintype.ofFinite _
instance {X : Type} [Nonempty X] : Nonempty (Cz X) := ⟨fun Y => if h : ∃ o, o ∉ Y then ⟨h.choose, Or.inl h.choose_spec⟩
  else ⟨Classical.arbitrary _, Or.inr (Set.eq_univ_of_forall (by simpa using h))⟩⟩
instance : Nonempty (Ex t) := ⟨by constructor <;> exact Classical.arbitrary _⟩
end HashSigs.OracleWorlds
