import Model.Batch.PackedCheck
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM

variable {E : Type} [Field E] {ι : Type} [DecidableEq ι]

/-- A local linear form in the values that a party holds, with public coefficients. -/
structure Aff (E : Type) where
  terms : List (E × Nat)
  const : E

def Aff.fn (φ : Aff E) (a : Nat → E → E) (x : E) : E := lsum φ.terms (fun p => p.1 * a p.2 x) + φ.const
def Aff.below (φ : Aff E) (n : Nat) : Prop := ∀ p ∈ φ.terms, p.2 < n

theorem Aff.isPoly {φ : Aff E} {n d : Nat} (h : φ.below n) {a : Nat → E → E} (ha : ∀ k, k < n → IsPoly (d + 1) (a k)) :
    IsPoly (d + 1) (φ.fn a) :=
  (IsPoly.lsum fun p hp => (ha _ (h p hp)).smul _).add (IsPoly.const d _)

theorem Aff.congr {φ : Aff E} {n : Nat} (h : φ.below n) {a b : Nat → E → E} {x : E} (hab : ∀ k, k < n → a k x = b k x) :
    φ.fn a x = φ.fn b x := by
  unfold fn; rw [lsum_congr fun p hp => by rw [hab _ (h p hp)]]

/-- The program of a batch: every factor, linear term and result is a linear form in the nS values on S (deal 0 without
its blind, then the shares returned to S) or in the nW values on W (deal 1 without its blind, then the shares returned to W). -/
structure Prog (E : Type) where
  κ : Nat
  c : Nat
  U : Nat
  lg : Nat
  c0 : E
  sl : Nat → E
  n1 : Nat
  n4 : Nat
  nA : Nat
  nB : Nat
  J : Nat
  n2 : Nat
  nS : Nat
  nW : Nat
  prods : Nat → List (Aff E × Aff E)
  lin : Nat → Aff E
  mixed : Nat → Aff E
  x0 : Aff E
  y0 : Aff E
  nc : Nat → Nat → Aff E
  td : Nat → Nat → Aff E
  prods' : Nat → List (Aff E × Aff E)
  up : Nat → Aff E
  x0' : Aff E
  y0' : Aff E
  h1 : Nat → Aff E
  h2 : Nat → Aff E
  M1 : Nat
  M2 : Nat
  seg : List (Nat × Nat)
  seg' : List (Nat × Nat)

abbrev Pairs (E : Type) := List ((E → E) × (E → E))
def ev (x : E) (p : (E → E) × (E → E)) : E × E := (p.1 x, p.2 x)
def ent1 (v : Pairs E) (x : E) (t : Nat) : E := ((v.map (ev x)).getD t (0, 0)).1
def ent2 (v : Pairs E) (x : E) (t : Nat) : E := ((v.map (ev x)).getD t (0, 0)).2

theorem ent_range (n : Nat) (g : Nat → (E → E) × (E → E)) (x : E) {t : Nat} (h : t < n) :
    ent1 ((List.range n).map g) x t = (g t).1 x ∧ ent2 ((List.range n).map g) x t = (g t).2 x := by
  simp [ent1, ent2, ev, List.getD_eq_getElem?_getD, h]
theorem place_lt {m n j e : Nat} (hj : j < m) (he : e < n) : n * j + e < n * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _) (Nat.mul_le_mul_left n hj)

namespace Log
variable (L : Log E) (γ ς x : E)
theorem first_at {j e : Nat} (hj : j < L.M1) (he : e < L.M2) :
    let p := if e + 1 = L.M2 then L.tail γ ς j else wgt γ 0 (Grid.entry L.prods j ((Grid.cols L.M1 L.seg 0).getD e (0, 0, 0)))
    ent1 (L.first γ ς) x (L.M2 * j + e) = p.1 x ∧ ent2 (L.first γ ς) x (L.M2 * j + e) = p.2 x := by
  have := ent_range _ (L.at1 γ ς) x (place_lt hj he)
  rwa [at1, Grid.place_at hj he, (div_mod_unit j he).1, (div_mod_unit j he).2] at this
theorem second_at {j e : Nat} (hj : j < L.M1) (he : e < L.M2) :
    let p := wgt γ L.n1 (Grid.entry L.prods' j ((Grid.cols L.M1 L.seg' 0).getD e (0, 0, 0)))
    ent1 (L.second γ) x (L.M2 * j + e) = p.1 x ∧ ent2 (L.second γ) x (L.M2 * j + e) = p.2 x := by
  have := ent_range _ (fun t => wgt γ L.n1 (Grid.place L.M1 L.M2 L.seg' L.prods' t)) x (place_lt hj he)
  rwa [Grid.place_at hj he] at this
theorem wgt_val (o : Nat) (c) : (wgt γ o c).1 x * (wgt γ o c).2 x = Grid.val γ o (fun p => p.1 x * p.2 x) c := by
  cases c with
  | none => exact Semiring.mul_zero _
  | some p => exact Semiring.mul_assoc ..
theorem second_sum (h : Grid.Takes L.M1 L.M2 L.n2 L.seg' fun k => (L.prods' k).length) :
    lsum (List.range L.M1) (fun j => γ ^ j * lsum (List.range L.M2) fun e =>
      ent1 (L.second γ) x (L.M2 * j + e) * ent2 (L.second γ) x (L.M2 * j + e)) = ip (L.row2 γ) x := by
  rw [row2, ip_weighed]
  refine Eq.trans (lsum_congr fun j hj => congrArg _ (lsum_congr fun e he => ?_)) (Grid.weighed γ L.n1 (fun p => p.1 x * p.2 x) _ h (Nat.le_refl _))
  have := L.second_at γ x (List.mem_range.1 hj) (List.mem_range.1 he)
  rw [this.1, this.2, wgt_val, Grid.place_at (List.mem_range.1 hj) (List.mem_range.1 he)]
theorem tail_sum (h1 : L.c < L.M1) (h2 : L.c ≤ L.n4 + 1) :
    lsum (List.range L.M1) (fun j => γ ^ j * ((L.tail γ ς j).1 x * (L.tail γ ς j).2 x))
      = lsum (List.range L.n1) (fun k => γ ^ (k + 1) * L.lin k x) + lsum (List.range L.c) fun r =>
        -γ ^ (L.n4 + 1) * lsum (List.range L.U) (fun u => γ ^ (L.c * u) * L.mixed (L.c * u + r) x) * L.ups γ ς r x := by
  obtain ⟨m, e⟩ : ∃ m, L.M1 = m + 1 := ⟨L.M1 - 1, by omega⟩
  rw [e, lsum_range_succ', ← Grid.cut L.c m (by omega)]
  refine congr (congrArg _ (by simp only [tail, if_true]; grind)) (lsum_congr fun r _ => ?_)
  rw [tail, if_neg (by omega)]
  by_cases c : r < L.c
  · rw [if_pos c, if_pos (show r + 1 ≤ L.c from c), show L.n4 + 1 = r + 1 + (L.n4 + 1 - (r + 1)) by omega, Semiring.pow_add γ (r + 1),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    grind
  · rw [if_neg c, if_neg (show ¬ r + 1 ≤ L.c from c)]; grind
theorem first_sum (h : Grid.Takes L.M1 (L.M2 - 1) L.n1 L.seg fun k => (L.prods k).length) (h0 : 0 < L.M2) (h1 : L.c < L.M1)
    (h2 : L.c ≤ L.n4 + 1) : lsum (List.range L.M1) (fun j => γ ^ j * lsum (List.range L.M2) fun e =>
      ent1 (L.first γ ς) x (L.M2 * j + e) * ent2 (L.first γ ς) x (L.M2 * j + e)) = ip (L.row1 γ ς) x := by
  have a := Grid.weighed γ 0 (fun p => p.1 x * p.2 x) _ h (Nat.sub_le L.M2 1)
  have b := L.tail_sum γ ς x h1 h2
  rw [row1, ip_append, ip_append, ip_weighed]
  simp only [ip, lsum_map, lsum_cons, lsum_nil, Nat.zero_add] at a ⊢
  rw [← a, Semiring.mul_one, Semiring.add_zero, Semiring.add_assoc, ← b, ← lsum_add]
  refine lsum_congr fun j hj => ?_
  have t := L.first_at γ ς x (List.mem_range.1 hj) (show L.M2 - 1 < L.M2 by omega)
  rw [if_pos (by omega)] at t
  rw [← Semiring.left_distrib, ← t.1, ← t.2, show List.range L.M2 = List.range (L.M2 - 1 + 1) by rw [Nat.sub_add_cancel h0], lsum_range_succ]
  refine congrArg _ (congrArg (· + _) (lsum_congr fun e he => ?_))
  have he := List.mem_range.1 he
  have := L.first_at γ ς x (List.mem_range.1 hj) (show e < L.M2 by omega)
  rw [if_neg (by omega)] at this
  rw [this.1, this.2, wgt_val, Grid.place_at (List.mem_range.1 hj) (by omega)]
end Log

theorem ent_isPoly {v : Pairs E} {n : Nat} (h : ∀ p ∈ v, IsPoly n p.1 ∧ IsPoly n p.2) (t : Nat) :
    IsPoly n (fun x => ent1 v x t) ∧ IsPoly n fun x => ent2 v x t := by
  induction v generalizing t with
  | nil => exact ⟨IsPoly.zero n, IsPoly.zero n⟩
  | cons p v ih =>
    cases t with
    | zero => exact h p (by simp)
    | succ t => exact ih (fun q hq => h q (by simp [hq])) t

theorem interp_fam {κ' : Type} [DecidableEq κ'] {n : Nat} (e : κ' → E) (l : List κ') {v : E → κ' → E}
    (h : ∀ i ∈ l, IsPoly n fun p => v p i) (x : E) : IsPoly n fun p => interp e l (v p) x :=
  IsPoly.lsum fun i hi => (h i hi).smul _

namespace Fold
variable (Φ : Fold E)
/-- What a party at the point p lists in step 5 as x (or y). -/
def lst (a0 : E → E) (a : E → Nat → E) (γ1 γ2 p : E) : E := Φ.f2 (a0 p) (Φ.f1 (a p) γ1) γ2

variable {Φ}
theorem f1_fam {n : Nat} {a : E → Nat → E} (h : ∀ t, IsPoly n fun p => a p t) (x : E) (e : Nat) :
    IsPoly n fun p => Φ.f1 (a p) x e := interp_fam _ _ (fun _ _ => h _) x
theorem f2_fam {n : Nat} {a0 : E → E} {a : E → Nat → E} (h0 : IsPoly n a0) (h : ∀ t, IsPoly n fun p => a p t) (x : E) :
    IsPoly n fun p => Φ.f2 (a0 p) (a p) x :=
  interp_fam _ _ (fun j _ => by split; exact h0; exact h _) x
theorem lst_isPoly {n : Nat} {a0 : E → E} {a : E → Nat → E} (h0 : IsPoly n a0) (h : ∀ t, IsPoly n fun p => a p t)
    (γ1 γ2 : E) : IsPoly n (Φ.lst a0 a γ1 γ2) := f2_fam h0 (fun t => f1_fam h γ1 t) γ2
theorem z1_fam {γ : E} {n : Nat} {z : E → E} {v : E → Nat → E} (h0 : IsPoly n z) (h : ∀ t, IsPoly n fun p => v p t) (x : E) :
    IsPoly n fun p => Φ.z1 γ (z p) (v p) x :=
  interp_fam _ _ (fun j _ => by split; exact h0.sub (IsPoly.lsum fun _ _ => (h _).smul _); exact h _) x
theorem z2_fam {n : Nat} {z : E → E} {v : E → Nat → E} (h0 : IsPoly n z) (h : ∀ t, IsPoly n fun p => v p t) (x : E) :
    IsPoly n fun p => Φ.z2 (z p) (v p) x :=
  interp_fam _ _ (fun j _ => by split; exact h0.sub (IsPoly.lsum fun _ _ => h _); exact h _) x
end Fold

namespace Prog
variable (P : Prog E)

def log (a b : Nat → E → E) : Log E where
  κ := P.κ
  c := P.c
  U := P.U
  lg := P.lg
  c0 := P.c0
  sl := P.sl
  n1 := P.n1
  n4 := P.n4
  nA := P.nA
  nB := P.nB
  J := P.J
  n2 := P.n2
  prods k := (P.prods k).map fun p => (p.1.fn a, p.2.fn a)
  lin k := (P.lin k).fn a
  mixed k := (P.mixed k).fn a
  nc k g := (P.nc k g).fn b
  td k g := (P.td k g).fn b
  prods' k := (P.prods' k).map fun p => (p.1.fn b, p.2.fn b)
  up k := (P.up k).fn b
  M1 := P.M1
  M2 := P.M2
  seg := P.seg
  seg' := P.seg'

/-- The columns take both lists; the last column of the first one is left to the tail. -/
def Fit1 : Prop := (Grid.Takes P.M1 (P.M2 - 1) P.n1 P.seg fun k => (P.prods k).length) ∧ P.c < P.M1 ∧ P.c ≤ P.n4 + 1
def Fit2 : Prop := Grid.Takes P.M1 P.M2 P.n2 P.seg' fun k => (P.prods' k).length

structure Ok (Φ : Fold E) : Prop where
  slot : ∀ h, h < P.κ → ∀ h', h' < P.κ → P.sl h = P.sl h' → h = h'
  cover : 2 ^ P.lg ≤ P.c * P.κ
  b4 : P.n4 + P.c * P.U ≤ P.n1
  bA : P.nA + P.c * P.U ≤ P.n1
  bB : P.nB + P.J ≤ P.n1
  rp : ∀ k, ∀ p ∈ P.prods k, p.1.below P.nS ∧ p.2.below P.nS
  rl : ∀ k, (P.lin k).below P.nS ∧ (P.mixed k).below P.nS
  r0 : P.x0.below P.nS ∧ P.y0.below P.nS
  rn : ∀ k g, (P.nc k g).below P.nW ∧ (P.td k g).below P.nW
  rp' : ∀ k, ∀ p ∈ P.prods' k, p.1.below P.nW ∧ p.2.below P.nW
  ru : ∀ k, (P.up k).below P.nW ∧ (P.h1 k).below P.nW ∧ (P.h2 k).below P.nW
  r0' : P.x0'.below P.nW ∧ P.y0'.below P.nW
  fold : Φ.Ok
  l1 : P.Fit1
  l2 : P.Fit2
  m : Φ.M1 = P.M1 ∧ Φ.M2 = P.M2

/-- The five values that a party lists in step 5, at the point p, after the sums s1 and s2 of the two folds. -/
def lx (Φ : Fold E) (a b : Nat → E → E) (ς γ γ1 γ2 : E) : E → E :=
  Φ.lst (P.x0.fn a) (ent1 ((P.log a b).first γ ς)) γ1 γ2
def ly (Φ : Fold E) (a b : Nat → E → E) (ς γ γ1 γ2 : E) : E → E :=
  Φ.lst (P.y0.fn a) (ent2 ((P.log a b).first γ ς)) γ1 γ2
def lx' (Φ : Fold E) (a b : Nat → E → E) (γ γ1 γ2 : E) : E → E :=
  Φ.lst (P.x0'.fn b) (ent1 ((P.log a b).second γ)) γ1 γ2
def ly' (Φ : Fold E) (a b : Nat → E → E) (γ γ1 γ2 : E) : E → E :=
  Φ.lst (P.y0'.fn b) (ent2 ((P.log a b).second γ)) γ1 γ2
def lz (Φ : Fold E) (a b : Nat → E → E) (ς γ γ1 γ2 : E) (s1 s2 : Nat → E) (p : E) : E :=
  Φ.z2 (Φ.z1 γ ((P.log a b).target γ ς p) (fun j => (P.h1 j).fn b p + s1 j) γ1) (fun j => (P.h2 j).fn b p + s2 j) γ2

variable {P} {Φ : Fold E}

theorem Ok.log (h : P.Ok Φ) (a b : Nat → E → E) : (P.log a b).Ok := ⟨h.slot, h.cover, h.b4, h.bA, h.bB⟩

section
variable {Q : (E → E) × (E → E) → (E → E) × (E → E) → Prop} (z : Q (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 0)) {a a' : Nat → E → E}
include z
theorem wgt_rel {pr : Nat → List (Aff E × Aff E)}
    (hp : ∀ c k, ∀ q ∈ pr k, Q (fun x => c * q.1.fn a x, q.2.fn a) (fun x => c * q.1.fn a' x, q.2.fn a')) (γ : E) (o m n seg t) :
    Q (Log.wgt γ o (Grid.place m n seg (fun k => (pr k).map fun p => (p.1.fn a, p.2.fn a)) t))
      (Log.wgt γ o (Grid.place m n seg (fun k => (pr k).map fun p => (p.1.fn a', p.2.fn a')) t)) := by
  rw [Grid.place_map, Grid.place_map]
  cases c : Grid.place m n seg pr t with
  | none => exact z
  | some p => exact have ⟨k, hk⟩ := Grid.place_mem c; hp _ k _ hk
theorem at1_rel (b b' : Nat → E → E) {γ ς : E}
    (hp : ∀ c k, ∀ q ∈ P.prods k, Q (fun x => c * q.1.fn a x, q.2.fn a) (fun x => c * q.1.fn a' x, q.2.fn a'))
    (hl : Q (fun x => lsum (List.range P.n1) fun k => γ ^ (k + 1) * (P.lin k).fn a x, fun _ => 1)
      (fun x => lsum (List.range P.n1) fun k => γ ^ (k + 1) * (P.lin k).fn a' x, fun _ => 1))
    (hm : ∀ c r, Q (fun x => c * lsum (List.range P.U) fun u => γ ^ (P.c * u) * (P.mixed (P.c * u + r)).fn a x, (P.log a b).ups γ ς r)
      (fun x => c * lsum (List.range P.U) fun u => γ ^ (P.c * u) * (P.mixed (P.c * u + r)).fn a' x, (P.log a b).ups γ ς r)) (t : Nat) :
    Q ((P.log a b).at1 γ ς t) ((P.log a' b').at1 γ ς t) := by
  show Q (if t % P.M2 + 1 = P.M2 then if t / P.M2 = 0 then _ else if t / P.M2 ≤ P.c then _ else _ else _)
    (if t % P.M2 + 1 = P.M2 then if t / P.M2 = 0 then _ else if t / P.M2 ≤ P.c then _ else _ else _)
  split
  · split
    · exact hl
    · split
      · exact hm _ _
      · exact z
  · exact wgt_rel z hp ..
end
theorem first_ev {a a' : Nat → E → E} (b b' : Nat → E → E) {x : E}
    (hp : ∀ k, ∀ q ∈ P.prods k, q.1.fn a x = q.1.fn a' x ∧ q.2.fn a x = q.2.fn a' x)
    (hl : ∀ k, (P.lin k).fn a x = (P.lin k).fn a' x ∧ (P.mixed k).fn a x = (P.mixed k).fn a' x) (γ ς : E) :
    ((P.log a b).first γ ς).map (ev x) = ((P.log a' b').first γ ς).map (ev x) := by
  rw [Log.first, Log.first, List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => at1_rel (Q := fun p p' => ev x p = ev x p') rfl b b' (fun c k q hq => by simp only [ev, hp k q hq])
    (by simp only [ev, hl]) (fun c r => by simp only [ev, hl]) t
theorem second_ev (a a' : Nat → E → E) {b b' : Nat → E → E} {x : E}
    (hp : ∀ k, ∀ q ∈ P.prods' k, q.1.fn b x = q.1.fn b' x ∧ q.2.fn b x = q.2.fn b' x) (γ : E) :
    ((P.log a b).second γ).map (ev x) = ((P.log a' b').second γ).map (ev x) := by
  rw [Log.second, Log.second, List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => wgt_rel (Q := fun p p' => ev x p = ev x p') rfl (fun c k q hq => by simp only [ev, hp k q hq]) ..

theorem first_isPoly (h : P.Ok Φ) {d : Nat} (hd : P.κ ≤ d + 1) {a : Nat → E → E} (b : Nat → E → E)
    (ha : ∀ k, k < P.nS → IsPoly (d + 1) (a k)) (γ ς : E) :
    ∀ p ∈ (P.log a b).first γ ς, IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2 := by
  intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact at1_rel (Q := fun p _ => IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2) (a' := a) ⟨IsPoly.zero _, IsPoly.zero _⟩ b b
    (fun _ k q hq => ⟨(Aff.isPoly (h.rp k q hq).1 ha).smul _, Aff.isPoly (h.rp k q hq).2 ha⟩)
    ⟨IsPoly.lsum fun k _ => (Aff.isPoly (h.rl k).1 ha).smul _, IsPoly.const d 1⟩
    (fun _ _ => ⟨(IsPoly.lsum fun u _ => (Aff.isPoly (h.rl _).2 ha).smul _).smul _,
      (interp_isPoly List.nodup_range _).mono (by rw [List.length_range]; exact hd)⟩) t

theorem second_isPoly (h : P.Ok Φ) {d : Nat} (a : Nat → E → E) {b : Nat → E → E}
    (hb : ∀ k, k < P.nW → IsPoly (d + 1) (b k)) (γ : E) :
    ∀ p ∈ (P.log a b).second γ, IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2 := by
  intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact wgt_rel (Q := fun p _ => IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2) (a' := b) ⟨IsPoly.zero _, IsPoly.zero _⟩
    (fun _ k q hq => ⟨(Aff.isPoly (h.rp' k q hq).1 hb).smul _, Aff.isPoly (h.rp' k q hq).2 hb⟩) ..

theorem target_isPoly (h : P.Ok Φ) {d : Nat} (a : Nat → E → E) {b : Nat → E → E}
    (hb : ∀ k, k < P.nW → IsPoly (d + 1) (b k)) (γ ς : E) : IsPoly (d + 1) ((P.log a b).target γ ς) :=
  (IsPoly.lsum fun t _ => (Aff.isPoly (h.ru t).1 hb).smul _).add (IsPoly.lsum fun g _ => IsPoly.smul _
    (((IsPoly.lsum fun p _ => (Aff.isPoly (h.rn p g).1 hb).smul _).smul _).add
      ((IsPoly.lsum fun p _ => (Aff.isPoly (h.rn p g).2 hb).smul _).smul _)))

theorem first_congr (h : P.Ok Φ) {a a' : Nat → E → E} (b b' : Nat → E → E) {x : E}
    (ha : ∀ k, k < P.nS → a k x = a' k x) (γ ς : E) :
    ((P.log a b).first γ ς).map (ev x) = ((P.log a' b').first γ ς).map (ev x) :=
  first_ev b b' (fun k q hq => ⟨Aff.congr (h.rp k q hq).1 ha, Aff.congr (h.rp k q hq).2 ha⟩)
    (fun k => ⟨Aff.congr (h.rl k).1 ha, Aff.congr (h.rl k).2 ha⟩) γ ς

theorem second_congr (h : P.Ok Φ) (a a' : Nat → E → E) {b b' : Nat → E → E} {x : E}
    (hb : ∀ k, k < P.nW → b k x = b' k x) (γ : E) :
    ((P.log a b).second γ).map (ev x) = ((P.log a' b').second γ).map (ev x) :=
  second_ev a a' (fun k q hq => ⟨Aff.congr (h.rp' k q hq).1 hb, Aff.congr (h.rp' k q hq).2 hb⟩) γ

theorem lxy_congr (h : P.Ok Φ) {a a' : Nat → E → E} (b b' : Nat → E → E) {x : E}
    (ha : ∀ k, k < P.nS → a k x = a' k x) (ς γ γ1 γ2 : E) :
    P.lx Φ a b ς γ γ1 γ2 x = P.lx Φ a' b' ς γ γ1 γ2 x ∧ P.ly Φ a b ς γ γ1 γ2 x = P.ly Φ a' b' ς γ γ1 γ2 x := by
  have e := first_congr h b b' ha γ ς
  constructor
  · unfold lx Fold.lst ent1; rw [Aff.congr h.r0.1 ha, e]
  · unfold ly Fold.lst ent2; rw [Aff.congr h.r0.2 ha, e]

theorem lw_congr (h : P.Ok Φ) (a a' : Nat → E → E) {b b' : Nat → E → E} {x : E}
    (hb : ∀ k, k < P.nW → b k x = b' k x) (ς γ γ1 γ2 : E) (s1 s2 : Nat → E) :
    P.lx' Φ a b γ γ1 γ2 x = P.lx' Φ a' b' γ γ1 γ2 x ∧ P.ly' Φ a b γ γ1 γ2 x = P.ly' Φ a' b' γ γ1 γ2 x ∧
      P.lz Φ a b ς γ γ1 γ2 s1 s2 x = P.lz Φ a' b' ς γ γ1 γ2 s1 s2 x := by
  have e := second_congr h a a' hb γ
  refine ⟨?_, ?_, ?_⟩
  · unfold lx' Fold.lst ent1; rw [Aff.congr h.r0'.1 hb, e]
  · unfold ly' Fold.lst ent2; rw [Aff.congr h.r0'.2 hb, e]
  · simp only [lz, Log.target, log, fun k => Aff.congr (h.ru k).1 hb, fun k => Aff.congr (h.ru k).2.1 hb,
      fun k => Aff.congr (h.ru k).2.2 hb, fun k g => Aff.congr (h.rn k g).1 hb, fun k g => Aff.congr (h.rn k g).2 hb]

def wt (P : Prog E) (ς : E) (s : Nat) : E := if s < P.κ then ς ^ (s + 1) else 1
def famX (P : Prog E) (a b : Nat → E → E) (ς γ : E) (s : Nat) : Nat → E :=
  if s < P.κ then ent1 ((P.log a b).first γ ς) (P.sl s) else ent1 ((P.log a b).second γ) 0
def famY (P : Prog E) (a b : Nat → E → E) (ς γ : E) (s : Nat) : Nat → E :=
  if s < P.κ then ent2 ((P.log a b).first γ ς) (P.sl s) else ent2 ((P.log a b).second γ) 0
def fam0 (P : Prog E) (φ φ' : Aff E) (a b : Nat → E → E) (s : Nat) : E := if s < P.κ then φ.fn a (P.sl s) else φ'.fn b 0

theorem lsum_fam (κ : Nat) (f : Nat → E) (A : Nat → E) (B : E) (h1 : ∀ s, s < κ → f s = A s) (h2 : f κ = B) :
    lsum (List.range (κ + 1)) f = lsum (List.range κ) A + B := by
  rw [lsum_range_succ, h2, lsum_congr fun s hs => h1 s (List.mem_range.1 hs)]

theorem claim_eq (h : P.Ok Φ) (a b : Nat → E → E) (ς γ : E) :
    Φ.claim γ (P.κ + 1) (P.wt ς) (P.famX a b ς γ) (P.famY a b ς γ)
      = lsum (List.range P.κ) (fun g => ς ^ (g + 1) * Log.ip ((P.log a b).row1 γ ς) (P.sl g))
        + Log.ip ((P.log a b).row2 γ) 0 := by
  refine lsum_fam _ _ _ _ (fun s hs => ?_) ?_
  · simp only [wt, famX, famY, if_pos hs]
    rw [h.m.1, h.m.2]
    exact congrArg _ ((P.log a b).first_sum γ ς _ (h.l1.1.mono fun _ => Nat.le_of_eq (List.length_map _)) (Nat.lt_of_lt_of_eq h.fold.p2 h.m.2) h.l1.2.1 h.l1.2.2)
  · simp only [wt, famX, famY, Nat.lt_irrefl, if_false]
    rw [h.m.1, h.m.2, Semiring.one_mul]
    exact (P.log a b).second_sum γ _ (Grid.Takes.mono h.l2 fun _ => Nat.le_of_eq (List.length_map _))

theorem H2_eq (a b : Nat → E → E) (ς γ γ1 γ2 : E) :
    Φ.H2 (P.κ + 1) (P.wt ς) (P.fam0 P.x0 P.x0' a b) (P.fam0 P.y0 P.y0' a b) (P.famX a b ς γ) (P.famY a b ς γ) γ1 γ2
      = lsum (List.range P.κ) (fun g => ς ^ (g + 1) * (P.lx Φ a b ς γ γ1 γ2 (P.sl g) * P.ly Φ a b ς γ γ1 γ2 (P.sl g)))
        + P.lx' Φ a b γ γ1 γ2 0 * P.ly' Φ a b γ γ1 γ2 0 := by
  refine lsum_fam _ _ _ _ (fun s hs => ?_) ?_
  · simp only [wt, famX, famY, fam0, if_pos hs]; rfl
  · simp only [wt, famX, famY, fam0, Nat.lt_irrefl, if_false, lx', ly', Fold.lst]; grind

end Prog

/-- Comb = â + sum_ι γ^ι a_ι (specs/moulin-majority.md, section 4, Algorithm 2); Comb runs with consecutive powers from γ^1 on
(specs/moulin-majority-bytes.md, section 7.5). -/
def comb (blind : E → E) (n : Nat) (a : Nat → E → E) (γ x : E) : E :=
  blind x + lsum (List.range n) fun k => γ ^ (k + 1) * a k x

def canon (pt : ι → E) (H : List ι) (d : Nat) (a : E → E) : E → E := interp pt (H.take (d + 1)) fun j => a (pt j)

theorem canon_isPoly {pt : ι → E} {H : List ι} (hH : Distinct pt H) (d : Nat) (a : E → E) :
    IsPoly (d + 1) (canon pt H d a) :=
  (interp_isPoly (hH.take _).nodup _).mono (by rw [List.length_take]; omega)

theorem canon_eq {pt : ι → E} {H : List ι} (hH : Distinct pt H) {d : Nat} (hl : d + 1 ≤ H.length) {a : E → E}
    (hc : Cons pt d H fun j => a (pt j)) {j : ι} (hj : j ∈ H) : a (pt j) = canon pt H d a (pt j) := by
  have := (cons_iff_syn (hH.take (d + 1)) (by rw [List.length_take]; omega) (List.take_subset _ _) _).1 hc j hj
  unfold syn at this; unfold canon; grind

theorem comb_count [FinT E] {pt : ι → E} {H : List ι} (hH : Distinct pt H) {d : Nat} (hl : d + 1 ≤ H.length)
    (blind : E → E) (n : Nat) (a : Nat → E → E) (hb : ∃ k, k < n ∧ ¬ Cons pt d H fun j => a k (pt j)) :
    cnt (fun γ => Cons pt d H fun j => comb blind n a γ (pt j)) ≤ n := by
  have hl0 : (H.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
  obtain ⟨k, hk, hc⟩ := hb
  rw [cons_iff_syn (hH.take (d + 1)) hl0 (List.take_subset _ _)] at hc
  obtain ⟨j, hj, hs⟩ : ∃ j, j ∈ H ∧ syn pt (H.take (d + 1)) (fun j => a k (pt j)) j ≠ 0 :=
    Classical.byContradiction fun hn => hc fun j hj => Classical.byContradiction fun h => hn ⟨j, hj, h⟩
  refine Nat.le_trans (cnt_mono fun γ hγ => ?_) (cnt_comb_le n (syn pt (H.take (d + 1)) (fun j => blind (pt j)) j)
    (fun k => syn pt (H.take (d + 1)) (fun j => a k (pt j)) j) ⟨k, hk, hs⟩)
  have := (cons_iff_syn (hH.take (d + 1)) hl0 (List.take_subset _ _) _).1 hγ j hj
  simp only [syn, comb] at this ⊢
  rw [interp_add, interp_lsum] at this
  rw [lsum_congr (g := fun k => γ ^ (k + 1) * a k (pt j)
      - interp pt (H.take (d + 1)) (fun i => γ ^ (k + 1) * a k (pt i)) (pt j)) fun k _ => by rw [interp_smul]; grind, lsum_sub]
  grind

theorem cons_sub {pt : ι → E} {d : Nat} {H : List ι} {u v : ι → E} (hu : Cons pt d H u) (hv : Cons pt d H v) :
    Cons pt d H fun j => u j - v j := by
  obtain ⟨_, h1⟩ := hu.fit
  obtain ⟨_, h2⟩ := hv.fit
  exact (h1.sub h2).cons

theorem comb_shift {pt : ι → E} {d : Nat} {H : List ι} (blind : E → E) (n : Nat) {a a' : Nat → E → E} (γ : E)
    (h : ∀ k, k < n → Cons pt d H fun j => a' k (pt j) - a k (pt j))
    (hc : Cons pt d H fun j => comb blind n a' γ (pt j)) : Cons pt d H fun j => comb blind n a γ (pt j) := by
  classical
  have h1 : ∀ k, ∃ v, k < n → Fit pt d H (fun j => γ ^ (k + 1) * (a' k (pt j) - a k (pt j))) v := fun k => by
    by_cases hk : k < n
    · obtain ⟨v, hv⟩ := (h k hk).fit; exact ⟨_, fun _ => hv.smul _⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have h2 := Fit.lsum (l := List.range n) (v := fun k => Classical.choose (h1 k))
    fun k hk => Classical.choose_spec (h1 k) (List.mem_range.1 hk)
  refine (cons_sub hc h2.cons).congr fun j _ => ?_
  unfold comb
  rw [lsum_congr (f := fun k => γ ^ (k + 1) * (a' k (pt j) - a k (pt j)))
    (g := fun k => γ ^ (k + 1) * a' k (pt j) - γ ^ (k + 1) * a k (pt j)) fun k _ => by grind, lsum_sub]
  grind

namespace Prog
variable {P : Prog E} {Φ : Fold E}

abbrev Coins (E : Type) := ((E × E) × E) × E

structure Accept (P : Prog E) (Φ : Fold E) (pt : ι → E) (H HW : List ι) (fb f : Nat) (a b bc : Nat → E → E)
    (blS blW : E → E) (s1 s2 : Nat → E) (c : Coins E) : Prop where
  ne : c.1.1.1 ≠ 0
  cS : Cons pt fb H fun j => comb blS P.nS a c.1.1.2 (pt j)
  cW : Cons pt f HW fun j => comb blW P.nW bc c.1.1.2 (pt j)
  eq : ∃ gx gy gx' gy' gz : E → E, IsPoly (fb + 1) gx ∧ IsPoly (fb + 1) gy ∧ IsPoly (f + 1) gx' ∧ IsPoly (f + 1) gy' ∧
    IsPoly (f + 1) gz ∧
    (∀ j ∈ H, gx (pt j) = P.lx Φ a b c.1.1.1 c.1.1.2 c.1.2 c.2 (pt j) ∧ gy (pt j) = P.ly Φ a b c.1.1.1 c.1.1.2 c.1.2 c.2 (pt j)) ∧
    (∀ j ∈ HW, gx' (pt j) = P.lx' Φ a b c.1.1.2 c.1.2 c.2 (pt j) ∧ gy' (pt j) = P.ly' Φ a b c.1.1.2 c.1.2 c.2 (pt j) ∧
      gz (pt j) = P.lz Φ a b c.1.1.1 c.1.1.2 c.1.2 c.2 s1 s2 (pt j)) ∧
    lsum (List.range P.κ) (fun g => c.1.1.1 ^ (g + 1) * (gx (P.sl g) * gy (P.sl g))) + gx' 0 * gy' 0 = gz 0

def False' (P : Prog E) (pt : ι → E) (H HW : List ι) (fb f : Nat) (a b : Nat → E → E) : Prop :=
  (∃ k, k < P.nS ∧ ¬ Cons pt fb H fun j => a k (pt j)) ∨ (∃ k, k < P.nW ∧ ¬ Cons pt f HW fun j => b k (pt j)) ∨
  (∃ k, k < P.n1 ∧ ∃ g, g < P.κ ∧ (P.log (fun n => canon pt H fb (a n)) fun n => canon pt HW f (b n)).err k g ≠ 0) ∨
  ∃ t, t < P.n2 ∧ (P.log (fun n => canon pt H fb (a n)) fun n => canon pt HW f (b n)).err' t ≠ 0

theorem accept_eq (h : P.Ok Φ) {pt : ι → E} {H HW : List ι} (hH : Distinct pt H) (hW : Distinct pt HW) {fb f : Nat}
    (lH : fb + 1 ≤ H.length) (lW : f + 1 ≤ HW.length) (hk : P.κ ≤ fb + 1) {a b bc A B : Nat → E → E}
    (pA : ∀ k, k < P.nS → IsPoly (fb + 1) (A k)) (pB : ∀ k, k < P.nW → IsPoly (f + 1) (B k))
    (eA : ∀ j ∈ H, ∀ k, k < P.nS → a k (pt j) = A k (pt j)) (eB : ∀ j ∈ HW, ∀ k, k < P.nW → b k (pt j) = B k (pt j))
    {blS blW : E → E} {s1 s2 : Nat → E} {c : Coins E} (acc : Accept P Φ pt H HW fb f a b bc blS blW s1 s2 c) :
    P.lz Φ A B c.1.1.1 c.1.1.2 c.1.2 c.2 s1 s2 0 = Φ.H2 (P.κ + 1) (P.wt c.1.1.1) (P.fam0 P.x0 P.x0' A B)
      (P.fam0 P.y0 P.y0' A B) (P.famX A B c.1.1.1 c.1.1.2) (P.famY A B c.1.1.1 c.1.1.2) c.1.2 c.2 := by
  obtain ⟨gx, gy, gx', gy', gz, p1, p2, p3, p4, p5, e1, e2, e⟩ := acc.eq
  have f1 := fun t => ent_isPoly (first_isPoly h hk B pA c.1.1.2 c.1.1.1) t
  have f2 := fun t => ent_isPoly (second_isPoly h A pB c.1.1.2) t
  have q1 := p1.eq_of_pts (Fold.lst_isPoly (Φ := Φ) (Aff.isPoly h.r0.1 pA) (fun t => (f1 t).1) c.1.2 c.2) hH lH
    fun j hj => (e1 j hj).1.trans (lxy_congr h b B (eA j hj) _ _ _ _).1
  have q2 := p2.eq_of_pts (Fold.lst_isPoly (Φ := Φ) (Aff.isPoly h.r0.2 pA) (fun t => (f1 t).2) c.1.2 c.2) hH lH
    fun j hj => (e1 j hj).2.trans (lxy_congr h b B (eA j hj) _ _ _ _).2
  have q3 := p3.eq_of_pts (Fold.lst_isPoly (Φ := Φ) (Aff.isPoly h.r0'.1 pB) (fun t => (f2 t).1) c.1.2 c.2) hW lW
    fun j hj => (e2 j hj).1.trans (lw_congr h a A (eB j hj) c.1.1.1 _ _ _ s1 s2).1
  have q4 := p4.eq_of_pts (Fold.lst_isPoly (Φ := Φ) (Aff.isPoly h.r0'.2 pB) (fun t => (f2 t).2) c.1.2 c.2) hW lW
    fun j hj => (e2 j hj).2.1.trans (lw_congr h a A (eB j hj) c.1.1.1 _ _ _ s1 s2).2.1
  have pz : IsPoly (f + 1) (P.lz Φ A B c.1.1.1 c.1.1.2 c.1.2 c.2 s1 s2) :=
    Fold.z2_fam (Fold.z1_fam (target_isPoly h A pB _ _)
      (fun t => (Aff.isPoly (h.ru t).2.1 pB).add (IsPoly.const f _)) _)
      (fun t => (Aff.isPoly (h.ru t).2.2 pB).add (IsPoly.const f _)) _
  have q5 := p5.eq_of_pts pz hW lW fun j hj => (e2 j hj).2.2.trans (lw_congr h a A (eB j hj) c.1.1.1 _ _ _ s1 s2).2.2
  rw [H2_eq, ← q5, ← e, q3, q4]
  congr 1
  exact lsum_congr fun g _ => by rw [q1, q2]; rfl

theorem check_sound [FinT E] (h : P.Ok Φ) {pt : ι → E} {H HW : List ι} (hH : Distinct pt H) (hW : Distinct pt HW)
    {fb f : Nat} (lH : fb + 1 ≤ H.length) (lW : f + 1 ≤ HW.length) (hk : P.κ ≤ fb + 1) (a b : Nat → E → E)
    (bc : Coins E → Nat → E → E) (hbc : ∀ c k, k < P.nW → Cons pt f HW fun j => bc c k (pt j) - b k (pt j))
    (blS blW : E → E) (s1 : E × E → Nat → E) (s2 : (E × E) × E → Nat → E) (hf : P.False' pt H HW fb f a b) {N : Nat}
    (n1 : P.nS ≤ N) (n2 : P.nW ≤ N) (n3 : P.κ + (P.n1 + P.n2) + (2 * Φ.M1 - 2) + 2 * Φ.M2 ≤ N) :
    PrLe (fun c : Coins E => Accept P Φ pt H HW fb f a b (bc c) blS blW (s1 c.1.1) (s2 c.1) c) N (card E) := by
  have lift : ∀ (q : E → Prop) (d : Nat), cnt q ≤ d → PrLe (fun c : Coins E => q c.1.1.2) d (card E) := fun q d hq =>
    prLe_fst (p := fun x : (E × E) × E => q x.1.2) (prLe_fst (p := fun x : E × E => q x.2) (cnt_prod_le _ d fun _ => hq))
  by_cases c1 : ∃ k, k < P.nS ∧ ¬ Cons pt fb H fun j => a k (pt j)
  · exact PrLe.le ((lift _ _ (comb_count hH lH blS P.nS a c1)).mono fun c acc => acc.cS) n1
  by_cases c2 : ∃ k, k < P.nW ∧ ¬ Cons pt f HW fun j => b k (pt j)
  · exact PrLe.le ((lift _ _ (comb_count hW lW blW P.nW b c2)).mono
      fun c acc => comb_shift blW P.nW _ (hbc c) acc.cW) n2
  have cA : ∀ k, k < P.nS → Cons pt fb H fun j => a k (pt j) := fun k hk => Classical.byContradiction fun hn => c1 ⟨k, hk, hn⟩
  have cB : ∀ k, k < P.nW → Cons pt f HW fun j => b k (pt j) := fun k hk => Classical.byContradiction fun hn => c2 ⟨k, hk, hn⟩
  let A := fun n => canon pt H fb (a n)
  let B := fun n => canon pt HW f (b n)
  have he := Log.err_count (P.log A B) (by
    rcases hf with hf | hf | hf | hf
    · exact absurd hf c1
    · exact absurd hf c2
    · exact Or.inl hf
    · exact Or.inr hf)
  refine PrLe.le ?_ n3
  refine seq_bound (fun x : (E × E) × E => x.1.1 ≠ 0 ∧ Φ.z1 x.1.2 ((P.log A B).target x.1.2 x.1.1 0)
      (fun j => (P.h1 j).fn B 0 + s1 x.1 j) x.2 = Φ.H1 (P.κ + 1) (P.wt x.1.1) (P.famX A B x.1.1 x.1.2) (P.famY A B x.1.1 x.1.2) x.2)
    (seq_bound _ he fun x hx => prLe_of_cnt ?_) fun x hx => prLe_of_cnt ?_
  · by_cases h0 : x.1 = 0
    · rw [cnt_eq_zero fun y hy => hy.1 h0]; omega
    · refine Nat.le_trans (cnt_mono fun y hy => hy.2) (Fold.z1_count h.fold (P.κ + 1) (P.wt x.1) (P.famX A B x.1 x.2)
        (P.famY A B x.1 x.2) (γ := x.2) (z := (P.log A B).target x.2 x.1 0) (fun e => hx ?_) fun j => (P.h1 j).fn B 0 + s1 x j)
      have := Log.weighed (h.log A B) x.2 h0
      rw [claim_eq h] at e
      have e2 : (P.log A B).κ = P.κ := rfl
      have e3 : (P.log A B).sl = P.sl := rfl
      rw [e2, e3, ← e] at this
      rw [e2, ← this]; grind
  · by_cases h0 : x.1.1 = 0
    · rw [cnt_eq_zero fun y acc => acc.ne h0]; omega
    · exact Nat.le_trans (cnt_mono fun y acc => accept_eq h hH hW lH lW hk (fun k _ => canon_isPoly hH fb _)
        (fun k _ => canon_isPoly hW f _) (fun j hj k hk => canon_eq hH lH (cA k hk) hj)
        (fun j hj k hk => canon_eq hW lW (cB k hk) hj) acc) (Fold.z2_count h.fold (P.κ + 1) (P.wt x.1.1) (P.fam0 P.x0 P.x0' A B)
          (P.fam0 P.y0 P.y0' A B) _ _ x.2 (fun e => hx ⟨h0, e⟩) fun j => (P.h2 j).fn B 0 + s2 x j)

/-- L^ς_i = sum_h ς^(h+1) L_(i,h), with L_(i,h) the Lagrange weight of i in S at slot h (specs/moulin-packed.md, section 5). -/
def Lsig (P : Prog E) (pt : ι → E) (S : List ι) (ς : E) (i : ι) : E :=
  lsum (List.range P.κ) fun g => ς ^ (g + 1) * lag pt S i (P.sl g)

theorem sum_Lsig {pt : ι → E} {S : List ι} (hS : Distinct pt S) (ς : E) {n : Nat} {Q : E → E} (hQ : IsPoly n Q)
    (hn : n ≤ S.length) :
    lsum S (fun i => P.Lsig pt S ς i * Q (pt i)) = lsum (List.range P.κ) fun g => ς ^ (g + 1) * Q (P.sl g) := by
  rw [lsum_congr (g := fun i => lsum (List.range P.κ) fun g => ς ^ (g + 1) * (lag pt S i (P.sl g) * Q (pt i))) fun i _ => by
    unfold Lsig; rw [← lsum_mul_right]; exact lsum_congr fun g _ => by grind, lsum_comm]
  exact lsum_congr fun g _ => by rw [lsum_mul_left, ← interp_poly hS hQ hn (P.sl g)]; rfl

/-- The inner products that a party at the point p forms at a point x of the first and of the second fold. -/
def in1 (Φ : Fold E) (v : Pairs E) (x p : E) : E :=
  lsum (List.range Φ.M2) fun e => Φ.f1 (ent1 v p) x e * Φ.f1 (ent2 v p) x e
def in2 (Φ : Fold E) (a0 b0 : E → E) (v : Pairs E) (γ1 x p : E) : E :=
  Φ.lst a0 (ent1 v) γ1 x p * Φ.lst b0 (ent2 v) γ1 x p

def foldSum (P : Prog E) (pt : ι → E) (S D : List ι) (ς : E) (Q1 Q2 hh : E → E) (pad : ι → E) : E :=
  lsum S fun i => P.Lsig pt S ς i * Q1 (pt i) + (if i ∈ D then lag pt D i 0 * (Q2 (pt i) - hh (pt i)) else 0) + pad i

theorem foldSum_eq {pt : ι → E} {S D : List ι} (hS : Distinct pt S) (hD : D.Nodup) (hDS : D ⊆ S) (ς : E) {n n' : Nat}
    {Q1 Q2 hh : E → E} (h1 : IsPoly n Q1) (hn : n ≤ S.length) (h2 : IsPoly n' Q2) (h3 : IsPoly n' hh) (hn' : n' ≤ D.length)
    {pad : ι → E} (hp : lsum S pad = 0) :
    hh 0 + P.foldSum pt S D ς Q1 Q2 hh pad = lsum (List.range P.κ) (fun g => ς ^ (g + 1) * Q1 (P.sl g)) + Q2 0 := by
  unfold foldSum
  rw [lsum_add, lsum_add, hp, sum_Lsig hS ς h1 hn, lsum_subset hS.nodup hD hDS fun i _ hi => if_neg hi,
    lsum_congr (l := D) (g := fun i => lag pt D i 0 * (Q2 (pt i) - hh (pt i))) fun i hi => if_pos hi]
  have := interp_poly (hS.subset hD hDS) (h2.sub h3) hn' 0
  unfold interp at this
  rw [this]; grind

theorem in1_isPoly {v : Pairs E} {d : Nat} (h : ∀ p ∈ v, IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2) (x : E) :
    IsPoly (d + d + 1) (in1 Φ v x) :=
  IsPoly.lsum fun e _ => (Fold.f1_fam (fun t => (ent_isPoly h t).1) x e).mul (Fold.f1_fam (fun t => (ent_isPoly h t).2) x e)

theorem in2_isPoly {v : Pairs E} {d : Nat} (h : ∀ p ∈ v, IsPoly (d + 1) p.1 ∧ IsPoly (d + 1) p.2) {a0 b0 : E → E}
    (ha : IsPoly (d + 1) a0) (hb : IsPoly (d + 1) b0) (γ1 x : E) : IsPoly (d + d + 1) (in2 Φ a0 b0 v γ1 x) :=
  (Fold.lst_isPoly ha (fun t => (ent_isPoly h t).1) γ1 x).mul (Fold.lst_isPoly hb (fun t => (ent_isPoly h t).2) γ1 x)

theorem lz_true (h : P.Ok Φ) (a b : Nat → E → E) {ς : E} (hς : ς ≠ 0) (γ γ1 γ2 : E)
    (t1 : ∀ k, k < P.n1 → ∀ g, g < P.κ → (P.log a b).err k g = 0) (t2 : ∀ t, t < P.n2 → (P.log a b).err' t = 0)
    {s1 s2 : Nat → E}
    (e1 : ∀ j, 1 ≤ j → j < 2 * Φ.M1 - 1 → (P.h1 j).fn b 0 + s1 j
      = lsum (List.range P.κ) (fun g => ς ^ (g + 1) * in1 Φ ((P.log a b).first γ ς) (Φ.e1 j) (P.sl g))
        + in1 Φ ((P.log a b).second γ) (Φ.e1 j) 0)
    (e2 : ∀ j, j ≠ 1 → j < 2 * Φ.M2 + 1 → (P.h2 j).fn b 0 + s2 j
      = lsum (List.range P.κ) (fun g => ς ^ (g + 1) *
          in2 Φ (P.x0.fn a) (P.y0.fn a) ((P.log a b).first γ ς) γ1 (Φ.e2 j) (P.sl g))
        + in2 Φ (P.x0'.fn b) (P.y0'.fn b) ((P.log a b).second γ) γ1 (Φ.e2 j) 0) :
    lsum (List.range P.κ) (fun g => ς ^ (g + 1) * (P.lx Φ a b ς γ γ1 γ2 (P.sl g) * P.ly Φ a b ς γ γ1 γ2 (P.sl g)))
      + P.lx' Φ a b γ γ1 γ2 0 * P.ly' Φ a b γ γ1 γ2 0 = P.lz Φ a b ς γ γ1 γ2 s1 s2 0 := by
  have w := Log.weighed (h.log a b) γ hς
  rw [lsum_eq_zero (l := List.range (P.log a b).n1) fun k hk => by
      rw [lsum_eq_zero fun g hg => by rw [t1 k (List.mem_range.1 hk) g (List.mem_range.1 hg)]; grind]; grind,
    lsum_eq_zero (l := List.range (P.log a b).n2) fun t ht => by rw [t2 t (List.mem_range.1 ht)]; grind] at w
  have c := claim_eq h a b ς γ
  have tz : (P.log a b).target γ ς 0 = Φ.claim γ (P.κ + 1) (P.wt ς) (P.famX a b ς γ) (P.famY a b ς γ) := by
    have e2 : (P.log a b).κ = P.κ := rfl
    have e3 : (P.log a b).sl = P.sl := rfl
    rw [e2, e3] at w
    grind
  unfold lz
  rw [tz, Fold.z1_true h.fold _ _ _ _ _ fun j hj hj' => ?_,
    Fold.z2_true h.fold _ _ (P.fam0 P.x0 P.x0' a b) (P.fam0 P.y0 P.y0' a b) _ _ _ _ fun j hj hj' => ?_, H2_eq]
  · rw [e2 j hj hj', H2_eq]; rfl
  · rw [e1 j hj hj']
    refine (lsum_fam _ _ _ _ (fun s hs => ?_) ?_).symm
    · simp only [wt, famX, famY, if_pos hs]; rfl
    · simp only [wt, famX, famY, Nat.lt_irrefl, if_false, in1]; grind

end Prog
end MM.Packed
