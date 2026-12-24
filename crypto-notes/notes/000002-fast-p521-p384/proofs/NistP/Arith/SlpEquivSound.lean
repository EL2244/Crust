import NistP.Arith.SlpEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Hom.Defs
/-! # Soundness of `slpEquiv` -/
namespace NistP

section Hom
variable {A : Type u} {B : Type v} [Add A] [Sub A] [Neg A] [Mul A] [IntCast A]
  [Add B] [Sub B] [Neg B] [Mul B] [IntCast B]

/-- A map that respects the operations of straight-line programs. -/
structure SlpHom (φ : A → B) : Prop where
  add : ∀ a b, φ (a + b) = φ a + φ b
  sub : ∀ a b, φ (a - b) = φ a - φ b
  neg : ∀ a, φ (-a) = -φ a
  mul : ∀ a b, φ (a * b) = φ a * φ b
  int : ∀ c : Int, φ (c : A) = (c : B)

theorem SlpHom.getD {φ : A → B} (h : SlpHom φ) (env : List A) (i : Nat) :
    φ (env.getD i ((0 : Int) : A)) = (env.map φ).getD i ((0 : Int) : B) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? <;> simp [h.int]

theorem SlpHom.expr {φ : A → B} (h : SlpHom φ) (env : List A) (e : Expr) :
    φ (e.eval env) = e.eval (env.map φ) := by
  induction e with
  | var i => exact h.getD env i
  | const c => exact h.int c
  | add a b ia ib => simp only [Expr.eval, h.add, ia, ib]
  | sub a b ia ib => simp only [Expr.eval, h.sub, ia, ib]
  | neg a ia => simp only [Expr.eval, h.neg, ia]
  | smul c a ia => simp only [Expr.eval, h.mul, h.int, ia]
  | mul a b ia ib => simp only [Expr.eval, h.mul, ia, ib]
  | sq a ia => simp only [Expr.eval, h.mul, ia]

theorem SlpHom.runLines {φ : A → B} (h : SlpHom φ) (es : List Expr) (env : List A) :
    (Slp.runLines env es).map φ = Slp.runLines (env.map φ) es := by
  induction es generalizing env with
  | nil => rfl
  | cons e es ih => simp only [Slp.runLines, ih, List.map_append, List.map_cons, List.map_nil, h.expr]

theorem SlpHom.slp {φ : A → B} (h : SlpHom φ) (s : Slp) (x : List A) :
    (s.eval x).map φ = s.eval (x.map φ) := by
  simp only [Slp.eval, List.map_map, ← h.runLines]
  exact List.map_congr_left fun i _ => h.getD _ i

theorem SlpHom.exprs {φ : A → B} (h : SlpHom φ) (env : List A) (a : List Expr) :
    (a.map (·.eval env)).map φ = a.map (·.eval (env.map φ)) := by
  simp only [List.map_map]; exact List.map_congr_left fun e _ => h.expr env e
end Hom

theorem SlpHom.ofRingHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) : SlpHom φ :=
  ⟨φ.map_add, φ.map_sub, φ.map_neg, φ.map_mul, fun c => map_intCast φ c⟩

variable {R : Type*} [CommRing R]

namespace FPoly

def monVal (ρ : Nat → R) : Mon → R
  | [] => 1
  | x :: a => ρ x * monVal ρ a

def val (ρ : Nat → R) : Terms → R
  | [] => 0
  | (a, c) :: p => (c : R) * monVal ρ a + val ρ p

variable (ρ : Nat → R) {m : Nat}

theorem monVal_ins (x : Nat) (a : Mon) : monVal ρ (monIns x a) = ρ x * monVal ρ a := by
  induction a with
  | nil => rfl
  | cons y r ih =>
    unfold monIns; cases Nat.ble x y <;> simp only [cond, monVal, ih]; ring

theorem monVal_mul (a b : Mon) : monVal ρ (monMul a b) = monVal ρ a * monVal ρ b := by
  induction a with
  | nil => simp [monMul, monVal]
  | cons x a ih => simp only [monMul, monVal_ins, monVal, ih]; ring

theorem monCmp_one (a b : Mon) (acc : Nat) (h : monCmp a b acc = 1) : acc = 1 ∧ a = b := by
  induction a generalizing b acc with
  | nil => cases b <;> simp_all [monCmp]
  | cons x a ih =>
    cases b with
    | nil => simp [monCmp] at h
    | cons y b =>
      obtain ⟨h1, h2⟩ := ih _ _ h
      cases e : Nat.beq acc 1
      · simp only [e, cond] at h1; subst h1; simp at e
      · simp only [e, cond] at h1
        cases e2 : Nat.beq x y
        · simp only [e2] at h1; cases e3 : Nat.blt x y <;> simp [e3] at h1
        · exact ⟨Nat.eq_of_beq_eq_true e, by rw [Nat.eq_of_beq_eq_true e2, h2]⟩

theorem val_append (p q : Terms) : val ρ (p ++ q) = val ρ p + val ρ q := by
  induction p with
  | nil => simp [val]
  | cons t p ih => obtain ⟨a, c⟩ := t; simp only [List.cons_append, val, ih]; ring

theorem cast_mod (hm : (m : R) = 0) (c : Nat) : ((c % m : Nat) : R) = c := by
  have := Nat.mod_add_div c m
  calc ((c % m : Nat) : R) = (c % m : Nat) + (m : R) * (c / m : Nat) := by rw [hm]; ring
    _ = ((c % m + m * (c / m) : Nat) : R) := by push_cast; ring
    _ = c := by rw [this]

theorem val_add (hm : (m : R) = 0) (p q : Terms) : val ρ (add m p q) = val ρ p + val ρ q := by
  induction p generalizing q with
  | nil => simp [add, val]
  | cons s p ih =>
    obtain ⟨a, c⟩ := s
    rw [add]
    induction q with
    | nil => simp [addHead, val]
    | cons t q ihq =>
      obtain ⟨b, d⟩ := t
      simp only [addHead]
      split
      · simp only [val, ih]; ring
      · rename_i h
        obtain ⟨-, rfl⟩ := monCmp_one _ _ _ h
        have hc := cast_mod hm (c + d)
        cases e : Nat.beq ((c + d) % m) 0
        · simp only [cond, val, ih, hc]; push_cast; ring
        · rw [Nat.eq_of_beq_eq_true e] at hc
          simp only [cond, val, ih]; push_cast at hc
          linear_combination (monVal ρ a) * hc
      · simp only [val, ihq]; ring

theorem val_mulTerm (hm : (m : R) = 0) (a : Mon) (c : Nat) (q : Terms) :
    val ρ (mulTerm m a c q) = c * monVal ρ a * val ρ q := by
  induction q with
  | nil => simp [mulTerm, val]
  | cons t q ih =>
    obtain ⟨b, d⟩ := t
    have hc := cast_mod hm (c * d)
    unfold mulTerm
    cases e : Nat.beq (c * d % m) 0
    · simp only [cond, val, ih, hc, monVal_mul]; push_cast; ring
    · rw [Nat.eq_of_beq_eq_true e] at hc
      simp only [cond, val, ih]; push_cast at hc
      linear_combination (monVal ρ a * monVal ρ b) * hc

theorem val_mul (hm : (m : R) = 0) (p q : Terms) : val ρ (mul m p q) = val ρ p * val ρ q := by
  induction p with
  | nil => simp [mul, val]
  | cons t p ih => obtain ⟨a, c⟩ := t; simp only [mul, val_add ρ hm, val_mulTerm ρ hm, ih, val]; ring

theorem val_neg (hm : (m : R) = 0) (h0 : 0 < m) (p : Terms) : val ρ (neg m p) = -val ρ p := by
  have : ((m - 1 : Nat) : R) = -1 := by
    rw [Nat.cast_sub h0, hm]; simp
  simp [neg, val_mulTerm ρ hm, this, monVal]

theorem val_const (hm : (m : R) = 0) (h0 : 0 < m) (c : Int) : val ρ (const m c) = c := by
  have h1 : 0 ≤ c % m := Int.emod_nonneg _ (by omega)
  have h2 : (((c % m).toNat : Int) : R) = c := by
    rw [Int.toNat_of_nonneg h1, Int.emod_def]; push_cast; rw [hm]; ring
  simp only [const, val_mulTerm ρ hm, val, monVal]
  rw [Int.cast_natCast] at h2; rw [h2]; simp

theorem hom (hm : (m : R) = 0) (h0 : 0 < m) : SlpHom (fun p : FPoly m => val ρ p.t) where
  add a b := val_add ρ hm a.t b.t
  sub a b := by
    show val ρ (add m a.t (neg m b.t)) = _
    rw [val_add ρ hm, val_neg ρ hm h0, sub_eq_add_neg]
  neg a := val_neg ρ hm h0 a.t
  mul a b := val_mul ρ hm a.t b.t
  int c := val_const ρ hm h0 c

theorem val_var (i : Nat) : val ρ (var i : FPoly m).t = ρ i := by simp [var, val, monVal]

theorem map_vars (k n : Nat) : (vars m k n).map (fun p => val ρ p.t) = (List.range' k n).map ρ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [vars, List.range', val_var, ih]

/-- Every definition has the value of its variable. -/
def DefsOk (defs : List (FPoly m)) : Prop := ∀ v, val ρ (defs.getD v (var v)).t = ρ v

theorem val_substMon (hm : (m : R) = 0) {defs : List (FPoly m)} (hd : DefsOk ρ defs) (lo hi c : Nat) (a : Mon) :
    val ρ (substMon defs lo hi c a) = c * monVal ρ a := by
  induction a with
  | nil => simp [substMon, val]
  | cons v a ih =>
    unfold substMon
    cases (Nat.ble lo v && Nat.blt v hi)
    · simp only [cond, val_mulTerm ρ hm, ih, monVal]; push_cast; ring
    · simp only [cond, val_mul ρ hm, ih, monVal, hd v]; ring

theorem val_subst (hm : (m : R) = 0) {defs : List (FPoly m)} (hd : DefsOk ρ defs) (lo hi : Nat) (p : Terms) :
    val ρ (subst defs lo hi p) = val ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih => obtain ⟨a, c⟩ := t; simp only [subst, val_add ρ hm, val_substMon ρ hm hd, ih, val]

theorem val_substs (hm : (m : R) = 0) {defs : List (FPoly m)} (hd : DefsOk ρ defs) (ex : List (Nat × Nat))
    (p : Terms) : val ρ (substs defs ex p) = val ρ p := by
  induction ex generalizing p with
  | nil => rfl
  | cons t ex ih => obtain ⟨lo, hi⟩ := t; simp only [substs, ih, val_subst ρ hm hd]

theorem val_congr {ρ ρ' : Nat → R} {k : Nat} (h : ∀ i < k, ρ i = ρ' i) {p : Terms} (hp : below k p = true) :
    val ρ p = val ρ' p := by
  have hm : ∀ a : Mon, monBelow k a = true → monVal ρ a = monVal ρ' a := by
    intro a ha
    induction a with
    | nil => rfl
    | cons x a ih =>
      simp only [monBelow, Bool.and_eq_true, Nat.blt_eq] at ha
      simp only [monVal, h x ha.1, ih ha.2]
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a, c⟩ := t
    simp only [below, Bool.and_eq_true] at hp
    simp only [val, hm a hp.1, ih hp.2]

/-- Triangular definitions have a solution with given values of the first indeterminates. -/
theorem exists_val (ds : List (FPoly m)) (k : Nat) (h : triangular k ds = true) (ρ₀ : Nat → R) :
    ∃ ρ : Nat → R, (∀ i < k, ρ i = ρ₀ i) ∧ ∀ j (hj : j < ds.length), val ρ ds[j].t = ρ (k + j) := by
  induction ds generalizing k ρ₀ with
  | nil => exact ⟨ρ₀, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons d r ih =>
    simp only [triangular, Bool.and_eq_true] at h
    obtain ⟨ρ, h1, h2⟩ := ih (k + 1) h.2 (fun i => if i = k then val ρ₀ d.t else ρ₀ i)
    have h3 : ∀ i < k, ρ i = ρ₀ i := fun i hi => by
      rw [h1 i (by omega)]; simp [Nat.ne_of_lt hi]
    refine ⟨ρ, h3, fun j hj => ?_⟩
    cases j with
    | zero => simp only [List.getElem_cons_zero, Nat.add_zero]; rw [h1 k (by omega), val_congr h3 h.1]; simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [h2 j (by simpa using hj)]; congr 1; omega

theorem length_vars (k n : Nat) : (vars m k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [vars, ih]

theorem getElem_vars (k n i : Nat) (h : i < (vars m k n).length) : (vars m k n)[i] = var (k + i) := by
  induction n generalizing k i with
  | zero => simp [vars] at h
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [vars, List.getElem_cons_succ]; rw [ih]; congr 1; omega

end FPoly
open FPoly
variable {m : Nat} (ρ : Nat → R)

theorem sameAfter_sound (hm : (m : R) = 0) (h0 : 0 < m) {defs : List (FPoly m)} (hd : DefsOk ρ defs) {ex p q}
    (h : sameAfter defs ex p q = true) : val ρ p.t = val ρ q.t := by
  have h1 := val_substs ρ hm hd ex (p - q).t
  rw [List.isEmpty_iff.1 h, (hom ρ hm h0).sub] at h1
  exact sub_eq_zero.1 h1.symm

theorem equivLines_sound (hm : (m : R) = 0) (h0 : 0 < m) {defs : List (FPoly m)} (hd : DefsOk ρ defs)
    (es : List Expr) (env : List (FPoly m)) (hs) {r} (h : equivLines defs env es hs = some r) :
    r.map (fun p => val ρ p.t) = Slp.runLines (env.map (fun p => val ρ p.t)) es := by
  have H := hom ρ hm h0
  induction es generalizing env hs with
  | nil => simp only [equivLines, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    match hs with
    | [] => simp only [equivLines] at h; rw [ih _ _ h]; simp [Slp.runLines, H.expr]
    | none :: hs => simp only [equivLines] at h; rw [ih _ _ h]; simp [Slp.runLines, H.expr]
    | some k :: hs =>
      simp only [equivLines] at h
      cases e1 : sameAfter defs k.expand (e.eval env) ⟨k.form⟩
      · simp [e1] at h
      · simp only [e1, cond] at h
        have e2 := sameAfter_sound ρ hm h0 hd e1
        rw [ih _ _ h]
        simp only [Slp.runLines, List.map_append, List.map_cons, List.map_nil, ← H.expr, e2]

theorem equivOuts_sound (hm : (m : R) = 0) (h0 : 0 < m) {defs vs env : List (FPoly m)} (hd : DefsOk ρ defs)
    (is : List Nat) (es : List Expr) (ex) (h : equivOuts defs vs env is es ex = true) :
    is.map (fun i => (env.map (fun p => val ρ p.t)).getD i ((0 : Int) : R)) =
      es.map (·.eval (vs.map (fun p => val ρ p.t))) := by
  have H := hom ρ hm h0
  induction is generalizing es ex with
  | nil => cases es <;> simp_all [equivOuts]
  | cons i is ih =>
    cases es with
    | nil => simp [equivOuts] at h
    | cons e es =>
      simp only [equivOuts, Bool.and_eq_true] at h
      rw [List.map_cons, List.map_cons, ih _ _ h.2, ← H.getD, ← H.expr, sameAfter_sound ρ hm h0 hd h.1]

theorem cutLines_prefix (es : List Expr) (ds env : List (FPoly m)) (fl) : ds <+: (cutLines ds env es fl).1 := by
  induction es generalizing ds env fl with
  | nil => exact List.prefix_refl _
  | cons e es ih =>
    unfold cutLines
    cases (fl.headD false ^^ linear (e.eval env).t)
    · exact (List.prefix_append _ _).trans (ih _ _ _)
    · exact ih _ _ _

theorem Chain.cut_prefix (as : List (Slp × List Expr)) (ds vs : List (FPoly m)) (fl) :
    ds <+: (Chain.cut ds vs as fl).1 := by
  induction as generalizing ds vs fl with
  | nil => exact List.prefix_refl _
  | cons t as ih => exact (cutLines_prefix _ _ _ _).trans (ih _ _ _)

theorem cutLines_sound (hm : (m : R) = 0) (h0 : 0 < m) {defs : List (FPoly m)} (hd : DefsOk ρ defs)
    (es : List Expr) (ds env : List (FPoly m)) (fl) (hp : (cutLines ds env es fl).1 <+: defs) :
    (cutLines ds env es fl).2.map (fun p => val ρ p.t) = Slp.runLines (env.map (fun p => val ρ p.t)) es := by
  have H := hom ρ hm h0
  induction es generalizing ds env fl with
  | nil => rfl
  | cons e es ih =>
    unfold cutLines at hp ⊢
    generalize (fl.headD false ^^ linear (e.eval env).t) = c at hp ⊢
    cases c
    · simp only [cond] at hp ⊢
      obtain ⟨t, ht⟩ := (cutLines_prefix _ _ _ _).trans hp
      have := hd ds.length
      rw [← ht] at this
      simp only [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.getD_some] at this
      rw [ih _ _ _ hp]
      simp only [Slp.runLines, List.map_append, List.map_cons, List.map_nil, ← H.expr, val_var, this]
    · simp only [cond] at hp ⊢
      rw [ih _ _ _ hp]
      simp only [Slp.runLines, List.map_append, List.map_cons, List.map_nil, ← H.expr]

theorem Chain.cut_sound (hm : (m : R) = 0) (h0 : 0 < m) {defs : List (FPoly m)} (hd : DefsOk ρ defs)
    (as : List (Slp × List Expr)) (ds vs : List (FPoly m)) (fl) (hp : (Chain.cut ds vs as fl).1 <+: defs) :
    (Chain.cut ds vs as fl).2.map (fun p => val ρ p.t) = Chain.run (vs.map (fun p => val ρ p.t)) as := by
  have H := hom ρ hm h0
  induction as generalizing ds vs fl with
  | nil => rfl
  | cons t as ih =>
    obtain ⟨f, a⟩ := t
    simp only [Chain.cut] at hp ⊢
    have h1 := cutLines_sound ρ hm h0 hd f.lines ds (a.map (·.eval vs)) (fl.headD [])
      ((Chain.cut_prefix _ _ _ _).trans hp)
    rw [H.exprs] at h1
    refine (ih _ _ _ hp).trans ?_
    simp only [Chain.run, Slp.eval, ← h1, List.map_append, List.map_map]
    congr 2
    exact List.map_congr_left fun i _ => H.getD _ i

theorem range_map_getD (x : List R) : (List.range' 0 x.length).map (fun i => x.getD i 0) = x := by
  apply List.ext_getElem <;> simp
  intro i h1; simp [h1]

/-- STATUS: if the check `slpEquiv` succeeds, the program and the chain of formulas give the same results in
every commutative ring in which m = 0. -/
theorem slpEquiv_sound {q : Slp} {t : Chain} {h} (hc : slpEquiv m q t h = true) (hm : (m : R) = 0)
    (x : List R) (hx : x.length = q.nIn) : q.eval x = t.eval x := by
  unfold slpEquiv at hc
  generalize hcut : Chain.cut (vars m 0 q.nIn) (vars m 0 q.nIn) t.apps h.keep = r at hc
  obtain ⟨defs, vs⟩ := r
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨h0, htri⟩, hc⟩ := hc
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_val _ _ htri (fun i => x.getD i 0)
  have hin : (vars m 0 q.nIn).map (fun p => val ρ p.t) = x := by
    rw [map_vars, ← range_map_getD x, hx]
    exact List.map_congr_left fun i hi => hρ1 i (by simpa using hi)
  have hpre := Chain.cut_prefix t.apps (vars m 0 q.nIn) (vars m 0 q.nIn) h.keep
  rw [hcut] at hpre
  have hd : DefsOk ρ defs := by
    intro v
    by_cases hv : v < defs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      by_cases hv2 : v < q.nIn
      · rw [← hpre.getElem (by rwa [length_vars]), getElem_vars, val_var, Nat.zero_add]
      · have := hρ2 (v - q.nIn) (by simp; omega)
        simp only [List.getElem_drop] at this
        have e : q.nIn + (v - q.nIn) = v := by omega
        simpa only [e] using this
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv), Option.getD_none, val_var]
  have h3 := Chain.cut_sound ρ hm h0 hd t.apps (vars m 0 q.nIn) (vars m 0 q.nIn) h.keep
    (by rw [hcut]; exact List.prefix_refl _)
  rw [hcut, hin] at h3
  split at hc
  · simp at hc
  · rename_i env he
    have h1 := equivLines_sound ρ hm h0 hd _ _ _ he
    have h2 := equivOuts_sound ρ hm h0 hd _ _ _ hc
    rw [h1, hin, h3] at h2
    exact h2

/-- The applications of a chain as nested equations, followed by a statement about all variables. -/
def Chain.Run (env : List R) : List (Slp × List Expr) → (List R → Prop) → Prop
  | [], k => k env
  | (f, a) :: r, k => ∃ y, f.eval (a.map (·.eval env)) = y ∧ Chain.Run (env ++ y) r k

theorem Chain.run_of_Run (as : List (Slp × List Expr)) (env : List R) (k : List R → Prop)
    (h : Chain.Run env as k) : k (Chain.run env as) := by
  induction as generalizing env with
  | nil => exact h
  | cons t as ih => obtain ⟨_, rfl, h⟩ := h; exact ih _ h

theorem Chain.Run.step {env : List R} {f a r k} {args y : List R} (e : Slp.eval f args = y)
    (h1 : a.map (·.eval env) = args) (h : Chain.Run (env ++ y) r k) : Chain.Run env ((f, a) :: r) k :=
  ⟨y, h1 ▸ e, h⟩

theorem Chain.Run.line {env : List R} {f a r k} {v x : R} (e : v = x)
    (h1 : Slp.eval f (a.map (·.eval env)) = [x]) (h : Chain.Run (env ++ [v]) r k) : Chain.Run env ((f, a) :: r) k :=
  ⟨[v], e ▸ h1, h⟩

open Lean Elab Tactic Meta in
/-- Closes `a = b` by reflexivity; the kernel checks it. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, _) := t.eq? | throwError "not an equation"
  g.assign (← mkExpectedTypeHint (← mkEqRefl l) t)

theorem Chain.eval_of_run {t : Chain} {x res : List R}
    (h : Chain.Run x t.apps fun env => t.outs.map (·.eval env) = res) : t.eval x = res :=
  Chain.run_of_Run _ _ _ h

theorem Slp.chain_eval (s : Slp) (x : List R) (hx : x.length = s.nIn) : s.chain.eval x = s.eval x := by
  have h1 : ((List.range s.nIn).map Expr.var).map (·.eval x) = x := by
    apply List.ext_getElem <;> simp [hx, Expr.eval]
    intro i h; simp [hx, h]
  simp only [Slp.chain, Chain.eval, Chain.run, h1]
  have hl : (s.eval x).length = s.outs.length := by simp [Slp.eval]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp [Expr.eval, ← hx, h2]

end NistP
