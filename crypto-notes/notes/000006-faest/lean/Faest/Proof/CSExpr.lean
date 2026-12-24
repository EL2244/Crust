import Faest.Proof.CtxOK
import Faest.Proof.UPolyGF
/-! Free algebra for the VOLE-ZK operations, and the relation between the three evaluations. -/
namespace Faest
open UPoly Lean.Grind

/-- Maps commuting with all operations but `lift`. -/
structure Alg.Hom {K Z Z' : Type} (A : Alg K Z) (B : Alg K Z') (φ : Z → Z') : Prop where
  add : ∀ a b, φ (A.add a b) = B.add (φ a) (φ b)
  mul : ∀ a b, φ (A.mul a b) = B.mul (φ a) (φ b)
  smul : ∀ c a, φ (A.smul c a) = B.smul c (φ a)
  const : ∀ c, φ (A.const c) = B.const c
  addc : ∀ a c, φ (A.addc a c) = B.addc (φ a) c

inductive Expr (K : Type) where
  | var (i : Nat)
  | const (c : K)
  | add (a b : Expr K)
  | mul (a b : Expr K)
  | smul (c : K) (a : Expr K)
  | addc (a : Expr K) (c : K)

def freeAlg (K : Type) : Alg K (Expr K) :=
  ⟨.add, .mul, .smul, .const, .addc, fun a _ => a⟩

namespace Expr
variable {K Z : Type}

def eval (A : Alg K Z) (env : Nat → Z) : Expr K → Z
  | var i => env i
  | const c => A.const c
  | add a b => A.add (eval A env a) (eval A env b)
  | mul a b => A.mul (eval A env a) (eval A env b)
  | smul c a => A.smul c (eval A env a)
  | addc a c => A.addc (eval A env a) c

theorem eval_hom (A : Alg K Z) (env : Nat → Z) : (freeAlg K).Hom A (eval A env) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def deg : Expr K → Nat
  | var _ => 1
  | const _ => 1
  | add a b => max a.deg b.deg
  | mul a b => a.deg + b.deg
  | smul _ a => a.deg
  | addc a _ => a.deg

variable {n : Nat}

def plain (w : Nat → GF n) : Expr (GF n) → GF n
  | var i => w i
  | const c => c
  | add a b => plain w a + plain w b
  | mul a b => plain w a * plain w b
  | smul c a => c * plain w a
  | addc a c => plain w a + c
end Expr

variable {n : Nat}

/-- Value and formal degree. -/
def plainAlg (n : Nat) : Alg (GF n) (GF n × Nat) where
  add a b := (a.1 + b.1, max a.2 b.2)
  mul a b := (a.1 * b.1, a.2 + b.2)
  smul c a := (c * a.1, a.2)
  const c := (c, 1)
  addc a c := (a.1 + c, a.2)
  lift a f := (a.1, a.2 + f)

theorem Expr.eval_plain (w : Nat → GF n) (e : Expr (GF n)) :
    e.eval (plainAlg n) (fun i => (w i, 1)) = (e.plain w, e.deg) := by
  induction e with
  | var i => rfl
  | const c => rfl
  | add a b iha ihb => simp only [eval, iha, ihb]; rfl
  | mul a b iha ihb => simp only [eval, iha, ihb]; rfl
  | smul c a ih => simp only [eval, ih]; rfl
  | addc a c ih => simp only [eval, ih]; rfl

theorem getD_pad (k : Nat) (p : List (GF n)) (j : Nat) :
    (List.replicate k (0 : GF n) ++ p).getD (k + j) 0 = p.getD j 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, Nat.add_right_comm]; simpa using ih

theorem getD_map_mul (c : GF n) (p : List (GF n)) (j : Nat) :
    (p.map (c * ·)).getD j 0 = c * p.getD j 0 := by
  induction p generalizing j with
  | nil => simp [GF.mul_zero]
  | cons a p ih => cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem top_mulCoeffs (p q : List (GF n)) (d e : Nat) (hp : p.length = d + 1) (hq : q.length = e + 1) :
    (mulCoeffs p q).getD (d + e) 0 = p.getD d 0 * q.getD e 0 := by
  induction p generalizing d with
  | nil => simp at hp
  | cons a p ih => cases p with
    | nil =>
      have : d = 0 := by simpa using hp
      subst this
      simp only [mulCoeffs, Nat.zero_add, getD_map_mul]; rfl
    | cons b p =>
      cases d with
      | zero => simp at hp
      | succ d =>
        rw [mulCoeffs, getD_addCoeffs, show d + 1 + e = (d + e) + 1 by omega]
        · have h1 : (q.map (a * ·)).getD (d + e + 1) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
          rw [h1, List.getD_cons_succ, List.getD_cons_succ, ih d (by simpa using hp), GF.zero_add]
        · simp

/-- Signer, verifier and plain evaluation of one expression. -/
theorem Expr.three (V w : Nat → GF n) (Δ : GF n) (e : Expr (GF n)) :
    let p := e.eval (signerAlg n) fun i => [V i, w i]
    p.length = e.deg + 1 ∧ p.getD e.deg 0 = e.plain w ∧
      e.eval (verifierAlg Δ) (fun i => (V i + w i * Δ, 1)) = (evalLow p Δ, e.deg) := by
  induction e with
  | var i => refine ⟨rfl, rfl, ?_⟩; simp only [eval, deg, evalLow_cons, evalLow_nil]; congr 1; grind
  | const c =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [eval, deg, signerAlg, verifierAlg, evalLow_cons, evalLow_nil]; congr 1; grind
  | add a b iha ihb =>
    obtain ⟨a1, a2, a3⟩ := iha; obtain ⟨b1, b2, b3⟩ := ihb
    simp only [eval, deg, plain, a3, b3]
    generalize eval (signerAlg n) _ a = p at *; generalize eval (signerAlg n) _ b = q at *
    simp only [signerAlg, verifierAlg, a1, b1]
    have e1 : max (a.deg + 1) (b.deg + 1) - (a.deg + 1) = max a.deg b.deg - a.deg := by omega
    have e2 : max (a.deg + 1) (b.deg + 1) - (b.deg + 1) = max a.deg b.deg - b.deg := by omega
    rw [e1, e2]
    refine ⟨by simp [length_addCoeffs, a1, b1]; omega, ?_, ?_⟩
    · rw [getD_addCoeffs, ← a2, ← b2]
      have h1 := getD_pad (max a.deg b.deg - a.deg) p a.deg
      have h2 := getD_pad (max a.deg b.deg - b.deg) q b.deg
      rw [show max a.deg b.deg - a.deg + a.deg = max a.deg b.deg by omega] at h1
      rw [show max a.deg b.deg - b.deg + b.deg = max a.deg b.deg by omega] at h2
      rw [h1, h2]
    · rw [evalLow_addCoeffs, evalLow_replicate_zero_append, evalLow_replicate_zero_append]
  | mul a b iha ihb =>
    obtain ⟨a1, a2, a3⟩ := iha; obtain ⟨b1, b2, b3⟩ := ihb
    simp only [eval, deg, plain, a3, b3]
    generalize eval (signerAlg n) _ a = p at *; generalize eval (signerAlg n) _ b = q at *
    simp only [signerAlg, verifierAlg]
    refine ⟨?_, ?_, ?_⟩
    · have := length_mulCoeffs (p := p) (q := q) (by rintro rfl; simp at a1) (by rintro rfl; simp at b1)
      omega
    · rw [top_mulCoeffs p q _ _ a1 b1, a2, b2]
    · rw [evalLow_mulCoeffs]
  | smul c a ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    simp only [eval, deg, plain, a3]
    generalize eval (signerAlg n) _ a = p at *
    simp only [signerAlg, verifierAlg]
    exact ⟨by simpa using a1, by rw [getD_map_mul, a2], by rw [evalLow_map_mul]⟩
  | addc a c ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    simp only [eval, deg, plain, a3]
    generalize eval (signerAlg n) _ a = p at *
    simp only [signerAlg, verifierAlg, a1, Nat.add_sub_cancel]
    refine ⟨by simp [length_addCoeffs, a1], ?_, ?_⟩
    · rw [getD_addCoeffs, a2]
      have := getD_pad a.deg [c] 0
      rw [Nat.add_zero] at this; rw [this]; rfl
    · rw [evalLow_addCoeffs, evalLow_replicate_zero_append]
      simp only [evalLow_cons, evalLow_nil]; congr 1; grind

def lowSum (p : List (GF n)) (Δ : GF n) : GF n :=
  (List.range 7).foldl (fun acc j => acc + p.getD j 0 * Δ ^ j) 0

theorem evalLow_eight (p : List (GF n)) (h : p.length = 8) (Δ : GF n) :
    evalLow p Δ = lowSum p Δ + p.getD 7 0 * Δ ^ 7 := by
  match p, h with
  | [a0,a1,a2,a3,a4,a5,a6,a7], _ =>
    simp [lowSum, List.range_succ]; grind

theorem evalLow_lift (p : List (GF n)) (h : p.length = 3) (Δ : GF n) :
    evalLow p Δ * Δ ^ 5 = lowSum ((signerAlg n).lift p 5) Δ + p.getD 2 0 * Δ ^ 7 := by
  match p, h with
  | [a0,a1,a2], _ =>
    simp [lowSum, List.range_succ, signerAlg, List.replicate]; grind

/-- The environment of a vector. -/
def envOf {K Z : Type} (A : Alg K Z) (c : K) {m : Nat} (w : Vector Z m) (i : Nat) : Z :=
  w.toList.getD i (A.const c)

/-- The constraint program is a fixed list of expressions of degree 2 (lifted) and 7. -/
def Ctx.CSShaped (C : Ctx) (L2 L7 : PK C.P → List (Expr C.K)) : Prop :=
  ∀ pk, (∀ e ∈ L2 pk, e.deg = 2) ∧ (∀ e ∈ L7 pk, e.deg = 7) ∧
    ∀ (Z : Type) (A : Alg C.K Z) (w : Vector Z C.P.ell),
      C.cons A pk w = (L2 pk).map (fun e => A.lift (e.eval A (envOf A 0 w)) 5) ++
        (L7 pk).map (Expr.eval A (envOf A 0 w))

def Ctx.topOf (C : Ctx) (L2 L7 : PK C.P → List (Expr C.K)) (pk : PK C.P)
    (_V w : Vector C.K C.P.ell) : List C.K :=
  (L2 pk ++ L7 pk).map (Expr.plain fun i => w.toList.getD i 0)

theorem envOf_ofFn {K Z : Type} (A : Alg K Z) (c : K) {m : Nat} (f : Fin m → Z) (g : Nat → Z)
    (h1 : ∀ i (h : i < m), f ⟨i, h⟩ = g i) (h2 : ∀ i, m ≤ i → A.const c = g i) :
    envOf A c (Vector.ofFn f) = g := by
  funext i
  unfold envOf
  by_cases h : i < m
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]; simp [h1]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
    exact h2 i (by omega)

theorem toList_getD_lt {α : Type} {m : Nat} (v : Vector α m) (d : α) (i : Nat) (h : i < m) :
    v.toList.getD i d = v[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]; simp

theorem toList_getD_ge {α : Type} {m : Nat} (v : Vector α m) (d : α) (i : Nat) (h : m ≤ i) :
    v.toList.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem Ctx.CSShaped.len {C : Ctx} {L2 L7} (h : C.CSShaped L2 L7) (pk V w) :
    (C.topOf L2 L7 pk V w).length = (C.polys pk V w).length := by
  simp [Ctx.topOf, Ctx.polys, (h pk).2.2]

theorem Ctx.CSShaped.eval {C : Ctx} {L2 L7} (h : C.CSShaped L2 L7) (pk V w) (Δ : C.K) :
    (C.cons (verifierAlg Δ) pk (Vector.ofFn fun i => (V[i] + w[i] * Δ, 1))).map (·.1) =
      List.zipWith (fun p t => C.low7 p Δ + t * Δ ^ 7) (C.polys pk V w) (C.topOf L2 L7 pk V w) := by
  obtain ⟨h2, h7, hc⟩ := h pk
  have e1 : envOf (verifierAlg Δ) 0 (Vector.ofFn fun i : Fin C.P.ell => (V[i] + w[i] * Δ, 1)) =
      fun i => (V.toList.getD i 0 + w.toList.getD i 0 * Δ, 1) :=
    envOf_ofFn _ _ _ _ (fun i hi => by rw [toList_getD_lt _ _ _ hi, toList_getD_lt _ _ _ hi]; rfl)
      (fun i hi => by
        rw [toList_getD_ge _ _ _ hi, toList_getD_ge _ _ _ hi]; simp only [verifierAlg]; congr 1; grind)
  have e2 : envOf (signerAlg _) 0 (Vector.ofFn fun i : Fin C.P.ell => [V[i], w[i]]) =
      fun i => [V.toList.getD i 0, w.toList.getD i 0] :=
    envOf_ofFn _ _ _ _ (fun i hi => by rw [toList_getD_lt _ _ _ hi, toList_getD_lt _ _ _ hi]; rfl)
      (fun i hi => by rw [toList_getD_ge _ _ _ hi, toList_getD_ge _ _ _ hi]; rfl)
  simp only [Ctx.polys, Ctx.topOf, hc, e1, e2, List.map_append, List.map_map]
  rw [List.zipWith_append (by simp), List.zipWith_map, List.zipWith_map, List.zipWith_self,
    List.zipWith_self]
  congr 1
  · apply List.map_congr_left
    intro e he
    obtain ⟨a1, a2, a3⟩ := Expr.three (fun i => V.toList.getD i 0) (fun i => w.toList.getD i 0) Δ e
    rw [h2 e he] at a1 a2
    simp only [Function.comp, a3]
    show _ * Δ ^ 5 = _
    rw [evalLow_lift _ a1, a2]; rfl
  · apply List.map_congr_left
    intro e he
    obtain ⟨a1, a2, a3⟩ := Expr.three (fun i => V.toList.getD i 0) (fun i => w.toList.getD i 0) Δ e
    rw [h7 e he] at a1 a2
    simp only [Function.comp, a3]
    rw [evalLow_eight _ a1, a2]; rfl

end Faest
