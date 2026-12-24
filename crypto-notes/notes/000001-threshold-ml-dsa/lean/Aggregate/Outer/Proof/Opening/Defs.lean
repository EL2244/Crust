import Aggregate.Outer.Statement.Basis

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {E : Type} [Field E] {nz : ℕ}

def cols : ℕ → ℕ
  | 0 => 1
  | c + 1 => cols c + cols c

theorem cols_eq (c : ℕ) : cols c = 2 ^ c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [cols, ih, pow_succ]; omega

def bitPt (m u : ℕ) (ro : List E) : ℕ → E :=
  fun b => if b < m then (if u.testBit b then 1 else 0) else ro.getD (b - m) 0

def wfun (om0 : (ℕ → E) → E) (out : List (ℕ × E × E)) (p : ℕ → E) : E :=
  om0 p + (out.map fun e => e.2.1 * ∏ b ∈ range e.1, (1 + p b + p b * sb e.2.2 b)).sum

def baseW (om0 : (ℕ → E) → E) (out : List (ℕ × E × E)) (m : ℕ) (ro : List E) (u : ℕ) : E :=
  wfun om0 out (bitPt m u ro)

def tableValue (om0 : (ℕ → E) → E) (out : List (ℕ × E × E)) (m : ℕ) (ro : List E) (T : ℕ → E) : E :=
  ∑ u ∈ range (2 ^ m), baseW om0 out m ro u * T u

def Affine (om : (ℕ → E) → E) : Prop :=
  ∀ (p : ℕ → E) (b : ℕ) (r : E), om (Function.update p b r) =
    (1 + r) * om (Function.update p b 0) + r * om (Function.update p b 1)

def extOf (mu : ℕ) (tab : ℕ → E) (p : ℕ → E) : E := ∑ y ∈ range (2 ^ mu), eqv mu p y * tab y

noncomputable def runW (om0 : (ℕ → E) → E) (n c : ℕ) (st : St E nz) :
    Fin (cols c) → Module.Dual E E[X] :=
  fun t => ∑ j ∈ range (2 ^ n), baseW om0 st.out (n + c) st.ro (t * 2 ^ n + j) • coord j +
    (st.mer.map fun e => (e.1 * e.2.2 ^ (t : ℕ)) • (Polynomial.leval e.2.1 : Module.Dual E E[X])).sum

noncomputable def tableOf (n : ℕ) {c : ℕ} (W : Fin (cols c) → E[X]) (u : ℕ) : E :=
  if h : u / 2 ^ n < cols c then coord (u % 2 ^ n) (W ⟨u / 2 ^ n, h⟩) else 0

def pts (cm : ℕ → E) (N : ℕ) : Fin N → E := fun x => cm x

def cur (cm : ℕ → E) (f : ℕ → ℕ → E) (m c : ℕ) (cf : List (E × E)) (x t : ℕ) : E :=
  ∑ j ∈ range (2 ^ m), cj m cf (cm x) j * f x (t + 2 ^ c * j)

def word (cm : ℕ → E) (f : ℕ → ℕ → E) (N k c : ℕ) (cf : List (E × E)) :
    Fin (cols c) → Fin N → E :=
  fun t x => cur cm f (k - c) c cf x t

def gcur (G : ℕ → E) (m i : ℕ) (ro : List E) (u : ℕ) : E :=
  ∑ j ∈ range (2 ^ m), eqv m (fun b => ro.getD b 0) j * G (u + 2 ^ i * j)

def Lv.rows (l : Lv) (n : ℕ) : ℕ := 2 ^ (n + l.rate)

def Lv.deg (l : Lv) (n : ℕ) : ℕ := 2 ^ n - 1 + l.k

def Lv.thr (l : Lv) (c : ℕ) : ℕ := l.A - 1 + (l.k - c)

def listAt (cm : ℕ → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ) (cf : List (E × E)) :
    Set (Fin (cols c) → E[X]) :=
  listOf (pts cm (l.rows n)) (l.deg n) (l.thr c) (word cm f (l.rows n) l.k c cf)

def CfOk (st : St E nz) : Prop := ∀ d ∈ st.cf, d.1 ≠ 1

def GoodAt [Fintype E] (cm : ℕ → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ) (cf : List (E × E))
    (pt : Fin nz → E × E) : Prop :=
  Good (T := cols c) (pts cm (l.rows n)) (l.deg n) (l.thr (c + 1))
    (word cm f (l.rows n) l.k (c + 1) cf) (3 * Fintype.card E / 2) pt

def InvF [Fintype E] (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  CfOk st ∧ GoodAt cm n l f c st.cf st.pt ∧ Distinct st.pt ∧
    ∀ W ∈ listAt cm n l f (c + 1) st.cf,
      Near (T := cols c) st.pt (fun s => (st.hv s).1) (fun s => (st.hv s).2) W →
        value (runW om0 n (c + 1) st) W ≠ st.claim

def InvM (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  CfOk st ∧ ∀ P ∈ listAt cm n l f c st.cf,
    value (runW om0 n c st) P ≠ st.claim ∨ ∃ s, sumAt (st.old s) P ≠ st.V s

def InvE (om0 : (ℕ → E) → E) (n : ℕ) (G : ℕ → E) (i : ℕ) (st : St E nz) : Prop :=
  tableValue om0 st.out i st.ro (gcur G (n - i) i st.ro) ≠ st.claim

def St.next (cm : ℕ → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (st : St E nz) (o : ℕ → E)
    (pt hv : Fin nz → E × E) (xh : Fin l.t → Fin (2 ^ (n + l.rate))) (γ : Fin nz → E)
    (δ : Fin l.t → E) : St E nz :=
  let s := (st.merge γ).close n l.k o
  { s with
    claim := s.claim + ∑ h, δ h * (above n l.k o (cm (xh h)) +
      ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm (xh h)) j * f (xh h) j)
    out := s.out ++ List.ofFn fun h => (n, δ h, cm (xh h))
    pt := pt
    hv := hv }

def RowsOk (cm : ℕ → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (cf : List (E × E)) (G o : ℕ → E)
    (xh : Fin l.t → Fin (2 ^ (n + l.rate))) : Prop :=
  ∀ h, f (xh h) 0 = (enc n G (cm (xh h)) + above n l.k o (cm (xh h)) +
    ∑ j ∈ Ico 1 (2 ^ l.k), cj l.k cf (cm (xh h)) j * f (xh h) j) / cj l.k cf (cm (xh h)) 0

def Lv.indexLine (l : Lv) (q n : ℕ) : ℚ :=
  (((l.A + l.k - 2 : ℕ) : ℚ) / (2 ^ (n + l.rate) : ℕ)) ^ l.t + 1 / q

end Aggregate.Iop
