import Refine.NilasRoot.Statement.Game
import Refine.Nilas.Proof.Game.Top
import NilasRoot.Proof.Nilas
/-! # The test of vouches in closed form -/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Common Rust Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Vouched Fields testVouches)

variable {P : Nilas.Params} {v : Bytes → Bytes → Bytes → Common.P Prop}
/-- The string that the signers of a certificate vouch for. -/
def message (d : Dig) (c : Vouched (judge v)) : Bytes :=
  Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨d, c.S, ⟨c.rho, 0, c.t1⟩, c.terms⟩)
def Shaped (P : Nilas.Params) (c : Vouched (judge v)) : Prop :=
  (c.L.Ok ∧ c.L.t = P.T ∧ c.S.length = P.T ∧ c.S.Pairwise (· < ·) ∧ (∀ j ∈ c.S, 1 ≤ j ∧ j ≤ c.L.n) ∧
    c.vouches.length = P.T) ∧ c.terms.notBefore ≤ c.terms.notAfter ∧ c.terms.notAfter ≤ c.L.last ∧ c.terms.free.length ≤ 255
def fieldsOf (d : Dig) (c : Vouched (judge v)) (h : Shaped P c) : Fields :=
  ⟨d, c.rho, c.t1, c.terms, h.2.1, h.2.2.1.trans_lt h.1.1.2.2.2.1, h.2.2.2⟩
/-- The result of the test, if the hash of the list is `d` and `φ` says which vouches pass. -/
def passed (P : Nilas.Params) (d : Dig) (φ : Bytes → Bytes → Bytes → Prop) (c : Vouched (judge v)) : Option Fields :=
  if h : Shaped P c then
    if ∀ x ∈ c.S.zip c.vouches, ∃ k ∈ c.L.key x.1, φ k (message d c) x.2 then some (fieldsOf d c h) else none
  else none
theorem passed_some {d φ} {c : Vouched (judge v)} {f} (h : passed P d φ c = some f) : ∃ s : Shaped P c, f = fieldsOf d c s ∧
    ∀ x ∈ c.S.zip c.vouches, ∃ k ∈ c.L.key x.1, φ k (message d c) x.2 := by
  unfold passed at h
  split_ifs at h with h1 h2
  exact ⟨h1, (Option.some.inj h).symm, h2⟩

theorem passed_congr {d φ φ'} {c : Vouched (judge v)} (h : ∀ j k, c.L.key j = some k → ∀ m σ, φ k m σ ↔ φ' k m σ) :
    passed P d φ c = passed P d φ' c := by
  unfold passed
  split_ifs with s h1 h2 h2 <;> try rfl
  · exact absurd (fun x hx => (h1 x hx).imp fun k e => ⟨e.1, (h _ k e.1 ..).1 e.2⟩) h2
  · exact absurd (fun x hx => (h2 x hx).imp fun k e => ⟨e.1, (h _ k e.1 ..).2 e.2⟩) h1
/-- The test makes one call for the list and at most 128 tests of vouches. -/
theorem calls_judge {qI} (h : ∀ k m σ, (v k m σ).Calls (fun _ => true) qI) (c) :
    (testVouches P (judge v) c).Calls (fun _ => true) (1 + 128 * qI) := by
  by_cases t : P.T ≤ 128
  · exact (_root_.NilasRoot.calls_check P (judge v) ⟨trivial, fun _ _ => trivial, h⟩ c).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ t) _)
  · have n : ¬ Shaped P c := fun e => t (e.1.2.1 ▸ e.1.1.2.1.trans e.1.1.2.2.1)
    rw [testVouches, dif_neg (by exact n)]; trivial

theorem fixed_mapM {Q α γ : Type} {R : Q → Type} (g : (x : Q) → R x) (p : γ → Prog Q R α) (w : γ → α) (l : List γ)
    (h : ∀ x ∈ l, Common.fixed g (p x) = PMF.pure (w x)) : Common.fixed g (l.mapM p) = PMF.pure (l.map w) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (fixed_bind ..).trans ?_
    rw [h x (by simp), PMF.pure_bind]
    refine (fixed_bind ..).trans ?_
    rw [ih fun y hy => h y (by simp [hy]), PMF.pure_bind]; rfl
theorem all_map {γ : Type} (l : List γ) (w : γ → Prop) : (∀ x ∈ l.map w, x) ↔ ∀ x ∈ l, w x := List.forall_mem_map

theorem fixed_test (g : (x : Nilas.Point Bytes P.b) → x.Ans) (φ : Bytes → Bytes → Bytes → Prop)
    (hv : ∀ k m σ, Common.fixed g ((v k m σ).via Nilas.hashH) = PMF.pure (φ k m σ)) (c : Vouched (judge v)) :
    Common.fixed g (testVouches P (judge v) c) = PMF.pure (passed P (g (.list c.L)) φ c) := by
  unfold testVouches passed
  by_cases h : Shaped P c
  swap
  · rw [dif_neg h, dif_neg (by exact h)]; rfl
  rw [dif_pos h, dif_pos (by exact h)]
  show Common.fixed g (Prog.bind (List.mapM _ _) _) = _
  rw [fixed_bind, fixed_mapM g _ (fun x => ∃ k ∈ c.L.key x.1, φ k (message (g (.list c.L)) c) x.2) _ fun x _ => ?_,
    PMF.pure_bind]
  · simp only [all_map]; rfl
  · cases c.L.key x.1 with
    | none => exact congrArg PMF.pure (by simp)
    | some k => exact (hv ..).trans (congrArg PMF.pure (by simp [message]))
theorem eval_test (f : (x : Nilas.Point Bytes P.b) → x.Ans) (φ : Bytes → Bytes → Bytes → Prop)
    (c : Vouched (judge fun k m σ => pure (φ k m σ))) :
    eval f (testVouches P (judge fun k m σ => pure (φ k m σ)) c) = some (passed P (f (.list c.L)) φ c) := by
  unfold testVouches passed
  by_cases h : Shaped P c
  swap
  · rw [dif_neg h, dif_neg (by exact h)]; rfl
  rw [dif_pos h, dif_pos (by exact h)]
  show eval f (List.mapM _ _ >>= _) = _
  rw [eval_bind, eval_mapM f _ _ (fun x => ∃ k ∈ c.L.key x.1, φ k (message (f (.list c.L)) c) x.2) fun x _ => ?_,
    Option.bind_some]
  · simp only [all_map]; rfl
  · cases c.L.key x.1 with
    | none => exact congrArg some (by simp)
    | some k => exact congrArg some (by simp [message])
/-- A program that draws nothing has one value on a table. -/
theorem noDraw_value {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) :
    ∃ a, Common.fixed g p = PMF.pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw l k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have := congrArg PMF.support h
  simpa using this
end Refine.NilasRoot.Code
