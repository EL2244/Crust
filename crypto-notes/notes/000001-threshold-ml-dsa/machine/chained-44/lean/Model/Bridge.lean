import Model.Program
import Model.Sign.CircBridge
import Model.Sign.Slots
import Model.Sign.Trit
import Model.Sign.Block
set_option linter.unusedSectionVars false
namespace MM.Pg
open Lean.Grind
open Sig (sumTo sumTo_congr sumTo_succ iv)
open Sig.Circ (Segs numR drop pairProd bdDigit mono prodTo popc cellOf table2 table2_eq def0 def1 def2 defJoin mono_or mono_vals)
attribute [local instance] Semiring.natCast Ring.intCast

section Generic
variable {F : Type} [Field F] {s : Pl → F}

theorem lsum_range (n : Nat) (f : Nat → F) : lsum (List.range n) f = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum_range_succ, ih, sumTo_succ]

theorem ev_sum {n : Nat} {f : Nat → A F} {g : Nat → F} (h : ∀ i, i < n → (f i).eval s = g i) :
    (sum n f).eval s = sumTo n g := by rw [eval_sum, lsum_range]; exact sumTo_congr h

theorem ev_num {β : Nat → A F} {b : Nat → F} {n : Nat} (h : ∀ j, j < n → (β j).eval s = b j) :
    (num β n).eval s = numR b n := ev_sum fun j hj => by rw [eval_smul, h j hj]

theorem sem_times {x y : A F} {a b : F} (hx : x.eval s = a) (hy : y.eval s = b) :
    RSem s (times x y) fun w => w.eval s = a * b := (rsem_times x y).imp fun w e => by rw [e, hx, hy]

theorem sem_squares (n : Nat) : RSem s (squares n) fun sq => ∀ i, i < n → s (.src i) * s (.src i) = sq i :=
  rsem_forN fun i _ => (rsem_reveal _ _).imp fun z h => by
    rw [h, lsum_cons, lsum_nil, eval_var, eval_cst]; grind

theorem sem_pairProds {β : Nat → A F} {b : Nat → F} {n : Nat} (h : ∀ j, j < 2 * n → (β j).eval s = b j) :
    RSem s (pairProds β n) fun π => ∀ d, d < n → (π d).eval s = pairProd b d :=
  rsem_forN (Q := fun d (w : A F) => w.eval s = pairProd b d) fun d hd => sem_times (h _ (by omega)) (h _ (by omega))

def SgR (s : Pl → F) (n : Nat) (sg : Sg F) (σ : Segs F) : Prop :=
  σ.n = n ∧ ∀ j, (sg.lt j).eval s = σ.lt j ∧ (sg.eq j).eval s = σ.eq j

theorem sem_segInit {β π : Nat → A F} {b : Nat → F} (bd : Nat) {n : Nat} (hn : 0 < n)
    (hβ : ∀ j, j < 2 * n → (β j).eval s = b j) (hπ : ∀ d, d < n → (π d).eval s = pairProd b d) :
    SgR s n (segInit β π bd n) (Segs.init b bd n) := by
  refine ⟨rfl, fun k => ?_⟩
  have : ∀ g, (digitFn g β π (n - 1 - k)).eval s = Sig.Circ.digitFn g b (n - 1 - k) := fun g => by
    simp only [digitFn, Sig.Circ.digitFn, eval_add, eval_smul, eval_cst]
    rw [hβ _ (by omega), hβ _ (by omega), hπ _ (by omega)]
  exact ⟨this _, this _⟩

theorem sem_lessStep {n : Nat} {sg : Sg F} {σ : Segs F} (h : SgR s n sg σ) :
    RSem s (lessStep n sg) fun sg' => SgR s ((n + 1) / 2) sg' (σ.step 0) := by
  obtain ⟨rfl, h⟩ := h
  refine (rsem_forN (Q := fun j x => x.1.eval s = σ.eq (2 * j) * σ.lt (2 * j + 1) ∧
    x.2.eval s = if 2 * j + 2 = σ.n then 0 else σ.eq (2 * j) * σ.eq (2 * j + 1)) fun j _ =>
    (sem_times (h _).2 (h _).1).both (R := fun w : A F => w.eval s =
      if 2 * j + 2 = σ.n then 0 else σ.eq (2 * j) * σ.eq (2 * j + 1)) ?_).map fun r hr => ⟨rfl, fun j => ?_⟩
  · split
    · exact rsem_pure (eval_cst s 0)
    · exact sem_times (h _).2 (h _).2
  · simp only [Segs.step]
    split
    · next hj => exact ⟨by rw [eval_add, (h _).1, (hr j hj).1], (hr j hj).2⟩
    · exact h _

theorem sem_lessAll {m : Nat} (dg : Nat → Nat) (t : Nat) {sg : Nat → Sg F} {σ : Nat → Segs F}
    (h : ∀ i, i < m → SgR s (segs (dg i) t) (sg i) ((σ i).steps (fun _ => 0) t)) :
    RSem s (lessAll m dg t sg) fun sg' => ∀ i, i < m → SgR s (segs (dg i) (t + 1)) (sg' i) ((σ i).steps (fun _ => 0) (t + 1)) :=
  rsem_forN fun i hi => sem_lessStep (h i hi)

theorem ev_slot (ω : F) (k : Nat) {a : Nat → A F} {p : Nat → F} (h : ∀ i, i < 256 → (a i).eval s = p i) :
    (slot ω k a).eval s = sumTo 256 fun i => ω ^ (k * i) * p i :=
  ev_sum fun i hi => by rw [eval_smul, h i hi]

theorem lsum_map_range (n : Nat) (f : Nat → A F × A F) {g : Nat → F} (h : ∀ i, i < n → (f i).1.eval s * (f i).2.eval s = g i) :
    lsum ((List.range n).map f) (fun p => p.1.eval s * p.2.eval s) + (cst 0).eval s = sumTo n g := by
  rw [lsum_map, lsum_range, eval_cst, sumTo_congr h]; grind

theorem ev_bitW (C : Consts F) (sq : Nat → F) (n : Nat) :
    (sign C sq n).eval s = s (.src n) / C.root (sq n) ∧ (bitW C sq n).eval s = (1 + s (.src n) / C.root (sq n)) / 2 := by
  simp only [bitW, sign, eval_smul, eval_add, eval_cst, eval_var, Field.div_eq_mul_inv]
  constructor <;> grind

end Generic
end MM.Pg
