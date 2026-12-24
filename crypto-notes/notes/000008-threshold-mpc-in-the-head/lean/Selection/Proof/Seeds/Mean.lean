import Faest.Proof.ProbAtMost
import Selection.Spec.Seeds.Prf
/-! Means under fixed functions. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {α β γ Q Q' A A' : Type} {f : (q : O.Q) → O.R q}

def ex (f : (q : O.Q) → O.R q) (p : Prog O α) (g : α → Rat) : Rat := (withFns f p).expect g

@[simp] theorem ex_pure (a : α) (g : α → Rat) : ex f (.pure a) g = g a := rfl
@[simp] theorem ex_bind (p : Prog O α) (k : α → Prog O β) (g : β → Rat) :
    ex f (p.bind k) g = ex f p fun a => ex f (k a) g := by
  simp only [ex, withFns, lift_bind, expect_bind]
@[simp] theorem ex_const (p : Prog O α) (c : Rat) : ex f p (fun _ => c) = c := expect_const _ _
theorem ex_bits (n : Nat) (g : BitVec n → Rat) : ex f (bits n) g = avg g := expect_bits n g
theorem ex_comm (p : Prog O α) (q : Prog O β) (g : α → β → Rat) :
    ex f p (fun a => ex f q (g a)) = ex f q fun b => ex f p fun a => g a b := expect_comm _ _ _
theorem ex_add (p : Prog O α) (g h : α → Rat) : ex f p (fun a => g a + h a) = ex f p g + ex f p h :=
  expect_add _ _ _
theorem ex_mul_left (p : Prog O α) (c : Rat) (g : α → Rat) : ex f p (fun a => c * g a) = c * ex f p g :=
  expect_mul_left _ _ _
theorem ex_sub (p : Prog O α) (g h : α → Rat) : ex f p (fun a => g a - h a) = ex f p g - ex f p h := by
  have := ex_add (f := f) p (fun a => g a - h a) h
  simp only [Rat.sub_add_cancel] at this; grind
theorem ex_lsum (p : Prog O α) (l : List β) (g : α → β → Rat) :
    ex f p (fun a => lsum l (g a)) = lsum l fun b => ex f p fun a => g a b := expect_lsum _ _ _

theorem all_withFns {P : α → Prop} {p : Prog O α} (h : All P p) : All P (withFns f p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h _)

theorem ex_congr_on {P : α → Prop} {p : Prog O α} (h : All P p) {g g' : α → Rat} (e : ∀ a, P a → g a = g' a) :
    ex f p g = ex f p g' := expect_congr_on (all_withFns h) e
theorem ex_congr (p : Prog O α) {g g' : α → Rat} (e : ∀ a, g a = g' a) : ex f p g = ex f p g' := by rw [funext e]

theorem always_iff {P : α → Prop} {p : Prog O α} : Always P p ↔ All P p := by
  induction p <;> simp [Always, All, *]

theorem ex_vec (n m : Nat) (g : Vector (BitVec n) m → Rat) : ex f (vec (bits n) m) g = avg g := by
  have h : ∀ m, withFns f (vec (bits n) m) = vec (bits n) m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [withFns] at ih; simp [withFns, vec, ih]
  rw [ex, h]; exact (isUnif_bits n).vec m g

theorem ex_mapList_cons (w : α → Prog O β) (a : α) (l : List α) (g : List β → Rat) :
    ex f (mapList w (a :: l)) g = ex f (w a) fun b => ex f (mapList w l) fun bs => g (b :: bs) := by
  simp [mapList]
@[simp] theorem ex_mapList_nil (w : α → Prog O β) (g : List β → Rat) : ex f (mapList w []) g = g [] := rfl

theorem ex_mapList_append (w : α → Prog O β) (l l' : List α) (g : List β → Rat) :
    ex f (mapList w (l ++ l')) g = ex f (mapList w l) fun a => ex f (mapList w l') fun b => g (a ++ b) := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, ex_mapList_cons, ih]

theorem ex_mapList_congr {w w' : α → Prog O β} {l : List α} (h : ∀ a ∈ l, ∀ g, ex f (w a) g = ex f (w' a) g)
    (g : List β → Rat) : ex f (mapList w l) g = ex f (mapList w' l) g := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [ex_mapList_cons, ex_mapList_cons, h a (by simp)]
    exact ex_congr _ fun b => ih (fun x hx => h x (by simp [hx])) _

theorem ex_mapList_zip (w : β → Prog O γ) (ask : α → β) (ans : α × γ → Prog O A) (l : List α) (g : List A → Rat) :
    ex f (mapList w (l.map ask)) (fun as => ex f (mapList ans (l.zip as)) g) =
      ex f (mapList (fun a => (w (ask a)).bind fun c => ans (a, c)) l) g := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, ex_mapList_cons, List.zip_cons_cons, ex_bind]
    refine ex_congr _ fun c => ?_
    rw [ex_comm]
    exact ex_congr _ fun b => ih _

theorem ex_vec_toList (p : Prog O α) (n : Nat) (g : List α → Rat) :
    ex f (vec p n) (fun v => g v.toList) = ex f (mapList (fun _ => p) (List.range n)) g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [vec, ex_bind, ex_pure, List.range_succ, ex_mapList_append, ex_mapList_cons, ex_mapList_nil,
      Vector.toList_push]
    exact ih fun l => ex f p fun a => g (l ++ [a])

theorem ex_mapList_bind (p : α → Prog O β) (k : β → Prog O γ) (l : List α) (g : List γ → Rat) :
    ex f (mapList (fun a => (p a).bind k) l) g = ex f (mapList p l) fun bs => ex f (mapList k bs) g := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    simp only [ex_mapList_cons, ex_bind, ih]
    exact ex_congr _ fun b => ex_comm _ _ _

def accept (b : Bool) : Rat := if b then 1 else 0

/-- The probability that the second stage accepts. -/
def stage (f : (q : O.Q) → O.R q) (w : Q → Prog O A) (r : List Q × (List A → Prog O Bool)) : Rat :=
  ex f (mapList w r.1) fun as => ex f (r.2 as) accept

def pr (f : (q : O.Q) → O.R q) (B : Adv O Q A) (w : Q → Prog O A) : Rat := ex f B (stage f w)

theorem prob_play (B : Adv O Q A) (w : Q → Prog O A) : (withFns f (B.play w)).prob = pr f B w := by
  show ex f (B.play w) accept = _
  simp only [Adv.play, bind_eq, ex_bind]; rfl

theorem adv_eq (B : Adv O Q A) (w w' : Q → Prog O A) : B.adv f w w' = pr f B w - pr f B w' := by
  rw [Adv.adv, prob_play, prob_play]

theorem pr_via (B : Adv O Q A) (ask : Q → Q') (ans : Q → A' → Prog O A) (w : Q' → Prog O A') :
    pr f (B.via ask ans) w = pr f B fun q => (w (ask q)).bind (ans q) := by
  simp only [pr, Adv.via, ex_bind, ex_pure]
  refine ex_congr _ fun (qs, k) => ?_
  simp only [stage, bind_eq, ex_bind]
  exact ex_mapList_zip w ask (fun (q, a) => ans q a) qs _

theorem pr_congr {B : Adv O Q A} {n : Nat} {ok : Q → Prop} (h : B.Names n ok) {w w' : Q → Prog O A}
    (e : ∀ q, ok q → ∀ g, ex f (w q) g = ex f (w' q) g) : pr f B w = pr f B w' :=
  ex_congr_on (always_iff.1 h) fun _ hr => ex_mapList_congr (fun q hq => e q (hr.2 q hq)) _

theorem names_via {B : Adv O Q A} {n : Nat} {ok : Q → Prop} {ok' : Q' → Prop} (h : B.Names n ok) {ask : Q → Q'}
    (ans : Q → A' → Prog O A) (e : ∀ q, ok q → ok' (ask q)) : (B.via ask ans).Names n ok' := by
  refine always_iff.2 ((always_iff.1 h).bind fun (qs, k) hr => ⟨by simpa using hr.1, ?_⟩)
  simp only [List.mem_map]
  rintro _ ⟨q, hq, rfl⟩
  exact e q (hr.2 q hq)

theorem sumTo_eq (n : Nat) (g : Nat → Rat) : sumTo n g = lsum (List.range n) g := by
  unfold sumTo
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sumTo_succ (n : Nat) (g : Nat → Rat) : sumTo (n + 1) g = sumTo n g + g n := by
  simp [sumTo_eq, List.range_succ, lsum_append]

theorem sumTo_telescope (n : Nat) (h : Nat → Rat) : sumTo n (fun j => h j - h (j + 1)) = h 0 - h n := by
  induction n with
  | zero => simp [sumTo, Rat.sub_self]
  | succ n ih => rw [sumTo_succ, ih]; grind

theorem sumTo_congr {n : Nat} {g g' : Nat → Rat} (h : ∀ j < n, g j = g' j) : sumTo n g = sumTo n g' := by
  rw [sumTo_eq, sumTo_eq]; exact lsum_congr fun j hj => h j (List.mem_range.1 hj)

theorem sumTo_le {n : Nat} {g : Nat → Rat} {a : Rat} (h : ∀ j < n, g j ≤ a) : sumTo n g ≤ n * a := by
  have := lsum_le_length_mul (l := List.range n) (f := g) (c := a) fun j hj => h j (List.mem_range.1 hj)
  rwa [List.length_range, ← sumTo_eq] at this

end Selection.Seeds
