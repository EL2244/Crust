import MoulinHelped.Model.Program
import MoulinHelped.Proof.Game.Field
open Moulin MoulinHelped
/-! # Programs read one round at a time

Unrolls p c rest says that the program p shows the claims c in its next round and goes on as rest. The lemmas carry it through
the forms in which the model writes its programs. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

theorem fl_pure_bind (a : α) (f : α → Program S β) : (pure a : Program S α) >>= f = f a := rfl
theorem fl_fail_bind (f : α → Program S β) : (Program.fail : Program S α) >>= f = .fail := rfl
theorem fl_map_pure (f : α → β) (a : α) : f <$> (pure a : Program S α) = pure (f a) := rfl
theorem fl_map_fail (f : α → β) : f <$> (Program.fail : Program S α) = .fail := rfl
theorem fl_bind_assoc {γ : Type} (p : Program S α) (f : α → Program S β) (g : β → Program S γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | done a => rfl
  | fail => rfl
  | step c k ih => exact congrArg (Program.step c) (funext ih)
theorem fl_map_bind {γ : Type} (p : Program S α) (f : α → β) (g : β → Program S γ) : (f <$> p) >>= g = p >>= fun a => g (f a) :=
  fl_bind_assoc p (fun a => .done (f a)) g
theorem fl_map_of_bind {γ : Type} (p : Program S α) (f : α → Program S β) (g : β → γ) : g <$> (p >>= f) = p >>= fun a => g <$> f a :=
  fl_bind_assoc p f fun b => .done (g b)
theorem fl_map_map {γ : Type} (p : Program S α) (f : α → β) (g : β → γ) : g <$> (f <$> p) = (fun a => g (f a)) <$> p :=
  fl_bind_assoc p (fun a => .done (f a)) fun b => .done (g b)
theorem pure_par (a : α) (q : Program S β) : (pure a : Program S α).par q = (a, ·) <$> q := by cases q <;> rfl
theorem par_pure (p : Program S α) (b : β) : p.par (pure b) = (·, b) <$> p := by cases p <;> rfl
theorem fail_par (q : Program S β) : (Program.fail : Program S α).par q = .fail := by cases q <;> rfl
theorem par_fail (p : Program S α) : p.par (Program.fail : Program S β) = .fail := by cases p <;> rfl

/-- The program p shows the claims c, and goes on as rest on one answer for each claim. -/
def Unrolls (p : Program S α) (c : List (Relation S)) (rest : List (Fp × S) → Program S α) : Prop :=
  ∃ k, p = .step c k ∧ ∀ r, r.length = c.length → k r = rest r
namespace Unrolls
variable {p : Program S α} {q : Program S β} {c c' : List (Relation S)} {f f' : List (Fp × S) → Program S α} {g : List (Fp × S) → Program S β}
theorem congr (h : Unrolls p c f) (e : ∀ r, r.length = c.length → f r = f' r) : Unrolls p c f' :=
  let ⟨k, a, b⟩ := h; ⟨k, a, fun r l => (b r l).trans (e r l)⟩
theorem of_eq (h : Unrolls p c f) (e : c = c') : Unrolls p c' f := e ▸ h
theorem bind (h : Unrolls p c f) (u : α → Program S β) : Unrolls (p >>= u) c fun r => f r >>= u := by
  obtain ⟨k, rfl, b⟩ := h; exact ⟨fun r => k r >>= u, rfl, fun r l => congrArg (· >>= u) (b r l)⟩
theorem map (h : Unrolls p c f) (u : α → β) : Unrolls (u <$> p) c fun r => u <$> f r := h.bind fun a => .done (u a)
theorem par (h : Unrolls p c f) (h' : Unrolls q c' g) :
    Unrolls (p.par q) (c ++ c') fun r => (f (r.take c.length)).par (g (r.drop c.length)) := by
  obtain ⟨k, rfl, b⟩ := h; obtain ⟨k', rfl, b'⟩ := h'
  refine ⟨_, rfl, fun r l => ?_⟩
  rw [List.length_append] at l
  rw [b _ (by rw [List.length_take]; omega), b' _ (by rw [List.length_drop]; omega)]
end Unrolls

/-- The programs of a list side by side. -/
def sideBy (l : List (Program S α)) : Program S (List α) := l.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])
theorem all_eq [Zero α] (n : ℕ) (p : ℕ → Program S α) : all n p = (fun l i => l.getD i 0) <$> sideBy ((List.range n).map p) := rfl
/-- The answers to the claims of program i, where len gives the count of each program's claims. -/
def piece {γ : Type} (len : ℕ → ℕ) (r : List γ) (i : ℕ) : List γ := (r.drop (∑ j ∈ range i, len j)).take (len i)
theorem opens_sideBy (c : ℕ → List (Relation S)) (p : ℕ → Program S α) (f : ℕ → List (Fp × S) → Program S α) :
    ∀ (n a : ℕ), (∀ i < n + 1, Unrolls (p (a + i)) (c (a + i)) (f (a + i))) →
    Unrolls (sideBy ((List.range' a (n + 1)).map p)) ((List.range' a (n + 1)).flatMap c) fun r =>
      sideBy ((List.range (n + 1)).map fun i => f (a + i) (piece (fun j => (c (a + j)).length) r i))
  | 0, a, h => by
    have := ((h 0 (by omega)).map fun x => (x, ([] : List α))).map fun z => z.1 :: z.2
    rw [← par_pure] at this
    refine (this.of_eq (by simp)).congr fun r l => ?_
    have l : r.length = (c a).length := by simpa using l
    simp only [sideBy, piece, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, par_pure, Nat.add_zero, range_zero, sum_empty, List.drop_zero, List.take_of_length_le l.le]
  | n + 1, a, h => by
    have ih := opens_sideBy c p f n (a + 1) fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by omega)
    have := ((h 0 (by omega)).par ih).map fun z => z.1 :: z.2
    refine (this.of_eq (by simp [List.range'_succ])).congr fun r _ => ?_
    rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map]
    simp only [sideBy, List.foldr_cons, piece, Nat.add_zero, range_zero, sum_empty, List.drop_zero]
    congr 3
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, List.drop_drop, sum_range_succ', Nat.add_zero]
    have e : ∀ j, a + 1 + j = a + (j + 1) := fun j => by omega
    simp only [e, Nat.add_comm (c a).length]
/-- Programs side by side show their claims in a row, and each goes on with its piece of the answers. -/
theorem opens_all [Zero α] {n : ℕ} (hn : 0 < n) {c : ℕ → List (Relation S)} {p : ℕ → Program S α} {f : ℕ → List (Fp × S) → Program S α}
    (h : ∀ i < n, Unrolls (p i) (c i) (f i)) :
    Unrolls (all n p) ((List.range n).flatMap c) fun r => all n fun i => f i (piece (fun j => (c j).length) r i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := (opens_sideBy c p f m 0 (by simpa using h)).map fun (l : List α) i => l.getD i 0
  simpa only [all_eq, List.range_eq_range', Nat.zero_add, Nat.succ_eq_add_one] using this
theorem piece_same {γ : Type} (m : ℕ) (r : List γ) (i : ℕ) : piece (fun _ => m) r i = (r.drop (m * i)).take m := by
  simp [piece, Nat.mul_comm]
theorem piece_congr {γ : Type} {len len' : ℕ → ℕ} (r : List γ) {i : ℕ} (h : ∀ j ≤ i, len j = len' j) : piece len r i = piece len' r i := by
  rw [piece, piece, h i le_rfl, sum_congr rfl fun j hj => h j (mem_range.1 hj).le]
theorem all_congr [Zero α] {n : ℕ} {p q : ℕ → Program S α} (h : ∀ i < n, p i = q i) : all n p = all n q := by
  rw [all_eq, all_eq, List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]
theorem sideBy_need (l : List ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℕ → α) :
    sideBy (S := S) (l.map fun i => if P i then pure (x i) else .fail) = if ∀ i ∈ l, P i then pure (l.map x) else .fail := by
  induction l with
  | nil => simp [sideBy]
  | cons a l ih =>
    rw [List.map_cons, sideBy, List.foldr_cons, ← sideBy, ih]
    by_cases h : P a <;> by_cases h' : ∀ i ∈ l, P i
    · rw [if_pos h, if_pos h', if_pos (by simpa [h] using h')]; rfl
    · rw [if_pos h, if_neg h', if_neg (by simpa [h] using h')]; rfl
    · rw [if_neg h, fail_par, if_neg (by simp [h])]; rfl
    · rw [if_neg h, fail_par, if_neg (by simp [h])]; rfl
/-- Programs side by side that have ended or failed. -/
theorem all_need [Zero α] (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℕ → α) :
    all (S := S) n (fun i => if P i then pure (x i) else .fail) = if ∀ i < n, P i then pure (fun i => if i < n then x i else 0) else .fail := by
  rw [all_eq, sideBy_need]
  by_cases h : ∀ i < n, P i
  · rw [if_pos (by simpa using h), if_pos h, fl_map_pure]
    refine congrArg pure (funext fun i => ?_)
    by_cases hi : i < n <;> simp [hi, List.getD_eq_getElem?_getD]
  · rw [if_neg (by simpa using h), if_neg h]; rfl
theorem all_pure [Zero α] (n : ℕ) (x : ℕ → α) : all (S := S) n (fun i => pure (x i)) = pure fun i => if i < n then x i else 0 := by
  simpa using all_need (S := S) n (fun _ => True) x

variable [AddCommGroup S] [Module Fp S] [One S]
/-- The claims of one call of claims. -/
def claimList (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) : List (Relation S) :=
  (List.range n).map fun i => ⟨p.map fun x => (x.1 i, x.2 i), v i, mask⟩
omit [AddCommGroup S] [Module Fp S] [One S] in
@[simp] theorem claimList_length (mask n) (p : Pairs S) (v) : (claimList mask n p v).length = n := by simp [claimList]
/-- The shown values and the held values of a row of answers. -/
def shownOf (r : List (Fp × S)) (i : ℕ) : Fp := (r.getD i 0).1
def heldOf (r : List (Fp × S)) (i : ℕ) : S := (r.getD i 0).2
omit [Module Fp S] [One S] in
theorem opens_tell (n : ℕ) (p : Pairs S) (v : ℕ → S) : Unrolls (reveal n p v) (claimList none n p v) fun r => pure (shownOf r) :=
  ⟨_, rfl, fun _ _ => rfl⟩
omit [Module Fp S] [One S] in
theorem opens_masked (b : Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) :
    Unrolls (maskedOpen b n p v) (claimList b n p v) fun r => pure (heldOf r) := ⟨_, rfl, fun _ _ => rfl⟩
omit [Module Fp S] [One S] in
theorem opens_times (n : ℕ) (x y : ℕ → S) : Unrolls (mulShared n x y) (claimList (some false) n [(x, y)] 0) fun r => pure (heldOf r) :=
  opens_masked false n _ _

/-- The claim x y less the next plain mask. -/
def timesClaim (x y : S) : Relation S := ⟨[(x, y)], 0, some false⟩
/-- The claims of one round of a comparison, and the segments after it on the products r. -/
def roundClaims : List (S × S) → List (Relation S)
  | [x, y] => [timesClaim x.2 y.1]
  | x :: y :: l => timesClaim x.2 y.1 :: timesClaim x.2 y.2 :: roundClaims l
  | _ => []
def roundNext : List (S × S) → List S → List (S × S)
  | [x, _], r => [(x.1 + r.getD 0 0, 0)]
  | x :: _ :: l, r => (x.1 + r.getD 0 0, r.getD 1 0) :: roundNext l (r.drop 2)
  | l, _ => l
/-- The count of products in one round on n segments. -/
def roundCount (n : ℕ) : ℕ := n - 1
omit [Module Fp S] [One S] in
theorem roundClaims_length : ∀ l : List (S × S), (roundClaims l).length = roundCount l.length
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: z :: l => by
    have := roundClaims_length (z :: l)
    simp only [roundClaims, List.length_cons, roundCount] at this ⊢; omega
omit [Module Fp S] [One S] in
theorem roundNext_length : ∀ (l : List (S × S)) (r : List S), (roundNext l r).length = l.length - l.length / 2
  | [], _ | [_], _ | [_, _], _ => by simp [roundNext]
  | _ :: _ :: z :: l, r => by
    have := roundNext_length (z :: l) (r.drop 2)
    simp only [roundNext, List.length_cons] at this ⊢; omega
omit [Module Fp S] [One S] in
theorem getD_snd (r : List (Fp × S)) (i : ℕ) : (r.map (·.2)).getD i 0 = heldOf r i := by
  simp only [heldOf, List.getD_eq_getElem?_getD, List.getElem?_map]; cases r[i]? <;> rfl
omit [Module Fp S] [One S] in
/-- One round of a comparison with at least two segments. -/
theorem opens_round : ∀ l : List (S × S), 2 ≤ l.length → Unrolls (mergeRound l) (roundClaims l) fun r => pure (roundNext l (r.map (·.2)))
  | [x, y], _ => by
    have := ((opens_times 1 (fun _ => x.2) fun i => if i = 0 then y.1 else y.2).map fun a => (a, ([] : List (S × S)))).map
      fun z : (ℕ → S) × List (S × S) => (x.1 + z.1 0, z.1 1) :: z.2
    rw [← par_pure] at this
    rw [mergeRound, if_pos rfl]
    refine (this.of_eq rfl).congr fun r l => ?_
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 l
    rfl
  | [x, y, z], _ => by
    have := ((opens_times 2 (fun _ => x.2) fun i => if i = 0 then y.1 else y.2).map fun a => (a, [z])).map
      fun z : (ℕ → S) × List (S × S) => (x.1 + z.1 0, z.1 1) :: z.2
    rw [← par_pure] at this
    rw [mergeRound, if_neg (by simp)]
    refine (this.of_eq rfl).congr fun r _ => ?_
    simp only [roundNext, getD_snd]; rfl
  | x :: y :: z :: w :: l, _ => by
    have := ((opens_times 2 (fun _ => x.2) fun i => if i = 0 then y.1 else y.2).par (opens_round (z :: w :: l) (by simp))).map
      fun z : (ℕ → S) × List (S × S) => (x.1 + z.1 0, z.1 1) :: z.2
    rw [mergeRound, if_neg (by simp)]
    refine (this.of_eq rfl).congr fun r l => ?_
    have l : 2 ≤ r.length := by rw [l]; simp
    obtain ⟨a, b, r, rfl⟩ : ∃ a b r', r = a :: b :: r' := match r, l with | a :: b :: r', _ => ⟨a, b, r', rfl⟩
    rfl
end Refine.Helped
