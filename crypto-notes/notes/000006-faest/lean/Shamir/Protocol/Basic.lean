import Rep3.Protocol.Strings
import Rep3.Protocol.Paths
import Shamir.Protocol.Defs
/-! Linear algebra of sharings, messages by keys, and reveals. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n ν m : Nat}

/-! ## Sums -/

def Additive (f : K → K) : Prop := ∀ a b, f (a + b) = f a + f b

theorem K.add_self (a : K) : a + a = 0 := by grind
theorem Additive.zero {f : K → K} (h : Additive f) : f 0 = 0 := by have := h 0 0; grind
theorem additive_proj (A : Subfield) : Additive A.proj := A.proj_add

theorem sum_congr {f g : Fin n → K} (h : ∀ i, f i = g i) : sum f = sum g := congrArg _ (funext h)
theorem sum_add (f g : Fin n → K) : sum (fun i => f i + g i) = sum f + sum g := total_add ..
@[simp] theorem sum_zero : sum (fun _ : Fin n => (0 : K)) = 0 := total_eq_zero fun _ _ => rfl
theorem sum_eq_zero {f : Fin n → K} (h : ∀ i, f i = 0) : sum f = 0 := total_eq_zero fun i _ => h i
theorem map_sum {φ : K → K} (h : Additive φ) (f : Fin n → K) : φ (sum f) = sum fun i => φ (f i) := map_total φ h ..

theorem total_single {ι : Type} {l : List ι} (nd : l.Nodup) {a} (ha : a ∈ l) {f : ι → K} (h : ∀ b, b ≠ a → f b = 0) : total l f = f a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    have e : total (x :: l) f = f x + total l f := rfl
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [e, total_eq_zero fun b hb => h b (fun e => nd.1 (e ▸ hb))]; grind
    · rw [e, ih nd.2 ha, h x fun e => nd.1 (e ▸ ha)]; grind
theorem sum_single (a : Fin n) {f : Fin n → K} (h : ∀ b, b ≠ a → f b = 0) : sum f = f a :=
  total_single (List.nodup_finRange n) (List.mem_finRange a) h
theorem sum_mem (A : Subfield) {f : Fin n → K} (h : ∀ i, A.proj (f i) = f i) : A.proj (sum f) = sum f := by
  rw [map_sum (additive_proj A)]; exact sum_congr h

@[simp] theorem times_true (v : K) : times true v = v := rfl
@[simp] theorem times_false (v : K) : times false v = 0 := rfl
@[simp] theorem times_zero (b : Bool) : times b 0 = 0 := by cases b <;> rfl
theorem times_add (b : Bool) (v w : K) : times b (v + w) = times b v + times b w := by cases b <;> simp <;> grind
theorem map_times {φ : K → K} (h : Additive φ) (b : Bool) (v : K) : φ (times b v) = times b (φ v) := by cases b <;> simp [h.zero]

/-! ## Tables and sharings -/

theorem Table.eval_congr (c : Table n ν) {x y : Sharing n ν} (h : ∀ i p, c i p = true → x i p = y i p) : c.eval x = c.eval y :=
  sum_congr fun i => sum_congr fun p => by cases e : c i p <;> simp [h i p, e]
theorem Table.eval_add (c : Table n ν) (x y : Sharing n ν) : c.eval (fun i p => x i p + y i p) = c.eval x + c.eval y := by
  simp only [Table.eval, times_add, sum_add]
theorem Table.eval_map {φ : K → K} (h : Additive φ) (c : Table n ν) (x : Sharing n ν) : c.eval (fun i p => φ (x i p)) = φ (c.eval x) := by
  simp only [Table.eval, map_sum h, map_times h]
@[simp] theorem Table.eval_zero (c : Table n ν) : c.eval (fun _ _ => 0) = 0 := by simp [Table.eval]
theorem Table.scale_add (c : Table n ν) (v w : K) (i p) : c.scale (v + w) i p = c.scale v i p + c.scale w i p := times_add ..
@[simp] theorem Table.scale_zero (c : Table n ν) (i p) : c.scale 0 i p = 0 := times_zero _
theorem Table.map_scale {φ : K → K} (h : Additive φ) (c : Table n ν) (v i p) : φ (c.scale v i p) = c.scale (φ v) i p := map_times h ..

theorem value_add (x y : Sharing n ν) : value (fun i p => x i p + y i p) = value x + value y := by
  simp only [value, ← sum_add]
theorem value_map {φ : K → K} (h : Additive φ) (x : Sharing n ν) : value (fun i p => φ (x i p)) = φ (value x) := by
  simp only [value, map_sum h]
@[simp] theorem value_zero : value (fun (_ : Fin n) (_ : Fin ν) => 0) = 0 := by simp [value]

theorem all_eval_add {l : List (Table n ν)} {x y : Sharing n ν} (hx : l.all (·.eval x = 0) = true) (hy : l.all (·.eval y = 0) = true) :
    l.all (·.eval (fun i p => x i p + y i p) = 0) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro c hc; rw [c.eval_add, hx c hc, hy c hc]; grind
theorem all_eval_map {φ : K → K} (h : Additive φ) {l : List (Table n ν)} {x : Sharing n ν} (hx : l.all (·.eval x = 0) = true) :
    l.all (·.eval (fun i p => φ (x i p)) = 0) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro c hc; rw [c.eval_map h, hx c hc, h.zero]

theorem add_add_cancel (x y : Sharing n ν) : (fun i p => (x i p + y i p) + y i p) = x := by funext i p; grind

theorem countP_val (p : Nat → Bool) : (finRange n).countP (fun i => p i.val) = (range n).countP p := by
  have : (finRange n).map Fin.val = range n := List.ext_getElem (by simp) (by simp)
  rw [← this, List.countP_map]; rfl

namespace Scheme
variable {S : Scheme n}

theorem valid_zero : S.valid (fun _ _ => 0) = true := by simp [valid]
theorem valid_add {x y} (hx : S.valid x = true) (hy : S.valid y = true) : S.valid (fun i p => x i p + y i p) = true := all_eval_add hx hy
theorem valid_map {φ : K → K} (h : Additive φ) {x} (hx : S.valid x = true) : S.valid (fun i p => φ (x i p)) = true := all_eval_map h hx
theorem lowDegree_add {x y} (hx : S.lowDegree x = true) (hy : S.lowDegree y = true) : S.lowDegree (fun i p => x i p + y i p) = true :=
  all_eval_add hx hy
theorem lowDegree_add_iff {x y} (hy : S.lowDegree y = true) : S.lowDegree (fun i p => x i p + y i p) = S.lowDegree x := by
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, (lowDegree_add · hy)⟩
  have := lowDegree_add h hy; rwa [add_add_cancel] at this

theorem recovered_add (H : Members n) (x y) : S.recovered H (fun i p => x i p + y i p) = fun i p => S.recovered H x i p + S.recovered H y i p := by
  funext i p; exact Table.eval_add ..
theorem recovered_map {φ : K → K} (h : Additive φ) (H : Members n) (x) :
    S.recovered H (fun i p => φ (x i p)) = fun i p => φ (S.recovered H x i p) := by
  funext i p; exact Table.eval_map h ..
theorem packed_add (x y : Fin S.ν → Sharing n S.ν) :
    S.packed (fun k i p => x k i p + y k i p) = fun i q => S.packed x i q + S.packed y i q := by
  funext i q; exact Table.eval_add (S.pack i q) (x · i) (y · i)
theorem packed_congr {x y : Fin S.ν → Sharing n S.ν} {i} (h : ∀ k, x k i = y k i) : S.packed x i = S.packed y i := by
  funext q; simp only [packed, h]

variable {Q : Members n}

theorem LawsFor.recovered_congr (l : S.LawsFor Q) {x y} (h : ∀ i, Q i = true → x i = y i) : S.recovered Q x = S.recovered Q y := by
  funext i p
  refine Table.eval_congr _ fun j q e => ?_
  cases hj : Q j
  · rw [l.recoverReads i p j q hj] at e; cases e
  · rw [h j hj]
theorem LawsFor.scale_outside (l : S.LawsFor Q) (v) {i} (h : Q i = false) (p) : (S.one Q).scale v i p = 0 := by
  simp [Table.scale, l.oneOutside i p h]
/-- Vectors of low degree that agree on Q are equal. -/
theorem LawsFor.lowDegree_ext (l : S.LawsFor Q) {x y} (hx : S.lowDegree x = true) (hy : S.lowDegree y = true)
    (h : ∀ i, Q i = true → x i = y i) : x = y := by
  have := l.degree _ (lowDegree_add hx hy) fun i hi => by funext p; rw [h i hi]; grind
  funext i p; have := congrFun (congrFun this i) p; grind
/-- Packed multiples of 1^Q. -/
theorem Laws.packed_one (L : S.Laws) (l : S.LawsFor Q) (h : Fin S.ν → K) :
    S.lowDegree (S.packed fun k => (S.one Q).scale (h k)) = true ∧ (∀ k, (S.unpack k).eval (S.packed fun k => (S.one Q).scale (h k)) = h k) ∧
    ∀ i, Q i = false → ∀ q, S.packed (fun k => (S.one Q).scale (h k)) i q = 0 := by
  have := L.pack (fun k => (S.one Q).scale (h k)) fun k => (l.one _).1
  refine ⟨this.1, fun k => (this.2 k).trans (l.one _).2, fun i hi q => ?_⟩
  have e : (fun k => (S.one Q).scale (h k) i) = fun _ _ => 0 := by funext k p; exact l.scale_outside _ hi p
  simp only [packed, e, Table.eval_zero]

theorem codeword_add {x y} (hx : S.codeword x = true) (hy : S.codeword y = true) : S.codeword (fun i p => x i p + y i p) = true :=
  all_eval_add hx hy
/-- Codewords that agree on Q are equal. -/
theorem LawsFor.codeword_ext (l : S.LawsFor Q) {x y} (hx : S.codeword x = true) (hy : S.codeword y = true)
    (h : ∀ i, Q i = true → x i = y i) : x = y := by
  have := l.codeword _ (codeword_add hx hy) fun i hi => by funext p; rw [h i hi]; grind
  funext i p; have := congrFun (congrFun this i) p; grind
theorem extended_congr {x y : Fin (S.d + 1) → Sharing n S.ν} {i} (j) (h : ∀ m, x m i = y m i) : S.extended x j i = S.extended y j i := by
  funext q; simp only [extended, h]

theorem Laws.court_self (L : S.Laws) (i : Fin n) : S.court i i = true := by
  have := L.minority
  simp only [court, decide_eq_true_eq, Nat.add_sub_cancel_left, Nat.mod_self]; omega
theorem Laws.court_size (_ : S.Laws) (j : Fin n) : (S.court j).size = n - S.d := by
  have hj := j.isLt
  have key (N) (hN : N ≤ n) : (range N).countP (fun i => (i + n - j.val) % n < n - S.d) =
      (min N (j.val + (n - S.d)) - j.val) + min N (j.val + (n - S.d) - n) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.countP_append, ih (by omega), List.countP_singleton]
      by_cases c : N < j.val
      · rw [Nat.mod_eq_of_lt (by omega)]; split <;> simp_all <;> omega
      · rw [show N + n - j.val = N - j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; split <;> simp_all <;> omega
  have := key n (Nat.le_refl _)
  rw [← countP_val] at this
  exact this.trans (by omega)
theorem Laws.forCourt (L : S.Laws) (j : Fin n) : S.LawsFor (S.court j) := L.sets _ (L.court_size j)
theorem Laws.batch_pos (L : S.Laws) : 0 < S.batch := Nat.mul_pos L.planes (Nat.succ_pos _)

end Scheme

theorem firstHonest_honest {C : Members n} {k i} (h : firstHonest C k i = true) : C i = false := by
  simp only [firstHonest, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
theorem firstHonest_size {C : Members n} {k} (h : C.size + k ≤ n) : (firstHonest C k).size = k := by
  let c (i : Nat) : Bool := if h : i < n then C ⟨i, h⟩ else true
  have ec (i : Fin n) : C i = c i.val := by simp [c]
  have below (N M) (h : N ≤ M) : (range M).countP (fun j => j < N ∧ c j = false) = (range N).countP (!c ·) := by
    induction h with
    | refl => exact List.countP_congr fun j hj => by simp [List.mem_range.1 hj]
    | step l ih => rw [List.range_succ, List.countP_append, ih, List.countP_singleton, ite_eq_right]; rfl; have : N ≤ _ := l; simp; omega
  have key (N) (hN : N ≤ n) : (range N).countP (fun i => !c i && (range n).countP (fun j => j < i ∧ c j = false) < k) =
      min ((range N).countP (!c ·)) k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.countP_append, List.countP_append, ih (by omega), List.countP_singleton, List.countP_singleton,
        below N n (by omega)]
      cases c N <;> simp <;> (try split) <;> omega
  have all : (range n).countP c + (range n).countP (!c ·) = n := by
    have := List.length_eq_countP_add_countP c (l := range n)
    simp only [List.length_range] at this
    refine Eq.trans ?_ this.symm; congr 2; funext i; simp
  have s : C.size = (range n).countP c := by rw [← countP_val]; exact List.countP_congr fun i _ => by rw [ec]
  have := key n (Nat.le_refl _)
  rw [← countP_val] at this
  refine Eq.trans (List.countP_congr fun i _ => ?_) (this.trans (by omega))
  rw [← countP_val]; simp only [firstHonest, ec, Fin.lt_def]

/-! ## Messages by keys -/

theorem readKey_map (keys : List (Key ν)) (f : Key ν → K) (key) : readKey keys (keys.map f) key = if key ∈ keys then f key else 0 := by
  unfold readKey
  split
  · next h =>
    have := List.idxOf_lt_length_iff.2 h
    simp [List.getD, this]
  · rfl
theorem readKey_of_mem {keys : List (Key ν)} {key} (h : key ∈ keys) (f : Key ν → K) : readKey keys (keys.map f) key = f key := by
  rw [readKey_map, ite_eq_left h]
@[simp] theorem readKey_nil (x : Msg) (key : Key ν) : readKey [] x key = 0 := rfl

/-- The steps whose messages are vectors of shares or entries. -/
def Op.reveals : Op n → Bool | .gamma .. | .toss .. | .verify .. | .opening .. | .give .. | .spread _ => true | _ => false
def Op.isSpread : Op n → Bool | .spread _ => true | _ => false

theorem Op.isSpread_false {op : Op n} : op.isSpread = false ↔ ∀ o, op ≠ .spread o := by cases op <;> simp [isSpread]
theorem Op.reveals_of_parts {op : Op n} (h : op.parts = true) : op.reveals = true := by cases op <;> first | rfl | cases h
theorem Op.not_spread_of_parts {op : Op n} (h : op.parts = true) : op.isSpread = false := by cases op <;> first | rfl | cases h

namespace Committee
variable (G : Committee n)

theorem keys_of_reveals {op : Op n} (h : op.reveals = true) (i j) :
    G.keys op i j = (range (G.groups j op)).flatMap fun g => (finRange G.ν).map (.plane g) := by
  cases op <;> first | rfl | cases h
theorem shows_of_not_reveals {op : Op n} (h : op.reveals = false) (j) : G.shows j op = 0 := by
  cases op <;> first | rfl | cases h
theorem plane_mem {op : Op n} (h : op.reveals = true) (i j g p) : Key.plane g p ∈ G.keys op i j ↔ g < G.groups j op := by
  simp [G.keys_of_reveals h]
theorem width_single {op : Op n} (h : op.parts = false) (s : op.isSpread = false) : G.width op = G.ν := by
  cases op <;> simp_all [width, Op.isSpread]
theorem width_parts {op : Op n} (h : op.parts = true) : G.width op = G.scheme.batch := by simp [width, h]
theorem width_spread (op : Op n) : G.width (.spread op) = G.scheme.batch := by simp [width]
theorem width_pos (L : G.scheme.Laws) (op : Op n) : 0 < G.width op := by
  have a := L.batch_pos; have b : 0 < G.ν := L.planes
  unfold width; split <;> split <;> assumption
theorem shows_spread (j) (op : Op n) : G.shows j (.spread op) = G.shows j op := rfl
theorem groups_spread (j) {op : Op n} (h : op.parts = true) : G.groups j (.spread op) = G.groups j op := by
  simp only [groups, width_spread, G.width_parts h, shows_spread]
theorem lt_groups' (L : G.scheme.Laws) {j op k} (h : k < G.shows j op) : k / G.width op < G.groups j op := by
  have := G.width_pos L op
  unfold groups
  have e := Nat.div_mul_le_self k (G.width op)
  refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le this).2 ?_)
  rw [Nat.succ_mul]; omega
theorem lt_groups (L : G.scheme.Laws) {j op k} (np : op.parts = false) (ns : op.isSpread = false) (h : k < G.shows j op) :
    k / G.ν < G.groups j op := G.width_single np ns ▸ G.lt_groups' L h
theorem length_chunks {w} (f : Nat → List K) (h : ∀ g, (f g).length = w) (N) : ((range N).flatMap f).length = N * w := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]; simp [h]
theorem getElem?_chunks {w} (f : Nat → List K) (h : ∀ g, (f g).length = w) {N g k} (hg : g < N) (hk : k < w) :
    ((range N).flatMap f)[g * w + k]? = (f g)[k]? := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases e : g = N
    · subst e; rw [List.getElem?_append_right (by rw [length_chunks f h]; omega), length_chunks f h]; simp
    · have l : (g + 1) * w ≤ N * w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at l
      rw [List.getElem?_append_left (by rw [length_chunks f h]; omega), ih (by omega)]
theorem flatMap_finRange {a} (f : Fin (a + 1) → List K) :
    (finRange (a + 1)).flatMap f = (range (a + 1)).flatMap fun m => f ⟨m % (a + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  have : (finRange (a + 1)).map Fin.val = range (a + 1) := List.ext_getElem (by simp) (by simp)
  rw [← this, List.flatMap_map, List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun m _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt m.isLt).symm))
theorem length_blocks (f : Nat → Fin ν → K) (N) : ((range N).flatMap fun g => (finRange ν).map (f g)).length = N * ν := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.succ_mul]; simp
theorem getElem?_blocks (f : Nat → Fin ν → K) {N g} (h : g < N) (k : Fin ν) :
    ((range N).flatMap fun g => (finRange ν).map (f g))[g * ν + k.val]? = some (f g k) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    have := k.isLt
    by_cases e : g = N
    · subst e; rw [List.getElem?_append_right (by rw [length_blocks]; omega), length_blocks]; simp
    · have l : (g + 1) * ν ≤ N * ν := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at l
      rw [List.getElem?_append_left (by rw [length_blocks]; omega), ih (by omega)]
theorem length_chunk {op : Op n} (ns : op.isSpread = false) (y : Sharing n G.ν) :
    (if op.parts then (finRange _).flatMap fun m => (finRange G.ν).map fun k => (G.scheme.decode m k).eval y
      else (finRange G.ν).map (G.scheme.unpacked y)).length = G.width op := by
  cases h : op.parts
  · simp [G.width_single h ns]
  · rw [G.width_parts h, ite_eq_left rfl, flatMap_finRange, length_chunks (w := G.ν) _ (by simp), Scheme.batch, Nat.mul_comm]
theorem length_values (L : G.scheme.Laws) (i) {op} (ns : op.isSpread = false) (inbox) : (G.values i op inbox).length = G.shows i op := by
  have := G.width_pos L op
  have e := Nat.div_add_mod' (G.shows i op + G.width op - 1) (G.width op)
  have l := Nat.mod_lt (G.shows i op + G.width op - 1) this
  rw [values, List.length_take, length_chunks _ fun g => G.length_chunk ns _, groups]
  exact Nat.min_eq_left (by omega)
theorem getD_values (L : G.scheme.Laws) (i) {op} (np : op.parts = false) (ns : op.isSpread = false) (inbox) {k} (h : k < G.shows i op) :
    (G.values i op inbox).getD k 0 = (G.scheme.unpack ⟨k % G.ν, Nat.mod_lt _ L.planes⟩).eval (inbox.group (k / G.ν)) := by
  have := getElem?_blocks (fun g k => G.scheme.unpacked (inbox.group g) k) (G.lt_groups L np ns h) ⟨k % G.ν, Nat.mod_lt _ L.planes⟩
  rw [Nat.div_add_mod'] at this
  rw [values, List.getD, List.getElem?_take_of_lt h]
  simp only [np, Bool.false_eq_true, ite_false]
  exact congrArg (·.getD 0) this
theorem split_batch (L : G.scheme.Laws) (k) :
    (k / G.scheme.batch * (G.scheme.d + 1) + k % G.scheme.batch / G.ν % (G.scheme.d + 1)) * G.ν + k % G.scheme.batch % G.ν = k := by
  have l : k % G.scheme.batch / G.ν < G.scheme.d + 1 := Nat.div_lt_of_lt_mul (Nat.mod_lt _ L.batch_pos)
  have a := Nat.div_add_mod' k G.scheme.batch
  have b := Nat.div_add_mod' (k % G.scheme.batch) G.ν
  have c : k / G.scheme.batch * (G.scheme.d + 1) * G.ν = k / G.scheme.batch * G.scheme.batch := by
    rw [Nat.mul_assoc, Nat.mul_comm (G.scheme.d + 1)]; rfl
  rw [Nat.mod_eq_of_lt l, Nat.add_mul, c]; omega
theorem getD_values_parts (L : G.scheme.Laws) (i) {op} (hp : op.parts = true) (inbox) {k} (h : k < G.shows i op) :
    (G.values i op inbox).getD k 0 = (G.scheme.decode ⟨k % G.scheme.batch / G.ν % (G.scheme.d + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      ⟨k % G.scheme.batch % G.ν, Nat.mod_lt _ L.planes⟩).eval (inbox.group (k / G.scheme.batch)) := by
  have ns := Op.not_spread_of_parts hp
  have l : k % G.scheme.batch / G.ν < G.scheme.d + 1 := Nat.div_lt_of_lt_mul (Nat.mod_lt _ L.batch_pos)
  have a := getElem?_chunks _ (fun g => G.length_chunk ns (inbox.group g)) (G.lt_groups' L h) (Nat.mod_lt k (G.width_pos L op))
  rw [Nat.div_add_mod'] at a
  rw [values, List.getD, List.getElem?_take_of_lt h, a, ite_eq_left hp, flatMap_finRange, G.width_parts hp]
  have b := getElem?_blocks (fun m (q : Fin G.ν) => (G.scheme.decode ⟨m % (G.scheme.d + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ q).eval
    (inbox.group (k / G.scheme.batch))) l ⟨k % G.scheme.batch % G.ν, Nat.mod_lt _ L.planes⟩
  rw [Nat.div_add_mod'] at b
  exact congrArg (·.getD 0) b
theorem values_congr (i op) {a b : Inbox n G.ν} (h : ∀ g, g < G.groups i op → a.group g = b.group g) : G.values i op a = G.values i op b := by
  unfold values
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun g hg => by rw [h g (List.mem_range.1 hg)])
theorem getD_values_of_le (_ : G.scheme.Laws) (i op inbox) {k} (h : G.shows i op ≤ k) : (G.values i op inbox).getD k 0 = 0 := by
  have : (G.values i op inbox).length ≤ k := Nat.le_trans (List.length_take_le ..) h
  simp [List.getD, List.getElem?_eq_none this]

end Committee

theorem Me.lowDegree_of_accepts {G : Committee n} {me : Me G} {op inbox} (h : me.accepts op inbox = true) (np : op.parts = false) {g}
    (hg : g < G.groups me.i op) : G.scheme.lowDegree (inbox.group g) = true := by
  simp only [Me.accepts, Bool.and_eq_true, List.all_eq_true, List.mem_range, np] at h
  exact h.1 g hg
theorem Me.codeword_of_accepts {G : Committee n} {me : Me G} {op inbox} (h : me.accepts op inbox = true) (hp : op.parts = true) {g}
    (hg : g < G.groups me.i op) : G.scheme.codeword (inbox.group g) = true := by
  simp only [Me.accepts, Bool.and_eq_true, List.all_eq_true, List.mem_range, hp] at h
  exact h.1 g hg

theorem Me.content_of_reveals {G : Committee n} (me : Me G) {op : Op n} (h : op.reveals = true) (j g p) :
    me.content op j (.plane g p) = me.reveal op j (me.secrets j op) (.plane g p) := by
  cases op <;> first | rfl | cases h
theorem Me.reveal_single {G : Committee n} (me : Me G) {op : Op n} (np : op.parts = false) (ns : op.isSpread = false) (j xs g q) :
    me.reveal op j xs (.plane g q) = me.packed xs g q := by
  cases op <;> simp_all [Me.reveal, Op.isSpread]
theorem Me.reveal_parts {G : Committee n} (me : Me G) {op : Op n} (hp : op.parts = true) (j xs g q) :
    me.reveal op j xs (.plane g q) = me.entry g q := by
  cases op <;> simp_all [Me.reveal, Op.parts]
theorem Me.reveal_spread {G : Committee n} (me : Me G) (op : Op n) (j xs g q) :
    me.reveal (.spread op) j xs (.plane g q) = (G.scheme.extend j q).eval fun m => me.packed xs (g * (G.scheme.d + 1) + m) := rfl

theorem Source.pads_zero {G : Committee n} (s : Source G) (pool) : s.pads 0 pool = pool.plus := by
  funext r b j k; simp [Source.pads]
theorem Source.receive_zero {G : Committee n} (s : Source G) (pool inbox) : s.receive 0 pool inbox = pool := by
  cases pool; simp only [Source.receive, pads_zero]; congr 1; funext r b j k; simp
theorem Me.drawn_none {G : Committee n} (me : Me G) {op : Op n} (d : op.draws = []) (z : op.batches = 0) (inbox) :
    me.drawn op inbox = me.toLocal := by
  simp only [Me.drawn, d, z, Source.receive_zero]; rfl

/-! ## The completed run -/

namespace Full
variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

@[simp] theorem me_i (r i) : (F.me r i).i = i := rfl
@[simp] theorem me_toLocal (r i) : (F.me r i).toLocal = F.state r i := rfl
@[simp] theorem me_toSource (r i) : (F.me r i).toSource = F.source r i := rfl

theorem H_honest {i} (h : F.H i = true) : F.Honest i := firstHonest_honest h
theorem H_of_corrupt {i} (h : F.corrupt i = true) : F.H i = false := by simp [H, firstHonest, h]
theorem H_size (L : G.scheme.Laws) (few : F.corrupt.size ≤ G.scheme.d) : F.H.size = n - G.scheme.d :=
  firstHonest_size (by have := L.minority; omega)
theorem Good.lawsH (g : F.Good C P D) : G.scheme.LawsFor F.H := g.laws.sets _ (H_size g.laws g.few)
theorem Good.exists_H (g : F.Good C P D) : ∃ i, F.H i = true := by
  have h := H_size g.laws g.few
  have := g.laws.minority
  obtain ⟨i, -, hi⟩ := List.countP_pos_iff.1 (show 0 < F.H.size by omega)
  exact ⟨i, hi⟩

theorem worth_add (x y) : F.worth (fun i p => x i p + y i p) = F.worth x + F.worth y := by
  rw [worth, Scheme.recovered_add, value_add]; rfl
theorem worth_map {φ : K → K} (h : Additive φ) (x) : F.worth (fun i p => φ (x i p)) = φ (F.worth x) := by
  rw [worth, Scheme.recovered_map h, value_map h]; rfl
@[simp] theorem worth_zero : F.worth (fun _ _ => 0) = 0 := by
  have := worth_add (F := F) (fun _ _ => 0) (fun _ _ => 0)
  have e : (fun (_ : Fin n) (_ : Fin G.ν) => (0 : K) + 0) = fun _ _ => 0 := by funext _ _; grind
  rw [e] at this; grind
theorem Good.worth_congr (g : F.Good C P D) {x y} (h : ∀ i, F.Honest i → x i = y i) : F.worth x = F.worth y := by
  rw [worth, worth, g.lawsH.recovered_congr fun i hi => h i (H_honest hi)]
theorem Good.worth_valid (g : F.Good C P D) {y} (h : G.scheme.valid y = true) : F.worth y = value y := by
  rw [worth, g.lawsH.recover y h]
theorem Good.worth_ext (g : F.Good C P D) {x y} (h : G.scheme.valid y = true) (e : ∀ i, F.Honest i → x i = y i) : F.worth x = value y :=
  (g.worth_congr e).trans (g.worth_valid h)
theorem Good.worth_one (g : F.Good C P D) (v) : F.worth ((G.scheme.one F.H).scale v) = v :=
  (g.worth_valid (g.lawsH.one v).1).trans (g.lawsH.one v).2
theorem Good.worth_unit (g : F.Good C P D) (v) : F.worth (G.scheme.unit.scale v) = v :=
  (g.worth_valid (g.laws.unit v).1).trans (g.laws.unit v).2
theorem Good.worth_mem (g : F.Good C P D) (A : Subfield) {x} (h : ∀ i, F.Honest i → ∀ p, A.proj (x i p) = x i p) :
    A.proj (F.worth x) = F.worth x := by
  rw [← worth_map (additive_proj A)]; exact g.worth_congr fun i hi => funext (h i hi)
/-- Honest shares that differ by a multiple of 1^H. -/
theorem Good.worth_shift (g : F.Good C P D) {x y v} (h : ∀ i, F.Honest i → ∀ p, x i p = y i p + (G.scheme.one F.H).scale v i p) :
    F.worth x = F.worth y + v := by
  rw [g.worth_congr (y := fun i p => y i p + (G.scheme.one F.H).scale v i p) fun i hi => funext (h i hi), worth_add, g.worth_one]

theorem Consistent.of_valid {y} (h : G.scheme.valid y = true) : F.Consistent y := ⟨y, h, fun _ _ => rfl⟩
theorem Consistent.zero : F.Consistent fun _ _ => 0 := .of_valid Scheme.valid_zero
theorem Consistent.congr {x y} (h : F.Consistent x) (e : ∀ i, F.Honest i → y i = x i) : F.Consistent y :=
  h.imp fun _ h => ⟨h.1, fun i hi => (e i hi).trans (h.2 i hi)⟩
theorem Consistent.add {x y} (hx : F.Consistent x) (hy : F.Consistent y) : F.Consistent fun i p => x i p + y i p := by
  obtain ⟨a, va, ea⟩ := hx; obtain ⟨b, vb, eb⟩ := hy
  exact ⟨_, Scheme.valid_add va vb, fun i hi => by funext p; simp only [ea i hi, eb i hi]⟩
theorem Consistent.map {φ : K → K} (h : Additive φ) {x} (hx : F.Consistent x) : F.Consistent fun i p => φ (x i p) := by
  obtain ⟨a, va, ea⟩ := hx
  exact ⟨_, Scheme.valid_map h va, fun i hi => by funext p; simp only [ea i hi]⟩
theorem Good.consistent_one (g : F.Good C P D) (v) : F.Consistent ((G.scheme.one F.H).scale v) := .of_valid (g.lawsH.one v).1
theorem Good.consistent_unit (g : F.Good C P D) (v) : F.Consistent (G.scheme.unit.scale v) := .of_valid (g.laws.unit v).1
theorem Good.consistent_shift (g : F.Good C P D) {x y v} (h : ∀ i, F.Honest i → ∀ p, x i p = y i p + (G.scheme.one F.H).scale v i p) :
    F.Consistent x ↔ F.Consistent y :=
  ⟨fun c => (c.add (g.consistent_one v)).congr fun i hi => by funext p; rw [h i hi]; grind,
   fun c => (c.add (g.consistent_one v)).congr fun i hi => funext (h i hi)⟩
/-- The valid extension of a consistent sharing is the recovered one. -/
theorem Good.consistent_iff (g : F.Good C P D) {x} : F.Consistent x ↔
    G.scheme.valid (G.scheme.recovered F.H x) = true ∧ ∀ i, F.Honest i → x i = G.scheme.recovered F.H x i := by
  refine ⟨fun ⟨y, v, e⟩ => ?_, fun h => ⟨_, h⟩⟩
  rw [g.lawsH.recovered_congr fun i hi => e i (H_honest hi), g.lawsH.recover y v]; exact ⟨v, e⟩
/-- If honest shares move by multiples of 1^H, the local products of H move by the change of the product. -/
theorem Good.product_shift (g : F.Good C P D) {x y x' y' u v} (hx : F.Consistent x) (hy : F.Consistent y)
    (ex : ∀ i, F.Honest i → ∀ p, x' i p = x i p + (G.scheme.one F.H).scale u i p)
    (ey : ∀ i, F.Honest i → ∀ p, y' i p = y i p + (G.scheme.one F.H).scale v i p) :
    (sum fun i => times (F.H i) (dot (x' i) (y' i) + dot (x i) (y i))) = F.worth x' * F.worth y' + F.worth x * F.worth y := by
  obtain ⟨a, va, ea⟩ := hx; obtain ⟨b, vb, eb⟩ := hy
  have l := g.lawsH
  have va' := Scheme.valid_add va (l.one u).1
  have vb' := Scheme.valid_add vb (l.one v).1
  rw [g.worth_ext va ea, g.worth_ext vb eb, g.worth_ext va' fun i hi => by funext p; rw [ex i hi, ea i hi],
    g.worth_ext vb' fun i hi => by funext p; rw [ey i hi, eb i hi], ← g.laws.product _ _ va vb, ← g.laws.product _ _ va' vb', ← sum_add]
  refine sum_congr fun i => ?_
  cases hi : F.H i
  · simp only [times_false, l.scale_outside _ hi]
    have (c : Share G.ν) : (fun p => c p + 0) = c := by funext p; grind
    rw [this, this]; grind
  · have h := H_honest hi
    rw [times_true, ← ea i h, ← eb i h, funext (ex i h), funext (ey i h)]
/-- The sum of the planes of H in a multiple of 1^H. -/
theorem Good.sum_one (g : F.Good C P D) (v) : (sum fun i => times (F.H i) (sum ((G.scheme.one F.H).scale v i))) = v := by
  refine Eq.trans (sum_congr fun i => ?_) (g.lawsH.one v).2
  cases hi : F.H i
  · rw [times_false, sum_eq_zero (g.lawsH.scale_outside v hi)]
  · rfl

theorem state_succ' (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl
theorem state_succ {i} (_ : F.Honest i) (r) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl
theorem message_honest {r i j} (h : F.Honest i) (f : F.forces r j = false) : F.message r i j = (F.me r i).message (F.op r) j := by
  simp [message, messageOf, h, f]
theorem message_corrupt {r i j} (h : F.corrupt i = true) : F.message r i j = F.got r i j := by simp [message, messageOf, h]
theorem message_forced {r i j} (h : F.Honest i) (f : F.forces r j = true) : F.message r i j =
    (G.keys (F.op r) i j).map ((F.me r i).reveal (F.op r) j <| (G.targets F.out j (F.op r)).mapIdx fun k v p =>
      F.secret r j k i p + (G.scheme.one F.H).scale (v + F.worth (F.secret r j k)) i p) := by
  simp only [message, messageOf, h, f, ite_true, Bool.false_eq_true, ite_false]; rfl
theorem forces_of_not_opening {r} (h : (F.op r).isOpening = false) (j) : F.forces r j = false := by
  unfold forces; split <;> simp_all [Op.isOpening, Op.core]
theorem update_spread (me : Me G) (op : Op n) (inbox) :
    me.update (.spread op) inbox = { me.toLocal with entry := fun g => G.scheme.unpacked (inbox.group g) } := by
  simp only [Me.update, me.drawn_none (op := .spread op) rfl rfl]
theorem state_spread {r o} (h : F.op r = .spread o) (i) :
    F.state (r + 1) i = { F.state r i with entry := fun g => G.scheme.unpacked ((F.inbox r i).group g) } := by
  rw [state_succ', h, update_spread]; rfl
theorem accepts_of_passes {r i} (h : F.passes r i = true) : (F.me r i).accepts (F.op r) (F.inbox r i) = true :=
  (Bool.and_eq_true_iff.1 h).2
theorem inbox_honest {r i j} (h : F.Honest j) (f : F.forces r i = false) (key) :
    F.inbox r i j key = if key ∈ G.keys (F.op r) j i then (F.me r j).content (F.op r) i key else 0 := by
  rw [inbox, message_honest h f]; exact readKey_map ..
theorem length_message {r i j} (h : F.Honest i) : (F.message r i j).length = (G.keys (F.op r) i j).length := by
  cases f : F.forces r j
  · simp [message_honest h f, Me.message, source]
  · simp [message_forced h f]
/-- The length test concerns only the corrupt members' messages. -/
theorem wellFormed_iff (r i) : G.wellFormed (F.op r) i (F.message r · i) = true ↔
    ∀ c, F.corrupt c = true → G.link (F.op r) c i = true → (F.got r c i).length = (G.keys (F.op r) c i).length := by
  simp only [Committee.wellFormed, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨fun h c hc l => ?_, fun h j => ?_⟩
  · rcases h c with e | e
    · rw [l] at e; cases e
    · rwa [message_corrupt hc] at e
  · cases hc : F.corrupt j
    · exact .inr (length_message hc)
    · cases l : G.link (F.op r) j i
      · exact .inl rfl
      · exact .inr (by rw [message_corrupt hc]; exact h j hc l)

/-! ## Reveals -/

/-- What honest members reveal to j as value number k: the secret, or in a forced opening the shifted secret. -/
def shown (F : Full G) (r : Nat) (j : Fin n) (k : Nat) : Sharing n G.ν := fun i p =>
  if F.forces r j then (G.targets F.out j (F.op r))[k]?.elim 0 fun v =>
    F.secret r j k i p + (G.scheme.one F.H).scale (v + F.worth (F.secret r j k)) i p
  else F.secret r j k i p

theorem shown_unforced {r j} (f : F.forces r j = false) (k) : F.shown r j k = F.secret r j k := by funext i p; simp [shown, f]
theorem length_targets {r j} (f : F.forces r j = true) (out) : (G.targets out j (F.op r)).length = G.shows j (F.op r) := by
  unfold forces at f; split at f <;> simp_all [Committee.targets, Committee.shows]
theorem shown_forced {r j k} (f : F.forces r j = true) (h : k < G.shows j (F.op r)) (i p) : F.shown r j k i p =
    F.secret r j k i p + (G.scheme.one F.H).scale ((G.targets F.out j (F.op r)).getD k 0 + F.worth (F.secret r j k)) i p := by
  have := length_targets f F.out ▸ h
  simp [shown, f, List.getD, List.getElem?_eq_getElem this]
theorem shown_forced_of_le {r j k} (f : F.forces r j = true) (h : G.shows j (F.op r) ≤ k) : F.shown r j k = fun _ _ => 0 := by
  have := length_targets f F.out ▸ h
  funext i p; simp [shown, f, List.getElem?_eq_none this]

/-- What an honest member sends in a reveal, forced or not. -/
theorem group_reveal {r} (h : (F.op r).reveals = true) (i) {j g} (hj : F.Honest j) (hg : g < G.groups i (F.op r)) :
    ∃ xs, (∀ q, (F.inbox r i).group g j q = (F.me r j).reveal (F.op r) i xs (.plane g q)) ∧
      ∀ a, (F.me r j).packed xs a = G.scheme.packed (fun k => F.shown r i (a * G.ν + k)) j := by
  have mem q := (G.plane_mem h j i g q).2 hg
  cases f : F.forces r i
  · refine ⟨_, fun q => by rw [Inbox.group, inbox_honest hj f, ite_eq_left (mem q), Me.content_of_reveals _ h], fun a => ?_⟩
    simp only [shown_unforced f]; rfl
  · refine ⟨_, fun q => by rw [Inbox.group, inbox, message_forced hj f, readKey_of_mem (mem q)], fun a => ?_⟩
    funext q
    refine Table.eval_congr _ fun k p _ => ?_
    simp only [shown, f, ite_true, List.getD, List.getElem?_mapIdx]
    cases (G.targets F.out i (F.op r))[a * G.ν + k]? <;> rfl

/-- The honest part of a group, in a reveal in one round. -/
theorem group_honest {r} (h : (F.op r).reveals = true) (np : (F.op r).parts = false) (ns : (F.op r).isSpread = false) (i) {j g}
    (hj : F.Honest j) (hg : g < G.groups i (F.op r)) :
    (F.inbox r i).group g j = G.scheme.packed (fun k => F.shown r i (g * G.ν + k)) j := by
  obtain ⟨xs, a, b⟩ := group_reveal h i hj hg
  funext q; rw [a, Me.reveal_single _ np ns, b]
/-- In the first of two rounds. -/
theorem group_spread {r o} (h : F.op r = .spread o) (i) {j g} (hj : F.Honest j) (hg : g < G.groups i (F.op r)) :
    (F.inbox r i).group g j =
      G.scheme.extended (fun m => G.scheme.packed fun k => F.shown r i ((g * (G.scheme.d + 1) + m) * G.ν + k)) i j := by
  obtain ⟨xs, a, b⟩ := group_reveal (by rw [h]; rfl) i hj hg
  funext q; rw [a, h, Me.reveal_spread]; simp only [b]; rfl
/-- In the second. -/
theorem group_parts {r} (hp : (F.op r).parts = true) (i) {j g} (hj : F.Honest j) (hg : g < G.groups i (F.op r)) :
    (F.inbox r i).group g j = (F.state r j).entry g := by
  obtain ⟨xs, a, -⟩ := group_reveal (Op.reveals_of_parts hp) i hj hg
  funext q; rw [a, Me.reveal_parts _ hp]; rfl

theorem Good.consistent_shown (g : F.Good C P D) {r j k} (h : F.Consistent (F.secret r j k)) : F.Consistent (F.shown r j k) := by
  cases f : F.forces r j
  · rwa [shown_unforced f]
  · by_cases l : k < G.shows j (F.op r)
    · exact (g.consistent_shift fun i _ p => shown_forced f l i p).2 h
    · rw [shown_forced_of_le f (by omega)]; exact .zero
theorem Good.worth_shown (g : F.Good C P D) {r j k} (f : F.forces r j = true) (h : k < G.shows j (F.op r)) :
    F.worth (F.shown r j k) = (G.targets F.out j (F.op r)).getD k 0 := by
  rw [g.worth_shift fun i _ p => shown_forced f h i p]; grind

/-- A group of low degree is the packing of the valid extensions. -/
theorem Good.group_eq (g : F.Good C P D) {r i gr} (h : (F.op r).reveals = true) (np : (F.op r).parts = false)
    (ns : (F.op r).isSpread = false) (hg : gr < G.groups i (F.op r))
    (c : ∀ k, F.Consistent (F.shown r i k)) (low : G.scheme.lowDegree ((F.inbox r i).group gr) = true) :
    (F.inbox r i).group gr = G.scheme.packed fun k => G.scheme.recovered F.H (F.shown r i (gr * G.ν + k)) :=
  g.lawsH.lowDegree_ext low (g.laws.pack _ fun _ => (g.consistent_iff.1 (c _)).1).1 fun j hj =>
    (group_honest h np ns i (H_honest hj) hg).trans (Scheme.packed_congr fun _ => (g.consistent_iff.1 (c _)).2 j (H_honest hj))

/-- A member that accepts a reveal of consistent sharings obtains their values. -/
theorem Good.values_shown (g : F.Good C P D) {r i} (np : (F.op r).parts = false) (ns : (F.op r).isSpread = false)
    (c : ∀ k, F.Consistent (F.secret r i k)) (ok : F.passes r i = true) {k}
    (hk : k < G.shows i (F.op r)) : (G.values i (F.op r) (F.inbox r i)).getD k 0 = F.worth (F.shown r i k) := by
  have h : (F.op r).reveals = true := by
    cases e : (F.op r).reveals
    · rw [G.shows_of_not_reveals e] at hk; omega
    · rfl
  have hg := G.lt_groups g.laws np ns hk
  have c' k := g.consistent_shown (c k)
  rw [G.getD_values g.laws _ np ns _ hk, g.group_eq h np ns hg c' (Me.lowDegree_of_accepts (accepts_of_passes ok) np hg),
    (g.laws.pack _ fun _ => (g.consistent_iff.1 (c' _)).1).2]
  simp only [Nat.div_add_mod']; rfl
theorem Good.values_secret (g : F.Good C P D) {r i} (np : (F.op r).parts = false) (ns : (F.op r).isSpread = false) (f : F.forces r i = false) (c : ∀ k, F.Consistent (F.secret r i k))
    (ok : F.passes r i = true) {k} (hk : k < G.shows i (F.op r)) :
    (G.values i (F.op r) (F.inbox r i)).getD k 0 = F.worth (F.secret r i k) := by
  rw [g.values_shown np ns c ok hk, shown_unforced f]

/-- Inboxes whose groups differ by packed multiples of 1^H pass the degree test together, and their values differ by the multiples. -/
theorem Good.group_shift (g : F.Good C P D) {x y : Sharing n G.ν} {h : Fin G.ν → K}
    (e : ∀ j q, x j q = y j q + G.scheme.packed (fun k => (G.scheme.one F.H).scale (h k)) j q) :
    G.scheme.lowDegree x = G.scheme.lowDegree y ∧ ∀ k, (G.scheme.unpack k).eval x = (G.scheme.unpack k).eval y + h k := by
  have p := g.laws.packed_one g.lawsH h
  obtain rfl : x = _ := funext fun j => funext (e j)
  exact ⟨Scheme.lowDegree_add_iff p.1, fun k => by rw [Table.eval_add, p.2.1]⟩

theorem shows_public {op : Op n} (ng : ∀ x b, op ≠ .give x b) (ns : ∀ o, op ≠ .spread o) (i j) : G.shows i op = G.shows j op := by
  cases op <;> first | rfl | exact absurd rfl (ng _ _) | exact absurd rfl (ns _)
theorem public_reveal {r} (ng : ∀ x b, F.op r ≠ .give x b) (ns : ∀ o, F.op r ≠ .spread o) (i j) :
    G.shows i (F.op r) = G.shows j (F.op r) ∧ G.groups i (F.op r) = G.groups j (F.op r) ∧ F.shown r i = F.shown r j := by
  have s : G.shows i (F.op r) = G.shows j (F.op r) := shows_public ng ns i j
  refine ⟨s, by simp only [Committee.groups, s], ?_⟩
  funext k
  unfold shown forces secret
  cases e : F.op r <;> first | rfl | exact absurd e (ng _ _) | exact absurd e (ns _)
theorem public_spread {r o} (e : F.op r = .spread o) (hp : o.parts = true) (i j) :
    G.shows i (F.op r) = G.shows j (F.op r) ∧ G.groups i (F.op r) = G.groups j (F.op r) ∧ F.shown r i = F.shown r j ∧
    F.secret r i = F.secret r j := by
  have s : G.shows i (F.op r) = G.shows j (F.op r) := by rw [e]; cases o <;> first | rfl | cases hp
  refine ⟨s, by simp only [Committee.groups, s], ?_, ?_⟩
  · funext k; unfold shown forces secret; rw [e]; cases o <;> first | rfl | cases hp
  · funext k; unfold secret; rw [e]; cases o <;> first | rfl | cases hp

theorem Good.sameValues (g : F.Good C P D) (r i j) (_ : F.Honest i) (_ : F.Honest j) (ng : ∀ x b, F.op r ≠ .give x b)
    (ns : ∀ o, F.op r ≠ .spread o) (hi : F.passes r i = true) (hj : F.passes r j = true) :
    G.values i (F.op r) (F.inbox r i) = G.values j (F.op r) (F.inbox r j) := by
  obtain ⟨s, gr, sh⟩ := public_reveal ng ns i j
  replace hi := accepts_of_passes hi
  replace hj := accepts_of_passes hj
  cases h : (F.op r).reveals
  · simp [Committee.values, G.shows_of_not_reveals h]
  have e : G.values j (F.op r) (F.inbox r j) = G.values i (F.op r) (F.inbox r j) := by simp only [Committee.values, s, gr]
  rw [e]
  refine G.values_congr _ _ fun a ha => ?_
  cases hp : (F.op r).parts
  · have ns := Op.isSpread_false.2 ns
    refine g.lawsH.lowDegree_ext (Me.lowDegree_of_accepts hi hp ha) (Me.lowDegree_of_accepts hj hp (gr ▸ ha)) fun l hl => ?_
    rw [group_honest h hp ns i (H_honest hl) ha, group_honest h hp ns j (H_honest hl) (gr ▸ ha), sh]
  · refine g.lawsH.codeword_ext (Me.codeword_of_accepts hi hp ha) (Me.codeword_of_accepts hj hp (gr ▸ ha)) fun l hl => ?_
    rw [group_parts hp i (H_honest hl) ha, group_parts hp j (H_honest hl) (gr ▸ ha)]

/-- A member that passes the first round of a reveal of consistent sharings holds the right entry. -/
theorem Good.entry_eq (g : F.Good C P D) {r o j a} (e : F.op r = .spread o) (c : ∀ k, F.Consistent (F.shown r j k))
    (ok : F.passes r j = true) (ha : a < G.groups j (F.op r)) :
    (F.state (r + 1) j).entry a = G.scheme.unpacked (G.scheme.extended
      (fun m => G.scheme.packed fun k => G.scheme.recovered F.H (F.shown r j ((a * (G.scheme.d + 1) + m) * G.ν + k))) j) := by
  rw [state_spread e]
  refine congrArg G.scheme.unpacked (g.lawsH.lowDegree_ext (Me.lowDegree_of_accepts (accepts_of_passes ok) (by rw [e]; rfl) ha)
    ((g.laws.extend _ fun m => (g.laws.pack _ fun _ => (g.consistent_iff.1 (c _)).1).1).1 j) fun l hl => ?_)
  exact (group_spread e j (H_honest hl) ha).trans
    (Scheme.extended_congr j fun m => Scheme.packed_congr fun _ => (g.consistent_iff.1 (c _)).2 l (H_honest hl))

/-- A member that passes the second round obtains the values, if the members of H have passed the first. -/
theorem Good.values_parts (g : F.Good C P D) {r o i} (e : F.op r = .spread o) (e' : F.op (r + 1) = o) (hp : o.parts = true)
    (c : ∀ k, F.Consistent (F.secret r i k)) (first : ∀ j, F.H j = true → F.passes r j = true) (ok : F.passes (r + 1) i = true) {k}
    (hk : k < G.shows i o) : (G.values i (F.op (r + 1)) (F.inbox (r + 1) i)).getD k 0 = F.worth (F.shown r i k) := by
  have hp' : (F.op (r + 1)).parts = true := e' ▸ hp
  have hk' : k < G.shows i (F.op (r + 1)) := e' ▸ hk
  have ha : k / G.scheme.batch < G.groups i (F.op (r + 1)) := G.width_parts hp' ▸ G.lt_groups' g.laws hk'
  have c' k := g.consistent_shown (c k)
  have x := g.laws.extend (fun m => G.scheme.packed fun q => G.scheme.recovered F.H
    (F.shown r i ((k / G.scheme.batch * (G.scheme.d + 1) + m) * G.ν + q))) fun m => (g.laws.pack _ fun _ => (g.consistent_iff.1 (c' _)).1).1
  have gr := g.lawsH.codeword_ext (Me.codeword_of_accepts (accepts_of_passes ok) hp' ha) x.2.1 fun l hl => by
    obtain ⟨-, gl, sh, -⟩ := public_spread e hp l i
    rw [group_parts hp' i (H_honest hl) ha, g.entry_eq e (sh ▸ c') (first l hl) (by rw [gl, e, G.groups_spread i hp, ← e']; exact ha), sh]
  rw [G.getD_values_parts g.laws _ hp' _ hk', gr, x.2.2, Scheme.unpacked, (g.laws.pack _ fun _ => (g.consistent_iff.1 (c' _)).1).2]
  simp only [G.split_batch g.laws]; rfl

/-- What a step adds to the published list. -/
def added (op : Op n) (inbox : Inbox n G.ν) : Msg := match op with
  | .layer ps _ _ u => u.hashed.elements (Three.pack (Three.maskedOf ps) fun p => inbox.total p.field (.product p.name))
  | .reshare _ p _ s => (range (p.slots s).length).map fun k => inbox.total .big (.sum k)
  | _ => []

theorem update_published (me : Me G) (op inbox) : (me.update op inbox).published = me.published ++ added op inbox := by
  cases op <;> first | rfl | exact (List.append_nil _).symm
theorem length_added (op : Op n) (a b : Inbox n G.ν) : (added op a).length = (added op b).length := by cases op <;> simp [added, Layout.elements]
theorem update_pub (me : Me G) (op inbox) : (me.update op inbox).pub = fun m =>
    (named (Three.maskedOf op.products) m).elim (me.pub m) fun p => inbox.total p.field (.product p.name) := by
  cases op <;> rfl

theorem pack_inj {ps : List Product} {f g : Product → K} (h : Three.pack ps f = Three.pack ps g) : ∀ p ∈ ps, p.field.proj (f p) = p.field.proj (g p) := by
  induction ps with
  | nil => nofun
  | cons q ps ih =>
    rw [Three.pack_cons, Three.pack_cons] at h
    obtain ⟨a, b⟩ := List.append_inj h (by simp)
    exact List.forall_mem_cons.2 ⟨congrArg q.field.decode a, ih b⟩

theorem Good.keeps (g : F.Good C P D) {r ps king via u} (e : F.op r = .layer ps king via u) :
    u.hashed.Keeps (Three.packedSize (Three.maskedOf ps)) := by
  refine (g.valid.fits _ (Three.Paths.follow_branch C.listing F.out.opened)).hashed ps king via u ?_
  have p : F.path = C.settings.path P.inputs _ := g.path
  rw [← p, ← e]
  by_cases l : r < F.path.length
  · simp [opAt, l]
  · simp [op, opAt, Nat.le_of_not_lt l] at e

theorem published_eq (g : F.Good C P D) (r i j) (hi : F.Honest i) (hj : F.Honest j) (e : (F.state r i).published = (F.state r j).published) :
    (F.state r i).pub = (F.state r j).pub ∧
    ∀ s q p ps k, s < r → F.op s = .reshare q p ps k → ∀ m, m < (p.slots k).length →
      (F.inbox s i).total .big (.sum m) = (F.inbox s j).total .big (.sum m) := by
  induction r with
  | zero => exact ⟨rfl, nofun⟩
  | succ r ih =>
    rw [state_succ hi, state_succ hj, update_published, update_published] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e (length_added ..)
    obtain ⟨p1, p2⟩ := ih e1
    refine ⟨?_, fun s q p ps k hs o m hm => ?_⟩
    · rw [state_succ hi, state_succ hj, update_pub, update_pub]
      funext m
      cases o : named (Three.maskedOf (F.op r).products) m with
      | none => exact congrFun p1 m
      | some p =>
        have mem := List.mem_of_find?_eq_some o
        cases x : F.op r with
        | layer ps a b u =>
          rw [x] at e2 mem
          have mm (l : Inbox n G.ν) : p.field.proj (l.total p.field (.product p.name)) = l.total p.field (.product p.name) :=
            sum_mem _ fun _ => Subfield.proj_proj ..
          have := pack_inj (g.keeps x _ _ (Three.length_pack ..) (Three.length_pack ..) e2) p mem
          rwa [mm, mm] at this
        | _ => rw [x] at mem; cases mem
    · by_cases l : s < r
      · exact p2 s q p ps k l o m hm
      · obtain rfl : s = r := by omega
        rw [o] at e2; exact List.map_inj_left.1 e2 m (List.mem_range.2 hm)

end Full
end Faest.Shamir
