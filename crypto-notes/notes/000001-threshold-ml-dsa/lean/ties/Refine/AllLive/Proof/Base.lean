import Refine.AllLive.Statement.Reads
import Refine.Mldsa.Proof.Ntt
import Rust.Std.Spec
/-! # How vectors of the code read as vectors of the model, the numbers of the rows, and the value of a program -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix rq ri si vq centre1 norm1 read_spec set_get slice_set_get)
open Refine.Gauss (flat)
open AllLive (Row Kind rows V₀)

/-! ## Lists and loops -/
section Lists
variable {T : Type} [Inhabited T]
theorem get_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem ext_get {a b : List T} (hl : a.length = b.length) (h : ∀ j < a.length, a[j]! = b[j]!) : a = b :=
  List.ext_getElem hl fun j h1 h2 => by have := h j h1; rwa [getElem!_pos a j h1, getElem!_pos b j h2] at this
theorem replicate_get (n j : ℕ) (x : T) (h : j < n) : (List.replicate n x)[j]! = x := by
  rw [getElem!_pos _ j (by simpa using h), List.getElem_replicate]
theorem slice_index (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem vec_index (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
/-- A loop that writes place i of a list at turn i, with a value that meets P i, in any holder of lists. -/
theorem fill_list {σ : Type} (v : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (hb : b.val ≤ (v s).length)
    (hs : ∀ (i : Usize) it it' (x : σ), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (v x).length = (v s).length → (∀ j, a.val ≤ j → j < i.val → P j (v x)[j]!) →
      (∀ j, j < a.val ∨ i.val ≤ j → (v x)[j]! = (v s)[j]!) →
      body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set i.val u ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (v r).length = (v s).length ∧ (∀ j, a.val ≤ j → j < b.val → P j (v r)[j]!) ∧
      ∀ j, j < a.val ∨ b.val ≤ j → (v r)[j]! = (v s)[j]! ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (v x).length = (v s).length ∧ (∀ j, a.val ≤ j → j < k → P j (v x)[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → (v x)[j]! = (v s)[j]!) _ a b s hab ⟨le_rfl, rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, hl, h1, h2⟩
    refine spec_mono (hs i it it' x h0 hi e hl h1 h2) ?_
    rintro _ ⟨y, u, hu, hy, rfl⟩
    refine ⟨_, rfl, by omega, by rw [hy, List.length_set, hl], fun j hj hj' => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c
      exacts [c ▸ hu, h1 j hj (by omega)]
    · rw [hy, get_set _ _ _ _ (by omega), if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨-, hl, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hl, h1, h2⟩
end Lists
theorem bytes_getD (l : List U8) (j : ℕ) : (bytes l).getD j 0 = byte l[j]! := by
  simp only [bytes, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
theorem part_apply (b : Bytes) (a n : ℕ) (i : Fin n) : part b a n i = b.getD (a + i.val) 0 := by
  simp [part, fix, List.getD_eq_getElem?_getD]

/-! ## Vectors -/
/-- Signed word p of a run of polynomials. The first n polynomials as one vector are Refine.Gauss.flat n v. -/
def int (v : List SignedPoly) (p : ℕ) : ℤ := ((v[p / 256]!).val[p % 256]!).val
theorem flat_apply (n : ℕ) (v : List SignedPoly) (i : Fin (n * 256)) : flat n v i = int v i.val := rfl
/-- The code's pair x has 5 and 6 polynomials and holds the integers of p. -/
structure IsPair (x : piece.Pair) (p : Pair) : Prop where
  one : x.one.val.length = 5
  two : x.two.val.length = 6
  fst : flat 5 x.one.val = p.1
  snd : flat 6 x.two.val = p.2
/-- The bytes l are the bits f, one byte each. -/
def IsBits {K : ℕ} (l : List U8) (f : Fin K → Bool) : Prop := l.length = K ∧ ∀ k : Fin K, (l[k.val]!).val = (f k).toNat

/-- A write of word i of polynomial l. -/
theorem int_set (v : List SignedPoly) (l : ℕ) (i : Usize) (x : I32) (hl : l < v.length) (hi : i.val < 256) (p : ℕ) :
    int (v.set l ((v[l]!).set i x)) p = if p = 256 * l + i.val then x.val else int v p := by
  unfold int
  rw [get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, set_get _ _ _ _ (by simpa using hi), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]
theorem flat_eq {n : ℕ} {v : List SignedPoly} {x : Vec n ℤ} (h : ∀ p (hp : p < n * 256), int v p = x ⟨p, hp⟩) : flat n v = x :=
  funext fun i => h i.val i.isLt
theorem int_le {n B : ℕ} {v : List SignedPoly} {x : Vec n ℤ} (e : flat n v = x) (h : size x ≤ B) {p : ℕ} (hp : p < n * 256) :
    |int v p| ≤ B := by
  have := size_le_iff.1 h ⟨p, hp⟩
  rw [← e, flat_apply] at this
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
theorem int_at (v : List SignedPoly) (l j : ℕ) (hj : j < 256) : int v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [int, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
theorem word_at (v : List Poly) (l j : ℕ) (hj : j < 256) : word v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [word, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
theorem toVec_vq (v : List Poly) (n : ℕ) : Fips204.toVec (vq v n) = fqs n v := by
  funext i
  simp only [Fips204.toVec, vq, rq, Fin.getElem_fin, Vector.getElem_ofFn, fqs, word]
  rfl
theorem chal_get (c : Poly) (hc : Red c) : (centre1 (rq c)).get = chal c := by
  funext k
  show (centre1 (rq c))[k.val] = _
  rw [Refine.Mldsa.centre1_get c hc k.val k.isLt]; rfl

/-! ## Constants and rows -/
theorem L_val : params.L = 5#usize := by unfold params.L; rfl
theorem K_val : params.K = 6#usize := by unfold params.K; rfl

/-- What the proofs read of a row beside its table. -/
structure Tame (r : Row) : Prop where
  sizes : 1 ≤ r.T ∧ r.T ≤ r.N ∧ r.N ≤ 25
  V : 2798978 < r.V ∧ r.V < 2 ^ 27
  bnd : 1 ≤ r.bnd ∧ r.bnd < 1000
  bits : 10 ≤ r.bits ∧ r.bits ≤ 11
  hid : r.hid < 25000
  K : 1 ≤ r.K ∧ r.K ≤ 805
  m : r.m = 10 ∨ r.m = 20
  weights : r.weights.length ≤ 5 ∧ r.weights.sum ≤ 14 ∧ r.weights.sum % 2 = 0
  dense : r.dense ≤ 64
theorem tame {r : Row} (h : r ∈ rows) : Tame r := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

section Rows
variable {x : params.Row} {r : Row} (h : IsRow x r)
include h
theorem IsRow.kind : x.kind = .Narrow ↔ r.kind = .narrow := h.1
theorem IsRow.t : x.t.val = r.T := h.2.1
theorem IsRow.n : x.n.val = r.N := h.2.2.1
theorem IsRow.variance : x.variance.val = r.V := h.2.2.2.1
theorem IsRow.bound : x.bound.val = r.bnd := h.2.2.2.2.1
theorem IsRow.bits : x.bits.val = r.bits := h.2.2.2.2.2.1
theorem IsRow.hidden : x.hidden.val = r.hid := h.2.2.2.2.2.2.1
theorem IsRow.attempts : x.attempts.val = r.K := h.2.2.2.2.2.2.2.1
theorem IsRow.cells : x.cells.val = r.m := h.2.2.2.2.2.2.2.2.1
theorem IsRow.table : x.table.val.map (·.val) = r.tab := h.2.2.2.2.2.2.2.2.2.1
theorem IsRow.dense : x.dense.val = r.dense := h.2.2.2.2.2.2.2.2.2.2.1
/-- Weight e of the code is weight e of the model, or 0 past the model's list. -/
theorem IsRow.weight (e : ℕ) (he : e < 5) : (x.weights.val[e]!).val = (r.weights.getD e 0 : ℕ) := by
  have k := congrArg (·.getD e 0) h.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos he, Option.getD_some] at k
  rw [k, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with c
  · rw [List.length_map] at c; simp [c]
  · rw [List.length_map] at c
    rw [List.getElem?_eq_none (l := r.weights) (by omega), List.getElem?_replicate]; split_ifs <;> simp
end Rows

@[step] theorem pieces_eq_spec (a b : params.Pieces) :
    params.Pieces.Insts.CoreCmpPartialEqPieces.eq a b ⦃ c => c = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [params.Pieces.Insts.CoreCmpPartialEqPieces.eq, read_discriminant, params.Pieces.read_discriminant]
@[step] theorem parties_spec (x : params.Row) : params.Row.parties x ⦃ n => n.val = x.n.val ⦄ := by
  simp [params.Row.parties, core.convert.IntoFrom.into]
theorem sum_five (l : List ℕ) (h : l.length ≤ 5) : l.sum = l.getD 0 0 + l.getD 1 0 + l.getD 2 0 + l.getD 3 0 + l.getD 4 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢ <;> omega
/-- The largest sizes of a coefficient in the two parts of a piece. -/
def rangeOf (r : Row) : ℕ × ℕ := if r.kind = .narrow then (r.weights.sum / 2, 1) else (4, 4)
theorem range_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) :
    params.Row.range x ⦃ a b => a.val = (rangeOf r).1 ∧ b.val = (rangeOf r).2 ⦄ := by
  have ⟨w1, w2, _⟩ := (tame hr).weights
  have s := sum_five r.weights w1
  have e0 : (x.weights.val[0]!).val = (r.weights.getD 0 0 : ℕ) := h.weight 0 (by omega)
  have e1 : (x.weights.val[1]!).val = (r.weights.getD 1 0 : ℕ) := h.weight 1 (by omega)
  have e2 : (x.weights.val[2]!).val = (r.weights.getD 2 0 : ℕ) := h.weight 2 (by omega)
  have e3 : (x.weights.val[3]!).val = (r.weights.getD 3 0 : ℕ) := h.weight 3 (by omega)
  have e4 : (x.weights.val[4]!).val = (r.weights.getD 4 0 : ℕ) := h.weight 4 (by omega)
  unfold params.Row.range rangeOf
  step as ⟨b, hb⟩
  rw [h.kind] at hb
  split_ifs with c c' c'
  · step with read_spec as ⟨a0, f0⟩
    step with read_spec as ⟨a1, f1⟩
    rw [← f0] at e0; rw [← f1] at e1
    step as ⟨s1, g1⟩
    step with read_spec as ⟨a2, f2⟩
    rw [← f2] at e2
    step as ⟨s2, g2⟩
    step with read_spec as ⟨a3, f3⟩
    rw [← f3] at e3
    step as ⟨s3, g3⟩
    step with read_spec as ⟨a4, f4⟩
    rw [← f4] at e4
    step as ⟨s4, g4⟩
    step as ⟨d, gd⟩
    rw [gd, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact ⟨by omega, rfl⟩
  · exact absurd (hb.1 c) c'
  · exact absurd (hb.2 c') c
  · simp

/-! ## The value of a program -/
section
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
@[simp] theorem value_pure (a : α) : value g (pure a : Prog Z V α) = a := rfl
@[simp] theorem value_call (z : Z) : value g (call z) = g z := rfl
@[simp] theorem value_bind (p : Prog Z V α) (f : α → Prog Z V β) : value g (p >>= f) = value g (f (value g p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem value_map (f : α → β) (p : Prog Z V α) : value g (f <$> p) = f (value g p) := value_bind g p _
@[simp] theorem value_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), value g (Common.each n f) = fun i => value g (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    funext i; simp only [Common.each, value_bind, value_pure, value_each n]; exact Fin.cases rfl (fun _ => rfl) i
@[simp] theorem value_ite (p : Prop) [Decidable p] (a b : Prog Z V α) :
    value g (if p then a else b) = if p then value g a else value g b := by split <;> rfl
end
end AllLive.Tie
