-- Split by tools-kernel/intree.py.
import NistP.Kernel.For.ArmLift
import NistP.Arith.LanesPlan
import NistP.Cores.Common.Spec
import NistP.Word.Embed
import NistP.Kernel.Cert
/-! # P-521 in NEON lanes: elements as halves of ten words, and the look-up of sixteen rows -/
namespace NistP.Cores.P521Neon
open Isa NistP.Arith NistP.Arith.Lanes NistP.Arith.Net NistP.Word Isa.Word

/-- The eighteen limbs of the element at word `b`, and the second copy of limbs 8 and 17. -/
def elParts (b : Nat) : List (Nat × Part) :=
  ([0, 1, 6, 2, 3, 7, 4, 5, 8].map fun j => (b + j, .lo)) ++ ([0, 1, 6, 2, 3, 7, 4, 5, 8].map fun j => (b + j, .hi)) ++ [(b + 9, .lo), (b + 9, .hi)]

def rowParts (n : Nat) : List (Nat × Part) := (List.range n).flatMap fun j => elParts (10 * j)

/-- What a carry leaves. -/
def tight (u : Nat) : Int := (if u % 18 = 17 ∨ u = 19 then 2 ^ 27 else 2 ^ 28) + if u % 9 ∈ [2, 3, 5, 8] ∨ 18 ≤ u then 128 else 0

def elWords (b : Nat) : Ranges := (List.range 20).map fun u => (b + u, ⟨-tight u, tight u⟩)
def elSums (b : Nat) : List (Fe × Rng) := [([(b + 8, 1), (b + 18, -1)], ⟨0, 0⟩), ([(b + 17, 1), (b + 19, -1)], ⟨0, 0⟩)]
def elFe (b : Nat) : Fe := (List.range 20).map fun u => (b + u, if u < 18 then 2 ^ (29 * u) else 0)

/-- `n` tight elements, then `k` numbers below `top`. -/
def rows (n k : Nat) (top : Int := 31) : Side where
  words := ((List.range n).flatMap fun j => elWords (20 * j)) ++ (List.range k).map fun i => (20 * n + i, ⟨0, top⟩)
  sums := (List.range n).flatMap fun j => elSums (20 * j)
  elems := ((List.range n).map fun j => elFe (20 * j)) ++ (List.range k).map fun i => [(20 * n + i, 1)]

def limb (y : List W) (b u : Nat) : Int := dec (-tight u) (y.getD (b + u) 0)
def RowOk (y : List W) (b : Nat) : Prop := (∀ u < 20, limb y b u ≤ tight u) ∧ limb y b 8 = limb y b 18 ∧ limb y b 17 = limb y b 19
def rowVal (y : List W) (b : Nat) : Int := ((List.range 20).map fun u => (if u < 18 then 2 ^ (29 * u) else 0) * limb y b u).sum

def rowsOk (n k : Nat) (top : Int) : Bool :=
  20 * n + k < vbase && (List.range n).all (fun j => (List.range 20).all fun u => (rows n k top).words.get (20 * j + u) == ⟨-tight u, tight u⟩) &&
    (List.range k).all fun i => (rows n k top).words.get (20 * n + i) == ⟨0, top⟩

section
variable {n k : Nat} {top : Int} (h : rowsOk n k top = true) (y : List W)
include h

theorem rows_int {j u : Nat} (hj : j < n) (hu : u < 20) :
    (rows n k top).words.int y (20 * j + u) = limb y (20 * j) u ∧ ((rows n k top).words.get (20 * j + u)).hi = tight u := by
  simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [Ranges.int_lt _ _ (by omega), h.1.2 j hj u hu]; exact ⟨rfl, rfl⟩

theorem rows_num {i : Nat} (hi : i < k) :
    (rows n k top).words.int y (20 * n + i) = (y.getD (20 * n + i) 0).toNat ∧ ((rows n k top).words.get (20 * n + i)).hi = top := by
  simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [Ranges.int_lt _ _ (by omega), h.2 i hi]
  refine ⟨?_, rfl⟩
  have := (y.getD (20 * n + i) 0).isLt
  simp only [dec]; omega

theorem rows_inRange : (rows n k top).InRange y ↔ (∀ j < n, RowOk y (20 * j)) ∧ ∀ i < k, ((y.getD (20 * n + i) 0).toNat : Int) ≤ top := by
  have tie : ∀ j < n, ∀ a < 20, ∀ b < 20, Fe.val (rows n k top).words y [(20 * j + a, 1), (20 * j + b, -1)] = limb y (20 * j) a - limb y (20 * j) b :=
    fun j hj a ha b hb => by simp only [Fe.val, (rows_int h y hj ha).1, (rows_int h y hj hb).1]; omega
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun j hj => ⟨fun u hu => ?_, ?_, ?_⟩, fun i hi => ?_⟩
    · have := h1 (20 * j + u, ⟨-tight u, tight u⟩) (by simp only [rows, elWords]; simp; exact .inl ⟨j, hj, u, hu, rfl, rfl⟩)
      rwa [(rows_int h y hj hu).1, (rows_int h y hj hu).2] at this
    · have := h2 (_, _) (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_self⟩)
      rw [tie j hj 8 (by decide) 18 (by decide)] at this; simp only at this; omega
    · have := h2 (_, _) (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      rw [tie j hj 17 (by decide) 19 (by decide)] at this; simp only at this; omega
    · have := h1 (20 * n + i, ⟨0, top⟩) (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      rwa [(rows_num h y hi).1, (rows_num h y hi).2] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e he => ?_, fun _ he => (nomatch he), fun _ he => (nomatch he)⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        rw [List.mem_range] at hj hu
        rw [(rows_int h y hj hu).1, (rows_int h y hj hu).2]; exact (h1 j hj).1 u hu
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        rw [List.mem_range] at hi
        rw [(rows_num h y hi).1, (rows_num h y hi).2]; exact h2 i hi
    · obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
      rw [List.mem_range] at hj
      obtain ⟨-, a, b⟩ := h1 j hj
      simp only [elSums, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [tie j hj 8 (by decide) 18 (by decide)]; simp only; omega
      · rw [tie j hj 17 (by decide) 19 (by decide)]; simp only; omega

theorem rows_el (m : Nat) {j : Nat} (hj : j < n) : ((rows n k top).res m y).getD j 0 = (rowVal y (20 * j) : ZMod m) := by
  have : ∀ l : List Nat, (∀ u ∈ l, u < 20) → Fe.val (rows n k top).words y (l.map fun u => (20 * j + u, if u < 18 then 2 ^ (29 * u) else 0)) =
      (l.map fun u => (if u < 18 then 2 ^ (29 * u) else 0) * limb y (20 * j) u).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a r ih => simp only [List.map_cons, Fe.val, List.sum_cons, (rows_int h y hj (hl a List.mem_cons_self)).1,
        ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
  have e : (rows n k top).elems[j]? = some (elFe (20 * j)) := by simp [rows, List.getElem?_append_left, hj]
  simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some]
  rw [elFe, this _ fun u hu => List.mem_range.1 hu]; rfl

theorem rows_idx (m : Nat) {i : Nat} (hi : i < k) : ((rows n k top).res m y).getD (n + i) 0 = ((y.getD (20 * n + i) 0).toNat : ZMod m) := by
  have e : (rows n k top).elems[n + i]? = some [(20 * n + i, 1)] := by simp [rows, List.getElem?_append_right, hi]
  simp only [Side.res, Side.vals, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some, Fe.val,
    (rows_num h y hi).1]
  simp [List.getD_eq_getElem?_getD]

end

theorem row_congr {y z : List W} {a b : Nat} (e : ∀ u < 20, y.getD (a + u) 0 = z.getD (b + u) 0) :
    (RowOk z b → RowOk y a) ∧ rowVal y a = rowVal z b := by
  have l : ∀ u < 20, limb y a u = limb z b u := fun u hu => by rw [limb, limb, e u hu]
  refine ⟨fun h => ⟨fun u hu => l u hu ▸ h.1 u hu, ?_, ?_⟩, ?_⟩
  · rw [l 8 (by decide), l 18 (by decide)]; exact h.2.1
  · rw [l 17 (by decide), l 19 (by decide)]; exact h.2.2
  · exact congrArg List.sum (List.map_congr_left fun u hu => by rw [l u (List.mem_range.1 hu)])

theorem sat_blocks {α} {F : Calls} {σ : Nat → W} {g : α → List Stmt} {w : Nat} (hw : ∀ a, bodyWidth (g a) = w) :
    ∀ {l : List α} {i : Nat}, Sat F σ i (l.flatMap g) → ∀ j (hj : j < l.length), Sat F σ (i + w * j) (g l[j])
  | a :: r, i, h, j, hj => by
    rw [List.flatMap_cons] at h
    have split : ∀ {p q : List Stmt} {i}, Sat F σ i (p ++ q) → Sat F σ i p ∧ Sat F σ (i + bodyWidth p) q := by
      intro p q
      induction p with
      | nil => exact fun h => ⟨trivial, h⟩
      | cons s p ih => exact fun h => ⟨⟨h.1, (ih h.2).1⟩, by simpa [bodyWidth, Nat.add_assoc] using (ih h.2).2⟩
    cases j with
    | zero => exact (split h).1
    | succ j =>
      have := sat_blocks hw (split h).2 j (by simpa using hj)
      rwa [hw, show i + w + w * j = i + w * (j + 1) by rw [Nat.mul_succ]; omega] at this

/-- Sixteen rows of `w` words out of 32, by the low five bits of sixteen numbers. -/
def select (w : Nat) : Fn where
  nIn := 32 * w + 16
  body := (List.range 16).flatMap fun i => .cat [⟨.n (32 * w + i), 0, 5⟩] ::
    (List.range w).map fun u => .sel (.n (32 * w + 16 + (w + 1) * i)) ((List.range 32).map fun v => .n (w * v + u))
  outs := (List.range 16).flatMap fun i => (List.range w).map fun u => .n (32 * w + 16 + (w + 1) * i + 1 + u)

valued selectCases : List (List Bits × List Nat) := (List.range 16).map fun i => ([⟨640 + i, 0, 5⟩], (List.range 20).map (20 * i + ·))

theorem sat_map {F : Calls} {σ : Nat → W} {g : Nat → Stmt} (hw : ∀ a, (g a).width = 1) {n i : Nat}
    (h : Sat F σ i ((List.range n).map g)) (j : Nat) (hj : j < n) : (g j).Sat F σ (i + j) := by
  have := sat_blocks (g := fun a => [g a]) (w := 1) (fun a => by simp [bodyWidth, hw]) (l := List.range n) (i := i)
    (by rwa [← List.map_eq_flatMap]) j (by simpa using hj)
  simpa using this.1

theorem width_map {g : Nat → Stmt} (hw : ∀ a, (g a).width = 1) : ∀ l : List Nat, bodyWidth (l.map g) = l.length
  | [] => rfl
  | a :: r => by simp [bodyWidth, hw, width_map hw r, Nat.add_comm]

theorem select_eval' (w : Nat) (hw : wfBody (select w).nIn (select w).body = true) (F : Calls) (y : List W) {i u : Nat} (hi : i < 16) (hu : u < w)
    (ho : (select w).outs[w * i + u]? = some (.n (32 * w + 16 + (w + 1) * i + 1 + u))) :
    ((select w).eval F y).getD (w * i + u) 0 = y.getD (w * ((y.getD (32 * w + i) 0).toNat % 32) + u) 0 := by
  have hs := (select w).nodes_sat F y hw
  have hin : ∀ j, j < 32 * w + 16 → _ := (select w).nodes_in F y
  rw [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, ho, Option.map_some, Option.getD_some]
  generalize (select w).nodes F.fn y = σ at hs hin
  obtain ⟨h1, h2⟩ := sat_blocks (w := w + 1) (fun a => by rw [bodyWidth, width_map fun _ => rfl]; simp [Stmt.width, Nat.add_comm]) hs i (by simpa using hi)
  have h3 := sat_map (fun _ => rfl) h2 u hu
  rw [List.getElem_range] at h1 h3
  replace h1 : σ (32 * w + 16 + (w + 1) * i) = catEval σ [⟨.n (32 * w + i), 0, 5⟩] := h1
  replace h3 : σ (32 * w + 16 + (w + 1) * i + 1 + u) =
    (((List.range 32).map fun v => Atom.n (w * v + u)).getD (σ (32 * w + 16 + (w + 1) * i)).toNat (.c 0)).eval σ := h3
  have e : (σ (32 * w + 16 + (w + 1) * i)).toNat = (y.getD (32 * w + i) 0).toNat % 32 := by
    rw [h1, ← hin _ (by omega)]; simp [catEval, catNat, Atom.eval]; omega
  have lt : (y.getD (32 * w + i) 0).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [e] at h3
  generalize (y.getD (32 * w + i) 0).toNat % 32 = k at h3 lt
  have : w * k + u < 32 * w + 16 := by have := Nat.mul_le_mul_left w (show k + 1 ≤ 32 by omega); rw [Nat.mul_succ] at this; omega
  rw [Atom.eval, h3, ← hin _ this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]
  rfl

/-- Arguments: 32 rows of two elements, sixteen numbers of rows.  Results: these rows. -/
def Look (a b : List (ZMod params521.p)) : Prop :=
  ∀ i < 16, (a.getD (64 + i) 0).val < 32 ∧ ∀ c < 2, b.getD (2 * i + c) 0 = a.getD (2 * (a.getD (64 + i) 0).val + c) 0

end NistP.Cores.P521Neon
