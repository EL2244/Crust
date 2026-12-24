import Refine.NunatakCores.Proof.Layout.Fresh.Tools
/-! # One dealer, and vectors by place -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {M : ℕ} {c : circuit.Builder} {n : ℕ} (h : St M c n) (hM : 10000 ≤ M)
include W h hM

theorem claims_ok {inputs : List Wire} {k top : ℕ} (hk : k ≤ M) (ht : top = 3 ∨ top = 4) (hl : inputs.length = 22 + top)
    (hi : ∀ w ∈ inputs, Bits k c w) (hn : n + 7 * M < 2 ^ 31) :
    (List.range' 1 (top - 1)).foldlM (m := Build) (init := none) (fun (before : Option Wire) e => do
      let o ← xor (← item inputs (22 + e)) (← xor (← item inputs (10 + e)) (← item inputs e))
      let left ← Gate.not gates (← item inputs (9 + e))
      let right ← item inputs (e - 1)
      let form ← match before with
        | none => pure (product left right (some o))
        | some x => do pure (product (← xor left x) (← xor right x) (some (← xor o x)))
      act (Program.claim · form)
      pure (some o)) c ⦃ _s c' => St M c' (n + 7 * M) ∧ Ext c c' ⦄ := by
  have S := steady W hk
  have hlen : (List.range' 1 (top - 1)).length * (2 * M + 8) ≤ 3 * (2 * M + 8) := Nat.mul_le_mul_right _ (by simp; omega)
  refine weaken ((countedSt M).foldlM _ _ (fun s d => ∀ x ∈ s, Bits k d x) (2 * M + 8) h (by simp) (by omega) ?_)
    fun _ _ ⟨a, b, _⟩ => ⟨(countedSt M).mono a (by omega), b⟩
  intro e he s d m e0 h0 hm hs
  have he' : 1 ≤ e ∧ e < top := by simp at he; omega
  have B : ∀ {x d'}, x ∈ inputs → Ext d d' → Bits k d' x := fun hx e' => e'.bits (e0.bits (hi _ hx))
  have R := (countedSt M).refl
  have T := @(countedSt M).trans
  refine bind_item (by omega) fun x1 i1 => ?_
  refine bind_item (by omega) fun x2 i2 => ?_
  refine bind_item (by omega) fun x3 i3 => ?_
  refine bind_then (S.xor h0 (by omega) (B i2 (R _)) (B i3 (R _))) ?_; rintro y1 d1 ⟨h1, e1, b1⟩
  refine bind_then (S.xor h1 (by omega) (B i1 e1) b1) ?_; rintro o d2 ⟨h2, e2, b2⟩
  refine bind_item (by omega) fun x4 i4 => ?_
  refine bind_then (S.not h2 (by omega) (B i4 (T e1 e2))) ?_; rintro left d3 ⟨h3, e3, b3⟩
  refine bind_item (by omega) fun right i5 => ?_
  have e13 := T e1 (T e2 e3)
  cases s with
  | none =>
    refine bind_same (P := fun f => f = product left right (some o)) (pure_spec ⟨rfl, rfl⟩) ?_
    rintro _ rfl
    refine bind_then (claim_ok W h3 (by omega) b3 (B i5 e13).1 (by simpa using (e3.bits b2).1)) ?_
    rintro _ d4 ⟨h4, e4⟩
    exact pure_spec ⟨(countedSt M).mono h4 (by omega), T e13 e4, by simpa using e4.bits (e3.bits b2)⟩
  | some x =>
    have bx := e13.bits (hs x rfl)
    dsimp only
    refine bind_then (S.xor h3 (by omega) b3 bx) ?_; rintro a d4 ⟨h4, e4, b4⟩
    refine bind_then (S.xor h4 (by omega) (B i5 (T e13 e4)) (e4.bits bx)) ?_; rintro b d5 ⟨h5, e5, b5⟩
    refine bind_then (S.xor h5 (by omega) ((T e3 (T e4 e5)).bits b2) ((T e4 e5).bits bx)) ?_; rintro z d6 ⟨h6, e6, b6⟩
    refine bind_same (P := fun f => f = product a b (some z)) (pure_spec ⟨rfl, rfl⟩) ?_
    rintro _ rfl
    refine bind_then (claim_ok W h6 (by omega) ((T e5 e6).bits b4) (e6.bits b5).1 (by simpa using b6.1)) ?_
    rintro _ d7 ⟨h7, e7⟩
    have e37 := T e4 (T e5 (T e6 e7))
    exact pure_spec ⟨(countedSt M).mono h7 (by omega), T e13 e37, by simpa using (T e3 e37).bits b2⟩

theorem dealt_ok {owner k b top : ℕ} {xi : Wire} (hk : k ≤ M) (ho : owner < 32) (ht : top = 3 ∨ top = 4) (hb : b ≤ 23) (hl : Live c xi)
    (hx : IsWire c.P xi.val .Residue k) (hn : n + 61 * M < 2 ^ 31) :
    dealt owner xi b top c ⦃ x c' => St M c' (n + 61 * M) ∧ Ext c c' ∧ x.1.length = 22 + top ∧ (∀ w ∈ x.1, Input c'.P w owner k) ∧
      x.2.length = b + top ∧ ∀ w ∈ x.2, Bits k c' w ⦄ := by
  have S := steady W hk
  have T := @(countedSt M).trans
  unfold dealt
  refine bind_same (count_ok W h hx) fun k' e => ?_
  subst k'
  refine bind_then (times_ok _ _ (fun w d => Bits k d w ∧ Input d.P w owner k) (2 * M + 7) 26 (53 * M) h (by omega) (by omega) (by omega)
    (fun _ _ _ e x => ⟨e.bits x.1, e.grows.input x.2⟩) fun d m _ hd hm => input_ok W hd hk hm ho) ?_
  rintro inputs d1 ⟨h1, e1, l1, b1⟩
  refine bind_item (by omega) fun x1 i1 => ?_
  refine bind_item (by omega) fun x2 i2 => ?_
  refine bind_then (S.xor h1 (by omega) (b1 _ i1).1 (b1 _ i2).1) ?_; rintro a d2 ⟨h2, e2, b2⟩
  refine bind_then (claims_ok W h2 hM hk ht l1 (fun w hw => e2.bits (b1 w hw).1) (by omega)) ?_; rintro _ d3 ⟨h3, e3⟩
  refine bind_then (tie_ok W h3 (by omega) ((T e1 (T e2 e3)).live hl)) ?_; rintro t d4 ⟨h4, e4, t1, -⟩
  have e14 := T e2 (T e3 e4)
  have hz : (inputs.zip (List.ofFn SeedEngine.gammaWeight)).length ≤ 23 := by simp
  refine bind_then (numbers_ok W h4 (by omega) (fun x hx => (e14.bits (b1 _ (List.of_mem_zip hx).1).1).1) t1) ?_
  rintro _ d5 ⟨h5, e5⟩
  have e15 := T e14 e5
  refine pure_spec ⟨(countedSt M).mono h5 (by omega), T e1 e15, l1, fun w hw => e15.grows.input (b1 w hw).2, by simp; omega, fun w hw => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with (hw | rfl) | hw
  · exact e15.bits (b1 w (List.mem_of_mem_take (List.mem_of_mem_drop hw))).1
  · exact (T e3 (T e4 e5)).bits b2
  · exact e15.bits (b1 w (List.mem_of_mem_drop hw)).1

theorem byPlace_ok {count m k : ℕ} {runs : List (ℕ × ℕ)} {l : List Wire} (hc : 0 < count ∧ count ≤ 384) (hr : l.length = runs.length)
    (h4 : 1 ≤ runs.length ∧ runs.length ≤ 4) (hs : count * (runs.map (·.2)).sum = k) (hk : k ≤ M) (hg : count * runs[0]!.2 ≤ M)
    (hl : ∀ w ∈ l, Bits m c w) (hn : n + 2 * M < 2 ^ 31) :
    byPlace count runs l c ⦃ w c' => St M c' (n + 2 * M) ∧ Ext c c' ∧ Bits k c' w ∧
      (∃ v, (node c'.P w.val).op = .Concat v ∧ ∀ y ∈ v.val, y.1 ∈ l) ∧ ∀ j < 32,
        (∀ x ∈ l, (node c.P x.val).ready.val = 0 ∧ (node c.P x.val).known.val = 2 ^ j) → Wired c'.P w .Bit k 0 (2 ^ j) ⦄ := by
  unfold byPlace
  set parts := (List.range count).flatMap fun x => List.zipWith (fun w a => (w, x * runs[0]!.2, a.2)) l runs with hp
  have one (x : ℕ) : (List.zipWith (fun (w : Wire) (a : ℕ × ℕ) => (w, x * runs[0]!.2, a.2)) l runs).map (·.2.2) = runs.map (·.2) := by
    apply List.ext_getElem <;> simp [hr]
  have sum : (parts.map (·.2.2)).sum = k := by
    rw [hp, List.map_flatMap, ← hs]; simp only [one]
    generalize count = t
    induction t with
    | zero => simp
    | succ t ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih]; simp [Nat.add_mul]
  have len : parts.length = count * runs.length := by simp [hp, List.length_flatMap, hr]
  have len' : parts.length ≤ 384 * 4 := len ▸ Nat.mul_le_mul hc.2 h4.2
  have mem : ∀ y ∈ parts, y.1 ∈ l ∧ y.2.1 ≤ M := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.getElem_zipWith]
    exact ⟨List.getElem_mem _, (Nat.mul_le_mul_right _ (List.mem_range.1 hx).le).trans hg⟩
  have pos : parts ≠ [] := List.ne_nil_of_length_pos (len ▸ Nat.mul_pos hc.1 h4.1)
  refine weaken (concat_ok W h sum (by omega) fun x hx => ⟨⟨m, hl _ (mem x hx).1⟩, by have := (mem x hx).2; omega⟩) ?_
  rintro w c' ⟨a, b, d, ⟨v, e, f⟩, g⟩
  refine ⟨(countedSt M).mono a (by omega), b, d, ⟨v, e, fun y hy => ?_⟩, fun j hj hx => g j hj pos fun x hx' => hx _ (mem x hx').1⟩
  have : y.1 ∈ parts.map (·.1) := f ▸ List.mem_map.2 ⟨y, hy, rfl⟩
  obtain ⟨z, hz, e'⟩ := List.mem_map.1 this
  exact e' ▸ (mem z hz).1

end Refine.NunatakCores.Proof
