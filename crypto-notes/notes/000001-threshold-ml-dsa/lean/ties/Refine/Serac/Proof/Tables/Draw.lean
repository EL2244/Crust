import Refine.Serac.Proof.Tables.Terms
/-! # products, below and choice run Algorithm 1 -/
noncomputable section
namespace Refine.Serac.Proof.Scripts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
variable {C B P : Type} {c c' : C}

theorem got {α β : Type} {l : List α} {i : ℕ} {f : α → Script C β} {c : C} {y} (h : (item l i >>= f) c = ok y) :
    ∃ x, l[i]? = some x ∧ f x c = ok y := NunatakCores.Proof.Sim.item_bind h
/-- Clears the lowest set bit. -/
def cleared (h : ℕ) : ℕ := h &&& (h - 1)
def turns (d : ℕ) : ℕ := (if d ≤ 1 then 1 else 2 ^ ((d - 1).log2 + 1)) / 2
theorem parts_of : ∀ a < 64, 0 < a → let d := ((List.range 32).filter a.testBit).length
    d = (ones a).length ∧ d ≤ 6 ∧ (d = 1 → (List.range 64).findIdx a.testBit = (ones a)[0]!) ∧ (∀ k < 4, k < turns d → 0 < cleared^[k] a) ∧
      turns d ≤ 4 ∧ (d ≠ 1 → cleared^[turns d] a = a - lowest a ∧ a ^^^ (a - lowest a) = lowest a) := by decide +kernel
theorem high_spec (a n : Usize) (h : ∀ k < n.val, 0 < cleared^[k] a.val) :
    tables.products_loop0_loop0 ⟨0#usize, n⟩ a ⦃ r => r.val = cleared^[n.val] a.val ⦄ := by
  unfold tables.products_loop0_loop0
  refine index_loop _ (fun k (s : Usize) => s.val = cleared^[k] a.val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e hs
    have := h _ hi
    simp only [tables.products_loop0_loop0.body, e, bind_tc_ok, unc]
    step as ⟨j, hj⟩
    simp only [lift, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [Function.iterate_succ_apply', ← hs, UScalar.val_and, hj, cleared]⟩
  · intro it it' s e hs
    simp only [tables.products_loop0_loop0.body, e, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, hs⟩
theorem products_length {G : nunatak_cores.circuit.Gates C B P} {bits out} (e : Draw.products G bits c = ok (out, c')) :
    out.length = 2 ^ bits.length := by
  replace e := got e
  obtain ⟨x, -, e⟩ := e
  have key : ∀ (l : List ℕ) (acc : List B) (c : C) (f : List B → ℕ → Script C B), l.foldlM (fun out a => (do
      let next ← f out a; pure (out ++ [next]) : Script C _)) acc c = ok (out, c') → out.length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc c f e; obtain ⟨rfl, -⟩ := pure_ok e; rfl
    | cons a l ih =>
      intro acc c f e
      rw [List.foldlM_cons] at e
      replace e := run_bind_ok e
      obtain ⟨_, _, u, e⟩ := e
      replace u := run_bind_ok u
      obtain ⟨_, _, -, u⟩ := u
      obtain ⟨rfl, rfl⟩ := pure_ok u
      rw [ih _ _ f e]; simp; omega
  have := Nat.one_le_two_pow (n := bits.length)
  rw [key _ _ _ _ e]; simp
theorem products_runs (W : Words64) (G : nunatak_cores.circuit.Gates C B P) (bits : Slice B) (hb : bits.val.length ≤ 6) {out}
    (e : Draw.products G bits.val c = ok (out, c')) : tables.products G c bits ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  replace e := got e
  obtain ⟨x, hx, e⟩ := e
  have mx := NunatakCores.Proof.Sim.max_eq W
  have b64 : UScalarTy.Usize.numBits = 64 := W
  have pw : 2 ^ bits.val.length ≤ 64 := two_pow_le hb
  have p1 := Nat.one_le_two_pow (n := bits.val.length)
  unfold tables.products
  simp only [slice_at (i := 0#usize) hx, lift, bind_tc_ok, single_vec]
  step as ⟨n, hn⟩
  have hn : n.val = 2 ^ bits.val.length := by
    rw [hn, Nat.one_shiftLeft]; simp only [Slice.len_val, Slice.length]
    exact Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits, b64]; omega)
  unfold tables.products_loop0
  refine sim_foldlM stepsSize _ _ _ _ _ e (fun k t c s => ∃ v, s = (c, v) ∧ v.val = t ∧ t.length = k + 1) (by simp [hn])
    ⟨_, rfl, vec_val (by simp), rfl⟩ ?_ ?_
  · rintro a it it' _ k hk _ c t' d ha n ⟨v, rfl, rfl, hl⟩ u
    simp only [List.length_range'] at hk
    have ha : a.val = 1 + k := ha
    rw [List.getElem_range', one_mul, ← ha] at u
    replace u := run_bind_ok u
    obtain ⟨y, d', u, w⟩ := u
    obtain ⟨rfl, rfl⟩ := pure_ok w
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := parts_of a.val (by omega) (by omega)
    simp only [tables.products_loop0.body, n, bind_tc_ok, unc]
    step as ⟨a32, h32⟩
    have h32 : a32.val = a.val := by rw [h32]; simp; omega
    simp only [core.num.U32.count_ones, bind_tc_ok]
    step as ⟨dd, hd⟩
    have hd : dd.val = ((List.range 32).filter a.val.testBit).length := by
      rw [hd, UScalar.cast_val_eq, u32_mk_val _ (by rw [h32]; omega), h32, b64]; omega
    rw [← hd] at f1 f2 f3 f4 f5 f6
    have : (if dd.val ≤ 1 then 1 else 2 ^ ((dd.val - 1).log2 + 1)) ≤ Usize.max := by unfold turns at f5; omega
    step as ⟨p, hp⟩
    step as ⟨h, hh⟩
    have hh : h.val = turns dd.val := by rw [hh, hp]; rfl
    step with high_spec a h (fun k hk => f4 k (by omega) (hh ▸ hk)) as ⟨high, hi⟩
    refine spec_bind (show _ ⦃ z => z = (d', y) ⦄ from ?_) ?_
    · split
      · have one : dd.val = 1 := by scalar_tac
        rw [if_pos (f1 ▸ one)] at u
        obtain ⟨u1, rfl⟩ := item_ok u
        step with zeros_spec W as ⟨z, hz⟩
        step as ⟨z', hz'⟩
        have : z'.val = (ones a.val)[0]! := by rw [hz', ← f3 one, ← hz]; simp
        simp [slice_at (this ▸ u1)]
      · have one : dd.val ≠ 1 := by scalar_tac
        rw [if_neg (f1 ▸ one)] at u
        replace u := got u
        obtain ⟨x1, u1, u⟩ := u
        replace u := got u
        obtain ⟨x2, u2, u⟩ := u
        have e2 : high.val = a.val - lowest a.val := by rw [hi, hh, (f6 one).1]
        have e1 : (a ^^^ high).val = lowest a.val := by rw [UScalar.val_xor, e2, (f6 one).2]
        have u : G.keep c (Batch.Build.vec [(x1, x2)]) none = ok (y, d') := u
        simp only [lift, bind_tc_ok, alloc.vec.Vec.index_slice_index, (vec_at (e1 ▸ u1)).2, (vec_at (e2 ▸ u2)).2, single_vec, u, unc, spec_ok]
    rintro _ rfl
    simp only [unc]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv', by simp [hl]⟩
  · rintro it it' _ n ⟨v, rfl, rfl, -⟩
    simp [tables.products_loop0.body, n]

variable (W : Words64) (S : tables.Sums C B P) (cp : ∀ x, (Draw.gates S).coremarkerCopyInst.cloneInst.clone x = .ok x)
theorem some_ok {α : Type} {o : Option α} {x} (e : (Draw.some' o : Script C α) c = ok (x, c')) : o = some x ∧ c' = c := by
  obtain ⟨a, b⟩ := item_ok e
  cases o <;> simp_all
theorem none_slice : (Array.to_slice (Std.Array.empty B)).val = [] := rfl
theorem one_slice (x : B) : (Array.to_slice (Array.make 1#usize [x])).val = [x] := rfl
theorem side_zero (l : List (U64 × U8)) : sideOf l 0 = (cellsOf l).map (·.1) := by simp [sideOf]
theorem side_one (l : List (U64 × U8)) : sideOf l 1 = (cellsOf l).map (·.2) := by simp [sideOf]
include W cp
theorem below_runs (cells : Slice (U64 × U8)) (all fair : Slice B) (hc : cells.val.length ∈ [1, 16, 32]) (ha : all.val.length ≤ 64)
    (hf : fair.val.length ≤ 64) {out} (e : Draw.below S (cellsOf cells.val) all.val fair.val c = ok (out, c')) :
    tables.below S c cells all fair ⦃ r d => r = out ∧ d = c' ⦄ := by
  replace e := run_bind_ok e
  obtain ⟨o, d, e, l⟩ := e
  obtain ⟨rfl, rfl⟩ := some_ok l
  unfold tables.below
  have : tables.below_loop S ⟨0#usize, fair.len⟩ c cells all fair none ⦃ z => z = (c', some out) ⦄ := by
    unfold tables.below_loop
    refine sim_foldlM stepsSize _ _ _ _ _ e (fun _ t c s => s = (c, t)) (by simp) rfl ?_ ?_
    · rintro k it it' _ k' hk t c t' d hi n rfl u
      obtain rfl : k' = k.val := by simpa using hi.symm
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at u
      have fk := slice_at (v := fair) (i := k) (List.getElem?_eq_getElem hk)
      simp only [tables.below_loop.body, n, bind_tc_ok, unc]
      step with column_spec W cells 0#usize k hc (by omega) as ⟨form, hform⟩
      rw [side_zero] at hform
      rw [← hform] at u
      cases t with
      | none =>
        replace u := run_bind_ok u
        obtain ⟨o, d1, u1, u⟩ := u
        simp only [lift, bind_tc_ok]
        rw [pair_eq (terms_runs S cp all _ form ha (by simp [none_slice]) (none_slice (B := B) ▸ u1)), bind_tc_ok]
        cases o with
        | none =>
          obtain ⟨rfl, rfl⟩ := pure_ok u
          simp only [unc]
          split
          · have : form.val = 1 := by scalar_tac
            simp [fk, this]
          · have : form.val ≠ 1 := by scalar_tac
            simp [this]
        | some x =>
          obtain ⟨y, g, rfl⟩ := map_ok u
          have u : S.nunatak_corescircuitGatesInst.keep _ (Batch.Build.vec [(fair.val[k.val], x)]) none = ok (y, d) := g
          simp [unc, fk, single_vec, u]
      | some x =>
        replace u := run_bind_ok u
        obtain ⟨left, d1, u1, u⟩ := u
        replace u := run_bind_ok u
        obtain ⟨o, d2, u2, u⟩ := u
        obtain ⟨y, g, rfl⟩ := map_ok u
        have u1 : S.nunatak_corescircuitGatesInst.xor _ fair.val[k.val] x = ok (left, d1) := u1
        have u : S.nunatak_corescircuitGatesInst.keep _ (Batch.Build.vec [(left, o.getD x)]) (some x) = ok (y, d) := g
        simp only [lift, bind_tc_ok, fk, u1, unc]
        rw [pair_eq (terms_runs S cp all _ form ha (by simp [one_slice]) (one_slice x ▸ u2)), bind_tc_ok]
        have : core.option.Option.unwrap_or o x = o.getD x := by cases o <;> rfl
        simp [unc, single_vec, this, u]
    · rintro it it' _ n rfl
      simp [tables.below_loop.body, n]
  refine spec_bind this ?_
  rintro _ rfl
  simp [unc, core.option.Option.expect]
theorem choice_runs (cells : Slice (U64 × U8)) (all more : Slice B) (hc : cells.val.length ∈ [1, 16, 32]) (ha : all.val.length ≤ 64)
    (hf : more.val.length ≤ 64) {keep out} (e : Draw.choice S (cellsOf cells.val) all.val keep more.val c = ok (out, c')) :
    tables.choice S c cells all keep more ⦃ r d => r.val = out ∧ d = c' ⦄ := by
  obtain ⟨l1, l2, l3⟩ := log_cells hc
  unfold tables.choice
  step with zeros_spec W as ⟨z, hz⟩
  step as ⟨n, hn⟩
  have hn : n.val = Nat.log 2 cells.val.length := by rw [hn]; simp [hz, l1]
  unfold tables.choice_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp [hn, cellsOf]) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    have hk : i.val < 5 := by simp [cellsOf] at hk; omega
    simp only [List.getElem_range, ← hi] at u
    replace u := run_bind_ok u
    obtain ⟨o, d1, u1, u⟩ := u
    replace u := run_bind_ok u
    obtain ⟨both, d2, u2, u⟩ := u
    obtain ⟨rfl, rfl⟩ := some_ok u2
    replace u := run_bind_ok u
    obtain ⟨o', d3, u3, u⟩ := u
    obtain ⟨rfl, rfl⟩ := pure_ok u
    simp only [tables.choice_loop.body, n, bind_tc_ok, unc]
    step with column_spec W cells 1#usize i hc (by omega) as ⟨form, hform⟩
    rw [side_one] at hform
    rw [← hform] at u1 u3
    have sh : (do let i1 ← (1#i32 <<< i : Result I32); (1#u64 <<< i1 : Result U64)) ⦃ r => r.val = 2 ^ 2 ^ i.val ⦄ := by
      have all : ∀ k : ℕ, k < 6 → ((1 : ℤ) <<< k).bmod (2 ^ 32) = (2 ^ k : ℕ) ∧ 2 ^ k < 64 := by decide
      obtain ⟨e1, e2⟩ := all i.val (by omega)
      step with I32.ShiftLeft_spec 1#i32 i (by omega) as ⟨j, hj, _⟩
      have hj : j.val = (2 ^ i.val : ℕ) := by rw [hj, ← e1]; simp [I32.size, I32.numBits]
      step with U64.ShiftLeft_IScalar_spec 1#u64 j (hj ▸ Int.natCast_nonneg _) (hj ▸ by exact_mod_cast e2) as ⟨x, hx, _⟩
      rw [hx, U64.size_eq, Nat.one_shiftLeft, hj, Int.toNat_natCast]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) e2) (by norm_num))
    rw [← bind_assoc]
    refine spec_bind sh fun x hx => ?_
    simp only [lift, bind_tc_ok]
    rw [← hx, ← UScalar.val_xor] at u1
    rw [pair_eq (terms_runs S cp all _ _ ha (by simp [none_slice]) (none_slice (B := B) ▸ u1)), bind_tc_ok]
    simp only [unc, core.option.Option.expect, Result.ofOption, bind_tc_ok]
    rw [pair_eq (terms_runs S cp all more form ha hf u3), bind_tc_ok]
    simp only [unc]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv'⟩
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [tables.choice_loop.body, n]

end Refine.Serac.Proof.Scripts
