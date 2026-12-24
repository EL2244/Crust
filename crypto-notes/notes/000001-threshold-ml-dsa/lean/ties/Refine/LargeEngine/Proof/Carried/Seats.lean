import Refine.LargeEngine.Proof.Ordered.Kit
/-! The rows that read values which stay in their slots. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply
variable {Self : Type} {ty : UScalarTy} {ρ : Ring}

/-- The words hold a table of scalars. -/
def Table (ρ : Ring) (R C : ℕ) (l : List U64) (E : ℕ → ℕ → ℤ) : Prop := l.length = R * C ∧ ∀ r < R, ∀ k < C, IsScalar ρ l[r * C + k]! (E r k)
theorem Table.set {R C r k : ℕ} {l : List U64} {E F : ℕ → ℕ → ℤ} {x : U64} (h : Table ρ R C l E) (hr : r < R) (hk : k < C)
    (hx : IsScalar ρ x (F r k)) (e : ∀ r' < R, ∀ k' < C, ¬ (r' = r ∧ k' = k) → F r' k' = E r' k') : Table ρ R C (l.set (r * C + k) x) F := by
  refine ⟨by simpa using h.1, fun r' hr' k' hk' => ?_⟩
  have := index_lt hr' hk'
  have := h.1
  rw [bang (by simp; omega)]
  by_cases c : r' = r ∧ k' = k
  · simp only [c.1, c.2, List.getElem_set_self]; exact hx
  · rw [List.getElem_set_ne fun e' => c ⟨by rw [← block_div r' hk', ← e', block_div r hk], by rw [← block_mod r' hk', ← e', block_mod r hk]⟩,
      e r' hr' k' hk' c, ← bang]
    exact h.2 r' hr' k' hk'
theorem sum_step (g : ℕ → ℤ) {C n k : ℕ} (hk : k < C) (hn : n < 8 * C) : (∑ c ∈ range 8, if c * C + k < n + 1 then g c else 0) =
    (∑ c ∈ range 8, if c * C + k < n then g c else 0) + if k = n % C then g (n / C) else 0 := by
  have : (if k = n % C then g (n / C) else 0) = ∑ c ∈ range 8, if c * C + k = n then g c else 0 := by
    split
    · rename_i e
      rw [sum_eq_single (n / C) (fun c _ ne => if_neg fun e => ne (by rw [← e, block_div c hk]))
        (fun e => absurd (mem_range.2 (Nat.div_lt_of_lt_mul (by omega))) e), if_pos (by rw [e, Nat.div_add_mod'])]
    · rename_i ne
      exact (sum_eq_zero fun c _ => if_neg fun e => ne (by rw [← e, block_mod c hk])).symm
  rw [this, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by split_ifs <;> first | omega | simp

variable (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (ne : ρ ≠ .Huge)
include L ne
theorem seat_row (aimAt : To) {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (t : Array U64 15#usize) (lane : Element) (r s n : Usize)
    {R : ℕ} {v : alloc.vec.Vec U64} {E : ℕ → ℕ → ℤ} (hv : Table ρ R M.cols v.val E) (hR : R < 2 ^ 16) (hr : r.val < R)
    (hs : 8 * s.val + 8 ≤ M.rows) (hn : n.val = 8 * M.cols) (ht : ∀ k (h : k < t.val.length), IsScalar ρ t.val[k] (traceAt ρ k 1))
    (hl : IsRow ρ lane.val (laneOut ρ 0)) :
    places.seats_loop0_loop0 B ⟨0#usize, n⟩ aimAt m.rows m.cols m.at m.high t v r s lane ⦃ x => Table ρ R M.cols x.val fun r' k =>
      E r' k + if r' = r.val then ∑ c ∈ range 8, (if Widens aimAt then traceAt ρ (r.val % 8 + c) 1 else laneOut ρ 0 c) * M.val (8 * s.val + c) k
        else 0 ⦄ := by
  have := hm.caps
  have ec := hm.cols
  have big : R * M.cols < 2 ^ 32 := (Nat.mul_lt_mul'' hR hm.caps.2).trans_eq (by norm_num)
  unfold places.seats_loop0_loop0
  generalize hf : (fun c => if Widens aimAt then traceAt ρ (r.val % 8 + c) 1 else laneOut ρ 0 c) = f
  refine index_loop _ (fun i (x : alloc.vec.Vec U64) => Table ρ R M.cols x.val fun r' k => E r' k + if r' = r.val then
    ∑ c ∈ range 8, if c * M.cols + k < i then f c * M.val (8 * s.val + c) k else 0 else 0) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro i it it' x hi nx hx
    simp only [places.seats_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.wide_eq, decide_eq_true_eq]
    refine spec_bind (div_ok _ _ (by omega)) fun c hc => spec_bind (rem_ok _ _ (by omega)) fun k hk => ?_
    rw [ec] at hc hk
    have c8 : c.val < 8 := hc ▸ Nat.div_lt_of_lt_mul (by omega)
    have kC : k.val < M.cols := hk ▸ Nat.mod_lt _ (by omega)
    have lt := index_lt hr kC
    refine spec_bind (Pₘ := fun a : U64 => IsScalar ρ a (f c.val)) ?_ fun a ha => ?_
    · subst hf
      split
      · rename_i w
        refine spec_bind (rem_ok _ _ (by simp)) fun a ha => spec_bind (add_ok _ _ (by simp [ha]; omega)) fun b hb => ?_
        simp only [UScalar.ofNatCore_val_eq, ha] at hb
        exact spec_mono (Array.index_usize_spec t b (by simp; omega)) fun x hx => by simp only [hx, if_pos w, ← hb]; exact ht _ _
      · rename_i w
        exact spec_mono (Array.index_usize_spec lane c (by simp; omega)) fun x hx => by simp only [hx, if_neg w]; exact hl _ _
    obtain ⟨p, ep, hp⟩ := spec_imp_exists (mul_ok r m.cols (by rw [ec]; omega))
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (add_ok p k (by rw [hp, ec]; omega))
    rw [hp, ec] at hj
    have jl : j.val < x.val.length := by rw [hj, hx.1]; exact lt
    simp only [ep, ej, bind_tc_ok, Build.idx _ _ jl, Build.idxMut _ _ jl, Std.uncurry_apply_pair]
    refine spec_bind (mul_ok _ _ (by simp; omega)) fun b hb => spec_bind (add_ok _ _ (by simp [hb]; omega)) fun d hd => ?_
    simp only [UScalar.ofNatCore_val_eq, hb] at hd
    refine spec_bind (Matrix.row_spec m M hm d (by omega)) fun row hrow => ?_
    have rl := hm.row_length (r := d.val) (by omega)
    have rw' := hm.row (fun e => absurd e ne) (r := d.val) (by omega)
    rw [← hrow] at rl rw'
    simp only [Build.sidx row k (by omega), bind_tc_ok]
    have old := hx.2 _ hr _ kC
    rw [← hj, bang jl] at old
    refine spec_bind (L.mul ne _ _ _ _ ha (rw' k.val (by omega))) fun u hu => spec_bind (L.add ne _ _ _ _ old hu) fun w hw =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Build.vec_val (by simp [hx.1]; omega), hj]
    refine hx.set hr kC ?_ fun r' _ k' hk' c => ?_
    · simpa only [if_true, sum_step _ kC (show i.val < _ by omega), if_pos hk, ← hc, ← hd, add_assoc] using hw
    · by_cases e : r' = r.val
      · rw [if_pos e, if_pos e, sum_step _ hk' (by omega), if_neg fun e' => c ⟨e, e'.trans hk.symm⟩, add_zero]
      · rw [if_neg e, if_neg e]
  · rintro it it' x nx hx
    simp only [places.seats_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.1, fun r' hr' k hk => ?_⟩
    refine (hx.2 r' hr' k hk).congr (congrArg _ (congrArg _ (if_congr Iff.rfl (sum_congr rfl fun c hc => ?_) rfl)))
    have := index_lt (mem_range.1 hc) hk
    rw [if_pos (show _ < n.val by omega), ← hf]
theorem seats_spec (nq : ρ ≠ .Q) (aimAt : To) (t : Terms) (a : Slice Element) (y : List (Pt ρ)) (k : ℕ) (ht : Valid t) (ha : AreElems ρ a.val y)
    (hy : y.length = t.slots.val * k) (h1 : 1 ≤ k) (h2 : k ≤ 256) :
    places.seats B t aimAt a ⦃ r => IsMat ρ r (seats t ρ aimAt y) ∧ r.high.val = [] ⦄ := by
  have := sizes ht
  have ek : y.length / t.slots.val = k := by rw [hy, Nat.mul_div_cancel_left _ (by omega)]
  have es : y.length / k = t.slots.val := by rw [hy, Nat.mul_div_cancel _ (by omega)]
  unfold places.seats
  refine spec_bind (div_ok _ _ (by omega)) fun c hc => ?_
  rw [Slice.len_val, Slice.length, elems_length ha, ek] at hc
  refine spec_bind (points.expand_spec B ne a c y ha (by omega) (by omega) (by rw [hy, hc]; exact Dvd.intro_left _ rfl) (by rw [hc, es]; omega))
    fun m ⟨hm, _⟩ => spec_bind (points.traces_spec B ne) fun tr ⟨_, htr⟩ => ?_
  rw [hc] at hm
  have rows : (expand ρ y k).rows = t.slots.val * 8 := by rw [expand_rows, es, coords_eq nq]
  have cols : (expand ρ y k).cols = k * 8 := by rw [expand_cols, coords_eq nq]
  have ec := hm.cols
  simp only [Build.toEq, Build.wide_eq, bind_tc_ok, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun s : Usize => s.val = if aimAt = .Level then 1 else t.slots.val) (by split <;> simp) fun s hs => ?_
  have sl : s.val ≤ t.slots.val := by rw [hs]; split <;> omega
  refine spec_bind (Pₘ := fun n : Usize => n.val = if Widens aimAt then 8 * s.val else s.val) (by
    split
    · exact mul_ok _ _ (by simp; omega)
    · simp) fun n hn => ?_
  have nl : n.val ≤ 8 * 256 := by rw [hn]; split <;> omega
  refine spec_bind (Matrix.new_spec _ _ (by omega) (by omega)) fun out ⟨ho, hh⟩ => ?_
  replace ho := ho ρ
  rw [ec] at ho
  unfold places.seats_loop0
  let F (r j : ℕ) : ℤ := ∑ c ∈ range 8, (if Widens aimAt then traceAt ρ (r % 8 + c) 1 else laneOut ρ 0 c) *
    (expand ρ y k).val (8 * (if Widens aimAt then r / 8 else r) + c) j
  refine spec_bind (index_loop _ (fun i (x : alloc.vec.Vec U64) => Table ρ n.val (expand ρ y k).cols x.val fun r j => if r < i then F r j else 0)
    (fun x => Table ρ n.val (expand ρ y k).cols x.val F) _ _ _ (by simp) ⟨ho.length, fun r hr j hj => by
      simpa using ho.entry (fun e => absurd e ne) hr hj⟩ ?_ ?_) fun v hv => (spec_ok _).2 ⟨?_, hh⟩
  · rintro r it it' x hr nx hx
    rw [ho.rows, matZero_rows] at hr
    simp only [places.seats_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.wide_eq, decide_eq_true_eq]
    refine spec_bind (Pₘ := fun s : Usize => s.val = if Widens aimAt then r.val / 8 else r.val) (by
      split
      · exact div_ok _ _ (by simp)
      · simp) fun u hu => spec_bind (points.lane_out_spec B ne _ (by simp)) fun lane hl => spec_bind (mul_ok _ _ (by simp; omega)) fun w hw =>
      spec_bind (seat_row B ne aimAt hm tr lane r u w hx (by omega) hr (by rw [rows, hu]; rw [hn] at hr; split_ifs at hr ⊢ <;> omega) (by simp [hw, ec])
        (fun k h => htr k h fun e => absurd e nq) hl) fun x' hx' => (spec_ok _).2 ⟨_, rfl, hx'.1, fun r' hr' j hj => ?_⟩
    convert hx'.2 r' hr' j hj using 1
    by_cases e : r' = r.val
    · simp only [e, hu, F, Nat.lt_succ_self, Nat.lt_irrefl, if_true, if_false, zero_add]
    · simp only [e, if_false, add_zero, show r' < r.val + 1 ↔ r' < r.val by omega]
  · rintro it it' x nx hx
    simp only [places.seats_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.1, fun r hr j hj => ?_⟩
    simpa only [ho.rows, matZero_rows, if_pos hr] using hx.2 r hr j hj
  · have e : seats t ρ aimAt y = ⟨n.val, (expand ρ y k).cols, F⟩ := by
      unfold seats
      by_cases c : Widens aimAt <;> simp only [F, hn, hs, ek, c, if_true, if_false]
    rw [e]
    exact isMat_of_entries ho.rows ho.cols ho.caps hv.1 hh hv.2

end Refine.LargeEngine.Proof.Places
