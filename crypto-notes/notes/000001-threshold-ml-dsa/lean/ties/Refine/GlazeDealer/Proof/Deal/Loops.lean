import Refine.GlazeDealer.Proof.Deal.Rows
import Refine.GlazeDealer.Proof.Whole.Sums
import Refine.Glaze.Proof.Steer.Base
/-! # The loops of deal_pieces -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


theorem cast_nat (z : I64) (h : 0 ≤ z.val) : (IScalar.hcast .U64 z).val = z.val.toNat := by
  have := z.hBounds
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h (by simp only [UScalarTy.numBits, IScalarTy.numBits] at *; omega)]
theorem form_loop (hw : Words64) (a : Std.Array I64 7#usize) (n : Usize) (hn : n.val = 7) (v : Vec U8) (hv : v.val.length = 9)
    (h : ∀ x ∈ a.val, 0 ≤ x.val) : dealer.deal_pieces_loop0 ⟨0#usize, n⟩ v a ⦃ r =>
      text r = text v ++ ((ints a.val).map Int.toNat).flatMap (le 8) ∧ r.val.length = 65 ⦄ := by
  have big := hw.max
  have la : a.val.length = 7 := by simp
  unfold dealer.deal_pieces_loop0
  refine index_loop _ (fun k (w : Vec U8) => text w = text v ++ (((ints a.val).map Int.toNat).take k).flatMap (le 8) ∧
    w.val.length = 9 + 8 * k) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < a.val.length := by omega
    simp only [dealer.deal_pieces_loop0.body, e, lift, bind_tc_ok]
    step as ⟨x, ex⟩
    step with extend_spec w (core.num.U64.to_le_bytes (IScalar.hcast .U64 x)).to_slice (by simp; omega) as ⟨w', ew⟩
    refine ⟨_, rfl, ?_, by rw [ew]; simp; omega⟩
    rw [text, ew, bytes_append, to_slice_val, u64_to_le, ← text, h1, List.take_succ_eq_append_getElem (by simpa using hi),
      List.flatMap_append, List.append_assoc, cast_nat x (ex ▸ h _ (List.getElem_mem hi)), ex]
    simp [ints]
  · rintro it it' w e ⟨h1, h2⟩
    simp only [dealer.deal_pieces_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_of_length_le (by simp)] at h1, by omega⟩

/-- Each piece has m polynomials with entries of at most 2^12. -/
def Short (m : ℕ) (x : List (List R)) : Prop := ∀ y ∈ x, y.length = m ∧ ∀ j < m, ∀ c : Fin 256, |(y[j]!)[c]| ≤ 2 ^ 12
theorem Short.mem {m x} (h : Short m x) {y} (hy : y ∈ x) : ∀ a ∈ y, ∀ v ∈ a, |v| ≤ 2 ^ 12 := fun a ha v hv => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨c, hc, rfl⟩ := Vector.mem_iff_getElem.1 hv
  have := (h y hy).2 j ((h y hy).1 ▸ hj) ⟨c, hc⟩
  rwa [getElem!_pos y j hj] at this
theorem total_get (x : List (List R)) (j : ℕ) (c : Fin 256) : (total 0 none x j)[c] = (x.map fun y => (y[j]!)[c]).sum := by
  simp [total]
theorem total_le {m x} (h : Short m x) {j} (hj : j < m) (c : Fin 256) : |(total 0 none x j)[c]| ≤ x.length * 2 ^ 12 := by
  rw [total_get]
  induction x with
  | nil => simp
  | cons y x ih =>
    have := abs_le.1 (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    have := abs_le.1 ((h y (List.mem_cons_self ..)).2 j hj c)
    rw [List.map_cons, List.sum_cons, List.length_cons, abs_le]
    push_cast
    omega
theorem piece_short {l k t f i y} (fit : Gauss.Fits t.v₁ t.v₂ l k) (b1 : Rime.Lemmas.Sampler.bound t.v₁.1 t.v₁.2 ≤ 2 ^ 12)
    (b2 : Rime.Lemmas.Sampler.bound t.v₂.1 t.v₂.2 ≤ 2 ^ 12) (e : Nonce.draw₂ l k t f i = some y) : Short (l + k) [y.1] := by
  obtain ⟨a, b⟩ := Nonce.draw₂_mem fit e
  intro z hz
  rw [List.mem_singleton.1 hz]
  refine ⟨a, fun j hj c => (b j hj _ (Vector.getElem_mem c.isLt)).trans ?_⟩
  split_ifs <;> assumption
theorem pieces_loop (hw : Words64) {s l k t} (hs : Nonce.Ready s l k t) (same : t.v₀ = t.v₂)
    (b1 : Rime.Lemmas.Sampler.bound t.v₁.1 t.v₁.2 ≤ 2 ^ 12) (b2 : Rime.Lemmas.Sampler.bound t.v₂.1 t.v₂.2 ≤ 2 ^ 12)
    (n : Usize) (hn : n.val ≤ 25) {f} (d) (hd : Gives d f 0) (x : zeroize.Zeroizing (Vec (Vec Ints))) (hx : x.val.val = [])
    (sum : Vec Ints) (ls : sum.val.length = l + k) (h0 : ∀ j < l + k, ∀ c < 256, (sum.val[j]!).val[c]! = 0#i64) :
    Runs (dealer.deal_pieces_loop1 ⟨0#usize, n⟩ d s x sum) (draws (Nonce.draw₂ l k t f) n.val 0) fun r y =>
      Gives r.1 f y.2 ∧ r.2.1.val.val.map (·.val.map ip) = y.1 ∧ Short (l + k) y.1 ∧ r.2.2.val.length = l + k ∧
      ∀ j < l + k, ip r.2.2.val[j]! = total 0 none y.1 j := by
  have big := hw.max
  have one (i) : Nonce.draw l k t f i = Nonce.draw₂ l k t f i := by
    unfold Nonce.draw
    cases Nonce.draw₂ l k t f i <;> simp [same]
  unfold dealer.deal_pieces_loop1
  refine Runs.draws_loop _ _ (fun y i (r : draw.Draw × zeroize.Zeroizing (Vec (Vec Ints)) × Vec Ints) => Gives r.1 f i ∧
    r.2.1.val.val.map (·.val.map ip) = y ∧ Short (l + k) y ∧ r.2.2.val.length = l + k ∧ ∀ j < l + k, ip r.2.2.val[j]! = total 0 none y j)
    _ n _ 0 ⟨hd, by simp [hx], nofun, ls, fun j hj => ip_ext fun c hc => by rw [h0 j hj c hc]; simp [total]⟩ ?_ ?_
  · rintro i it it' ⟨d, x, sum⟩ y j hi e ly ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h4 h5
    simp only [dealer.deal_pieces_loop1.body, e, bind_tc_ok]
    rw [← bind_pure (Nonce.draw₂ l k t f j), ← one]
    refine Runs.bind (Nonce.draw_runs hw hs d h1) ?_
    rintro ⟨p, d1⟩ ⟨z, j1⟩ ez ⟨e1, g1⟩
    have sz := piece_short hs.shape.fits b1 b2 (one j ▸ ez) z (List.mem_singleton_self _)
    dsimp only at e1 g1 sz
    subst e1
    have lp : p.val.length = l + k := by simpa using sz.1
    have at' (j) (hj : j < l + k) : (p.val.map ip)[j]! = ip p.val[j]! := Nonce.map_ip _ _ (by omega)
    refine Runs.some ?_
    simp only [uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have sv : sum.slice.val = sum.val := rfl
    step with add_times_spec sum.slice p.deref 1#i64 (by simp [Slice.length, sv]; omega) (fun j hj c => by
      have hj : j < l + k := h4 ▸ hj
      have a := abs_le.1 (total_le h3 hj c)
      have b := abs_le.1 (sz.2 j hj c)
      rw [at' j hj] at b
      rw [sv, deref_val, h5 j hj, abs_lt]
      simp only [IScalar.ofInt_val_eq, one_mul]
      omega) as ⟨u, lu, eu⟩
    have lx : x.val.val.length = i.val := by rw [← ly, ← h2, List.length_map]
    step as ⟨w, ew⟩
    refine ⟨_, rfl, g1, by simp [ew, h2], fun z hz => (List.mem_append.1 hz).elim (h3 z) fun hz => List.mem_singleton.1 hz ▸ sz,
      lu.trans h4, fun j hj => Vector.ext fun c hc => ?_⟩
    have := eu j (hj.trans_eq h4.symm) ⟨c, hc⟩
    rw [sv, deref_val, h5 j hj, total_get] at this
    have t2 := total_get (y ++ [p.val.map ip]) j ⟨c, hc⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, at' j hj] at t2
    simp only [Fin.getElem_fin, IScalar.ofInt_val_eq, one_mul] at this t2
    exact this.trans t2.symm
  · rintro it it' ⟨d, x, sum⟩ y j e - h
    simp only [dealer.deal_pieces_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem vec_clone {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := inst.clone) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem members_loop (hw : Words64) (n : Usize) (hn : n.val ≤ 25) (x : zeroize.Zeroizing (Vec (Vec Ints)))
    (P : zeroize.Zeroizing (Vec (Vec Seed))) (lx : x.val.val.length = n.val) (lP : P.val.val.length = n.val) (v : Vec dealer.Member)
    (hv : v.val = []) : dealer.deal_pieces_loop4 ⟨0#usize, n⟩ x P v ⦃ M => M.val.length = n.val ∧ ∀ i < n.val, ∀ m ∈ M.val[i]?,
      m.id.val = i ∧ m.share = x.val.val[i]! ∧ m.rest = x.val.val[i]! ∧ m.scale.val = 1 ∧ m.pairs = P.val.val[i]! ⦄ := by
  have big := hw.max
  unfold dealer.deal_pieces_loop4
  refine index_loop _ (fun k (M : Vec dealer.Member) => M.val.length = k ∧ ∀ i < k, ∀ m ∈ M.val[i]?,
      m.id.val = i ∧ m.share = x.val.val[i]! ∧ m.rest = x.val.val[i]! ∧ m.scale.val = 1 ∧ m.pairs = P.val.val[i]!) _ _ _ _ (by simp)
    ⟨by simp [hv], nofun⟩ ?_ ?_
  · rintro i it it' M hi e ⟨h1, h2⟩
    simp only [dealer.deal_pieces_loop4.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
      alloc.vec.Vec.index_slice_index]
    step with Comb.vec_read x.val i (by omega) as ⟨a, ea⟩
    rw [vec_clone _ (Steer.clone_array _ fun _ => rfl), bind_tc_ok]
    step with Comb.vec_read x.val i (by omega) as ⟨b, eb⟩
    rw [vec_clone _ (Steer.clone_array _ fun _ => rfl), bind_tc_ok]
    step with Comb.vec_read P.val i (by omega) as ⟨c, ec⟩
    rw [vec_clone _ (Steer.clone_array _ fun _ => rfl), bind_tc_ok]
    step as ⟨M', eM⟩
    refine ⟨_, rfl, by simp [eM, h1], fun j hj m hm => ?_⟩
    rw [eM] at hm
    by_cases c' : j = i.val
    · rw [c', ← h1, List.getElem?_concat_length, Option.mem_def, Option.some.injEq] at hm
      subst hm
      exact ⟨c'.symm, c' ▸ ea, c' ▸ eb, rfl, c' ▸ ec⟩
    · rw [List.getElem?_append_left (by omega)] at hm
      exact h2 j (by omega) m hm
  · rintro it it' M e h
    simp only [dealer.deal_pieces_loop4.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Glaze.Dealer
