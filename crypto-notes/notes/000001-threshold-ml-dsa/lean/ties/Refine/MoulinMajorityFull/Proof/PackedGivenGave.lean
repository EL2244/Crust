import Refine.MoulinMajorityFull.Proof.PackedGivenGaveParts
import Refine.MoulinMajorityFull.Proof.PackedGivenSides
import Refine.MoulinMajorityFull.Proof.PackedShapeFold
open Rust Moulin MoulinMajority.Packed
open MoulinMajority moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull

theorem sidesL_fst_dvd (k : ℕ) (shows : List Reveal) (xs : List (List Fp)) (hx : xs.length = shows.length)
    (hm : ∀ i (h : i < xs.length), k ∣ (xs[i]).length) :
    ∀ p ≤ shows.length, k ∣ (sidesL k (shows.take p) (xs.take p)).1.length := by
  intro p
  induction p with
  | zero => intro _; simp [sidesL]
  | succ p ih =>
    intro hp
    rw [sidesL_take_succ k shows xs p (by omega) (by omega)]
    have h1 := ih (by omega)
    have h2 := hm p (by omega)
    simp only [addTo, List.length_append]
    cases (shows[p]'(by omega)).kind <;> simp [contrib, mixUnitsL] <;>
      first | exact h1 | exact h1.add h2 | exact h1.add (h2.add h2)

variable [X : Rust.Ext] {G : Setup} {t : _root_.MoulinMajority.Task G}

omit [X : Rust.Ext] in
@[step] theorem unread_spec {gv : packed.given.Gives} (h : ShapeIs gv.shape t) (hk0 : 0 < t.slots) (shows : Slice Reveal)
    (hb : t.slots * ((lensOf shows.val).sum) ≤ Usize.max) :
    packed.given.unread gv shows ⦃ r => r.val.map fpOf = List.replicate (t.slots * (lensOf shows.val).sum) 0 ∧ ∀ w ∈ r.val, FpOk w ⦄ := by
  have hs : (lensOf shows.val).sum ≤ Usize.max := le_trans (Nat.le_mul_of_pos_left _ hk0) hb
  unfold packed.given.unread
  step with unread_loop_spec shows hs as ⟨c, hc⟩
  step with shape_k_spec h as ⟨k, hk⟩
  have : k.val * c.val ≤ Usize.max := by rw [hk, hc]; exact hb
  step as ⟨i2, hi2⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2 rfl as ⟨r, hr, _⟩
  have z0 : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = 0 := by unfold FpOk fpOf field.Fp.ZERO; simp
  refine ⟨by rw [hr, List.map_replicate, z0.2, hi2, hk, hc], fun w hw => ?_⟩
  rw [hr] at hw; rw [List.eq_of_mem_replicate hw]; exact z0.1

omit [X : Rust.Ext] in
@[step] theorem gave_spec (ht : Packed.Ok t) {gv : packed.given.Gives} (hg : GivesIs gv t) (shows : Slice Reveal)
    (told : Slice field.Fp) (read : alloc.vec.Vec field.Fp) (hT : ∀ w ∈ told.val, FpOk w) (hR : ∀ w ∈ read.val, FpOk w)
    (hn : (lensOf shows.val).sum ≤ 2 ^ 22) (hkn : t.slots * (lensOf shows.val).sum ≤ 2 ^ 23)
    (hmix : ∀ sh ∈ shows.val, sh.kind = .Mixed → (t.slots * sh.covers.val.length) % (Check.ceilDiv 256 t.slots * t.slots) = 0)
    (hcov : ∀ sh ∈ shows.val, ∀ c ∈ sh.covers.val, t.slots * c.val + t.slots ≤ told.val.length)
    (hrl : t.slots * (lensOf shows.val).sum ≤ read.val.length) :
    packed.given.gave gv shows told read ⦃ r =>
      let held := heldAll t.slots shows.val (read.val.map fpOf) (told.val.map fpOf)
      let S := sidesL t.slots shows.val held
      ((∃ sh ∈ shows.val, sh.kind = .Square) ∧ ¬ rootedL shows.val held → r = .Err (End.Failed Test.SquareOrBit)) ∧
      ((¬ ∃ sh ∈ shows.val, sh.kind = .Square) ∨ rootedL shows.val held → ∃ c p h, r = .Ok (c, p, h) ∧
        h.val.map (fun v => bytes v.val) = held.map (fun x => pack [(false, x.length)] (ofP fun i => x.getD i 0)) ∧
        bytes c.val = pack [(false, S.2.2.length)] (ofP fun i => S.2.2.getD i 0) ∧
        p.val.length = #t.parties ∧ ∀ j (hj : j < p.val.length),
          bytes (p.val[j]).val = pack [(false, (givenWide t j S.1).length)] (ofP fun i => (givenWide t j S.1).getD i 0) ++
               pack [(false, (givenKept t j S.2.1).length)] (ofP fun i => (givenKept t j S.2.1).getD i 0)) ⦄ := by
  have hsc := seat_counts ht
  have hk63 : t.slots ≤ 63 := hsc.2.2.1
  unfold packed.given.gave
  step with shape_k_spec hg.shape as ⟨k, hk⟩
  step with shape_m_spec hg.shape as ⟨m, hm⟩
  have hr' : k.val * (lensOf shows.val).sum ≤ read.val.length := by rw [hk]; exact hrl
  step with held_all_spec shows told read k (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) (Slice.len shows))
    (by simp [alloc.vec.Vec.with_capacity]) hT hR hr' (by rw [hk]; omega) hn (by rw [hk]; exact hkn) (by rw [hk]; exact hcov)
    as ⟨held1, squared, hh1, hsq⟩
  simp only [core.mem.drop, bind_tc_ok]
  set xs := heldAll t.slots shows.val (read.val.map fpOf) (told.val.map fpOf) with hxsdef
  have hxl : xs.length = shows.val.length := by simp [hxsdef, heldAll]
  have hxi : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), xs[i] = heldOf t.slots shows.val[i] (startOf shows.val i)
      (read.val.map fpOf) (told.val.map fpOf) := by
    intro i h1 h2; simp [hxsdef, heldAll, List.getElem?_eq_getElem h1]
  have hh1' : held1.val.map (fun v => bytes v.val) = xs.map fun x => pack [(false, x.length)] (ofP fun i => x.getD i 0) := by
    rw [hh1, heldPacks, hk, List.take_of_length_le (by simp [heldAll])]
  have hhl : held1.val.length = shows.val.length := by have := congrArg List.length hh1'; simpa [hxl] using this
  have hxlen : ∀ i (h1 : i < shows.val.length) (h2 : i < xs.length), (xs[i]).length = t.slots * (shows.val[i]).covers.val.length := by
    intro i h1 h2; rw [hxi i h1 h2, heldOf_length]
  have hsumx : (xs.map List.length).sum = t.slots * (lensOf shows.val).sum := by
    have : xs.map List.length = (lensOf shows.val).map (t.slots * ·) := by
      apply List.ext_getElem (by simp [lensOf, hxl])
      intro i h1 h2
      simp only [List.getElem_map]
      rw [hxlen i (by simpa [hxl] using h1) (by simpa using h1)]; simp [lensOf]
    rw [this, List.sum_map_mul_left, List.map_id']
  have hgs : packed.given.given_sides gv shows (alloc.vec.Vec.deref held1) ⦃ r =>
      SidesIs r.1 (sidesL t.slots shows.val xs) ∧ (r.2 = true ↔ rootedL shows.val xs) ⦄ := by
    unfold packed.given.given_sides
    step with shape_k_spec hg.shape as ⟨k2, hk2⟩
    have hl := sides_loop_spec shows (alloc.vec.Vec.deref held1) k2 xs hxl (by simp [Code.deref_val, hhl])
      (by
        intro i h1 h2
        have := List.getElem_of_eq hh1' (i := i) (by simp; simpa [Code.deref_val] using h1)
        simpa [Code.deref_val] using this)
      (by intro i h1 h2; rw [hk2]; exact hxlen i h1 h2)
      (by intro i h1 h2 hkm; rw [hk2, hxlen i h1 h2]; exact hmix _ (List.getElem_mem _) hkm)
      (by omega) (by omega) (by rw [hsumx]; omega)
      (Array.make 3#usize [alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new field.Fp, alloc.vec.Vec.new field.Fp])
      ⟨by simp [sidesL, alloc.vec.Vec.new, Array.make], by simp [alloc.vec.Vec.new, Array.make]⟩
    rw [hk2] at hl
    exact hl
  step with hgs as ⟨sides, rooted, hS, hRt⟩
  have hsl3 : sides.val.length = 3 := sides.property
  have hSd : ∀ d (hd : d < 3), (sides.val[d]!).val.map fpOf = [(sidesL t.slots shows.val xs).1, (sidesL t.slots shows.val xs).2.1,
      (sidesL t.slots shows.val xs).2.2].getD d [] := by
    intro d hd
    have := congrArg (fun l => l.getD d []) hS.1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show d < sides.val.length by omega),
      getElem!_pos sides.val d (by omega)] using this
  have hgd : ∀ d (hd : d < 3), Goods fpLaws (sides.val[d]!).val := by
    intro d hd; rw [getElem!_pos sides.val d (by omega)]; exact hS.2 _ (List.getElem_mem _)
  have hlen := sidesL_len t.slots shows.val xs hxl shows.val.length le_rfl
  rw [List.take_of_length_le le_rfl, List.take_of_length_le (by omega)] at hlen
  have hmod := sidesL_fst_dvd t.slots shows.val xs hxl (fun i h => by
    rw [hxlen i (by omega) h]; exact Dvd.intro _ rfl) shows.val.length le_rfl
  rw [List.take_of_length_le le_rfl, List.take_of_length_le (by omega)] at hmod
  have l0 : (sides.val[0]!).val.length = (sidesL t.slots shows.val xs).1.length := by
    have := congrArg List.length (hSd 0 (by omega)); simpa using this
  have l1 : (sides.val[1]!).val.length = (sidesL t.slots shows.val xs).2.1.length := by
    have := congrArg List.length (hSd 1 (by omega)); simpa using this
  have l2 : (sides.val[2]!).val.length = (sidesL t.slots shows.val xs).2.2.length := by
    have := congrArg List.length (hSd 2 (by omega)); simpa using this
  have hsq' : squared = true ↔ ∃ sh ∈ shows.val, sh.kind = .Square := by
    rw [hsq, List.any_eq_true]
    constructor
    · rintro ⟨sh, h1, h2⟩; exact ⟨sh, h1, by revert h2; cases sh.kind <;> simp [isSq]⟩
    · rintro ⟨sh, h1, h2⟩; exact ⟨sh, h1, by rw [h2]; rfl⟩
  have hgv : GivesIs { shape := gv.shape, reader := gv.reader, to_parties := gv.to_parties, to_signers := gv.to_signers } t := by
    cases gv; exact hg
  have h0 : (sides.val[0]!).val.length % t.slots = 0 := by rw [l0]; exact Nat.mod_eq_zero_of_dvd hmod
  have hs0 : (sides.val[0]!).val.length ≤ 2 ^ 24 := by rw [l0]; rw [hsumx] at hlen; omega
  have hs1 : (sides.val[1]!).val.length ≤ 2 ^ 24 := by rw [l1]; rw [hsumx] at hlen; omega
  have hs2 : 44 * (sides.val[2]!).val.length ≤ Usize.max := by
    have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    rw [l2]; rw [hsumx] at hlen; omega
  have hcommon : ∀ v : alloc.vec.Vec field.Fp, v = sides.val[2]! →
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref v) ⦃ c =>
        bytes c.val = pack [(false, (sidesL t.slots shows.val xs).2.2.length)]
             (ofP fun i => (sidesL t.slots shows.val xs).2.2.getD i 0) ⦄ := by
    intro v hv
    refine spec_mono (Bits.write_p (s := alloc.vec.Vec.deref v) (n := v.val.length)
      (by simpa [Code.deref_val] using holdsP_goods v.val (by rw [hv]; exact hgd 2 (by omega))) (by rw [hv]; exact hs2)) ?_
    intro c hc
    have hvm : v.val.map fpOf = (sidesL t.slots shows.val xs).2.2 := by rw [hv]; simpa using hSd 2 (by omega)
    have hvl : v.val.length = (sidesL t.slots shows.val xs).2.2.length := by rw [hv, l2]
    rw [hc, hvl]; congr 2; funext i; rw [← hvm]; simp [List.getD_eq_getElem?_getD]
  have hpartEq : ∀ j, partBytes t j ((sides.val[0]!).val.map fpLaws.val) ((sides.val[1]!).val.map fpLaws.val) =
      partBytes t j (sidesL t.slots shows.val xs).1 (sidesL t.slots shows.val xs).2.1 := by
    intro j
    rw [show (sides.val[0]!).val.map fpLaws.val = (sidesL t.slots shows.val xs).1 by simpa using hSd 0 (by omega),
      show (sides.val[1]!).val.map fpLaws.val = (sidesL t.slots shows.val xs).2.1 by simpa using hSd 1 (by omega)]
  split
  · rename_i hsqt
    simp only [_root_.moulin_majority_full.check, holds, bind_tc_ok]
    split
    · rename_i hro
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with gave_parts1_spec ht gv.shape gv.reader gv.to_parties gv.to_signers hgv sides (hgd 0 (by omega))
        (hgd 1 (by omega)) h0 hs0 hs1 m hm (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) m) rfl as ⟨pr, hp1, hp2⟩
      step as ⟨v, hv⟩
      step with hcommon v (by rw [hv]; simp) as ⟨c, hc⟩
      refine ⟨fun _ _ _ hnr => absurd ((hRt).1 hro) hnr, fun _ => ⟨c, pr, held1, rfl, hh1', hc, hp1, fun j hj => by
        rw [hp2 j hj, hpartEq]; rfl⟩⟩
    · rename_i hro
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      refine ⟨fun _ _ _ _ => rfl, fun h => ?_⟩
      rcases h with h | h
      · exact absurd (hsq'.1 hsqt) h
      · exact absurd ((hRt).2 h) hro
  · rename_i hsqt
    step with gave_parts2_spec ht gv.shape gv.reader gv.to_parties gv.to_signers hgv sides (hgd 0 (by omega))
      (hgd 1 (by omega)) h0 hs0 hs1 m hm (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) m) rfl as ⟨pr, hp1, hp2⟩
    step as ⟨v, hv⟩
    step with hcommon v (by rw [hv]; simp) as ⟨c, hc⟩
    refine ⟨fun x hx hkx _ => absurd (hsq'.2 ⟨x, hx, hkx⟩) (by simpa using hsqt), fun _ => ⟨c, pr, held1, rfl, hh1', hc, hp1, fun j hj => by
      rw [hp2 j hj, hpartEq]; rfl⟩⟩

omit [X : Rust.Ext] in
@[step] theorem fold_entry_spec (ht : Packed.Ok t) {gv : packed.given.Gives} (hg : GivesIs gv t) (count j : Usize)
    (hj : j.val < #t.parties) (entry : Slice U8) (z : Vals) (he : bytes entry.val = pack [(false, count.val)] z)
    (hc : count.val ≤ 2 ^ 22) (read : Slice field.Fp) (hr : ∀ w ∈ read.val, FpOk w)
    (hl : read.val.length = count.val * t.slots) :
    packed.given.fold_entry gv count j entry read ⦃ r => (∀ w ∈ r.val, FpOk w) ∧
      r.val.map fpOf = (List.range read.val.length).map fun n => (read.val.map fpOf).getD n 0 +
        ((lagrL (numL (sPts t)) (((slotAt (n % t.slots) : ℕ) : ZMod P))).getD j.val 0) * (z (n / t.slots)).1 ⦄ := by
  have hsc := seat_counts ht
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold packed.given.fold_entry
  have hel : entry.val.length = Form.size [(false, count.val)] := by
    have := congrArg List.length he; rwa [bytes_length, pack_length_size] at this
  have hsz : Form.size [(false, count.val)] ≤ 2 ^ 25 := by rw [Bits.size_one]; simp [_root_.MoulinMajority.width]; omega
  step with Bits.read_p entry hel (by omega) as ⟨vals, hvals⟩
  rw [he, Bits.holdsP_pack] at hvals
  obtain ⟨gvals, evals⟩ := Bits.holdsP_iff.1 hvals
  have hvl : vals.val.length = count.val := by have := congrArg List.length evals; simpa using this
  step as ⟨s, hs⟩
  have hsv : s.val = vals.val := by rw [hs]; simp [List.slice, hvl]
  have hRl : gv.reader.weights.val.length = t.slots := by
    have := congrArg List.length hg.reader; simpa [slotsOf] using this
  have hRw : ∀ w ∈ gv.reader.weights.val, j.val < w.val.length ∧ Goods fpLaws w.val := by
    intro w hw
    refine ⟨?_, hg.readerGood w hw⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := congrArg (fun l => (l.getD i []).length) hg.reader
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at this
    have hi' : i < (slotsOf t).length := by simp [slotsOf]; omega
    simp [List.getElem?_eq_getElem hi', lagrL_length, numL, sPts_length] at this
    omega
  step with reader_fold_spec fpLaws gv.reader j s read (by omega) hRw (by rw [hsv]; exact gvals) hr
    (by rw [hl, hsv, hvl, hRl]) as ⟨r, e1, e2, e3⟩
  refine ⟨e2, ?_⟩
  show List.map fpLaws.val r.val = _
  rw [e3]
  apply List.map_congr_left
  intro n hn; simp only [List.mem_range] at hn
  have hk : 0 < t.slots := by omega
  have hnk : n % t.slots < t.slots := Nat.mod_lt _ hk
  have hnv : n / t.slots < count.val := by rw [Nat.div_lt_iff_lt_mul hk, ← hl]; exact hn
  refine congrArg₂ (· + ·) rfl ?_
  rw [hRl]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [wAt]
    have := congrArg (fun l => (l.getD (n % t.slots) []).getD j.val 0) hg.reader
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show n % t.slots < gv.reader.weights.val.length by omega),
      Option.map_some, Option.getD_some] at this ⊢
    rw [this]
    simp [slotsOf, hnk]
  · rw [hsv]
    have := congrArg (fun l => l.getD (n / t.slots) 0) evals
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
    exact this.trans (by simp [Bits.wordsOf, hnv])
end Refine.MoulinMajorityFull.Packed
