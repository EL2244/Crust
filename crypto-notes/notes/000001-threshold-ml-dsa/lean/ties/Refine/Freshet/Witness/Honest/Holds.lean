import Refine.Freshet.Witness.Honest.Parts
/-! # The columns, the rows and the vouch -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.RangeKeys (pack_length cut_length)
open Refine.RangeKeys.Bridge (blend_length)
open Refine.RangeKeys.Spec (Vals cut pack packedLen addVals subVals)
variable {R : Run}

theorem sub_add_vals {a b : Vals} (h : a.length = b.length) : subVals (addVals a b) b = a :=
  List.ext_getElem (by simp [addVals, subVals, h]) fun k _ _ => by simp [addVals, subVals]
theorem column_length (l j : ℕ) : ((R.echoed l).column R.g R.base j).length = 36 * R.sh.views := blend_length ..
theorem padded_length (v : Vals) (k : Bytes) : (addVals v (columnPad R.O k v.length)).length = v.length := by
  rw [addVals, List.length_zipWith, columnPad, Sharing.valsG_length, min_self]
theorem covered_short (L : R.Lays) (l j : ℕ) : (R.covered l j).length < 2 ^ 30 := by
  have := L.sizes.2.1
  rw [Run.covered, DealEchoed.covered]
  split
  · exact Nat.two_pow_pos _
  · rw [List.length_append, pack_length, padded_length, column_length, stamp, Sharing.bytesG_length, packedLen]; omega
/-- A party outside the base reads the columns that an honest party sent. -/
theorem uncover_eq (h : R.Fair) {l j : ℕ} (hl : l ∈ R.S) (nb : l ∉ R.base) (hj : j ∈ R.S) (ne : j ≠ l) :
    (R.final l).uncover R.O j (R.covered j l) = (R.echoed j).column R.g R.base l := by
  have out : (R.echoed j).held.links.out[l - 1]! = link R.O R.sid j l (R.secret j l) := parties_at _ (rising_mem h.rising hl)
  have back : (R.final l).links.back[j - 1]! = link R.O R.sid j l (R.secret j l) :=
    (on_at _ _ (rising_mem h.rising hj)).trans (if_pos (List.mem_filter.2 ⟨hj, decide_eq_true ne⟩))
  rw [Run.covered, DealEchoed.covered, if_neg (show ¬ (l = (R.echoed j).session.me ∨ _) from not_or.2 ⟨ne.symm, nb⟩), out, Opened.uncover, back]
  have len := column_length (R := R) j l
  generalize (R.echoed j).column R.g R.base l = v at len
  generalize link R.O R.sid j l (R.secret j l) = k
  have pl := padded_length (R := R) v k
  have rd := Sharing.readVals_pack (pl.trans len)
  generalize hy : pack (addVals v (columnPad R.O k v.length)) = y at rd
  have e : (y ++ stamp R.O k y).length - 32 = y.length := by rw [List.length_append, stamp, Sharing.bytesG_length]; omega
  rw [e, List.drop_left, List.take_left, if_neg (not_not.2 rfl), show (R.final l).session.shape = R.sh from rfl, rd]
  dsimp only
  rw [pl]
  exact sub_add_vals (by rw [columnPad, Sharing.valsG_length])
theorem decode_eq (h : R.Fair) (V : R.Values) (L : R.Lays) {l : ℕ} (hl : l ∈ R.S) (nb : l ∉ R.base) (seed : Bytes) :
    (R.final l).decodeRows R.O R.g (R.all (R.covered · l)) seed = .ok (R.trueRows l) := by
  obtain ⟨s1, s2, s3, -⟩ := h.sizes
  have sent : ∀ j ∈ R.g.s.parties, (if j = (R.final l).session.me then (R.final l).rows[0]! else
      if j ≤ (R.all (R.covered · l)).length ∧ (R.final l).links.heard[j - 1]! = true then
        (R.final l).uncover R.O j (R.all (R.covered · l))[j - 1]! else []) =
      if j ∈ R.S then (List.range (36 * R.sh.views)).map fun k => (R.rowPoly l k).eval (j : Fq) else [] := fun j hj => by
    have heard : (R.final l).links.heard[j - 1]! = if j ∈ R.S.filter (· ≠ l) then true else false := on_at _ _ hj
    rw [← column_eq h V L, heard, show (R.final l).session.me = l from rfl]
    by_cases c : j = l
    · rw [if_pos c, c, if_pos hl, show (R.final l).rows = [_] from if_neg nb]; rfl
    rw [if_neg c]
    by_cases d : j ∈ R.S
    · rw [if_pos d, if_pos ⟨by rw [Run.all, on_length]; exact (mem_parties.1 hj).2, if_pos (List.mem_filter.2 ⟨d, decide_eq_true c⟩)⟩,
        Run.all, on_mem h.rising _ _ d, uncover_eq h hl nb d c]
    · rw [if_neg d, if_neg fun e => by rw [if_neg fun m => d (List.mem_of_mem_filter m)] at e; cases e.2]
  have pos := L.sizes.1
  rw [← rowPoly_coeffs]
  refine rowsDecode R.O R.g (R.final l) _ seed (R.rowPoly l) h.ok (show 0 < 36 * R.sh.views by omega) (rowPoly_degree l) ?_ ?_ ?_
  · rw [filter_eq h.rising fun j hj => ?_]
    · omega
    rw [decide_eq_true_iff]; beta_reduce; rw [sent j hj]
    refine ⟨fun e => by_contra fun d => ?_, fun d => if_pos d⟩
    rw [if_neg d] at e
    have := congrArg List.length e
    rw [List.length_map, List.length_range] at this
    change 0 = 36 * R.sh.views at this
    omega
  all_goals rw [List.filter_eq_nil_iff.2 fun j hj e => by
    rw [decide_eq_true_iff] at e; beta_reduce at e; rw [sent j hj] at e
    split at e
    exacts [e.2 rfl, e.1 rfl]]
  exacts [Nat.zero_le _, nofun]

theorem vouch_eq [Lock] (h : R.Fair) (V : R.Values) (L : R.Lays) (P : R.Plans) (T : R.Tables) {l : ℕ} (hl : l ∈ R.S) :
    (R.final l).vouch R.O R.g R.lastReq (R.all (R.covered · l)) (R.seed l 9) (R.lasting l) = .ok (R.done l) := by
  have a : 51 * (R.final l).session.shape.keys * (R.final l).plan.makers.length = R.ops.length := by
    rw [P.ops, ← L.makers.1]; rfl
  have keys : (R.final l).plan.keys R.O R.g (R.final l).session.sid (R.final l).sorted (R.final l).digests R.lastReq = .ok R.pks :=
    P.keys _ _ fun i hi => on_mem h.rising _ _ (L.makers.2.2.2 hi)
  have tab : tableFrom R.O R.g (R.final l).session.shape (R.final l).digest R.pks (R.final l).base (R.lastReq.drop R.ops.length) =
      .ok R.table := by rw [Run.lastReq, List.drop_left]; exact T.table.1
  have rows : (if (R.final l).columns[(R.final l).session.me - 1]! = [] then
      (R.final l).decodeRows R.O R.g (R.all (R.covered · l)) (R.own l) else pure (R.final l).rows) = .ok (R.trueRows l) := by
    have col : (R.final l).columns[(R.final l).session.me - 1]! =
        if l ∈ R.base then cut (R.low l l) (R.sh.locksAt R.g) (36 * R.sh.views) else [] := on_at _ _ (rising_mem h.rising hl)
    rw [col]
    by_cases c : l ∈ R.base
    · rw [if_pos c, if_neg, trueRows_base h V L c]
      · exact congrArg Except.ok (if_pos c)
      · have := L.sizes.1
        refine List.ne_nil_of_length_pos ?_
        rw [cut_length, (V.curve l).1, Shape.low]; omega
    · rw [if_neg c, if_pos rfl, decode_eq h V L hl c]
  have few : ¬ ∃ v < (R.final l).session.shape.views, (R.table.entry v).nonce ≠ noNonce ∧
      (R.final l).nonces.length ≤ (R.table.entry v).nonce := fun ⟨v, hv, ne, le⟩ => by
    have r := T.reads v hv
    have n : (R.final l).nonces.length = R.supply := (List.length_map _).trans List.length_range
    split at r
    · rw [r.1, r.2.1] at le; omega
    · exact ne r
  rw [Opened.vouch, show (R.final l).session.on R.g = .ok () from if_pos rfl, a]
  simp only [bind, Except.bind]
  rw [if_neg (by rw [Run.lastReq, List.length_append, T.table.2.2.1]; exact not_not.2 rfl), keys]
  simp only [Except.mapError, tab]
  rw [if_neg few]
  split at rows <;> rename_i c
  · rw [if_pos c]; erw [rows]; rfl
  · rw [if_neg c, rows]; rfl

theorem holds [Lock] (h : R.Deals) (V : R.Values) (L : R.Lays) (P : R.Plans) (T : R.Tables) : R.Holds :=
  ⟨covered_short L, fun _ => vouch_eq h.toFair V L P T, fun l hl =>
    ⟨_, (holding_eq h.toFair L T l).symm ▸ (parts_fit h.toFair L l).load (rising_mem h.rising hl)⟩⟩

end Refine.Freshet.Prepare.Honest
