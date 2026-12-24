import Refine.Freshet.Witness.Run.Gather
/-! # From four votes to a full tally, and from four shares to the signature -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Finset Classical
open Fips204.Twin hiding cut first pack
open Refine.Nilas (field)
open Refine.Flurry (div_pair mod_pair)
open Refine.RangeKeys (range_map_get)
open Refine.RangeKeys.Spec (Vals cut zeros unpack lagrange points blend subVals)

theorem list_four {α : Type} {L : List α} (h : L.length = 4) : ∃ a b c d, L = [a, b, c, d] :=
  match L, h with
  | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
theorem cast_get (l : List ℕ) (j : ℕ) : (l.map (Nat.cast : ℕ → Fq))[j]! = (l[j]! : ℕ) := by
  by_cases h : j < l.length
  · simp [h]
  · rw [getElem!_neg (l.map (Nat.cast : ℕ → Fq)) j (by simpa using h), getElem!_neg l j h]; rfl
theorem then_ok {ε α β : Type} {x : Except ε α} {a : α} {f : α → Except ε β} {r} (h : x = .ok a) (h' : f a = r) : x >>= f = r :=
  h ▸ h'
theorem share_dig {v : Bytes} {k : ℕ} (h : k < 768) : dig 23 (piece (number v) 132 2208) k = field 23 (v.drop 132) k :=
  dig_piece v 132 h (by norm_num)
theorem unpack_share {v : Bytes} (lv : v.length = 2340) (h : ∀ k < 768, Nat.blt (dig 23 (piece (number v) 132 2208) k) 8380417 = true) :
    unpack (v.drop 132) 768 = .ok (shareOf v) := by
  have l : (v.drop 132).length = 2208 := by rw [List.length_drop, lv]
  refine if_pos ⟨l, fun k hk => share_dig hk ▸ Nat.blt_eq.mp (h k hk), ?_⟩
  have := number_lt (v.drop 132)
  rwa [l, Fips204.Pack.pow256] at this
theorem power_eq (g : ℕ) (k : Fin 256) : (powerT g k : Fq) = power g k := by
  unfold powerT power
  split_ifs
  exacts [minus, Nat.cast_one, Nat.cast_zero]
theorem slot_eq {u : ℕ} (h : u < 2) : slot u = ((8380416 - u : ℕ) : Fq) := by
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  all_goals decide +kernel
open Fips204 Refine.Mldsa in
theorem signed_eq {pk mu ct σ : Bytes} {ch : Challenge} {z : Vec 5 Fq} (lp : pk.length = 1952) (hm : ch.mu = mu)
    (hc : ch.ct.take 48 = ct) (hb : ch.c = sampleInBall (real.out ct)) (hh : ct = real.h (mu ++ Common.w1Encode ch.entry.w1) 48)
    (h : assemble ml65 real used pk ct (ofVec z) (ofVec fun i => ((ch.entry.w1 i).val : ℤ)) = some σ) :
    Refine.RangeKeys.Spec.Expands pk ∧ signed pk ch z = some σ := by
  have v := assembleSound ml65 (.inr (.inl rfl)) real used pk mu ct _ _ σ lp (by
    rw [Refine.Nilas.Signs.w1Encode_flat _ ch.entry.w1 fun i => ?_]
    · exact hh
    obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [← toVec_eq, toVec, ofVec, div_pair, mod_pair, Fin.getElem_fin, Vector.getElem_ofFn]) h
  have h' := h
  rw [assemble_eq] at h'
  split at h'
  · cases h'
  obtain ⟨A, hA, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨c, hc', -⟩ := Option.bind_eq_some_iff.1 h'
  rw [assemble_on _ _ hA hc'] at h
  rw [ball_out le_rfl hc'] at hb
  refine ⟨Option.isSome_iff_exists.2 ⟨A, hA⟩, ?_⟩
  simp only [signed, hA, hm, hc, hb, show Vector.ofFn c.get = c from Vector.ofFn_getElem, h, v, Option.bind_eq_bind, Option.bind_some,
    if_true]

variable [Lock] {O : Oracles} (hO : Real O) {tab keys t dg M : Bytes} {L : List Bytes}
theorem rows_fold (hL : L.length = 4) (lv : ∀ j < 4, L[j]!.length = 140) (c : ∀ j < 4, (pieces (number L[j]!) (32 + 16) 2).all canon = true)
    (hd : digest O tab M = dg) : ([1, 2, 3, 4].zip L).foldlM (fun x v => x.add four v.1 v.2) (Rows.new O four tab M) =
      .ok ⟨tab, tallied 0 32 dg L [] 0⟩ := by
  have add {x : Rows} (hx : x.tally.lock = 0) (i : ℕ) (hi : i < 4) (h : x.tally.ballots[i]! = none) : x.add four (i + 1) L[i]! =
      .ok { x with tally := { x.tally with ballots := x.tally.ballots.set i (some (ballotAt 32 L[i]!)) } } := by
    rw [Rows.add, show four.firstLen = 140 from rfl, if_neg (not_not.2 (lv i hi)), tally_add (a := 32) rfl hx hi h (by rw [lv i hi]; omega) (c i hi)]; rfl
  obtain ⟨v0, v1, v2, v3, rfl⟩ := list_four hL
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, Rows.new, hd]
    refine then_ok (add rfl 0 (by omega) rfl) ?_
    refine then_ok (add rfl 1 (by omega) rfl) ?_
    refine then_ok (add rfl 2 (by omega) rfl) ?_
    exact then_ok (add rfl 3 (by omega) rfl) rfl
/-- The shares of all four voters, under their pads. -/
def shared (dg : Bytes) (L : List Bytes) : Shares :=
  ⟨dg, tallied 1 24 dg L [] 0, L.map shareOf, [false, false, false, false], [], 0, 0, 0⟩
theorem shares_fold (hL : L.length = 4) (lv : ∀ j < 4, L[j]!.length = 2340)
    (c : ∀ j < 4, (pieces (number L[j]!) (24 + 16) 2).all canon = true) (u : ∀ j < 4, unpack (L[j]!.drop 132) 768 = .ok (shareOf L[j]!))
    (hd : digest O tab M = dg) :
    ([1, 2, 3, 4].zip L).foldlM (fun x v => x.add four v.1 v.2) (Shares.new O four tab M) = .ok (shared dg L) := by
  have add {x : Shares} (hx : x.tally.lock = 1) (i : ℕ) (hi : i < 4) (h : x.tally.ballots[i]! = none) : x.add four (i + 1) L[i]! =
      .ok { x with tally := { x.tally with ballots := x.tally.ballots.set i (some (ballotAt 24 L[i]!)) }
                   values := x.values.set i (shareOf L[i]!) } := by
    rw [Shares.add, show four.secondLen = 2340 from rfl, if_neg (not_not.2 (lv i hi)), lv i hi,
      show 2340 - four.shareLen = 132 from rfl, show four.width = 768 from rfl, u i hi]
    dsimp only
    rw [tally_add (a := 24) rfl hx hi h (by rw [lv i hi]; omega) (c i hi)]; rfl
  obtain ⟨v0, v1, v2, v3, rfl⟩ := list_four hL
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, Shares.new, hd]
    refine then_ok (add rfl 0 (by omega) rfl) ?_
    refine then_ok (add rfl 1 (by omega) rfl) ?_
    refine then_ok (add rfl 2 (by omega) rfl) ?_
    exact then_ok (add rfl 3 (by omega) rfl) rfl
include hO
theorem final_spec (hL : L.length = 4) (lv : ∀ j < 4, L[j]!.length = 2340) (hd : digest O tab M = dg) {pk ct salt σ} {ch : Challenge}
    (hc : (⟨tab, dg, salt, M⟩ : Opened).challenge O (tableAt tab keys t) = .ok ch) (hp : ch.place = 1) (hk : keyAt keys 1 = pk)
    (lp : pk.length = 1952) (he : ch.entry = entryAt t 3990 1) (ec : ch.ct.take 48 = ct) (hb : ch.c = sampleInBall (O.h ct))
    (hh : ct = Fips204.real.h (ch.mu ++ w1Encode ch.entry.w1) 48)
    (c : finalT zetasN dg pk ct ch.entry.shift (piece (number t) 4770 768) (L.map number) σ = true) :
    ([1, 2, 3, 4].zip L).foldlM (fun x v => x.add four v.1 v.2) (Shares.new O four tab M) = .ok (shared dg L) ∧
      Refine.RangeKeys.Spec.Expands pk ∧
      FirstTry O four (shared dg L) (tableAt tab keys t) ⟨tab, dg, salt, M⟩ [1, 2, 3, 4] (salt ++ σ) := by
  simp only [finalT, forceB_eq, now_eq, force_eq] at c
  obtain ⟨c, t1, -, t2, t3⟩ := tally_spec hO hL (fun j hj => by rw [lv j hj]; omega) c
  have lP : (polyT 24 (L.map number)).length = 2 := rfl
  generalize polyT 24 _ = p at c t2 t3 lP
  simp only [tab_eq, Bool.and_eq_true, allN_iff, number_get] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have pads (j : ℕ) (hj : j < 3) : Plenty "freshet/pad" (dg ++ le 1 (j + 1) ++ enc (valueAt (els p) (j + 1))) 768 ∧
      pad O dg (j + 1) (valueAt (els p) (j + 1)) 768 = (List.range 768).map fun k => (dig 24 (padN dg (j + 1) (atT p (j + 1))) k : Fq) := by
    have := c2 j hj
    rw [cut_eq _ hj] at this
    rw [pad, valueAt_eq _ _ lP, enc_el (canon_at ..)]
    exact valsG_eq hO this
  have a := assemble_spec (.inr (.inl rfl)) c3 (b := Refine.Mldsa.used) (by unfold Fips204.Bound.Le; decide)
    (Fips204.ofVec fun i => ((ch.entry.w1 i).val : ℤ)) fun r hr x hx => by
      have hr : r < 6 := hr
      simp only [Fips204.ofVec, Vector.getElem_ofFn, he, entryAt, finProdFinEquiv_apply_val, ZMod.val_natCast]
      rw [dig_piece t 4770 (m := 1536) (by omega) (by norm_num), add_comm x, field]
      exact congrArg _ (Nat.mod_mod ..)
  let y : Shares := { shared dg L with tally := tallied 1 24 dg L (els p) 1 }
  have ez : V 5 (responseT ch.entry.shift (Fips204.Twin.cut 4 fun j => piece (number L[j]!) 132 2208)
      (Fips204.Twin.cut 3 fun j => padN dg (j + 1) (atT p (j + 1)))) = Fips204.ofVec
      (([1, 2, 3].foldl (Shares.uncover O four) y).response four [1, 2, 3, 4] + shiftOf ch.entry.shift) := by
    have ev : [1, 2, 3].map (([1, 2, 3].foldl (Shares.uncover O four) y).values[· - 1]!) = (List.range 3).map fun j =>
        subVals (shareOf L[j]!) (pad O dg (j + 1) (valueAt (els p) (j + 1)) 768) := by
      obtain ⟨v0, v1, v2, v3, rfl⟩ := list_four hL
      simp [y, shared, tallied, Shares.uncover, List.range_succ, show four.width = 768 from rfl]
    refine Vector.ext fun r hr => Vector.ext fun k hk => ?_
    rw [V_get, P_getElem, responseT, force_eq, dig_mkq _ hk, now_eq, Nat.add_eq, Nat.cast_add, sumN_eq, Nat.cast_sum]
    simp only [Fips204.ofVec, Vector.getElem_ofFn, Pi.add_apply, Shares.response, shiftOf, div_pair, mod_pair]
    congr 1
    swap
    · simp only [Fin.ext_iff, ← power_eq, Fin.val_zero, Fin.val_one]
      split_ifs <;> simp
    rw [show four.degree + 1 = 3 from rfl, show four.slots = 2 from rfl, show [1, 2, 3, 4].take 3 = [1, 2, 3] from rfl, ev,
      slot_eq (by omega), lagrange_eq, blend, range_map_get _ hk]
    refine sum_congr rfl fun j hj => ?_
    have hj : j < 3 := mem_range.1 hj
    have hm : 256 * (r / 2) + k < 768 := by omega
    rw [range_map_get _ hj, (pads j hj).2, cut_eq _ hj, cut_eq _ (by omega : j < 4), share_dig hm, subVals, shareOf, List.zipWith_map,
      List.zipWith_self, range_map_get _ hm, cast_get,
      Nat.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, minus]
    ring
  rw [show V Fips204.ml65.l _ = _ from ez] at a
  obtain ⟨s1, s2⟩ := signed_eq lp rfl ec (hb.trans (congrArg _ (funext (hO.real.h ct)))) hh a
  obtain ⟨-, f1, f2⟩ := first_four t2
  have rk : y.ranked O four [1, 2, 3, 4] = [1, 2, 3, 4] := by
    rw [Shares.ranked, show four.n = 4 from rfl, show firstOf (y.tally.Fits O) _ _ = _ from f1]
    simp [show four.parties = [1, 2, 3, 4] from rfl]
  refine ⟨shares_fold hL lv t1 (fun j hj => unpack_share (lv j hj) fun k hk => by
    have := c1 j hj k hk; rwa [cut_eq _ hj] at this) hd, s1, ?_⟩
  rw [FirstTry, show (shared dg L).tally.open O four _ = _ from t3]
  dsimp only
  rw [show Shares.ranked O four _ _ = _ from rk]
  refine ⟨rfl, rfl, t2 0 (by omega) |>.1, nofun, fun i hi => ?_, ch, hc, fun coins => ?_⟩
  · have : i ∈ [1, 2, 3] := hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at this; omega⟩
    exact (pads j (by simp at this; omega)).1
  · rw [Shares.sign, hp, show (tableAt tab keys t).terms.keyFor 1 = pk from (key_for tab keys t).trans hk]
    exact congrArg (Option.map _) s2

end Refine.Freshet.Run
