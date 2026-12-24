import Refine.GraupelKeygen.Witness.AbleCalls
import Refine.GraupelKeygen.Witness.Zeros
import Refine.MoulinUnaided.Proof.Driver
import Refine.GraupelKeygen.Proof.Carried
/-! # Rounds 25 to 29 of specs/graupel-keygen.md on zero values, under any coins -/
noncomputable section
namespace Refine.GraupelKeygen.Witness.Able
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes roundedQuotient)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs coefficient ofFirst)

def dumb : Calls := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
def span (fs : List Field) : ℕ := len (fs.flatMap (·.common (first 3))) + len (fs.flatMap (·.own (first 3) 2))
theorem young {j : ℕ} (h : j < 3) : ¬ (first 3).IsNew j := by simp [Parties.IsNew, first]; omega
theorem places : (first 3).places .signers = [0, 1, 2] := rfl
structure Zero (fs : List Field) (l : Landed) : Prop where
  values : Blank 0 (l.values Moulin.P 0)
  entry : ∀ i f j, fs[i]? = some f → f.Lists → f.src = .signers → j < 3 → l.entry i j = noughts (len f.entry)
theorem hears {ch : Chan} (hp : ch.parties = first 3) (hj : ch.place = 2) (r : Round) (src : ∀ f ∈ r.fields, f.src = .signers)
    (own : ∀ i f, r.fields[i]? = some f → f.Lists → r.data.getD i [] = noughts (len f.entry)) :
    ∃ l, ch.receive dumb r (noughts (span r.fields)) = .ok (l, ch.absorb dumb l) ∧ Zero r.fields l := by
  have ha := fits_zero (r.fields.flatMap (·.common (first 3)))
  have hb := fits_zero (r.fields.flatMap (·.own (first 3) 2))
  have e : land r.fields (first 3) 2 (noughts (span r.fields)) = some ⟨r.fields, first 3,
      cut (r.fields.map fun f => len (f.common (first 3))) (noughts (span r.fields)),
      cut (r.fields.map fun f => len (f.own (first 3) 2)) (noughts (len (r.fields.flatMap (·.own (first 3) 2)))), none⟩ := by
    have rd (f : Field) : f.ReadBy (first 3) 2 := .inl (young (by norm_num))
    simp only [land, rd, if_true, if_neg (young (show 2 < 3 by norm_num)), List.append_nil, span, List.take_replicate, List.drop_replicate,
      List.length_replicate, Nat.le_add_right, min_eq_left, Nat.add_sub_cancel_left, ha, hb, and_self]
  have hz : Zero r.fields ⟨r.fields, first 3, cut (r.fields.map fun f => len (f.common (first 3))) (noughts (span r.fields)),
      cut (r.fields.map fun f => len (f.own (first 3) 2)) (noughts (len (r.fields.flatMap (·.own (first 3) 2)))), none⟩ := by
    have c (i) := cut_zero (ns := r.fields.map fun f => len (f.common (first 3))) (n := span r.fields)
      (by rw [← len_flatMap]; exact Nat.le_add_right _ _) i
    refine ⟨by rw [Landed.values, c]; exact readMod_zero _, fun i f j hf hl hs h3 => ?_⟩
    have en (k) (hk : k < 3) : f.entryOf (first 3) k = f.entry := if_neg (young hk)
    have co : len (f.common (first 3)) = len f.entry + (len f.entry + len f.entry) := by
      unfold Field.common Field.Lists at *
      split at hl <;> simp_all [places]
    simp only [Landed.entry, hf, c, getD_map _ hf, hs, places, co, List.map_cons, List.map_nil, en 0, en 1, en 2, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Nat.lt_add_one]
    rw [cut_zero (by simp)]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  refine ⟨_, ?_, hz⟩
  unfold Chan.receive
  rw [hp, hj, e]
  dsimp only
  rw [check_pos fun i f hf hl _ _ => (hz.entry i f 2 hf hl (src f (List.mem_of_getElem? hf)) (by norm_num)).trans (own i f hf hl).symm,
    check_pos fun i f title hf ht hd => ?_]
  · rfl
  · rw [cut_zero (by rw [← len_flatMap]), getD_map _ hf, Field.own, if_pos hd, ht]
    simp only [Chan.tag, dumb, first_zero, flatMap_zero, len_cons, len_nil, len_bytes, add_zero]
theorem span_small : ∀ r ∈ [25, 27, 28, 29], span (ofAll r) < 2 ^ 20 ∧ ∀ f ∈ ofAll r, f.src = .signers := by
  have o := @young
  simp [span, ofAll, Field.common, Field.own, Field.values, echo, plain, places, Field.entryOf, o, Parties.others, len_formsQ,
    Form.len, Form.summed, Form.mod, Form.bytes, bitsOf_P]

/-- The third of three parties at round r, with no masks, on zeros. -/
structure Still (r : ℕ) (s : Late) : Prop where
  (round : s.round = r) (T : s.com.T = 2) (N : s.com.N = 3) (parties : s.ch.parties = first 3) (place : s.ch.place = 2) (masks : s.masks = none)
  (key : (s.coins.key .check).isSome) (points : s.points = 0) (came : s.pub.came = []) (t : s.pub.t = 0)
  waiting : r ≠ 26 → s.waiting.fields = ofAll r ∧ ∀ i f, (ofAll r)[i]? = some f → f.Lists → s.waiting.data.getD i [] = noughts (len f.entry)
variable {s : Late} {π : ℕ → Stream} {κ : (c p : ℕ) → ℕ → ZMod p}
theorem keeps (ch : Chan) (l : Landed) : (ch.absorb dumb l).parties = ch.parties ∧ (ch.absorb dumb l).place = ch.place := by
  unfold Chan.absorb; split <;> exact ⟨rfl, rfl⟩
theorem not_listed {n i : ℕ} {f : Field} (h : [Field.values n][i]? = some f) : ¬ f.Lists := by
  rcases i with _ | i
  · obtain rfl := Option.some.inj h; exact id
  · cases h
theorem Still.hear {r} (h : Still r s) (hr : r ∈ [25, 27, 28, 29]) :
    ∃ l, engine (s.ch.receive dumb s.waiting (noughts (span (ofAll r)))) = .ok (l, s.ch.absorb dumb l) ∧ Zero (ofAll r) l := by
  obtain ⟨e, own⟩ := h.waiting (by rintro rfl; simp at hr)
  obtain ⟨l, hl, hz⟩ := hears h.parties h.place s.waiting (e ▸ (span_small r hr).2) (e ▸ own)
  rw [e] at hl hz
  exact ⟨l, by rw [hl]; rfl, hz⟩
theorem waits (r : ℕ) (hr : r ∈ [27, 28, 29]) (x : Bytes) (i f) (hf : (ofAll r)[i]? = some f) (hl : f.Lists) :
    (withFirst (ofAll r) (x :: if r = 29 then [noughts (len (formsQ 10))] else [])).data.getD i [] = noughts (len f.entry) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (not_listed hf hl).elim
  all_goals match i, hf with
    | 0, hf => obtain rfl := Option.some.inj hf; exact hl.elim
    | 1, hf => obtain rfl := Option.some.inj hf; rfl
theorem opened_nil {v : Public} (h : v.came = []) : v.opened = 0 := funext fun k => by simp [Public.opened, h]
theorem gamma_nil {v : Public} (h : v.came = []) : v.gamma = 0 := funext fun k => by simp [Public.gamma, opened_nil h]

theorem step25 (h : Still 25 s) : ∃ m t, s.step dumb (adding π κ) (noughts (span (ofAll 25))) = .ok (m, some t) ∧ Still 26 t ∧ t.forms = s.forms := by
  obtain ⟨l, hr, -⟩ := h.hear (by simp)
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.project, Late.takeCoin, h.masks]
  exact ⟨_, _, rfl, ⟨rfl, h.T, h.N, (keeps _ _).1.trans h.parties, (keeps _ _).2.trans h.place, rfl, h.key, h.points, h.came, h.t,
    fun a => (a rfl).elim⟩, rfl⟩
/-- The true values of K2 and K3 on zero values, under the matrix of the bits b. -/
def near (b : Graupel.Keygen.Checks.Bits) : List Fp := upTo 1024 fun i =>
  if 512 ≤ i then -(116906 * (Projection.ternary (b (.ofNat 512 (i - 512)) (.ofNat 61440 0)) : Fp)) else 0
def raised : List (List ℕ) := upTo 55 fun b => List.replicate 512 (2 * 2 ^ (width b - 1))
def sums (b : Graupel.Keygen.Checks.Bits) : Bytes := write ((ofUploaders 26).map (·.summed 2)) raised ++ packMod (near b)
theorem raised_fit : Fits ((ofUploaders 26).map (·.summed 2)) (write ((ofUploaders 26).map (·.summed 2)) raised) ∧
    read ((ofUploaders 26).map (·.summed 2)) (write ((ofUploaders 26).map (·.summed 2)) raised) = raised := by
  have pos (b) : width b - 1 + 1 = width b := by unfold width; split_ifs <;> rfl
  refine fits_write ?_
  simp only [raised, ofUploaders, upTo, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun b _ => ⟨List.length_replicate, fun x hx => ⟨?_, .inl rfl⟩⟩
  rw [List.eq_of_mem_replicate hx, ← pow_succ', pos]
  exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
theorem sums_fit (b) : Fits ((ofUploaders 26).map (·.summed 2) ++ [.mod Moulin.P 1024]) (sums b) :=
  fits_join raised_fit.1 (by have := fits_pack (near b); rwa [near, upTo_length] at this)
theorem sums_small (b) : (sums b).length < 2 ^ 32 := by rw [(sums_fit b).1]; decide +kernel
theorem near_get {x : List Fp} (hx : x.length = 2) (b) {i} (hi : i < 1024) : (x ++ near b).getD (2 + i) 0 =
    if 512 ≤ i then -(116906 * (Projection.ternary (b (.ofNat 512 (i - 512)) (.ofNat 61440 0)) : Fp)) else 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), hx, Nat.add_sub_cancel_left, near, List.getD_eq_getElem _ _ (by rwa [upTo_length]), upTo_getElem]
theorem near_small : ∀ x : Fin 4, (-(116906 * (Projection.ternary x : Fp))).valMinAbs ^ 2 ≤ 116906 ^ 2 := by decide +kernel
theorem step26 (h : Still 26 s) (hf : s.forms.length = 2) (b) : ∃ m t, s.step dumb (adding π κ) (sums b) = .ok (m, some t) ∧ Still 27 t ∧
    t.forms = s.forms ++ near b ∧ t.pub.shown = 0 := by
  let fs := (ofUploaders 26).map (·.summed 2)
  obtain ⟨fit, back⟩ := raised_fit
  have all := sums_fit b
  have rd : read fs (sums b) = raised := by
    rw [← back, read, read, ← cut_take _ (sums b) le_rfl, show (fs.map Form.len).sum = _ from fit.1.symm, sums, List.take_left' rfl]
  have dr : readMod Moulin.P ((sums b).drop (len fs)) = near b := by
    rw [sums, List.drop_left' fit.1]; exact read_pack (fun n => by rw [bitsOf_P]; omega) _
  have sh : (fun (a : Fin 55) (r : Fin 512) => ((((read fs (sums b)).getD a []).getD r 0 : ℕ) : ℤ) - (2 : ℕ) * 2 ^ (width a - 1) +
      if a.val < 54 then 0 else Projection.image (s.pub.bits (adding π κ))
        (Graupel.Keygen.Checks.padded (tie s.pub.gamma fun k => s.pub.opened (At.a + k))) 0 r) = 0 := by
    funext a r
    rw [rd, raised, List.getD_eq_getElem _ [] (by rw [upTo_length]; exact a.2), upTo_getElem,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact r.2), List.getElem_replicate, gamma_nil h.came, opened_nil h.came]
    simp [Projection.image, Graupel.Keygen.Checks.padded, tie]
  obtain ⟨t, ht, e, ft, st⟩ : ∃ t, s.testLengths dumb (adding π κ) (sums b) = .ok t ∧
      t = { s with ch := { s.ch with dg := t.ch.dg }, pub := { s.pub with shown := t.pub.shown }, forms := t.forms } ∧
      t.forms = s.forms ++ near b ∧ t.pub.shown = 0 := by
    simp only [Late.testLengths, Late.takeSums, h.T]
    rw [test_pos ⟨all.1, by rw [← all.1, List.take_length]; exact all⟩]
    simp only [ok_bind, pure_bind]
    rw [test_pos (k1_zero sh 2), test_pos ?_, test_pos ?_]
    · exact ⟨_, rfl, rfl, congrArg _ dr, sh⟩
    · show 128 * ∑ r : Fin 512, ((s.forms ++ readMod Moulin.P ((sums b).drop (len fs))).getD (514 + r) 0).valMinAbs ^ 2 ≤ _
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (116906 ^ 2) fun r _ => ?_) (by norm_num)) (by simp)
      rw [dr, show 514 + r.val = 2 + (512 + r.val) by omega, near_get hf b (by have := r.2; omega), if_pos (by omega)]
      exact near_small _
    · show 128 * ∑ r : Fin 512, ((s.forms ++ readMod Moulin.P ((sums b).drop (len fs))).getD (2 + r) 0).valMinAbs ^ 2 ≤ _
      rw [sum_eq_zero fun r _ => by rw [dr, near_get hf b (by have := r.2; omega), if_neg (by have := r.2; omega), ZMod.valMinAbs_zero]; rfl]
      positivity
  have r : t.round = 26 := by rw [e, h.round]
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, if_true, ht, ok_bind]
  refine ⟨_, _, rfl,
    ⟨by show t.round + 1 = 27; rw [r], by show t.com.T = 2; rw [e]; exact h.T, by show t.com.N = 3; rw [e]; exact h.N,
      by show t.ch.parties = _; rw [e]; exact h.parties, by show t.ch.place = _; rw [e]; exact h.place, by show t.masks = _; rw [e]; exact h.masks,
      by show (t.coins.key _).isSome; rw [e]; exact h.key, by show t.points = _; rw [e]; exact h.points,
      by show t.pub.came = _; rw [e]; exact h.came, by show t.pub.t = _; rw [e]; exact h.t, fun _ => ?_⟩, ft, st⟩
  show (withFirst (ofAll (t.round + 1)) _).fields = _ ∧ ∀ i f, _ → _ → (withFirst (ofAll (t.round + 1)) _).data.getD i [] = _
  rw [r]
  exact ⟨rfl, waits 27 (by simp) _⟩
theorem step27 (h : Still 27 s) : ∃ m t, s.step dumb (adding π κ) (noughts (span (ofAll 27))) = .ok (m, some t) ∧ Still 28 t ∧
    t.forms = s.forms ∧ t.pub.shown = s.pub.shown := by
  obtain ⟨l, hr, -⟩ := h.hear (by simp)
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd]
  exact ⟨_, _, rfl, ⟨rfl, h.T, h.N, (keeps _ _).1.trans h.parties, (keeps _ _).2.trans h.place, h.masks, h.key, h.points, h.came, h.t,
    fun _ => ⟨rfl, waits 28 (by simp) _⟩⟩, rfl, rfl⟩
theorem listed_zero (v : Public) (U l k) : v.listed U 0 l k = 0 := by simp [Public.listed]
theorem list_zero (v : Public) (U) :
    write (formsQ 10) (List.ofFn fun a : Fin 6 => upTo 10 fun k => (v.listed U 0 a k).val) = noughts (len (formsQ 10)) := by
  refine write_zero ?_
  rw [formsQ, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro a _
  simp only [listed_zero, ZMod.val_zero, upTo_const]; rfl
theorem step28 (h : Still 28 s) (hs : s.pub.shown = 0) : ∃ m t J, s.step dumb (adding π κ) (noughts (span (ofAll 28))) = .ok (m, some t) ∧
    Still 29 t ∧ t.forms = s.forms ++ J ∧ Blank 0 J := by
  obtain ⟨l, hr, hz⟩ := h.hear (by simp)
  have total (c k) : (s.pub.weigh (adding π κ) c k).2 = 0 := by
    cases k <;> simp only [Public.weigh, hs, h.t, Pi.zero_apply, Int.cast_zero, mul_zero, sum_const_zero, zero_sub, neg_eq_zero]
    rfl
  have k4 : s.pub.K4 (adding π κ) s.com.T (l.values Moulin.P 0) :=
    ⟨fun y hy => by rw [hz.values.mem y hy, ZMod.valMinAbs_zero]; positivity, fun c _ => by rw [joinedAt_blank hz.values, total, Int.cast_zero]⟩
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.list, test_pos k4, h.points, list_zero]
  exact ⟨_, _, _, rfl, ⟨rfl, h.T, h.N, (keeps _ _).1.trans h.parties, (keeps _ _).2.trans h.place, h.masks, h.key, rfl, h.came, h.t,
    fun _ => ⟨rfl, waits 29 (by simp) _⟩⟩, rfl, hz.values⟩
theorem step29 (h : Still 29 s) (hJ : Blank 0 (s.forms.drop 1026)) : ∃ m t l, s.step dumb (adding π κ) (noughts (span (ofAll 29))) = .ok (m, some t) ∧
    t.forms = s.forms ∧ land (ofAll 29) (first 3) 2 (noughts (span (ofAll 29))) = some l ∧ Zero (ofAll 29) l := by
  obtain ⟨l, hr, hz⟩ := h.hear (by simp)
  have k5 : s.pub.K5 (adding π κ) s.com.T s.com.N (s.forms.drop 1026) fun i a k =>
      (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ) := fun a k hk => by
    refine ⟨0, by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _, by simp [joinedAt_blank hJ, opened_nil h.came], fun i hi => ?_⟩
    rw [h.N, mem_Icc] at hi
    simp only [hz.entry 1 _ (i - 1) rfl trivial rfl (by omega), read_zero, Nat.cast_zero, Polynomial.eval_zero]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h.key
  have ld := (Join.receive_ok hr).1
  rw [(h.waiting (by norm_num)).1, h.parties, h.place] at ld
  have st (ch a b δ) : ∃ x, Checking.start dumb ch a b (some (s.coins, δ)) = .ok x := by
    simp only [Checking.start, Coins.bytes, Coins.stream, hy, due]; exact ⟨_, rfl⟩
  choose x hx using st
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.commit, test_pos k5, Late.takeCoin, hx]
  exact ⟨_, _, l, rfl, rfl, ld, hz⟩
end Refine.GraupelKeygen.Witness.Able
