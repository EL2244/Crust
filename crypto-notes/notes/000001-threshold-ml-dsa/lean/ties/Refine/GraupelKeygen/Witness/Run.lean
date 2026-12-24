import Refine.GraupelKeygen.Witness.Seats
import Refine.MoulinUnaided.Proof.Driver
import Graupel.Proof.Literals.Table
/-! # A run of the specification from round 23 to the store -/
noncomputable section
namespace Refine.GraupelKeygen.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs)

def key (i : Fin 256) : Bytes := List.replicate 64 i ++ noughts 1504
def trio : Committee := ⟨2, 0, [key 0, key 1, key 2]⟩
theorem key_length (i) : (key i).length = 1568 := by rw [key, List.length_append, List.length_replicate, List.length_replicate]
theorem key_ne {i j} (h : i ≠ j) : key i ≠ key j := fun e => h (List.cons.inj e).1
theorem trio_valid : trio.Valid loud := by
  refine ⟨le_rfl, by decide, by decide, ?_, fun k hk => ?_⟩
  · simp only [trio, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨key_ne (by decide), key_ne (by decide)⟩, key_ne (by decide)⟩
  · simp only [trio, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact key_length _
def bare : Kept := (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

/-- Streams on which each draw is 0. -/
def high : Lines := fun _ _ _ => 255
theorem scan_high : Graupel.tableScan (fun _ => 255) = 0 := by
  have top : Graupel.tableEntry 13.2 155 16 1 < 2 ^ 127 := by rw [← Graupel.Literals.Table.table_eq 1 le_rfl]; decide +kernel
  have x : ∑ i : Fin 16, (255 : Fin 256).val * 256 ^ i.val = 2 ^ 128 - 1 := by decide +kernel
  have : #{k ∈ Icc 1 155 | (2 ^ 128 - 1) / 2 < Graupel.tableEntry 13.2 155 16 k} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun k hk => by
    have : Graupel.tableEntry 13.2 155 16 k ≤ Graupel.tableEntry 13.2 155 16 1 := sum_le_sum_of_subset (Icc_subset_Icc_left (mem_Icc.1 hk).1)
    omega)
  simp only [Graupel.tableScan, x, this, Nat.cast_zero, neg_zero, ite_self]
theorem chain_high (i w a b n) : chain i w (high a b) n = 0 := by simp only [chain, high, scan_high, mul_zero, sum_const_zero]
theorem masks_high (k c : ℕ) : secretMask high k = 0 ∧ gammaNoise high k = 0 ∧ projectionMask high k = 0 ∧ secondMask high k = 0 ∧
    thirdMask high k = 0 ∧ drawnDigit high c k = 0 := by
  simp only [secretMask, gammaNoise, projectionMask, secondMask, thirdMask, drawnDigit, chain_high, ite_self, and_self]
theorem dealing_high (t : Late) (x : ℕ) : t.dealing loud high x = 0 := by
  have d (k) : dealt high k = 0 := by
    unfold dealt
    split
    · exact (masks_high _ 0).1
    · exact sum_eq_zero fun i _ => by rw [digitMask, if_pos (Nat.le_add_right _ _), (masks_high i _).2.2.2.2.2, sub_zero, mul_zero]
  funext k
  simp only [Late.dealing, d, Int.cast_zero, show ∀ b i j, t.stream loud b i j = 0 from fun _ _ _ => rfl, Pi.zero_apply, ite_self, mul_zero,
    sum_const_zero]

/-- Party j of three at round r, on zeros. The first two hold masks. -/
structure Calm (j r : ℕ) (s : Late) : Prop where
  (seat : j < 3) (round : s.round = r) (com : s.com = trio) (parties : s.ch.parties = first 3) (place : s.ch.place = j)
  (masks : s.masks = if j < 2 ∧ r < 26 then some high else none) (dither : r < 24 → s.coins.key .dither = some (noughts 64))
  (rows : s.rows = bare) (key : r < 30 → s.coins.key .check = some (noughts 64)) (points : s.points = 0) (forms : Blank 2 s.forms)
  waiting : r ≠ 24 → r ≠ 26 → s.waiting.fields = ofAll r ∧
    ∀ i f, (ofAll r)[i]? = some f → f.Lists → s.waiting.data.getD i [] = noughts (len f.entry)
  check : 30 ≤ r → s.check = ⟨"key-open", some (noughts 64)⟩
  commits : r = 31 → ∃ l, s.commits = some l ∧ Hushed (ofAll 30) l
/-- Some reply that fits a slice leads from s to a state under Q. -/
def Leads (s : Late) (Q : Late → Prop) : Prop := ∃ y : Bytes, y.length < 2 ^ 32 ∧ ∃ p, s.step mute loud y = .ok p ∧ ∃ t, p.2 = some t ∧ Q t

variable {s : Late} {j : ℕ}
theorem absorb_keeps (ch : Chan) (l : Landed) : (ch.absorb mute l).parties = ch.parties ∧ (ch.absorb mute l).place = ch.place := by
  unfold Chan.absorb; split <;> exact ⟨rfl, rfl⟩
theorem blank_append {a b : List Fp} (ha : Blank 2 a) (hb : Blank 0 b) : Blank 2 (a ++ b) := fun i hi => by
  by_cases h : i < a.length
  · rw [List.getD_append _ _ _ _ h, ha i hi]
  · rw [List.getD_append_right _ _ _ _ (by omega), hb _ (Nat.zero_le _)]
theorem unlisted {n i : ℕ} {f : Field} (h : [Field.values n][i]? = some f) : ¬ f.Lists := by
  rcases i with _ | i
  · obtain rfl := Option.some.inj h; exact id
  · cases h
theorem Calm.hear {r} (h : Calm j r s) (hr : r ∈ [25, 27, 28, 29, 30, 31]) : ∃ l, engine (s.ch.receive mute s.waiting (noughts (sizeAt j (ofAll r)))) =
    .ok (l, s.ch.absorb mute l) ∧ Hushed (ofAll r) l ∧ (noughts (sizeAt j (ofAll r))).length < 2 ^ 32 := by
  obtain ⟨e, own⟩ := h.waiting (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
  obtain ⟨l, hl, hz⟩ := receive_at h.seat h.parties h.place s.waiting (e ▸ (sizeAt_small h.seat r hr).2) (e ▸ own)
  rw [e] at hl hz
  exact ⟨l, by rw [hl]; rfl, hz, by rw [List.length_replicate]; exact (sizeAt_small h.seat r hr).1.trans (by norm_num)⟩
theorem engine_ok {α : Type} (a : α) : engine (.ok a) = .ok a := rfl
theorem stream_loud (t : Late) (b i j) : t.stream loud b i j = 0 := rfl

theorem calm23 (h : Calm j 23 s) : Leads s (Calm j 24) := by
  obtain ⟨e, -⟩ := h.waiting (by norm_num) (by norm_num)
  let x : List Fp := upTo (At.long + 12) fun i => if i = At.bits ∨ i = At.bits + 1 then 1 else 0
  have fit : Fits [.mod Moulin.P (At.long + 12)] (packMod x) := by have := fits_pack x; rwa [upTo_length] at this
  have hl := land_at h.seat (fs := ofAll 23) (a := packMod x) (b := []) (by simpa [ofAll, Field.common, Field.values, Form.summed, Form.mod] using fit)
    (by simp only [ofAll, List.flatMap_cons, List.flatMap_nil, Field.own, Field.values, ite_self, List.append_nil]; exact ⟨rfl, .nil⟩)
  rw [List.append_nil] at hl
  obtain ⟨l, hl, hv⟩ : ∃ l, land (ofAll 23) (first 3) j (packMod x) = some l ∧ l.values Moulin.P 0 = x := ⟨_, hl, by
    have : len ((Field.values (At.long + 12)).common (first 3)) = (packMod x).length := by
      rw [fit.1]; simp [Field.common, Field.values, Form.summed, Form.mod]
    simp only [Landed.values, ofAll, List.map_cons, List.map_nil, cut, List.getD_cons_zero, this, List.take_length]
    exact read_pack (fun n => by rw [bitsOf_P]; omega) x⟩
  have hr : engine (s.ch.receive mute s.waiting (packMod x)) = .ok (l, s.ch.absorb mute l) := by
    unfold Chan.receive
    rw [h.parties, h.place, e, hl]
    dsimp only
    rw [check_pos ?_, check_pos ?_]
    · rfl
    · exact fun i f t hf ht _ => (unlisted hf (by rw [Field.Lists, ht]; trivial)).elim
    · exact fun i f hf hl _ _ => (unlisted hf hl).elim
  have get (i) (hi : i < At.long + 12) : x.getD i 0 = if i = At.bits ∨ i = At.bits + 1 then 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by rwa [upTo_length]), upTo_getElem]
  refine ⟨packMod x, by rw [fit.1]; simp [Form.len, Form.mod, bitsOf_P, At.long], ?_⟩
  have bits : x.getD At.bits 0 = 1 ∧ x.getD (At.bits + 1) 0 = 1 :=
    ⟨by rw [get _ (by norm_num), if_pos (.inl rfl)], by rw [get _ (by norm_num), if_pos (.inr rfl)]⟩
  have pa := (absorb_keeps s.ch l).1.trans h.parties
  have pl := (absorb_keeps s.ch l).2.trans h.place
  have bl : Blank 2 [1, 1] := fun i hi => by match i, hi with | i + 2, _ => rfl
  by_cases u : j < 2
  · have m : s.masks = some high := h.masks.trans (if_pos ⟨u, by norm_num⟩)
    simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.upload, hv, m, test_pos bits, Coins.bytes,
      Coins.stream, h.dither (by norm_num), due]
    refine ⟨_, rfl, _, rfl, h.seat, rfl, h.com, pa, pl, (if_pos ⟨u, by norm_num⟩).symm, fun a => by omega, h.rows,
      fun _ => (Function.update_of_ne (show Key.check ≠ .dither by decide) none s.coins.key).trans (h.key (by norm_num)), ?_, bl, fun a => (a rfl).elim, fun a => by omega, fun a => by omega⟩
    simp only [h.points, stream_loud, neg_zero, ite_self, sum_const_zero, add_zero, dealing_high]
  · have m : s.masks = none := h.masks.trans (if_neg fun a => u a.1)
    simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.upload, hv, m, test_pos bits]
    refine ⟨_, rfl, _, rfl, h.seat, rfl, h.com, pa, pl, (if_neg fun a => u a.1).symm, fun a => by omega, h.rows, fun _ => h.key (by norm_num), ?_,
      bl, fun a => (a rfl).elim, fun a => by omega, fun a => by omega⟩
    simp only [h.points, stream_loud, neg_zero, ite_self, sum_const_zero, add_zero]
theorem bounds_zero : Refine.Graupel.BoundsPass (noughts 784) ∧ ∀ k < 7,
    Refine.Graupel.binary64 (number (((noughts 784).drop (112 * k)).take 8)) ≤ 2 ^ (-104.8 : ℝ) := by
  have z (a) : Refine.Graupel.binary64 (number (((noughts 784).drop a).take 8)) = 0 := by
    simp only [List.drop_replicate, List.take_replicate, number, List.map_replicate, Fin.val_zero, digits_zero, Refine.Graupel.binary64,
      Nat.zero_div, if_true, Nat.cast_zero, zero_mul]
  refine ⟨⟨List.length_replicate, fun k _ => ?_⟩, fun k _ => by rw [z]; positivity⟩
  simp only [z, mul_zero, Nat.ceil_zero]
  exact ⟨by positivity, by positivity, by positivity, fun _ _ => by positivity, by simp⟩
/-- The state that sends values in round r, with no listed entry but y. -/
theorem Calm.sends {r} {t : Late} (seat : j < 3) (hr : r ∈ [25, 27, 28, 29]) (round : t.round = r) (com : t.com = trio) (parties : t.ch.parties = first 3)
    (place : t.ch.place = j) (masks : t.masks = if j < 2 ∧ r < 26 then some high else none) (rows : t.rows = bare) (key : t.coins.key .check = some (noughts 64)) (points : t.points = 0)
    (forms : Blank 2 t.forms) (x) {more} (hm : more = if r = 29 then [noughts (len (formsQ 10))] else []) :
    ∃ u, (t.sendValues mute x more).2 = some u ∧ Calm j r u := by
  refine ⟨_, rfl, seat, round, com, parties, place, masks, fun a => by simp at hr; omega, rows, fun _ => key, points, forms, fun _ _ => ⟨by rw [← round]; rfl, fun i f hf hl => ?_⟩,
    fun a => by simp at hr; omega, fun a => by simp at hr; omega⟩
  show (withFirst (ofAll t.round) _).data.getD i [] = _
  rw [round, hm]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (unlisted hf hl).elim
  · exact (unlisted hf hl).elim
  all_goals match i, hf with
    | 0, hf => obtain rfl := Option.some.inj hf; exact hl.elim
    | 1, hf => obtain rfl := Option.some.inj hf; rfl
theorem calm24 (h : Calm j 24 s) : Leads s (Calm j 25) := by
  let c := #{i ∈ range s.com.T | s.com.Travels i s.ch.place}
  have hc : c ≤ 2 := (card_filter_le _ _).trans (by rw [card_range, h.com]; exact le_rfl)
  have got : ∀ x ∈ cut (List.replicate c pointBytes) ((noughts (len (ofUploaders 24) + pointBytes * c)).drop (len (ofUploaders 24))),
      x = noughts pointBytes := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [length_cut, List.length_replicate] at hi
    rw [← List.getD_eq_getElem _ [], List.drop_replicate, cut_zero (by rw [List.sum_replicate, smul_eq_mul, mul_comm]; omega),
      List.getD_eq_getElem _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
  have pb : pointBytes = len (formsQ 15420) := by rw [len_formsQ]
  obtain ⟨t, ht, e⟩ : ∃ t, s.assemble mute loud (noughts (len (ofUploaders 24) + pointBytes * c)) = .ok t ∧
      t = { s with ch := { s.ch with dg := t.ch.dg }, pub := t.pub, hash := t.hash } := by
    simp only [Late.assemble, Late.takeSums]
    rw [test_pos ⟨List.length_replicate, by rw [List.take_replicate, min_eq_left (Nat.le_add_right _ _)]; exact fits_zero _⟩]
    simp only [ok_bind, pure_bind]
    rw [test_pos fun x hx => by rw [got x hx, pb]; exact fits_zero _]
    simp only [ok_bind, loud, quiet, Except.mapError, test_pos bounds_zero]
    refine ⟨_, rfl, ?_⟩
    rw [List.sum_eq_zero fun g hg => ?_, add_zero]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    funext k
    simp only [got x hx, read_zero, ofLimbs, mul_zero, Nat.cast_zero, sum_const_zero, Pi.zero_apply]
  obtain ⟨u, hu, hq⟩ := Calm.sends (r := 25) (t := { t with round := t.round + 1 }) h.seat (by simp) (by rw [e, h.round]) (by rw [e, h.com]) (by rw [e, h.parties])
    (by rw [e, h.place]) (by rw [e, h.masks]; simp) (by rw [e, h.rows]) (by rw [e, h.key (by norm_num)]) (by rw [e, h.points]) (by rw [e]; exact h.forms)
    (Late.coinShare { t with round := t.round + 1 } 1) (more := []) rfl
  refine ⟨noughts (len (ofUploaders 24) + pointBytes * c), ?_, by simp only [Late.step, h.round, if_true, ht, ok_bind]; exact ⟨_, rfl, u, hu, hq⟩⟩
  have := (uploads_sane 24).2.1
  rw [List.length_replicate]; simp only [pointBytes]; omega
theorem calm25 (h : Calm j 25 s) : Leads s (Calm j 26) := by
  obtain ⟨l, hr, -, hy⟩ := h.hear (by simp)
  refine ⟨_, hy, ?_⟩
  have done {m : Move} {t : Late} (e : t = { s with ch := s.ch.absorb mute l, round := 26, masks := none, pub := t.pub }) :
      ∃ p, (Except.ok (m, some t) : Except Stop _) = .ok p ∧ ∃ t, p.2 = some t ∧ Calm j 26 t := by
    refine ⟨_, rfl, _, rfl, ?_⟩
    rw [e]
    exact ⟨h.seat, rfl, h.com, (absorb_keeps _ _).1.trans h.parties, (absorb_keeps _ _).2.trans h.place, by simp, fun a => by omega, h.rows,
      fun _ => h.key (by norm_num), h.points, h.forms, fun _ a => (a rfl).elim, fun a => by omega, fun a => by omega⟩
  by_cases u : j < 2
  · have m : s.masks = some high := h.masks.trans (if_pos ⟨u, by norm_num⟩)
    have z (t : Late) (b r) : t.projected loud high b r = 0 := by
      simp only [Late.projected, bits_loud, Projection.image, Pi.zero_apply, Projection.ternary, Matrix.cons_val_zero, zero_mul, sum_const_zero,
        (masks_high _ 0).2.2.1, mul_zero, ite_self, add_zero]
    simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.project, Late.takeCoin, m, z, zero_add]
    rw [test_pos fun b _ _ => ⟨by positivity, pow_lt_pow_right₀ one_lt_two (by unfold width; split_ifs <;> norm_num)⟩]
    exact done rfl
  · have m : s.masks = none := h.masks.trans (if_neg fun a => u a.1)
    simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.project, Late.takeCoin, m]
    exact done rfl
theorem calm26 (h : Calm j 26 s) : Leads s (Calm j 27) := by
  let fs := (ofUploaders 26).map (·.summed 2)
  let vs := upTo 55 fun b => List.replicate 512 (2 * 2 ^ (width b - 1))
  have pos (b) : width b - 1 + 1 = width b := by unfold width; split_ifs <;> rfl
  obtain ⟨fit, back⟩ := fits_write (fs := fs) (vs := vs) (by
    simp only [fs, vs, ofUploaders, upTo, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    refine fun b _ => ⟨List.length_replicate, fun x hx => ⟨?_, .inl rfl⟩⟩
    rw [List.eq_of_mem_replicate hx, ← pow_succ', pos]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  let y := write fs vs ++ noughts (len [.mod Moulin.P 1024])
  have all : Fits (fs ++ [.mod Moulin.P 1024]) y := fits_join fit (fits_zero _)
  have rd : read fs y = vs := by rw [← back, read, read, ← cut_take _ y le_rfl, show (fs.map Form.len).sum = _ from fit.1.symm, List.take_left' rfl]
  have dr : y.drop (len fs) = noughts (len [.mod Moulin.P 1024]) := List.drop_left' fit.1
  have bl : Blank 2 (s.forms ++ readMod Moulin.P (y.drop (len fs))) := blank_append h.forms (dr ▸ readMod_zero _)
  have T : s.com.T = 2 := by rw [h.com]; rfl
  obtain ⟨t, ht, e, ft⟩ : ∃ t, s.testLengths mute loud y = .ok t ∧
      t = { s with ch := { s.ch with dg := t.ch.dg }, pub := t.pub, forms := t.forms } ∧ Blank 2 t.forms := by
    simp only [Late.testLengths, Late.takeSums, T]
    rw [test_pos ⟨all.1, by rw [← all.1, List.take_length]; exact all⟩]
    simp only [ok_bind, pure_bind]
    rw [test_pos (k1_zero ?_ 2), test_pos (short_blank bl 2 le_rfl _), test_pos (short_blank bl 2 (by norm_num) _)]
    · exact ⟨_, rfl, rfl, bl⟩
    · funext b r
      show ((((read fs y).getD b []).getD r 0 : ℕ) : ℤ) - _ + _ = 0
      rw [rd, List.getD_eq_getElem _ [] (by rw [upTo_length]; exact b.2), upTo_getElem,
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact r.2), List.getElem_replicate]
      simp [bits_loud, Projection.image, Projection.ternary]
  obtain ⟨u, hu, hq⟩ := Calm.sends (r := 27) (t := { t with round := t.round + 1 }) h.seat (by simp) (by rw [e, h.round]) (by rw [e, h.com]) (by rw [e, h.parties])
    (by rw [e, h.place]) (by rw [e, h.masks]; simp) (by rw [e, h.rows]) (by rw [e, h.key (by norm_num)]) (by rw [e, h.points]) ft
    (Late.coinShare { t with round := t.round + 1 } 2) (more := []) rfl
  refine ⟨y, ?_, by simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, if_true, ht, ok_bind]; exact ⟨_, rfl, u, hu, hq⟩⟩
  rw [all.1]
  decide +kernel
theorem calm27 (h : Calm j 27 s) : Leads s (Calm j 28) := by
  obtain ⟨l, hr, -, hy⟩ := h.hear (by simp)
  let t := Late.takeCoin { s with ch := s.ch.absorb mute l, round := 28 } l
  obtain ⟨u, hu, hq⟩ := Calm.sends (r := 28) (t := t) h.seat (by simp) rfl h.com ((absorb_keeps _ _).1.trans h.parties) ((absorb_keeps _ _).2.trans h.place)
    (h.masks.trans (by simp)) h.rows (h.key (by norm_num)) h.points h.forms (upTo 4364 fun d => t.share loud (1026 + d)) (more := []) rfl
  exact ⟨_, hy, by simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd]; exact ⟨_, rfl, u, hu, hq⟩⟩
theorem calm28 (h : Calm j 28 s) : Leads s (Calm j 29) := by
  obtain ⟨l, hr, hz, hy⟩ := h.hear (by simp)
  let t : Late := { s with ch := s.ch.absorb mute l, round := 29 }
  obtain ⟨u, hu, hq⟩ := Calm.sends (r := 29) (t := { t with forms := s.forms ++ l.values Moulin.P 0 }) h.seat (by simp) rfl h.com
    ((absorb_keeps _ _).1.trans h.parties) ((absorb_keeps _ _).2.trans h.place) (h.masks.trans (by simp)) h.rows (h.key (by norm_num)) h.points
    (blank_append h.forms hz.values) (t.coinShare 3) rfl
  have w : write (formsQ 10) (List.ofFn fun a : Fin 6 => upTo 10 fun k => (s.pub.listed loud s.points a k).val) = noughts (len (formsQ 10)) := by
    refine write_zero ?_
    rw [formsQ, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro a _
    simp only [h.points, listed_loud, ZMod.val_zero, upTo_const]; rfl
  exact ⟨_, hy, by
    simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.list, test_pos (k4_loud _ hz.values _), w]
    exact ⟨_, rfl, u, hu, hq⟩⟩
theorem filled_zero (n : ℕ) : Wire.filled Moulin.P n 0 = 0 := by
  funext i
  have : ∀ x ∈ kept Moulin.P (max (2 * n) (2 ^ 22) + 1024) 0, x = 0 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    simp only [word, Pi.zero_apply, Fin.val_zero, List.ofFn_const, digits_zero, Nat.zero_mod]
  unfold Wire.filled
  by_cases hi : i.val < (kept Moulin.P (max (2 * n) (2 ^ 22) + 1024) 0).length
  · rw [List.getD_eq_getElem _ _ hi, this _ (List.getElem_mem hi), Nat.cast_zero, Pi.zero_apply]
  · rw [List.getD_eq_default _ _ (by omega), Nat.cast_zero, Pi.zero_apply]
theorem pad_zero (ch : Chan) (t i) : packMod (ch.pad mute t i (List.ofFn (coords (0 : F)))) = noughts 17 := by
  have z (n) : ch.zero mute t i Moulin.P n = 0 := by
    simp only [Chan.zero, Chan.shared, mute, filled_zero, neg_zero, ite_self, List.map_const', List.sum_replicate, smul_zero]
  have e : ch.pad mute t i (List.ofFn (coords (0 : F))) = List.replicate 3 0 := by
    simp only [Chan.pad, z, map_zero, Pi.zero_apply, add_zero]
    exact List.ext_getElem (by simp) fun n _ _ => by simp
  rw [e, packMod, List.map_replicate, ZMod.val_zero, pack_zero, bitsOf_P]
theorem share_bare {t : Late} (h : t.rows = bare) : t.checkShare loud = 0 := by
  simp only [Late.checkShare, h, bare, RowsOf.held, MoulinUnaided.Held.check, Moulin.Claim.check, Pi.zero_apply, mul_zero, add_zero,
    sum_const_zero, sub_zero]
theorem veil_zero (a b c d n) : veil mute a b c d n = (noughts 64, noughts n) := by
  simp only [veil, mute, first_zero, List.take_replicate, List.drop_replicate, Nat.add_sub_cancel_left, Nat.le_add_right, min_eq_left]
theorem calm29 (h : Calm j 29 s) : Leads s (Calm j 30) := by
  obtain ⟨l, hr, hz, hy⟩ := h.hear (by simp)
  have ent (i) : ∃ n, l.entry 1 i = noughts n ∨ 3 ≤ i := by
    by_cases hi : i < 3
    · exact ⟨_, .inl (hz.entry 1 _ i rfl trivial rfl hi)⟩
    · exact ⟨0, .inr (by omega)⟩
  have k5 : s.pub.K5 loud s.com.T s.com.N (s.forms.drop 1026) fun i a k => (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ) := by
    intro a k hk
    obtain ⟨f, f1, f2, f3⟩ := k5_loud s.pub (h.forms.drop (n := 1026) (by norm_num)) s.com.T s.com.N (y := fun _ _ _ => 0) (fun _ _ _ => rfl) a k hk
    refine ⟨f, f1, f2, fun i hi => (f3 i hi).trans ?_⟩
    rw [h.com, mem_Icc] at hi
    obtain ⟨n, e | e⟩ := ent (i - 1)
    · simp only [e, read_zero, Nat.cast_zero]
    · have : i ≤ 3 := hi.2; omega
  refine ⟨_, hy, ?_⟩
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.commit, test_pos k5]
  rw [share_bare (by exact h.rows)]
  simp only [Checking.start, pad_zero, Coins.bytes, Coins.stream, Late.takeCoin, h.key (by norm_num), due, ok_bind]
  refine ⟨_, rfl, _, rfl, h.seat, rfl, h.com, (absorb_keeps _ _).1.trans h.parties, (absorb_keeps _ _).2.trans h.place, h.masks.trans (by simp),
    fun a => by omega, h.rows, fun a => by omega,
    h.points, h.forms, fun _ _ => ⟨rfl, fun i f hf _ => ?_⟩, fun _ => congrArg (Checking.mk _ ∘ some) (first_zero 64), fun a => by omega⟩
  match i, hf with
  | 0, hf =>
    obtain rfl := Option.some.inj hf
    show commit mute _ _ _ _ _ = _
    simp only [commit, veil_zero, List.length_replicate, xor_zero, List.replicate_append_replicate]; rfl
theorem calm30 (h : Calm j 30 s) : Leads s (Calm j 31) := by
  obtain ⟨l, hr, hz, hy⟩ := h.hear (by simp)
  refine ⟨_, hy, ?_⟩
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd]
  refine ⟨_, rfl, _, rfl, h.seat, rfl, h.com, (absorb_keeps _ _).1.trans h.parties, (absorb_keeps _ _).2.trans h.place, h.masks.trans (by simp),
    fun a => by omega, h.rows, fun a => by omega,
    h.points, h.forms, fun _ _ => ⟨?_, fun i f hf _ => ?_⟩, fun _ => h.check le_rfl, fun _ => ⟨l, rfl, hz⟩⟩
  · show (s.check.open _).fields = _
    rw [h.check le_rfl]; rfl
  · show (s.check.open _).data.getD i [] = _
    rw [h.check le_rfl]
    match i, hf with
    | 0, hf => obtain rfl := Option.some.inj hf; rfl
theorem calm31 (h : Calm j 31 s) : ∃ y : Bytes, y.length < 2 ^ 32 ∧ ∃ z, s.step mute loud y = .ok (.store z, none) := by
  obtain ⟨l, hr, hz, hy⟩ := h.hear (by simp)
  obtain ⟨c, hc, hcz⟩ := h.commits rfl
  have sh (sid k) (hj : k < 3) : Checking.share mute ⟨"key-open", some (noughts 64)⟩ sid c l k = some 0 := by
    have f : Fits [.mod Moulin.P 3] (noughts 17) := by
      have := fits_zero [.mod Moulin.P 3]
      rwa [show len [Form.mod Moulin.P 3] = 17 by simp [Form.len, Form.mod, bitsOf_P]] at this
    rw [Checking.share, hcz.entry 0 _ k rfl trivial rfl hj, uncommit, veil_zero, show len (echo "key-commit" [.bytes 81] .signers .signers).entry = 64 + 17 by
      simp [echo], if_pos ⟨List.length_replicate, by rw [List.take_replicate]; rfl⟩, List.drop_replicate, Nat.add_sub_cancel_left, xor_zero]
    simp only [Option.bind_eq_bind, Option.bind_some, if_pos f, readMod_zero _ _ (Nat.zero_le _)]
    exact congrArg some (map_zero coords.symm)
  have settle (sid) : Checking.settle mute ⟨"key-open", some (noughts 64)⟩ sid c l = .ok () := by
    simp only [Checking.settle, reduceCtorEq, if_false, hz.parties, three, List.map_cons, List.map_nil, sh sid 0, sh sid 1, sh sid 2, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Nat.lt_add_one]
    rw [check_pos (by simp), check_pos (by simp)]
    rfl
  refine ⟨_, hy, ?_⟩
  simp only [Late.step, h.round, Nat.reduceEqDiff, if_false, hr, ok_bind, Nat.reduceAdd, Late.store, hc, h.check (by norm_num), due, engine_ok, settle]
  exact ⟨_, rfl⟩
end Refine.GraupelKeygen.Witness
