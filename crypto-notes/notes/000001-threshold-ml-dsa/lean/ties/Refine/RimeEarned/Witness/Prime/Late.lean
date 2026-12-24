import Refine.RimeEarned.Witness.Prime.Party
/-! # The later steps of a party at row 13 -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Finset Fips204 Rust RimeCapped Plain
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000
variable {a : Signer} {n : ℕ} {p : Process}

theorem Fair.finer_eq {ρ : Row} (h : Fair ρ) {x : Nonce} (hx : Flat x) {j : ℕ} (hj : j < 16) :
    ∃ r m, RimeEarned.finer toy ρ (Z 64) j x places = some (r, m) ∧ ∀ t < 238, r t = 0 := by
  have f (t : ℕ) (ht : t < places.length) : ρ.finerAt (x.k places[t]!) (x.n places[t]!)
      (num (toy.stream (Z 64) 3 j 0 0 (12 * ρ.nR)) (12 * t) 12) = some (0, 0) := by
    have : places[t]! < 2048 := by
      rw [getElem!_pos places t ht]; exact (List.mem_range'_1.1 (List.mem_of_mem_filter (List.getElem_mem ht))).2
    rw [(hx.2 _ this).1, (hx.2 _ this).2, stream_eq 3 (by norm_num) j hj 0 (by norm_num), if_neg (by norm_num), num_Z, h.finer]
  have e := every_of (n := places.length) fun t ht => Option.isSome_of_eq_some (f t ht)
  generalize hy : (fun t => (ρ.finerAt (x.k places[t]!) (x.n places[t]!)
    (num (toy.stream (Z 64) 3 j 0 0 (12 * ρ.nR)) (12 * t) 12)).getD default) = y at e
  refine ⟨_, _, finer_of e, fun t ht => ?_⟩
  have : y t = (0, 0) := by rw [← hy]; exact congrArg (Option.getD · default) (f t (ht.trans_eq places_length.symm))
  exact congrArg Prod.fst this
def refined (a : Signer) (k : ℕ → Option Kept) (vw : Bytes) : Refined :=
  ⟨owner a, Z 64, Z 96, 8191, ⟨0, share⟩, Z (128 * a.g.ρ.T), zeros 32768, k, vw⟩
/-- All attempts are kept, with the sum S. -/
def Keeps (S : List ℕ) (k : ℕ → Option Kept) : Prop := ∀ j < 16, ∃ y m, k j = some ⟨0, places, S, y, m⟩ ∧ ∀ p < 1792, y p = Y
theorem Party.refine (h : Party a) (hp : Live a n p) {x} (hx : ∀ j < 16, Flat (x j)) (vw) : ∃ z p',
    (opened a x vw).refine toy p (Z 32) file (ask a.g 2) = (.next z (reply a.g 2), p') ∧
      ∃ k vw', z = refined a k vw' ∧ Keeps [] k := by
  refine Reaches.runs (P := fun z _ => ∃ k vw', z = refined a k vw' ∧ Keeps [] k) (.bind (fits hp 2) ?_)
  extract_lets ρ bitsAt stop seeds
  have s : stop = 73 + (48 * ρ.T + 2) := congrArg (73 + 48 * ρ.T + ·) h.bits
  have l : (ask a.g 2).length = stop + 2 * 16 := by simp only [ask_length, body, List.length_append, Z_length, sixteen_length, s, ρ]; rfl
  have eb : part (ask a.g 2) bitsAt (bitsLen ρ.K) = [255, 255] := (ask_part ..).trans (part_after (Z_length _) h.bits.symm)
  refine .need ⟨h.gid.symm, rfl⟩ (.need (by omega) (.must (eb ▸ h.bit) ?_))
  refine .need l (.bind (congrArg _ (h.unpadded h.quorum.2 _)) ?_)
  extract_lets kept
  have ek (j : ℕ) (hj : j < 16) : ∃ m, kept j = some (⟨0, places, [], (x j).y, m⟩, fine ρ) := by
    obtain ⟨r, m, ef, er⟩ := h.finer_eq (hx j hj) hj
    refine ⟨m, (if_neg (not_not.2 (live_at j hj).1)).trans ?_⟩
    extract_lets mine img
    rw [show img = 0 from congrArg Prod.snd (h.off ..), show mine = zeros 2048 by
      simp only [mine]; rw [show ρ.nP = 2048 from h.nP, part_zeros (by omega)]]
    refine some_bind (h.places ..) (some_bind ef (congrArg (fun b => some (_, b)) ?_))
    rw [show ρ.nR = 238 from h.nR, map_zeros fun t ht => by rw [er t ht, show (opened a x vw).fine = zeros 3808 from rfl, nth_zeros]; rfl]
    rfl
  refine .pure ⟨?_, fun j => (kept j).map (·.1), _, rfl, fun j hj => ?_⟩
  · show echo toy _ _ ++ bitsToBytes ((List.range ρ.K).map (kept · |>.isSome)) ++ (List.range ρ.K).flatMap (fun j => (kept j).elim [] (·.2)) = _
    rw [show ρ.K = 16 from h.K, bits_of fun j hj => let ⟨_, e⟩ := ek j hj; Option.isSome_of_eq_some e,
      sixteen_of (b := fine ρ) fun j hj => let ⟨_, e⟩ := ek j hj; by rw [e]; rfl, echo_zero, List.append_assoc]
    rfl
  · obtain ⟨m, e⟩ := ek j hj
    exact ⟨_, m, by simp only [e, Option.map_some], (hx j hj).1⟩

theorem Party.others (h : Party a) : (a.others 8191).length = a.g.ρ.T - 1 := by
  rw [Signer.others, List.length_erase_of_mem h.member, h.quorum.2]
theorem Party.tags (h : Party a) (vw) : a.tags toy 8191 vw = Z (32 * (a.g.ρ.T - 1)) ∧ a.expects toy 8191 vw = Z (32 * (a.g.ρ.T - 1)) := by
  have e (k i l) : Signer.tag toy k i l vw = Z 32 := by rw [Signer.tag, block_zero, Z_take (by omega)]
  rw [Signer.tags, Signer.expects, if_neg h.masks, if_neg h.masks, flat_Z fun _ _ => e .., flat_Z fun _ _ => e .., h.others]
  exact ⟨rfl, rfl⟩
theorem Party.reveal (h : Party a) (hp : Live a n p) {k} (hk : Keeps [] k) (vw) : ∃ z p',
    (refined a k vw).reveal toy p (Z 32) a.g.gid [] [] (ask a.g 3) = (.next z (reply a.g 3), p') ∧
      ∃ k' vw' mu, z = ⟨refined a k' vw', mu⟩ ∧ Keeps (zeros 238) k' := by
  have l : (ask a.g 3).length = 75 + a.g.ρ.lenB * 16 + 1 := by simp [ask_length, body, sixteen_length, h.lenB]; omega
  refine Reaches.runs (P := fun (z : Revealed) _ => ∃ k' vw' mu, z = ⟨refined a k' vw', mu⟩ ∧ Keeps (zeros 238) k') (.bind (fits hp 3) ?_)
  extract_lets ρ sumsAt mu
  have s₀ : sumsAt = 73 + 2 := congrArg (73 + ·) h.bits
  have eb : part (ask a.g 3) 73 (bitsLen ρ.K) = [255, 255] := by rw [h.bits]; exact ask_part 3 0 2
  refine .need (by omega) (.must (eb ▸ h.bit) ?_)
  extract_lets stop len kept vw'
  have s : stop = 73 + (2 + ρ.lenB * 16) := by simp only [stop, s₀, show live.count true = 16 from rfl]; omega
  have n0 : len = 0 := by
    rw [show len = num (ask a.g 3) stop 1 from rfl, s, num, ask_part, body, ← List.append_nil (_ ++ [0]),
      part_after (n := 1) (by simp [sixteen_length, h.lenB, ρ]; omega) rfl]; rfl
  have b : ρ.lenB = a.g.ρ.lenB := rfl
  have ek (j : ℕ) (hj : j < 16) : ∃ y m, kept j = .ok ⟨0, places, zeros 238, y, m⟩ ∧ ∀ p < 1792, y p = Y := by
    obtain ⟨y, m, e0, hy⟩ := hk j hj
    have e : part (ask a.g 3) (sumsAt + ρ.lenB * (live.take j).count true) ρ.lenB = fine ρ := by
      have := Nat.mul_le_mul_left ρ.lenB (Nat.succ_le_of_lt hj)
      rw [s₀, (live_at j hj).2, Nat.add_assoc, ask_part, ← sixteen_part h.lenB hj, body, List.append_assoc, part, ← List.drop_drop, part]
      show (((sixteen (fine ρ)) ++ [0]).drop _).take _ = _
      rw [Nat.mul_succ] at this
      rw [List.drop_append_of_le_length (by rw [sixteen_length, h.lenB]; omega), List.take_append_of_le_length (by
        rw [List.length_drop, sixteen_length, h.lenB]; omega)]
    exact ⟨y, m, Reaches.eq (.must ((congrArg ρ.decB e).trans h.decB) (.must e0 (.pure rfl))), hy⟩
  obtain ⟨r, er⟩ := mapM_runs (f := kept) (l := ((List.range ρ.K).filter (live[·]!)).reverse) fun j hj =>
    let ⟨_, _, e, _⟩ := ek j (h.K ▸ List.mem_range.1 (List.mem_of_mem_filter (List.mem_reverse.1 hj))); ⟨_, e⟩
  refine .need (by omega) (.bind er (.need ⟨rfl, by simp [part, n0], List.drop_eq_nil_of_le (by omega)⟩ ?_))
  refine .pure ⟨?_, fun j => if live[j]! then (kept j).toOption else none, vw', mu, rfl, fun j hj => ?_⟩
  · show echo toy _ _ ++ (Z 96).drop 48 ++ a.tags toy 8191 vw' = _
    rw [echo_zero, Z_drop, (h.tags _).1, List.append_assoc, Z_add]; rfl
  · obtain ⟨y, m, e, hy⟩ := ek j hj
    exact ⟨y, m, by simp only [e, (live_at j hj).1]; rfl, hy⟩

theorem Fair.exponent {ρ : Row} (h : Fair ρ) (c y n I) : ρ.exponent 0 c y n I = 2 ^ 65 * ρ.lm := by
  rw [Row.exponent, times_none, Row.power, Row.energy]
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, h.den]
  push_cast; ring
def flagged (a : Signer) (vw : Bytes) (f : ℕ → Option Ready) : Flagged := ⟨owner a, 8191, share, vw, f, 0⟩
theorem Party.sign (h : Party a) (hp : Live a n p) {k} (hk : Keeps (zeros 238) k) (vw mu) : ∃ z p',
    Revealed.sign toy p (Z 32) ⟨refined a k vw, mu⟩ (ask a.g 4) = (.next z (reply a.g 4), p') ∧
      ∃ f y, z = flagged a vw f ∧ f 0 = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y := by
  refine Reaches.runs (P := fun z _ => ∃ f y, z = flagged a vw f ∧ f 0 = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y)
    (.bind (fits hp 4) ?_)
  extract_lets ρ tagsAt seeds
  refine .need ?_ (.bind (congrArg _ (h.highs h.quorum.2 _)) (.need ?_ ?_))
  · simp only [ask_length, body, List.length_append, Z_length, tagsAt, ρ, h.tagLen, Nat.add_assoc]
  · exact ((ask_drop ..).trans (List.drop_left' (Z_length _))).trans (h.tags _).2.symm
  extract_lets ready
  have er (j : ℕ) (hj : j < 16) : ∃ y, ready j = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y := by
    obtain ⟨y, m, e, hy⟩ := hk j hj
    obtain ⟨w, ew⟩ := h.picks mu vw seeds (zeros 32768) (0, 0) j 0 places (zeros 238)
    refine ⟨y, some_bind e (some_bind ew (if_pos ⟨h.admits, ?_⟩)), hy⟩
    show Accepts (ρ.exponent 0 chal y m places) (number (toy.stream (Z 64) 4 j 0 0 12))
    rw [stream_eq 4 (by norm_num) j hj 0 (by norm_num), if_neg (by norm_num), number_Z, h.exponent]
    exact .inr h.accepts
  obtain ⟨y, e, hy⟩ := er 0 (by norm_num)
  refine .pure ⟨?_, ready, y, rfl, e, hy⟩
  show echo toy _ _ ++ bitsToBytes ((List.range ρ.K).map (ready · |>.isSome)) = _
  rw [show ρ.K = 16 from h.K, bits_of fun j hj => let ⟨_, e, _⟩ := er j hj; Option.isSome_of_eq_some e, echo_zero]
  rfl

/-- A credit of 16 does not cover the price of 30, and a credit of 32 does. -/
theorem Party.waits (h : Party a) (hp : Live a 16 p) (vw f) :
    (flagged a vw f).respond toy p (Z 32) (ask a.g 5) = (.wait (reply a.g 5), p) := by
  have (c : p.Covers (flagged a vw f).owner.gid (Z 32) (((ask a.g 5).length - 73) / 2)) : False := by
    have := c _ hp.key
    rw [show p.credit (flagged a vw f).owner.gid (Z 32) = 16 from hp.credit, ask_length, show (Held.mk a 1).a.g.ρ.D = 30 from h.D] at this
    simp [body] at this
  rw [Flagged.respond, if_pos ⟨rfl, this⟩, wait_zero, reply, rest, List.append_nil]
theorem Party.masked (h : Party a) {y} (hy : ∀ p < 1792, y p = Y) (vw j ct) : a.masked toy 8191 vw share j ⟨y, chal, ct⟩ = some answer := by
  have z (n p : ℕ) : (List.replicate n (0 : ℤ))[p]! = 0 := by by_cases c : p < n <;> simp [c]
  have e (lb l) : a.mask toy lb l = some 0 := by
    have v : a.values toy l 34 lb = fun _ => 0 := by rw [Signer.values, flat_Z fun _ _ => block_zero ..]; exact funext (unpacked_Z _ _)
    have w : ((List.range 1849).map fun _ => (0 : ℤ)).filter (· < (prime : ℤ)) = List.replicate 1849 0 := by
      rw [List.map_const', List.length_range, List.filter_replicate_of_pos (by decide)]
    rw [Signer.mask, if_pos h.kind, v, w, h.l, if_pos (by rw [List.length_replicate]; omega)]
    exact congrArg some (funext (z _))
  unfold Signer.masked
  extract_lets lb
  refine some_bind (mapM_some (b := 0) fun l _ => by rw [e, Option.map_some]; exact congrArg _ (funext fun p => by simp)) (congrArg some ?_)
  rw [h.l, if_pos h.kind, answer]
  exact packed_congr fun p hp => by simp [hy p hp]
theorem Party.respond (h : Party a) (hp : Live a 32 p) {f y} (hf : f 0 = some ⟨y, chal, value⟩) (hy : ∀ p < 1792, y p = Y) (vw) :
    ∃ z p', (flagged a vw f).respond toy p (Z 32) (ask a.g 5) = (.next z (reply a.g 6), p') ∧ True := by
  rw [Flagged.respond, if_neg fun c => c.2 fun x hx => by
    obtain rfl : (⟨a, 1⟩ : Held) = x := Option.some.inj (hp.key.symm.trans hx)
    rw [show p.credit (flagged a vw f).owner.gid (Z 32) = 32 from hp.credit, ask_length, show (Held.mk a 1).a.g.ρ.D = 30 from h.D]
    simp [body]]
  refine Reaches.runs (P := fun _ _ => True) (.bind (fits hp 5) ?_)
  extract_lets ρ ready
  have e0 : ready 0 = ⟨y, chal, value⟩ := congrArg (Option.getD · default) hf
  have ed : decode (fun l : List ℕ => l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < ρ.K) (·.flatMap (le 2)) ((ask a.g 5).drop 73) = some [0] := by
    rw [show (ask a.g 5).drop 73 = [0, 0] from ask_drop 5 0, show ρ.K = 16 from h.K]
    refine decode_some ⟨by simp, by simp, by simp⟩ (by decide +kernel) fun u hu e => ?_
    have l := congrArg List.length e
    match u, hu, l, e with
    | [a], hu, _, e => have := hu.2.2 a (.head _); revert e; interval_cases a <;> decide +kernel
    | _ :: _ :: _, _, l, _ => simp at l
  refine .must ed (.need ⟨fun j hj => by rw [List.mem_singleton.1 hj]; exact Option.isSome_of_eq_some hf, show 0 + 1 ≤ 4 by omega⟩
    (.must (a := answer) ?_ (.pure ⟨by rw [echo_zero]; rfl, trivial⟩)))
  rw [Signer.responses, if_neg h.masks, mapM_some (b := answer) fun x hx => by
    rw [show x = (0, ready 0) from List.mem_singleton.1 hx, e0]; exact h.masked hy ..]
  exact congrArg some (List.append_nil _)
end Refine.RimeEarned.Prime
