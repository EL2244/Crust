import Refine.RimeEarned.Witness.Plain.Party
/-! # The later steps of a party -/
noncomputable section
namespace Refine.RimeEarned.Plain
open Finset Fips204 Rust RimeCapped
open RimeCapped.Witness (every_of)
set_option maxRecDepth 100000
variable {a : Signer} {set n : ℕ} {p : Process}

theorem finer_of {φ} {ρ : Row} {tk j} {x : Nonce} {I : List ℕ} {y} (h : every I.length (fun i =>
    ρ.finerAt (x.k I[i]!) (x.n I[i]!) (num (φ.stream tk 3 j 0 0 (12 * ρ.nR)) (12 * i) 12)) = some y) :
    finer φ ρ tk j x I = some (fun i => (y i).1, fun p => if p ∈ I then (y (I.idxOf p)).2 else x.n p) := by
  simp only [finer, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
theorem Fair.finer_eq {ρ : Row} (h : Fair ρ) {x : Nonce} (hx : Flat x) {j : ℕ} (hj : j < 5) :
    ∃ r m, RimeEarned.finer toy ρ (Z 64) j x places = some (r, m) ∧ ∀ t < 287, r t = 0 := by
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
def refined (a : Signer) (set : ℕ) (k : ℕ → Option Kept) (vw : Bytes) : Refined :=
  ⟨owner a, Z 64, Z 96, set, ⟨0, 0⟩, Z (128 * a.g.ρ.T), zeros 10240, k, vw⟩
/-- All attempts are kept, with the sum S. -/
def Keeps (S : List ℕ) (k : ℕ → Option Kept) : Prop := ∀ j < 5, ∃ y m, k j = some ⟨0, places, S, y, m⟩ ∧ ∀ p < 1792, y p = Y
theorem Party.refine (h : Party a set) (hp : Live a n p) {x} (hx : ∀ j < 5, Flat (x j)) (vw) : ∃ z p',
    (opened a set x vw).refine toy p (Z 32) file (ask a.g 2) = (.next z (reply a.g 2), p') ∧
      ∃ k vw', z = refined a set k vw' ∧ Keeps [] k := by
  refine Reaches.runs (P := fun z _ => ∃ k vw', z = refined a set k vw' ∧ Keeps [] k) (.bind (hp.fits 2) ?_)
  extract_lets ρ bitsAt stop seeds
  have s : stop = 73 + (48 * ρ.T + 1) := congrArg (73 + 48 * ρ.T + ·) h.bits
  have l : (ask a.g 2).length = stop + 2 * 5 := by simp only [ask_length, body, List.length_append, Z_length, five_length, s, ρ]; rfl
  have eb : part (ask a.g 2) bitsAt (bitsLen ρ.K) = [31] := (ask_part ..).trans (part_after (Z_length _) h.bits.symm)
  refine .need ⟨h.gid.symm, rfl⟩ (.need (by omega) (.must (eb ▸ h.bit) ?_))
  refine .need l (.bind (congrArg _ (h.unpadded h.quorum.2 _)) ?_)
  extract_lets kept
  have ek (j : ℕ) (hj : j < 5) : ∃ m, kept j = some (⟨0, places, [], (x j).y, m⟩, fine ρ) := by
    obtain ⟨r, m, ef, er⟩ := h.finer_eq (hx j hj) hj
    refine ⟨m, (if_neg (not_not.2 (live_at j hj).1)).trans ?_⟩
    extract_lets mine img
    rw [show img = 0 from congrArg Prod.snd (h.off ..), show mine = zeros 2048 by
      simp only [mine]; rw [show ρ.nP = 2048 from h.nP, part_zeros (by omega)]]
    refine some_bind (h.places ..) (some_bind ef (congrArg (fun b => some (_, b)) ?_))
    rw [show ρ.nR = 287 from h.nR, map_zeros fun t ht => by rw [er t ht, show (opened a set x vw).fine = zeros 1435 from rfl, nth_zeros]; rfl]
    rfl
  refine .pure ⟨?_, fun j => (kept j).map (·.1), _, rfl, fun j hj => ?_⟩
  · show echo toy _ _ ++ bitsToBytes ((List.range ρ.K).map (kept · |>.isSome)) ++ (List.range ρ.K).flatMap (fun j => (kept j).elim [] (·.2)) = _
    rw [show ρ.K = 5 from h.K, bits_of fun j hj => let ⟨_, e⟩ := ek j hj; Option.isSome_of_eq_some e,
      five_of (b := fine ρ) fun j hj => let ⟨_, e⟩ := ek j hj; by rw [e]; rfl, echo_zero, List.append_assoc]
    rfl
  · obtain ⟨m, e⟩ := ek j hj
    exact ⟨_, m, by simp only [e, Option.map_some], (hx j hj).1⟩

theorem Party.tags (h : Party a set) (vw) : a.tags toy set vw = [] ∧ a.expects toy set vw = [] := ⟨if_pos h.kind, if_pos h.kind⟩
theorem Party.reveal (h : Party a set) (hp : Live a n p) {k} (hk : Keeps [] k) (vw) : ∃ z p',
    (refined a set k vw).reveal toy p (Z 32) a.g.gid [] [] (ask a.g 3) = (.next z (reply a.g 3), p') ∧
      ∃ k' vw' mu, z = ⟨refined a set k' vw', mu⟩ ∧ Keeps (zeros 287) k' := by
  have l : (ask a.g 3).length = 74 + a.g.ρ.lenB * 5 + 1 := by simp [ask_length, body, five_length, h.lenB]; omega
  refine Reaches.runs (P := fun (z : Revealed) _ => ∃ k' vw' mu, z = ⟨refined a set k' vw', mu⟩ ∧ Keeps (zeros 287) k') (.bind (hp.fits 3) ?_)
  extract_lets ρ sumsAt mu
  have s₀ : sumsAt = 73 + 1 := congrArg (73 + ·) h.bits
  have eb : part (ask a.g 3) 73 (bitsLen ρ.K) = [31] := by rw [h.bits]; exact ask_part 3 0 1
  refine .need (by omega) (.must (eb ▸ h.bit) ?_)
  extract_lets stop len kept vw'
  have s : stop = 73 + (1 + ρ.lenB * 5) := by simp only [stop, s₀, show live.count true = 5 from rfl]; omega
  have n0 : len = 0 := by
    rw [show len = num (ask a.g 3) stop 1 from rfl, s, num, ask_part, body, ← List.append_nil (_ ++ [0]),
      part_after (n := 1) (by simp [five_length, h.lenB, ρ]; omega) rfl]; rfl
  have b : ρ.lenB = a.g.ρ.lenB := rfl
  have ek (j : ℕ) (hj : j < 5) : ∃ y m, kept j = .ok ⟨0, places, zeros 287, y, m⟩ ∧ ∀ p < 1792, y p = Y := by
    obtain ⟨y, m, e0, hy⟩ := hk j hj
    have e : part (ask a.g 3) (sumsAt + ρ.lenB * (live.take j).count true) ρ.lenB = fine ρ := by
      have := Nat.mul_le_mul_left ρ.lenB (Nat.succ_le_of_lt hj)
      rw [s₀, (live_at j hj).2, Nat.add_assoc, ask_part, ← five_part h.lenB hj, body, List.append_assoc, part, ← List.drop_drop, part]
      show (((five (fine ρ)) ++ [0]).drop _).take _ = _
      rw [Nat.mul_succ] at this
      rw [List.drop_append_of_le_length (by rw [five_length, h.lenB]; omega), List.take_append_of_le_length (by
        rw [List.length_drop, five_length, h.lenB]; omega)]
    exact ⟨y, m, Reaches.eq (.must ((congrArg ρ.decB e).trans h.decB) (.must e0 (.pure rfl))), hy⟩
  obtain ⟨r, er⟩ := mapM_runs (f := kept) (l := ((List.range ρ.K).filter (live[·]!)).reverse) fun j hj =>
    let ⟨_, _, e, _⟩ := ek j (h.K ▸ List.mem_range.1 (List.mem_of_mem_filter (List.mem_reverse.1 hj))); ⟨_, e⟩
  refine .need (by omega) (.bind er (.need ⟨rfl, by simp [part, n0], List.drop_eq_nil_of_le (by omega)⟩ ?_))
  refine .pure ⟨?_, fun j => if live[j]! then (kept j).toOption else none, vw', mu, rfl, fun j hj => ?_⟩
  · show echo toy _ _ ++ (Z 96).drop 48 ++ a.tags toy set vw' = _
    rw [echo_zero, Z_drop, (h.tags _).1, List.append_nil]; rfl
  · obtain ⟨y, m, e, hy⟩ := ek j hj
    exact ⟨y, m, by simp only [e, (live_at j hj).1]; rfl, hy⟩

theorem Fair.exponent {ρ : Row} (h : Fair ρ) (c y n I) : ρ.exponent 0 c y n I = 2 ^ 65 * ρ.lm := by
  rw [Row.exponent, times_none, Row.power, Row.energy, h.den]
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, Nat.cast_one, mul_one, ceilDiv_one]
  rw [Int.toNat_of_nonneg (by positivity)]; ring
def flagged (a : Signer) (set : ℕ) (vw : Bytes) (f : ℕ → Option Ready) : Flagged := ⟨owner a, set, 0, vw, f, 0⟩
theorem Party.sign (h : Party a set) (hp : Live a n p) {k} (hk : Keeps (zeros 287) k) (vw mu) : ∃ z p',
    Revealed.sign toy p (Z 32) ⟨refined a set k vw, mu⟩ (ask a.g 4) = (.next z (reply a.g 4), p') ∧
      ∃ f y, z = flagged a set vw f ∧ f 0 = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y := by
  refine Reaches.runs (P := fun z _ => ∃ f y, z = flagged a set vw f ∧ f 0 = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y)
    (.bind (hp.fits 4) ?_)
  extract_lets ρ tagsAt seeds
  have l : (ask a.g 4).length = tagsAt := by simp only [ask_length, body, Z_length, tagsAt, ρ]
  refine .need (by rw [l, show ρ.tagLen = 0 from h.tagLen]; omega) (.bind (congrArg _ (h.highs h.quorum.2 _)) (.need ?_ ?_))
  · exact (List.drop_eq_nil_of_le l.le).trans (h.tags _).2.symm
  extract_lets ready
  have er (j : ℕ) (hj : j < 5) : ∃ y, ready j = some ⟨y, chal, value⟩ ∧ ∀ p < 1792, y p = Y := by
    obtain ⟨y, m, e, hy⟩ := hk j hj
    obtain ⟨w, ew⟩ := h.picks mu vw seeds (zeros 10240) (0, 0) j 0 places (zeros 287)
    refine ⟨y, some_bind e (some_bind ew (if_pos ⟨h.admits, ?_⟩)), hy⟩
    show Accepts (ρ.exponent 0 chal y m places) (number (toy.stream (Z 64) 4 j 0 0 12))
    rw [stream_eq 4 (by norm_num) j hj 0 (by norm_num), if_neg (by norm_num), number_Z, h.exponent]
    exact .inr h.accepts
  obtain ⟨y, e, hy⟩ := er 0 (by norm_num)
  refine .pure ⟨?_, ready, y, rfl, e, hy⟩
  show echo toy _ _ ++ bitsToBytes ((List.range ρ.K).map (ready · |>.isSome)) = _
  rw [show ρ.K = 5 from h.K, bits_of fun j hj => let ⟨_, e, _⟩ := er j hj; Option.isSome_of_eq_some e, echo_zero]
  rfl

/-- A credit of 5 does not cover the price of 9, and a credit of 10 does. -/
theorem Party.waits (h : Party a set) (hp : Live a 5 p) (vw f) :
    (flagged a set vw f).respond toy p (Z 32) (ask a.g 5) = (.wait (reply a.g 5), p) := by
  have (c : p.Covers (flagged a set vw f).owner.gid (Z 32) (((ask a.g 5).length - 73) / 2)) : False := by
    have := c _ hp.key
    rw [show p.credit (flagged a set vw f).owner.gid (Z 32) = 5 from hp.credit, ask_length, show (Held.mk a 1).a.g.ρ.D = 9 from h.D] at this
    simp [body] at this
  rw [Flagged.respond, if_pos ⟨rfl, this⟩, wait_zero, reply, rest, List.append_nil]
theorem Party.respond (h : Party a set) (hp : Live a 10 p) {f y} (hf : f 0 = some ⟨y, chal, value⟩) (hy : ∀ p < 1792, y p = Y) (vw) :
    ∃ z p', (flagged a set vw f).respond toy p (Z 32) (ask a.g 5) = (.next z (reply a.g 6), p') ∧ True := by
  rw [Flagged.respond, if_neg fun c => c.2 fun x hx => by
    obtain rfl : (⟨a, 1⟩ : Held) = x := Option.some.inj (hp.key.symm.trans hx)
    rw [show p.credit (flagged a set vw f).owner.gid (Z 32) = 10 from hp.credit, ask_length, show (Held.mk a 1).a.g.ρ.D = 9 from h.D]
    simp [body]]
  refine Reaches.runs (P := fun _ _ => True) (.bind (hp.fits 5) ?_)
  extract_lets ρ ready
  have e0 : ready 0 = ⟨y, chal, value⟩ := congrArg (Option.getD · default) hf
  have ed : decode (fun l : List ℕ => l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < ρ.K) (·.flatMap (le 2)) ((ask a.g 5).drop 73) = some [0] := by
    rw [show (ask a.g 5).drop 73 = [0, 0] from ask_drop 5 0, show ρ.K = 5 from h.K]
    refine decode_some ⟨by simp, by simp, by simp⟩ (by decide +kernel) fun u hu e => ?_
    have l := congrArg List.length e
    match u, hu, l, e with
    | [a], hu, _, e => have := hu.2.2 a (.head _); revert e; interval_cases a <;> decide +kernel
    | _ :: _ :: _, _, l, _ => simp at l
  have ec : a.clear 0 ⟨y, chal, value⟩ = some (packed 19 7 fun _ => Y + 2 ^ 18) := by
    unfold Signer.clear
    rw [h.l]
    extract_lets z
    have e (p : ℕ) (hp : p < 1792) : z p = Y := by simp only [z, times_none, hy p hp, Pi.zero_apply, add_zero]
    exact (if_pos fun p hp => by rw [e p hp]; decide).trans (congrArg some (packed_congr fun p hp => by rw [e p hp]))
  refine .must ed (.need ⟨fun j hj => by rw [List.mem_singleton.1 hj]; exact Option.isSome_of_eq_some hf, show 0 + 1 ≤ 4 by omega⟩
    (.must (a := answer) ?_ (.pure ⟨by rw [echo_zero]; rfl, trivial⟩)))
  rw [Signer.responses, if_pos h.kind]
  simp only [List.map_singleton, e0, flagged, ec, List.flatMap_singleton, Option.getD_some, Option.isSome_some]
  rw [show le 1 (bitsToInteger [true]) = [1] by decide +kernel]; rfl
end Refine.RimeEarned.Plain
