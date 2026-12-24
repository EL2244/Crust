import Aggregate.Built.Proof.Fills
import Aggregate.Flat.Proof.DigestComplete
import Aggregate.Half.Witness.Live
import Aggregate.Registered.Statement.Complete
open Aggregate.Circuit Aggregate.Iop.Fields

/-! # Completeness of the rounds for the half form -/

noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Iop.Fields (K E4)
open Aggregate.Circuit.Compact (W)

/-- A block whose eleven segments hold given numbers, with one unused word set. -/
theorem block_of (N : ℕ → ℕ → ℕ) (hN : ∀ m u, N m u ≤ 524287 + place m 19) : ∃ e : ℕ → W, e 8048 = 1 ∧
    (∀ i, ¬ (7168 ≤ i ∧ i ≤ 8048) → e i = 0) ∧ ∀ m < 11, ∀ u < 256, seg (Decode.blk e) m u = N m u := by
  let top (m u : ℕ) : Bool := 2 ^ 19 ≤ N m u
  let r (m u : ℕ) : ℕ := if top m u then N m u - place m 19 else N m u
  let pl (π u : ℕ) : Bool := if π % 20 < 19 then (r (π / 20) u).testBit (π % 20) else top (π / 20) u
  let e (i : ℕ) : W := if 7168 ≤ i ∧ i < 8048 then
    Full.ofBits fun s => pl (4 * ((i - 7168) / 16) + s % 4) (16 * ((i - 7168) % 16) + s / 4) else if i = 8048 then 1 else 0
  refine ⟨e, by simp [e], fun i hi => (if_neg (by omega)).trans (if_neg (by omega)), fun m hm u hu => ?_⟩
  have at' (k) (hk : k < 20) : Decode.plane (Decode.blk e) (20 * m + k) u = Compact.bit (pl (20 * m + k) u) := by
    rw [Decode.plane_eq _ rfl rfl]
    simp only [e]
    rw [if_pos (by omega), Full.ofBits_bit, decide_eq_true (by omega), Bool.true_and]
    congr 2 <;> omega
  have w : place m 19 ≤ 2 ^ 19 ∧ 523267 ≤ place m 19 := by unfold place; split_ifs <;> omega
  have := hN m u
  have lowBits : Decode.bits (Decode.blk e) (20 * m) 19 u = (r m u / 2 ^ 0 % 2 ^ 19 : ℕ) := Full.bits_eq fun k hk => by
    rw [at' k (by omega)]
    simp only [pl, show (20 * m + k) % 20 = k by omega, show (20 * m + k) / 20 = m by omega, if_pos hk, zero_add]
  rw [seg, sum_range_succ, sum_congr rfl (g := fun k => 2 ^ k * Decode.plane (Decode.blk e) (20 * m + k) u) fun k hk => by
    rw [place, if_pos (mem_range.1 hk)]; push_cast; rfl, ← Decode.bits, lowBits, at' 19 (by omega)]
  simp only [pl, show (20 * m + 19) % 20 = 19 by omega, show (20 * m + 19) / 20 = m by omega, lt_irrefl, if_false, r, top]
  by_cases c : 2 ^ 19 ≤ N m u <;> simp only [c, decide_true, decide_false, Compact.bit, if_true, if_false,
    Bool.false_eq_true] <;> omega

/-- A key under which a signature verifies passes the tests on keys. -/
theorem key_ok {b pk M sig} (h : Fips204.verifyInternal Fips204.ml65 Fips204.real b pk M sig = some true) :
    pk.length = 1952 ∧ ∃ b, (Fips204.expandA Fips204.ml65 Fips204.real b (Fips204.pkDecode Fips204.ml65 pk).1).isSome := by
  unfold Fips204.verifyInternal Fips204.verifyMu at h
  split at h
  · cases h
  rename_i hl
  refine ⟨not_not.1 fun e => hl (.inl e), b, ?_⟩
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, -⟩ := h
    rw [hA]; rfl
  · cases h

theorem tr {f g : ℕ → ℤ} {i : ℕ} (h : ∀ u ∈ range 256, (f u : ZMod 8380417) * Flat.zeta i ^ u = g u * Flat.zeta i ^ u) :
    Flat.transform f i = Flat.transform g i := by
  rw [Flat.transform_form, Flat.transform_form]; exact sum_congr rfl h

theorem Proof.complete : Complete := by
  refine ⟨?_, fun T x w₁ v ⟨hx, hs⟩ => ?_⟩
  · obtain ⟨pk, M, sig, b, -, hb, hv⟩ := Built.Proof.fillable
    obtain ⟨_, -, _, -, _, -, r⟩ := relaxes b pk M sig (hb.trans (by unfold Rounds.Circ.Slot.capOf; split_ifs <;> omega)) hv
    exact ⟨⟨[pk], {0}, fun _ => M, false⟩, fun _ => _, fun _ => _, ⟨by simp, by simp, by simp, by simpa using key_ok hv⟩,
      fun i hi => by obtain rfl := mem_singleton.1 hi; exact r⟩
  have one : ∀ j, ∃ z : ℕ → W, j < #x.signers → z ≠ 0 ∧ (∀ i, ¬ (7168 ≤ i ∧ i ≤ 8048) → z i = 0) ∧
      vector (digitsOf (Decode.blk (low z))) = v (x.index j) ∧ ∀ y ct, (dataOf y T #x.signers (fun j => x.key (x.index j))
        (fun j => Shown.tilde ⟨⟨x, ct⟩, w₁⟩ (x.index j)) (fun j => w₁ (x.index j)) ct).Ring j z := fun j => by
    by_cases hj : j < #x.signers
    swap
    · exact ⟨0, fun h => (hj h).elim⟩
    obtain ⟨-, -, h1, c, hc, r, h2, h3⟩ := hs _ (index_nth hj).2
    let N (m u : ℕ) : ℕ := (if h : m < 5 ∧ u < 256 then v (x.index j) ⟨m, h.1⟩ ⟨u, h.2⟩ + 524091
      else if h : m - 5 < 6 then r ⟨m - 5, h⟩ u + 523777 else 0).toNat
    obtain ⟨z, z1, z2, z3⟩ := block_of N fun m u => by
      have w : 523267 ≤ place m 19 ∧ (m < 5 → place m 19 = 523895) := by unfold place; split_ifs <;> omega
      simp only [N]
      split_ifs with a b
      · have := abs_lt.1 (h1 ⟨m, a.1⟩ ⟨u, a.2⟩); omega
      · have := abs_le.1 (h2 ⟨m - 5, b⟩ u); omega
      · omega
    have a (m : Fin 5) (u : Fin 256) : seg (Decode.blk z) m u - 524091 = v (x.index j) m u := by
      have := abs_lt.1 (h1 m u)
      rw [z3 m (by omega) u u.2]
      simp only [N, dif_pos (And.intro m.2 u.2), Fin.eta]
      omega
    have b (k : Fin 6) (u) (hu : u < 256) : seg (Decode.blk z) (5 + k) u - 523777 = r k u := by
      have := abs_le.1 (h2 k u)
      rw [z3 _ (by omega) u hu]
      simp only [N, show ¬ (5 + k.val < 5 ∧ u < 256) by omega, dite_false, Nat.add_sub_cancel_left, dif_pos k.2, Fin.eta]
      omega
    refine ⟨z, fun _ => ⟨fun h => absurd (z1.symm.trans (congrFun h _)) (by decide), z2, funext₂ fun m u => (vector_digits z m u).trans (a m u), fun y ct k i => ?_⟩⟩
    have hc' : challenge (Shown.tilde ⟨⟨x, ct⟩, w₁⟩ (x.index j)) = some c := hc
    simp only [dataOf, Flat3.digestOf, Flat.pub, if_pos hj, hc', Option.elim_some]
    refine Eq.trans ?_ ((h3 k i).trans (tr fun u hu => by beta_reduce; rw [b k u (mem_range.1 hu)]))
    refine congrArg₂ (· - ·) (sum_congr rfl fun m _ => congrArg _ (tr fun u hu => ?_)) rfl
    beta_reduce
    rw [dif_pos (mem_range.1 hu), ← a]
  refine ⟨by choose z hz using one; exact ⟨z, hz⟩, fun z hz => ?_⟩
  obtain ⟨d1, d2⟩ := digest_slots T x fun j => low (z j)
  refine ⟨d1, fun ct hc => ?_⟩
  intro x'
  obtain ⟨y, hy⟩ : ∃ y, systems.lookup x'.byte.val = some y := Option.isSome_iff_exists.1 (by
    unfold Shown.byte Flat3.byte; split_ifs <;> decide)
  refine ⟨y, hy, ?_⟩
  intro H
  obtain ⟨z', e1, e2, e3, e4⟩ := d2 ct hc
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts (x := x') hx hy
  have c3 := (by decide : ∀ x ∈ systems, x.2.spare = if x.2.spare ≠ 0 then 10 else 0) _ hm
  have sl' : Flat.Shown.slots ⟨x, ct⟩ = #x.signers + y.spare := by
    rw [Flat.Shown.slots, show Flat.Shown.rounded ⟨x, ct⟩ = _ from b2]
    simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  let Z (j : ℕ) : ℕ → W := if j < #x.signers then z j else z' j
  have out (j i) (h : ¬ (7168 ≤ i ∧ i ≤ 8048)) : Z j i = 0 := by
    simp only [Z]
    split_ifs with hj
    exacts [(hz j hj).2.1 i h, e2 j (not_lt.1 hj) i (by omega)]
  have lowZ (j) : low (Z j) = z' j := by
    simp only [Z]
    split_ifs with hj
    · exact (e1 j hj).symm
    · funext i
      rw [low]
      split_ifs
      exacts [rfl, (e2 j (not_lt.1 hj) i (by omega)).symm]
  have p : 0 < 2 ^ y.lo := by positivity
  let a : Tab K := fun c k => if c ∈ listed y #x.signers ∧ k < 2 ^ (y.lo + 7) then
    Fields.word (Z (k % 2 ^ y.lo + 2 ^ y.lo * (c / 8)) (7168 + 128 * (c % 8) + k / 2 ^ y.lo)).toNat else 0
  have e : slot y a = Z := funext₂ fun j i => by
    rw [slot]
    split_ifs with hi
    swap
    · exact (out j i (by omega)).symm
    have lt := Nat.mod_lt j p
    have k : j % 2 ^ y.lo + 2 ^ y.lo * (i % 128) < 2 ^ (y.lo + 7) :=
      calc _ < 2 ^ y.lo * (i % 128 + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ y.lo * 2 ^ 7 := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_add _ _ _).symm
    generalize hq : j / 2 ^ y.lo = q
    by_cases c : (i - 7168) / 128 + 8 * q ∈ listed y #x.signers
    · simp only [a, if_pos (And.intro c k), Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ p,
        Nat.div_eq_of_lt lt, zero_add, show ((i - 7168) / 128 + 8 * q) / 8 = q by omega,
        show 7168 + 128 * ((i - 7168) / 128 % 8) + i % 128 = i by omega]
      rw [← hq, Nat.mod_add_div]
      exact BoolProof.ofNat_wordNat _
    · simp only [a, if_neg fun h : _ ∧ _ => c h.1]
      rw [Flat3.word_zero]
      simp only [listed, mem_filter, mem_range, not_and_or, not_lt] at c
      rcases c with c | c
      · have := Nat.lt_mul_div_succ (#x.signers + y.spare + 2 ^ y.lo - 1) p
        have := Nat.mul_le_mul_left (2 ^ y.lo) (show y.cols #x.signers ≤ q by omega)
        have := Nat.mod_add_div j (2 ^ y.lo)
        rw [Flat3.Sys.cols, Nat.mul_succ, hq] at *
        simp only [Z, if_neg (show ¬ j < #x.signers by omega), e3 j (by omega)]
        rfl
      · exact (out j i (by omega)).symm
  have s1 := card_pos.2 hx.2.1
  have wit : H.Witness (slot y a) := by
    rw [e]
    refine ⟨fun j hj => by simp only [Z, if_pos (show j < #x.signers from hj)]; exact (hz j hj).2.2.2 y ct, ?_⟩
    rw [funext lowZ]
    have := e4 (y.n, y.r, [])
    rw [Flat.Shown.data, show Flat.Shown.rounded ⟨x, ct⟩ = _ from b2] at this
    exact this
  have on : On (group y) (listed y H.s) a := fun c k h => if_neg fun g => h.elim (· g.1) fun n => n.not_gt g.2
  have ne : a ≠ 0 := fun h0 => (hz 0 s1).1 (by
    rw [show z 0 = Z 0 from (if_pos s1).symm, ← e, h0]
    funext i
    rw [slot]
    split_ifs
    exacts [Flat3.word_zero, rfl])
  let f (r t : ℕ) : K := enc (group y).logMsg (a (t % 7 + 8 * (t / 7))) (cm r)
  have com : Commits cm (group y) (listed y H.s) a fun r c => f r (stored c) := fun r _ c hc => by
    have := (mem_filter.1 hc).2
    simp only [f, stored, show (c % 8 + 7 * (c / 8)) % 7 + 8 * ((c % 8 + 7 * (c / 8)) / 7) = c by omega]
  exact ⟨a, f, fun j hj => by rw [e]; exact if_pos hj, wit, on, com, (live _ hm).2 H a f _ ⟨data_ok (x := x') hx hy _ _ _ _, rfl, slots_eq hm _ _ _ _ _, on, ne, wit,
    fun j hj => by rw [e]; simp only [Z, if_neg (show ¬ j < #x.signers from hj.not_gt)]; exact e2 j hj⟩ com fun _ _ => rfl⟩

end Aggregate.Half
