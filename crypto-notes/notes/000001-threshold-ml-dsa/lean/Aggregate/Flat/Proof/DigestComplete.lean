import Aggregate.Flat.Proof.Digest.Round
import Aggregate.Flat.Proof.Fill.Join
import Aggregate.Flat.Statement.DigestComplete
import Aggregate.Flat.Witness.DigestLive
import Aggregate.Flat3.Proof.Frame
import Aggregate.Flat3.Witness.Opening
import Aggregate.Flat3.Witness.Rounds
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Zerocheck Aggregate.Flat.Proof Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof

/-! # Valid signatures and their digest give a proof that can pass: the proofs -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Circuit.Rounds.Prot Aggregate.Reader Aggregate.Flat.Live Digest.Family Aggregate.Flat.DigestRing
open Aggregate.Iop.Fields (K E2 E4)
open Aggregate.Circuit.Compact (W)

/-- A slot that holds the digits below 128 of `D` alone. -/
theorem spare_of (D : ℕ → ℕ → ℕ) (hD : ∀ u g, D u g ≤ 127) :
    ∃ e : ℕ → W, Spare e ∧ ∀ u < 256, ∀ g < 14, digit7 (Decode.blk e) (16 * u + g) = D u g := by
  let pl (π u : ℕ) : Bool := (D u (π / 7)).testBit (π % 7)
  refine ⟨fun i => if 7168 ≤ i ∧ i < 7568 then
    Full.ofBits fun s => pl (4 * ((i - 7168) / 16) + s % 4) (16 * ((i - 7168) % 16) + s / 4) else 0,
    fun i hi => if_neg hi, fun u hu g hg => ?_⟩
  rw [digit7, show (16 * u + g) % 16 = g by omega, show (16 * u + g) / 16 = u by omega,
    sum_congr rfl fun e he => by
      rw [if_pos (by have := mem_range.1 he; omega), planeAt, if_pos (by have := mem_range.1 he; omega)]]
  refine (Full.bits_eq (N := D u g) (o := 0) (n := 7) fun e he => ?_).trans (by have := hD u g; omega)
  rw [Decode.plane_eq _ rfl rfl, if_pos (by omega), Full.ofBits_bit, decide_eq_true (by omega), Bool.true_and]
  simp only [pl]
  congr 2
  · congr 1 <;> omega
  · omega

theorem conv_eq {S : Digested} {z : ℕ → ℕ → W} {M : ℕ → KeyMatrix flatRing}
    (hM : ∀ h, ∀ j < S.s, ∀ t : Fin 4096, S.mat h j t = M j (Flat.half h) 0 t) (h : Fin 2) (u : Fin 4096) :
    conv S z h u = (∑ j ∈ range S.s, M j * red flatRing (digitsOf (Decode.blk (z j)))) (Flat.half h) 0 u := by
  rw [Matrix.sum_apply, Digest.Poly.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_one, mul_comm, Digest.Poly.mul_apply, sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [hM h j (mem_range.1 hj), Digest.Poly.sign]
  show _ = _ * (((digit7 (Decode.blk (z j)) (u - t : Fin 4096).val : ℤ) : ZMod p) * _)
  rw [Digest.Poly.sub_val]
  by_cases c : t ≤ u
  · rw [if_pos c, if_pos c, if_pos (show t.val ≤ u.val from c), one_mul, mul_comm]
  · rw [if_neg c, if_neg c, if_neg (show ¬ t.val ≤ u.val from c), add_comm 4096]
    push_cast
    ring

/-- Slots for the parts that rounding drops. -/
theorem dropped_slots (τ : Fin 2 → ℕ → ℕ) (hτ : ∀ h v, τ h v < 2 ^ ![19, 33] h) : ∃ e : ℕ → ℕ → W, (∀ a, Spare (e a)) ∧
    ∀ h, ∀ v < 4096, ∑ f ∈ range 128, (if (dropped f).1 = h ∧ f % 16 = v % 16 then
      (dropped f).2 * digit7 (Decode.blk (e (f / 14))) (16 * (v / 16) + f % 14) else 0 : ℤ) = τ h v := by
  choose d h1 h2 using fun h v => Proof.rounding.2 h _ (hτ h v)
  choose e h3 h4 using fun a => spare_of
    (fun u g => d (dropped (14 * a + g)).1 (16 * u + (14 * a + g) % 16) ((14 * a + g) / 16)) fun _ _ => h1 _ _ _
  refine ⟨e, h3, fun h v hv => ?_⟩
  rw [← h2 h v, sum_filter, Nat.cast_sum]
  refine (sum_of_injOn (fun k => 16 * k + v % 16) (fun a _ b _ e => by simp only at e; omega)
    (fun k hk => by simp only [coe_range, Set.mem_Iio] at hk ⊢; omega) (fun f hf hn => if_neg fun c => hn
      ⟨f / 16, by have := mem_range.1 hf; simp only [coe_range, Set.mem_Iio]; omega, by simp only; omega⟩)
    fun k hk => ?_).symm
  have := mem_range.1 hk
  have e1 : dropped (16 * k + v % 16) = dropped (16 * k) := by
    rw [dropped, dropped, show (16 * k + v % 16) / 16 = 16 * k / 16 by omega]
  rw [h4 _ _ (by omega) _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod, e1, show (16 * k + v % 16) % 16 = v % 16 by omega,
    Nat.div_add_mod, show (16 * k + v % 16) / 16 = k by omega]
  by_cases c : (dropped (16 * k)).1 = h
  · rw [if_pos c, if_pos ⟨c, rfl⟩, c]; push_cast; rfl
  · rw [if_neg c, if_neg fun a => c a.1]; rfl

/-- Slots of signers have a digest, and slots for what its rounding drops. -/
theorem digest_slots (T : Table) (x : Claim) (z : ℕ → ℕ → W) : let d (i : ℕ) := digitsOf (Decode.blk (z (x.rank i)))
    (∃ ct, Shown.Sums ⟨x, ct⟩ T d) ∧ ∀ ct, Shown.Sums ⟨x, ct⟩ T d → ∃ z' : ℕ → ℕ → W, (∀ j < #x.signers, z' j = z j) ∧
      (∀ j, #x.signers ≤ j → Spare (z' j)) ∧ (∀ j, Shown.slots ⟨x, ct⟩ ≤ j → z' j = 0) ∧
      ∀ y, (Shown.data T ⟨x, ct⟩ y).Opens z' := by
  refine ⟨?_, fun ct ⟨_, hc⟩ => ?_⟩
  · obtain ⟨ct, h1, h2⟩ := Proof.rounding.1 (Shown.rounded ⟨x, []⟩) fun h v =>
      (∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (digitsOf (Decode.blk (z (x.rank i))))) (Flat.half h) 0 (.ofNat _ v)
    refine ⟨ct, h1, fun h v => ?_⟩
    obtain ⟨τ, a, b⟩ := h2 h v v.2
    rw [Fin.ofNat_val_eq_self] at b
    exact ⟨τ, a, by fin_cases h <;> exact b⟩
  set x' : Shown := ⟨x, ct⟩
  choose τ t1 t2 using hc
  obtain ⟨e, e1, e2⟩ := dropped_slots (fun h v => τ h (.ofNat _ v)) fun h v =>
    (t1 h _).trans_le (by split_ifs; exacts [le_rfl, Nat.one_le_two_pow])
  let z' (j : ℕ) : ℕ → W := if j < #x.signers then z j else if j < x'.slots then e (j - #x.signers) else 0
  have le : #x.signers ≤ x'.slots := Nat.le_add_right _ _
  refine ⟨z', fun j hj => if_pos hj, fun j hj => ?_,
    fun j hj => by simp only [z', if_neg (le.trans hj).not_gt, if_neg hj.not_gt], fun y h v hv => ?_⟩
  · simp only [z', if_neg (show ¬ j < #x.signers from hj.not_gt)]
    split_ifs
    exacts [e1 _, fun _ _ => rfl]
  have c := conv_eq (S := x'.data T y) (z := z') (M := fun j => T (addr (x.key (x.index j))))
    (fun h j hj t => (if_pos hj).trans (congrArg _ (Fin.ofNat_val_eq_self t))) h ⟨v, hv⟩
  have s : ∑ j ∈ range #x.signers, T (addr (x.key (x.index j))) * red flatRing (digitsOf (Decode.blk (z' j))) =
      ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (digitsOf (Decode.blk (z (x.rank i)))) :=
    (sum_nbij x.rank (fun i hi => mem_range.2 (index_rank hi).1)
      (fun i hi i' hi' e => by rw [← (index_rank hi).2, e, (index_rank hi').2])
      (fun j hj => ⟨x.index j, (index_nth (mem_range.1 hj)).2, rank_index (mem_range.1 hj)⟩)
      fun i hi => by rw [(index_rank hi).2]; simp only [z', if_pos (index_rank hi).1]).symm
  have er : err (x'.data T y) z' h v = τ h ⟨v, hv⟩ := by
    cases hr : x'.rounded
    · have := t1 h ⟨v, hv⟩
      rw [hr, if_neg (by simp), Nat.lt_one_iff] at this
      rw [this]
      exact sum_eq_zero fun f _ => if_neg fun a => by
        have : x'.rounded = true := a.1
        rw [hr] at this; cases this
    · have := e2 h v hv
      rw [show (Fin.ofNat 4096 v) = ⟨v, hv⟩ from Fin.ext (Nat.mod_eq_of_lt hv)] at this
      rw [← this]
      refine sum_congr rfl fun f hf => if_ctx_congr (and_iff_right hr) (fun _ => ?_) fun _ => rfl
      have := mem_range.1 hf
      have sl : x'.slots = #x.signers + 10 := by rw [Shown.slots, hr]; rfl
      show _ * digit7 (Decode.blk (z' (#x.signers + f / 14))) _ = _
      simp only [z', if_neg (show ¬ #x.signers + f / 14 < #x.signers by omega),
        if_pos (show #x.signers + f / 14 < x'.slots by omega), Nat.add_sub_cancel_left]
  show (x'.data T y).shown h v + (err (x'.data T y) z' h v : ℤ) = conv (x'.data T y) z' h v
  rw [er]
  refine Eq.trans ?_ ((t2 h ⟨v, hv⟩).trans ((congrFun (congrFun (congrFun s _) _) _).symm.trans c.symm))
  fin_cases h <;> exact congrArg₂ (· + ·) rfl (Int.cast_natCast _)

/-- The slots of an honest prover. -/
theorem filling : Filling fun T x z₀ => x.Sized ∧ ∃ z : ℕ → ℕ → W, (∀ j < #x.signers, z j = z₀ j) ∧
    (∀ j < #x.signers, circuit.check (z j) ∧ ∀ y, (x.toClaim.data y).Mu j (z j) ∧ (x.toClaim.data y).Ring j (z j)) ∧
    (∀ j i, 8184 ≤ i → z j i = 0) ∧ (∀ j, #x.signers ≤ j → Spare (z j)) ∧ (∀ j, x.slots ≤ j → z j = 0) ∧
    ∀ y, (x.data T y).Opens z := by
  refine ⟨fun x sig hx hs => ?_, fun T x sig z hx hs hz => ?_⟩
  · have one : ∀ j, ∃ z, j < #x.signers → (circuit.check z ∧ ∀ y, (x.data y).Mu j z ∧ (x.data y).Ring j z) ∧
        (∀ i, 8184 ≤ i → z i = 0) ∧ unpack (x.key (x.index j)) (x.message (x.index j)) (digitsOf (Decode.blk z)) =
          sig (x.index j) := fun j => by
      by_cases hj : j < #x.signers
      · obtain ⟨b, hb, hv⟩ := hs _ (index_nth hj).2
        obtain ⟨z, a, b, c, d, e⟩ := fills (0, 0, []) _ (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0)
          j _ _ b hj hb hv fun _ => rfl
        exact ⟨z, fun _ => ⟨⟨a, fun _ => ⟨b, c⟩⟩, d, by rw [unpack, regroup_digits]; exact e⟩⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose z hz using one
    exact ⟨z, fun j hj => ⟨(hz j hj).1.1, (hz j hj).1.2, (hz j hj).2⟩⟩
  obtain ⟨d1, d2⟩ := digest_slots T x z
  refine ⟨d1, fun ct hc => ⟨hx, ?_⟩⟩
  obtain ⟨z', a, b, c, d⟩ := d2 ct hc
  refine ⟨z', a, fun j hj => a j hj ▸ ⟨(hz j hj).1, (hz j hj).2.1⟩, fun j i hi => ?_, b, c, d⟩
  rcases lt_or_ge j #x.signers with hj | hj
  exacts [a j hj ▸ (hz j hj).2.2.1 i hi, b j hj i (by omega)]

theorem Filling.mono {P Q} (h : Filling P) (hq : ∀ T x z, P T x z → Q T x z) : Filling Q :=
  ⟨h.1, fun T x sig z hx hs hz => let ⟨a, b⟩ := h.2 T x sig z hx hs hz; ⟨a, fun ct e => hq _ _ _ (b ct e)⟩⟩
theorem Honestly.mono {P Q : Table → Shown → Prop} (h : Honestly P) (hq : ∀ T x, P T x → Q T x) : Honestly Q :=
  Filling.mono h fun T x _ => hq T x
theorem slots : Honestly fun T x => x.Sized ∧ ∃ z : ℕ → ℕ → W,
    (∀ j < #x.signers, circuit.check (z j) ∧ ∀ y, (x.toClaim.data y).Mu j (z j) ∧ (x.toClaim.data y).Ring j (z j)) ∧
    (∀ j i, 8184 ≤ i → z j i = 0) ∧ (∀ j, #x.signers ≤ j → Spare (z j)) ∧ (∀ j, x.slots ≤ j → z j = 0) ∧
    ∀ y, (x.data T y).Opens z := filling.mono fun _ _ _ ⟨hx, z, _, h⟩ => ⟨hx, z, h⟩

theorem lookup_digest (T : Table) (x : Shown) : ∃ y ∈ (withDigest T).systems.lookup x.byte.val, y.2.2.head?.isSome := by
  rw [(digest_twin T 0).1]
  unfold Shown.byte Shown.slots Shown.rounded
  by_cases h : #x.signers + 10 ≤ 1024
  · simp only [h, decide_true, if_true]
    cases x.small <;> split_ifs <;> decide +kernel
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [if_neg (by omega), if_neg (by omega)]
    cases x.small <;> decide +kernel

theorem Proof.digestComplete : DigestComplete := filling.mono fun T x _ ⟨hx, z, h0, h1, h2, h3, h4, h5⟩ => by
  obtain ⟨y, hy, hl0⟩ := lookup_digest T x
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl0
  refine ⟨y, hy, l, hl, ?_⟩
  have hm := mem_of_lookup (l := (withDigest T).systems) hy
  obtain ⟨⟨n6, k6⟩, gq⟩ := (by decide +kernel : ∀ x ∈ (withDigest 0).systems,
    (6 ≤ x.2.1 ∧ (x.2.2.2.head?.map Lv.k = some 6)) ∧ ∀ l ∈ x.2.2.2, (1 / 2 ^ 25 : ℚ) < Iop.pass l.gq) _ ((digest_twin T 0).1 ▸ hm)
  replace n6 : 6 ≤ y.1 := n6
  have k6 : l.k = 6 := by simpa [Option.mem_def.1 hl] using k6
  have ok := (digest_ok (T := T) hx hy).1
  have e : slotOf y.1 (Live.tableOf y.1 z) = z := funext₂ fun j i => by
    rw [slot_tableOf n6]
    split_ifs
    exacts [rfl, (h2 j i (by omega)).symm]
  have holds : (x.data T y).Holds (Live.tableOf y.1 z) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · show circuit.check (slotOf y.1 _ j) ∧ (x.toClaim.data y).Mu j (slotOf y.1 _ j) ∧ (x.toClaim.data y).Ring j (slotOf y.1 _ j)
      rw [e]; exact ⟨(h1 j hj).1, (h1 j hj).2 y⟩
    · show (x.data T y).Opens (slotOf y.1 _)
      rw [e]; exact h5 y
  have zero : ∀ i, x.slots ≤ 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) → Live.tableOf y.1 z i = 0 := fun i hi => by
    rw [Live.tableOf, h4 _ (by omega)]
    simp [Fields.word]
  have p : 0 < 2 ^ (y.1 - 6) := by positivity
  have n7 : y.1 + 13 - l.k = y.1 + 7 := by omega
  have honest : Honest Fields.cm (y.1 + 13) l (Live.tableOf y.1 z) fun r t =>
      enc (y.1 + 7) (fun j => Live.tableOf y.1 z (t * 2 ^ (y.1 + 7) + j)) (Fields.cm r) := by
    refine ⟨fun i hi => zero i (le_trans ok.2.2 ?_), fun _ _ _ _ => by rw [n7]⟩
    calc (2 : ℕ) ^ y.1 = 2 ^ (y.1 - 6) * 2 ^ 6 := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [← pow_add, add_comm, add_assoc]))
  refine ⟨_, _, fun j hj => by rw [e]; exact h0 j hj, holds, honest, fun r t ht => sum_eq_zero fun j hj => ?_, ?_⟩
  · beta_reduce
    rw [zero _ ?_, zero_mul]
    rw [mul_comm t, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
    have := Nat.lt_mul_div_succ (x.slots + 2 ^ (y.1 - 6) - 1) p
    have := Nat.mul_le_mul_left (2 ^ (y.1 - 6)) ht
    rw [Nat.mul_succ] at *
    omega
  · obtain ⟨rest, hr⟩ : ∃ rest, y.2.2 = l :: rest := List.head?_eq_some_iff.1 hl
    refine opening_complete K E2 5 (1 / 2 ^ 142) _ Fields.cm (kind y) l rest _ _ _ hr
      (by rw [fintypeCard_E2]; exact ((digest_numbers T).2 _ hm).2.2.2) honest (by norm_num)
      (by rw [fintypeCard_E2, Levels.pow4]; norm_num [Iop.pass, eighths, Nat.choose]) gq fun h => ?_
    exact digestFrontLive.1 (x.data T y) _ ok ⟨holds,
      fun j hj => by show Spare (slotOf y.1 _ j); rw [e]; exact h3 j hj,
      fun j _ i _ => by show slotOf y.1 _ j _ = 0; rw [e]; exact h2 j _ (by omega)⟩
      (h.mono (ENNReal.ofReal_le_ofReal (by norm_num)) fun _ a => a)

/-- The zero slot misses the round constants. -/
theorem zero_fails {c : Circ.CCirc} {u} (hu : u ∈ c.units) (rc : u.rc = RC) : ¬ c.check 0 := fun h => by
  have := congrFun (congrFun (congrFun (h.1 _ hu 1 (by rw [rc]; decide)) 0) 0) 1
  simp only [rc] at this
  revert this
  simp [Circ.state, Circ.Call.prev, rnd, Zerocheck.iota, chiStep,
    Zerocheck.lin, piStep, Zerocheck.rho, theta, colPar, rcBit]
  exact (by decide +kernel : (RC[1]'(by decide))[1] = true)
theorem not_check_zero : ¬ circuit.check 0 := by
  obtain ⟨len, each⟩ := Full.units_ranked
  have lt : 0 < circuit.units.length := by omega
  exact zero_fails (List.getElem_mem lt) (each 0 _ (List.getElem?_eq_getElem lt)).2.1

end Aggregate.Flat

namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Iop.Fields (K E4)

theorem word_zero : BitVec.ofNat 64 (wordNat β (0 : K)) = 0 := by
  have := ofNat_wordNat 0
  rwa [show Fields.word (0 : BitVec 64).toNat = 0 by simp [Fields.word]] at this

theorem tree_rest (y : Sys) (S : Digested) (ws) : (Iop.after (first nine five S) (rest y S)).tree ws =
    ((first nine five S).bind (second S.toPub y.lo)).bind fun c => (opening y S.s c).tree ws := by
  rw [Local.tree_after, bind_assoc']
  exact congrArg _ (funext fun c => Local.tree_after _ _ _)

attribute [local irreducible] first second opening in
theorem joined {b y} (hm : (b, y) ∈ systems) {S : Digested} {a : Tab K} (hs : S.s + y.spare ≤ 2 ^ y.n)
    (on : On y.group (range (y.cols S.s)) a) (ne : a ≠ 0)
    (live : ¬ Doomed lucky (fun c => c.Holds β y.group a) ((first nine five S).bind (second S.toPub y.lo))) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True) ((Iop.after (first nine five S) (rest y S)).tree
      fun _ r t => algebraMap K E4 (enc y.group.logMsg (a t) (cm r))) := by
  have le : ENNReal.ofReal (1 / 2 ^ 23 : ℚ) ≤ lucky := ENNReal.ofReal_le_ofReal (by norm_num)
  rw [tree_rest]
  refine Complete.nd_bind (R := fun c => c.Holds β y.group a) (fun c hc => ?_) fun h => live (h.mono le fun _ a => a)
  exact openLive (b, y) hm S.s hs a (fun r t => enc y.group.logMsg (a t) (cm r)) c _ on ne (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) hc

theorem lookup_three (x : Flat.Shown) : (systems.lookup (byte x).val).isSome := by
  unfold byte
  split_ifs <;> decide +kernel

theorem Proof.complete : Complete := filling.mono fun T x _ ⟨hx, z, h0, h1, h2, h3, h4, h5⟩ => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (lookup_three x)
  refine ⟨y, hy, ?_⟩
  intro S
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts hx hy
  obtain ⟨c1, c2, c3⟩ := (by decide +kernel : ∀ x ∈ systems,
    (x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ x.2.lo ≤ x.2.n ∧ x.2.spare = if x.2.spare ≠ 0 then 10 else 0) _ hm
  have sl : S.slots = #x.signers + y.spare := by
    show _ + (if decide (y.spare ≠ 0) = true then 10 else 0) = _
    simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  have sl' : x.slots = #x.signers + y.spare := by
    rw [Shown.slots, b2]; simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  have p : 0 < 2 ^ y.lo := by positivity
  let a : Tab K := fun c k => if c < y.cols #x.signers ∧ k < 2 ^ (y.lo + 13) then
    Fields.word (z (k % 2 ^ y.lo + 2 ^ y.lo * c) (k / 2 ^ y.lo)).toNat else 0
  have e : y.slot a = z := funext₂ fun j i => by
    rw [Sys.slot]
    split_ifs with hi
    swap
    · exact (h2 j i (by omega)).symm
    have lt := Nat.mod_lt j p
    have k : j % 2 ^ y.lo + 2 ^ y.lo * i < 2 ^ (y.lo + 13) :=
      calc _ < 2 ^ y.lo * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ y.lo * 2 ^ 13 := Nat.mul_le_mul_left _ hi
        _ = _ := (pow_add _ _ _).symm
    by_cases c : j / 2 ^ y.lo < y.cols #x.signers
    · simp only [a, if_pos (And.intro c k), Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_add_div,
        Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt lt, zero_add]
      exact ofNat_wordNat _
    · have := Nat.lt_mul_div_succ (#x.signers + y.spare + 2 ^ y.lo - 1) p
      have := Nat.mul_le_mul_left (2 ^ y.lo) (not_lt.1 c)
      have := Nat.mod_add_div j (2 ^ y.lo)
      simp only [a, if_neg fun h : _ ∧ _ => c h.1]
      rw [Sys.cols, Nat.mul_succ] at *
      rw [h4 j (by omega)]
      exact word_zero
  have wit : Witness S (y.slot a) := by
    rw [e]
    have eS : S = x.data T (y.n, y.r, []) := by rw [Shown.data, b2]; rfl
    rw [eS]
    exact ⟨fun j hj => ⟨(h1 j hj).1, (h1 j hj).2 _⟩, h5 _⟩
  have on : On y.group (range (y.cols S.s)) a := fun c k h => if_neg fun g =>
    h.elim (fun n => n (mem_range.2 g.1)) fun n => n.not_gt g.2
  have ne : a ≠ 0 := fun a0 => not_check_zero (by
    have := (h1 0 (card_pos.2 hx.2.1)).1
    rwa [← e, a0, show y.slot 0 0 = 0 from funext fun i => by
      rw [Sys.slot]
      split_ifs
      exacts [word_zero, rfl]] at this)
  refine ⟨a, fun r c => enc y.group.logMsg (a c) (cm r), fun j hj => by rw [e]; exact h0 j hj, wit, on,
    fun _ _ _ _ => rfl, ?_⟩
  have ok : Fits S y := ⟨⟨c1, card_pos.2 hx.2.1, sl.trans_le b1⟩, rfl, c2, sl⟩
  have live := frontLive S y a ok wit (fun j _ i _ => by rw [e]; exact h2 j _ (by omega)) fun j hj => by rw [e]; exact h3 j hj
  exact joined hm b1 on ne live

end Aggregate.Flat3
