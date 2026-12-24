import Aggregate.Half.Proof.Complete
import Aggregate.Registered.Proof.Bounds
import Aggregate.Registered.Proof.CompleteJoin
open Aggregate.Built.Proof Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

/-! # Completeness of the rounds for the registered form -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Iop.Fields (K)
open Aggregate.Circuit.Compact (W)

/-- A slot that holds given digits alone. -/
theorem spare_cut (c : Cut) (h0 : 0 < c.bd) (h : c.bd * c.fr ≤ 100) (D : ℕ → ℕ → ℕ) (hD : ∀ u g, D u g < 2 ^ c.bd) :
    ∃ e : ℕ → Circuit.Compact.W, Spare e ∧ ∀ u < 256, ∀ g < c.fr, c.digit (Decode.blk e) g u = D u g := by
  let pl (π u : ℕ) : Bool := (D u (π / c.bd)).testBit (π % c.bd)
  refine ⟨fun i => if 7168 ≤ i ∧ i < 7568 then
    Full.ofBits fun s => pl (4 * ((i - 7168) / 16) + s % 4) (16 * ((i - 7168) % 16) + s / 4) else 0,
    fun i hi => if_neg hi, fun u hu g hg => ?_⟩
  have lt : c.bd * g + c.bd ≤ 100 := le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg) h
  rw [Cut.digit, sum_congr rfl fun e he => by
    rw [if_pos (by have := mem_range.1 he; omega), planeAt, if_pos (by have := mem_range.1 he; omega)]]
  refine (Full.bits_eq (N := D u g) (o := 0) (n := c.bd) fun e he => ?_).trans
    (by rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hD u g)])
  generalize hπ : c.bd * g + e = π
  rw [Decode.plane_eq _ rfl rfl, if_pos (by omega), Full.ofBits_bit, decide_eq_true (by omega), Bool.true_and,
    show 4 * ((7168 + (16 * (π / 4) + u / 16) - 7168) / 16) + (4 * (u % 16) + π % 4) % 4 = π by omega,
    show 16 * ((7168 + (16 * (π / 4) + u / 16) - 7168) % 16) + (4 * (u % 16) + π % 4) / 4 = u by omega, ← hπ]
  simp only [pl, Nat.mul_add_div h0, Nat.div_eq_of_lt he, Nat.mul_add_mod, Nat.mod_eq_of_lt he, add_zero, zero_add]

/-- Slots for the parts that rounding drops. -/
theorem dropped_cut {n : ℕ} (hn : n ∈ [6, 8, 10, 12, 14]) (τ : ℕ → Fin 2 → ℕ → ℕ) (hτ : ∀ i h v, τ i h v < 2 ^ dropped n true h) :
    let c := cutOf n
    ∃ e : ℕ → ℕ → Circuit.Compact.W, (∀ a, Spare (e a)) ∧ ∀ i < 2 ^ c.lc, ∀ h, ∀ v < 4096, ∑ f ∈ range c.errors,
      (if c.cipher f = i ∧ (c.dropped f).1 = h ∧ f % 16 = v % 16 then
        (c.dropped f).2 * c.digit (Decode.blk (e (f / c.fr))) (f % c.fr) (v / 16) else 0 : ℤ) = τ i h v := by
  obtain ⟨n', hn', e1, e2⟩ : ∃ n' ∈ [10, 12, 14], cutOf n = cutOf n' ∧ dropped n true = dropped n' true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    exacts [⟨10, by simp, rfl, rfl⟩, ⟨10, by simp, rfl, rfl⟩, ⟨10, by simp, rfl, rfl⟩, ⟨12, by simp, rfl, rfl⟩, ⟨14, by simp, rfl, rfl⟩]
  rw [e2] at hτ
  rw [e1]
  intro c
  obtain ⟨b0, b1, b2, b3⟩ : 0 < c.bd ∧ c.bd * c.fr ≤ 100 ∧ 0 < c.fr ∧ 0 < c.weights.length :=
    (by decide : ∀ n ∈ [10, 12, 14], let c := cutOf n; 0 < c.bd ∧ c.bd * c.fr ≤ 100 ∧ 0 < c.fr ∧ 0 < c.weights.length) n' hn'
  choose d h1 h2 using fun i h v => Proof.covers n' hn' h _ (hτ i h v)
  choose e h3 h4 using fun a => spare_cut c b0 b1 (fun u g => d (c.cipher (c.fr * a + g)) (c.dropped (c.fr * a + g)).1
    (16 * u + (c.fr * a + g) % 16) ((c.fr * a + g) / 16 % c.weights.length)) fun _ _ => h1 _ _ _ _
  refine ⟨e, h3, fun i hi h v hv => ?_⟩
  rw [← h2 i h v, Nat.cast_sum]
  have pos (k : Fin c.weights.length) : let f := 16 * (c.weights.length * i + k) + v % 16
      f / 16 / c.weights.length = i ∧ f / 16 % c.weights.length = k ∧ f % 16 = v % 16 := by
    intro f
    rw [show f / 16 = c.weights.length * i + k by omega, Nat.mul_add_div b3, Nat.div_eq_of_lt k.2, Nat.mul_add_mod,
      Nat.mod_eq_of_lt k.2]
    omega
  refine (sum_of_injOn (fun k : Fin c.weights.length => 16 * (c.weights.length * i + k) + v % 16)
    (fun a _ b _ e => Fin.ext (by simp only at e; omega)) (fun k _ => ?_) (fun f _ hn => if_neg fun a => hn
      ⟨⟨f / 16 % c.weights.length, Nat.mod_lt _ b3⟩, mem_coe.2 (mem_univ _), ?_⟩) fun k _ => ?_).symm
  · have := Nat.mul_le_mul_left c.weights.length (Nat.succ_le_of_lt hi)
    have := k.2
    rw [mem_coe, mem_range, Cut.errors, mul_assoc, mul_comm (2 ^ c.lc)]
    rw [Nat.mul_succ] at *
    simp only
    omega
  · have := Nat.div_add_mod (f / 16) c.weights.length
    have a1 : f / 16 / c.weights.length = i := a.1
    rw [a1] at this
    simp only
    omega
  · obtain ⟨p1, p2, p3⟩ := pos k
    generalize 16 * (c.weights.length * i + k) + v % 16 = f at p1 p2 p3
    have e0 : c.dropped f = c.weights[k] := by rw [Cut.dropped, p2, List.getD_eq_getElem _ _ k.2]; rfl
    rw [h4 _ _ (by omega) _ (Nat.mod_lt _ b2), Nat.div_add_mod, p2, p3, Nat.div_add_mod, e0, show c.cipher f = i from p1]
    by_cases a : c.weights[k].1 = h
    · rw [if_pos a, if_pos ⟨rfl, a, rfl⟩, a]; push_cast; rfl
    · rw [if_neg a, if_neg fun b => a b.2.1]; rfl

/-- Any sums have a digest. -/
theorem has_digest {n : ℕ} (r : Bool) (Y : ℕ → Fin 2 → ℕ → ZMod p) : ∃ ct : List Word, ct.length = digestWords n r ∧
    ∀ i < 2 ^ (cutOf n).lc, ∀ h, ∀ v < 4096, ∃ τ : ℕ, τ < 2 ^ dropped n r h ∧ shownOf n r ct i h v + τ = Y i h v := by
  haveI : NeZero p := ⟨by norm_num⟩
  have le (h : Fin 2) : dropped n r h ≤ 41 := by unfold dropped; split_ifs <;> fin_cases h <;> simp
  have lt (y : ZMod p) (h) : y.val / 2 ^ dropped n r h < 2 ^ (41 - dropped n r h) := Nat.div_lt_of_lt_mul (by
    rw [← pow_add, Nat.add_sub_cancel' (le h)]; exact (ZMod.val_lt y).trans (by norm_num))
  obtain ⟨ct, l, e⟩ := packs (41 - dropped n r 0) (41 - dropped n r 1) (digestWords n r) (4096 * 2 ^ (cutOf n).lc) (by
      have := le 0; have := le 1
      rw [digestWords, show 82 - dropped n r 0 - dropped n r 1 = 41 - dropped n r 0 + (41 - dropped n r 1) by omega]; ring)
    (fun h x => (Y (x / 4096) h (x % 4096)).val / 2 ^ dropped n r h) (fun _ => lt _ _) fun _ => lt _ _
  refine ⟨ct, l, fun i hi h v hv => ⟨(Y i h v).val % 2 ^ dropped n r h, Nat.mod_lt _ (by positivity), ?_⟩⟩
  have := e h (v + 4096 * i) (by omega)
  simp only [show (v + 4096 * i) / 4096 = i by omega, show (v + 4096 * i) % 4096 = v by omega] at this
  have k : shownOf n r ct i h v = (((Y i h v).val / 2 ^ dropped n r h * 2 ^ dropped n r h : ℕ) : ZMod p) := by
    rw [← this, shownOf, Nat.sub_sub_self (le h)]; fin_cases h <;> rfl
  rw [k, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]

theorem not_check_zero (m) : ¬ (slotCirc m).check 0 :=
  zero_fails (u := u1 m) (by simp [slotCirc]) rfl

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} [Fact (c.hw ≤ 8)]

/-- Filled slots and their digest give a table that is a witness, with spare slots after the signers'. -/
theorem tabled (hc : Good c)
    (hb : ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool, (c.systems.lookup ((c.byte + n + if r then 0 else 32) % 256)).isSome)
    {T} {x : Claim} {z ct} (hx : x.Sized) {sig} (hz : x.Filled T sig z) (hs : Claim.Sums { x with ct := ct } T z) :
    ∃ y ∈ c.systems.lookup (byte c x).val, let P := pubOf y #x.signers x.index ct
      y.1 ∈ c.classes ∧ y.1.n = x.n ∧ Fits y.1 P ∧ ∃ a : Tab K, (∀ j < #x.signers, y.1.slot a j = z j) ∧
        Witness c P (x.listed T) (MessageClaim.sw x.message) (y.1.slot a) ∧ (∀ j, P.s ≤ j → Spare (y.1.slot a j)) ∧
        On y.1.t₁.group (range (y.1.cols P.slots)) a ∧ a ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, c.systems.lookup (byte c x).val = some y :=
    Option.isSome_iff_exists.1 (hb _ (indices hx).2.1 x.rounded)
  refine ⟨y, hy, ?_⟩
  intro P
  have hx' : Claim.Sized { x with ct := ct } := ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hs.1, hx.2.2.2.2.2⟩
  obtain ⟨n1, n2, fit⟩ := fits hc hx' hy
  replace n1 : y.1.n = x.n := n1
  replace n2 : y.2 = x.rounded := n2
  have m := class_of (mem_of_lookup hy)
  obtain ⟨-, y1, y2, -⟩ := hc.ok.2 _ m
  choose! τ t1 t2 using hs.2
  obtain ⟨e, e1, e2⟩ := dropped_cut (indices hx).2.1 (fun i h v => if i < 2 ^ (cutOf x.n).lc ∧ v < 4096 ∧ x.rounded then τ i h v else 0)
    fun i h v => by
      split_ifs with a
      exacts [a.2.2 ▸ t1 i a.1 h v a.2.1, by positivity]
  let Z (j : ℕ) : ℕ → Circuit.Compact.W := if j < #x.signers then z j else if j < P.slots then e (j - #x.signers) else 0
  have spare (j) (hj : #x.signers ≤ j) : Spare (Z j) := by
    simp only [Z, if_neg hj.not_gt]
    split_ifs
    exacts [e1 _, fun _ _ => rfl]
  have low (j) (hj : j < #x.signers) : Z j = z j := if_pos hj
  have p : 0 < 2 ^ y.1.lo := by positivity
  let a : Tab K := fun c k => if c < y.1.cols P.slots ∧ k < 2 ^ (y.1.lo + 13) then
    Fields.word (Z (k % 2 ^ y.1.lo + 2 ^ y.1.lo * c) (k / 2 ^ y.1.lo)).toNat else 0
  have ea : y.1.slot a = Z := funext₂ fun j i => by
    rw [Sys.slot]
    split_ifs with hi
    swap
    · rcases lt_or_ge j #x.signers with hj | hj
      exacts [low j hj ▸ ((hz j hj).2.1 i (by omega)).symm, (spare j hj i (by omega)).symm]
    have lt := Nat.mod_lt j p
    have k : j % 2 ^ y.1.lo + 2 ^ y.1.lo * i < 2 ^ (y.1.lo + 13) :=
      calc _ < 2 ^ y.1.lo * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ y.1.lo * 2 ^ 13 := Nat.mul_le_mul_left _ hi
        _ = _ := (pow_add _ _ _).symm
    by_cases c : j / 2 ^ y.1.lo < y.1.cols P.slots
    · simp only [a, if_pos (And.intro c k), Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_add_div,
        Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt lt, zero_add]
      exact BoolProof.ofNat_wordNat _
    · have := Nat.lt_mul_div_succ (P.slots + 2 ^ y.1.lo - 1) p
      have := Nat.mul_le_mul_left (2 ^ y.1.lo) (not_lt.1 c)
      have := Nat.mod_add_div j (2 ^ y.1.lo)
      have : #x.signers ≤ P.slots := Nat.le_add_right _ _
      simp only [a, if_neg fun h : _ ∧ _ => c h.1]
      rw [Sys.cols, Nat.mul_succ] at *
      simp only [Z, if_neg (show ¬ j < #x.signers by omega), if_neg (show ¬ j < P.slots by omega)]
      exact Flat3.word_zero
  have cut : P.cut = cutOf x.n := congrArg cutOf n1
  have wit : Witness c P (x.listed T) (MessageClaim.sw x.message) (y.1.slot a) := by
    rw [ea]
    refine ⟨⟨fun j hj => low j hj ▸ (hz j hj).2.2.2 y ct, fun i hi h v hv => ?_⟩,
      fun j hj => by rw [in_slot c.Y hj, low j hj]; exact (hz j hj).1⟩
    rw [cut] at hi ⊢
    refine Eq.trans (congrArg₂ (· + ·) (by simp only [P, pubOf, n1, n2]; rfl) ?_) ((t2 i hi h v hv).trans
      (sum_congr rfl fun j hj => by
        rw [low j (mem_range.1 hj), show P.index j = x.index j from if_pos (mem_range.1 hj)]; exact sum_congr rfl fun _ _ => rfl))
    rw [← Int.cast_natCast]
    refine congrArg _ ?_
    cases hr : x.rounded
    · have := t1 i hi h v hv
      rw [show Claim.rounded { x with ct := ct } = false from hr, dropped, if_neg (by simp), pow_zero, Nat.lt_one_iff] at this
      rw [this]
      exact sum_eq_zero fun f _ => if_neg fun a => by
        have : y.2 = true := a.1
        rw [n2, hr] at this; cases this
    · have := e2 i hi h v hv
      rw [if_pos ⟨hi, hv, hr⟩] at this
      rw [← this]
      refine sum_congr rfl fun f hf => if_ctx_congr (and_iff_right (n2.trans hr)) (fun _ => ?_) fun _ => rfl
      have sl : P.slots = #x.signers + (cutOf x.n).es := by
        show _ + (if y.2 then P.cut.es else 0) = _
        rw [n2, hr, cut]; rfl
      have : f / (cutOf x.n).fr < (cutOf x.n).es := Nat.div_lt_of_lt_mul ((mem_range.1 hf).trans_le (by
        unfold cutOf; split_ifs <;> decide))
      show _ * Cut.digit _ (Decode.blk (Z (#x.signers + f / (cutOf x.n).fr))) _ _ = _
      simp only [Z, if_neg (Nat.le_add_right #x.signers (f / (cutOf x.n).fr)).not_gt,
        if_pos (show #x.signers + f / (cutOf x.n).fr < P.slots by omega), Nat.add_sub_cancel_left]
  have on : On y.1.t₁.group (range (y.1.cols P.slots)) a := fun c k h => if_neg fun g =>
    h.elim (· (mem_range.2 g.1)) fun n => (y1 ▸ n : 2 ^ (y.1.lo + 13) ≤ k).not_gt g.2
  have s1 := card_pos.2 hx.2.1
  have ne : a ≠ 0 := fun h0 => not_check_zero x.message (by
    have := (hz 0 s1).1
    rwa [← low 0 s1, ← ea, h0, show y.1.slot 0 0 = 0 from funext fun i => by
      rw [Sys.slot]
      split_ifs
      exacts [Flat3.word_zero, rfl]] at this)
  exact ⟨m, n1, fit, a, fun j hj => by rw [ea]; exact low j hj, wit, fun j hj => ea ▸ spare j hj, on, ne⟩

theorem completeAt (hc : Good c) (hd : 0 < c.d) (h3 : 3 < Fintype.card E) (g1 : c.g₂ ≤ 26)
    (g : ∀ y ∈ c.classes, y.gr ≤ 26 ∧ y.top - c.less ≤ 26 ∧ ∀ g ∈ y.pow, g ≤ 26)
    (hb : ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool, (c.systems.lookup ((c.byte + n + if r then 0 else 32) % 256)).isSome) :
    CompleteAt c := by
  refine ⟨fun T x sig ⟨hx, hs⟩ hp => ?_, fun T x sig z ⟨hx, _⟩ hz => ?_⟩
  · suffices one : ∀ j, ∃ z : ℕ → Circuit.Compact.W, j < #x.signers → (slotCirc x.message).check z ∧ (∀ i, 8184 ≤ i → z i = 0) ∧
      unpack (x.key (x.index j)) x.message (digitsOf (Decode.blk z)) = sig (x.index j) ∧ ∀ y ct,
        let P := pubOf y #x.signers x.index ct; (P.flat (x.listed T)).Ring j z ∧ P.Tr (x.listed T) j z by
      choose z hz using one; exact ⟨z, hz⟩
    intro j
    by_cases hj : j < #x.signers
    swap
    · exact ⟨0, fun h => (hj h).elim⟩
    have m := (index_nth (x := x.flat) hj).2
    have lt : x.index j < x.keys.length := mem_range.1 (hx.2.2.1 m)
    have here : x.Present T (x.index j) := hp _ m
    obtain ⟨b, hb, hv⟩ := hs _ m
    obtain ⟨z, a1, a2, a3, a4, a5⟩ := fills _ _ _ b hx.2.2.2.1 hb hv
    refine ⟨z, fun _ => ⟨a1, a4, by rw [unpack, DigestRing.regroup_digits]; exact a5, fun y ct => ⟨fun k i => ?_, fun i _ => ?_⟩⟩⟩
    · have := a3 (0, 0, []) 1 (fun _ => x.key (x.index j)) 0 0 one_pos rfl k i
      have e (m : Fin 5) : (x.listed T).row (x.index j) (5 * k + m) i =
          Built.expand (Fips204.pkDecode Fips204.ml65 (x.key (x.index j))).1 k m i := by
        have := k.2; have := m.2
        simp only [Claim.listed, if_pos here, dif_pos (show 5 * k.val + m.val < 30 ∧ i.val < 256 from ⟨by omega, i.2⟩)]
        congr <;> omega
      simp only [Pub.flat, pubOf, if_pos hj, e]
      simpa only [Flat.pub, one_pos, if_true, Claim.listed, if_pos here, show ¬ (30 + k.val < 30 ∧ i.val < 256) by omega,
        dite_false, Nat.add_sub_cancel_left, dif_pos k.2, neg_neg, Fin.getElem_fin] using this
    · have := (a2 ⟨x.keys.length, x.key, [], 0⟩ _ lt rfl).2
      simp only [pubOf, if_pos hj, Claim.listed, if_pos here, show ¬ (36 < 30 ∧ i < 256) by omega, show ¬ 36 - 30 < 6 by omega,
        dite_false]
      rewrite [Flat.transform_form, Flat.transform_form]
      refine sum_congr rfl fun u hu => congrArg (· * _) ?_
      have := (ZMod.intCast_eq_intCast_iff _ _ 8380417).2 (this u (mem_range.1 hu))
      rw [Int.cast_sub, Int.cast_zero, sub_eq_zero] at this
      rw [← this]
      simp [Mod.Fidelity.End.rowsOf, Fidelity.Built.rowsOf, Decode.rowTR, lt, Built.Hash.shake_eq]
  refine ⟨has_digest (n := x.n) x.rounded fun i h v => ∑ j ∈ range #x.signers, ∑ t ∈ range 4096,
    (x.listed T).mat h (x.index j) t * let d (a : ℕ) := (cutOf x.n).digit (Decode.blk (z j)) (a % 16 + 16 * i) (a / 16)
      (if t ≤ v then d (v - t) else -d (v + 4096 - t) : ℤ), fun ct hs => ?_⟩
  obtain ⟨y, hy, m, n1, fit, a, low, wit, spare, on, ne⟩ := tabled hc hb hx hz hs
  refine ⟨y, hy, ?_⟩
  intro P
  let ws (i r j : ℕ) : Word := if i = 0 then ((x.listed T).leaf x.n r).getD j 0 else toWord (enc y.1.first.n (a j) (cm r))
  have com : Commits cm y.1.t₁.group (range (y.1.cols P.slots)) a fun r j => Fields.word (ws 1 r j) :=
    fun r _ j _ => word_toWord _
  exact ⟨a, ws, low, wit, on, fun _ _ => rfl, com, whole_live hc.ok m fit hd h3 g1 (g _ m).1 (g _ m).2.1 (g _ m).2.2 wit
    spare on ne (by
      show Keys.Tree _ y.1.n _
      rw [n1]; exact tree_of_leaf _ _ fun _ _ _ => rfl) com⟩

theorem Proof.complete : Complete :=
  ⟨completeAt three_good (by decide) (by rw [← Nat.card_eq_fintype_card, card_E4]; norm_num) (by decide) (by decide)
      (by decide +kernel),
    completeAt one_good (by decide) (by rw [card3]; norm_num) (by decide) (by decide) (by decide +kernel), by
    obtain ⟨pk, M, sig, b, hM, hb, hv⟩ := fillable
    exact ⟨⟨[pk], {0}, M, List.replicate 1920 0⟩, fun _ => sig, ⟨by simp, by simp, by simp, hM, List.length_replicate.trans rfl,
      fun _ a _ b _ => (mem_singleton.1 a).trans (mem_singleton.1 b).symm, by simpa using Half.key_ok hv⟩, fun i hi => by obtain rfl := mem_singleton.1 hi; exact ⟨b, hb, hv⟩⟩⟩

end Aggregate.Registered
