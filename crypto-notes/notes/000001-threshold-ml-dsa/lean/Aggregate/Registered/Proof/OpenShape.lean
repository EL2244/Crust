import Aggregate.Flat3.Proof.OpenShape
import Aggregate.Inner.Proof.Verifier.Samples
import Aggregate.Outer.Proof.Constraints.Rounds
import Aggregate.Registered.Proof.Bool
import Aggregate.Registered.Proof.OpenSound
open Aggregate.Iop.Fields Aggregate.Iop.WordReading Compressed

/-! # The registered form: tables, samples, steps, trees and lines of the opening -/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat3 (follows_bindE follows_later rounds_bindE keeps_later)
export Aggregate.Flat.Zero (bit_word split_at)
section
open Aggregate.Iop.Inner Aggregate.Flat3
instance (Q κ t₀ t₁) : ∀ lvs gs, Decidable (OpeningOk Q κ t₀ t₁ lvs gs)
  | _ :: _, _ :: _ => by unfold OpeningOk; infer_instance
  | [], _ | _ :: _, [] => isFalse id
theorem three_ok : three.Ok := by
  refine ⟨(BoolProof.pinned_ok 0 0).2.2.1, ?_⟩
  rw [← Nat.card_eq_fintype_card, card_E4]
  decide +kernel
theorem one_ok : one.Ok := by
  refine ⟨one_root, ?_⟩
  rw [card3]
  decide +kernel
end

open Classical Finset Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Flat (cat)
open Aggregate.Flat3 (Word' bindSteps boundarySteps FollowsQ Plan codes starts followsQ_after followsQ_read keeps_after rounds_ground rounds_draw)
open Aggregate.Iop.Fields (K)
variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2]

/-! ## Words of the tables -/

theorem word_word (w : K) :
    algebraMap K E (Fields.word (BitVec.ofNat 64 (wordNat β w)).toNat) = algebraMap K E w := by
  rw [← word_bits, word_sum β β_apply, ← Fin.sum_univ_eq_sum_range (fun b =>
    algebraMap K E (Fields.word (2 ^ b)) * if (BitVec.ofNat 64 (wordNat β w)).getLsbD b then 1 else 0)]
  exact sum_congr rfl fun b _ => by rw [bit_word, Flat.Boolean.word_pow b.2, map_pow]

/-- Two tables of words that differ have one value at few points. -/
theorem chance_words (a b : ℕ) (U U' : ℕ → ℕ → E) {j i : ℕ} (hj : j < 2 ^ a) (hi : i < 2 ^ b) (h : U j i ≠ U' j i) :
    chance {d : Fin (a + b) → E | ∑ i ∈ range (2 ^ b), ∑ j ∈ range (2 ^ a), eqv a (point d) j * eqv b (drop a (point d)) i *
      U j i = ∑ i ∈ range (2 ^ b), ∑ j ∈ range (2 ^ a), eqv a (point d) j * eqv b (drop a (point d)) i * U' j i} ≤
      ((a + b : ℕ) : ℚ) / Fintype.card E := by
  refine le_trans (chance_mono fun d hd => ?_) (Bottom.chance_table (k := a + b)
    (fun x => U (x % 2 ^ a) (x / 2 ^ a) - U' (x % 2 ^ a) (x / 2 ^ a)) (x := 2 ^ a * i + j) (by
      rw [pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt hi)]) ?_)
  · rw [Set.mem_setOf_eq, sum_eqv_add, ← sub_eq_zero.2 (show _ = _ from hd), ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [(split_at (mem_range.1 hj)).1, (split_at (mem_range.1 hj)).2, mul_sub]
    rfl
  · rwa [(split_at hj).1, (split_at hj).2, sub_ne_zero]

namespace Sys
variable (y : Sys)

theorem holds_iff (h1 : y.first.n = y.lo + 13) (hl : y.lo ≤ y.n) (a : Tab K) (zo q : ℕ → E) (v : E) :
    PointClaim.Holds β y.t₁.group ⟨drop y.lo zo, drop 13 q, cat y.lo zo q, v⟩ a ↔ zh y.n (y.slot a) zo q = v :=
  Flat.Zero.holds_slot h1 hl a (fun _ _ h => if_pos h) zo q v

theorem claim_iff (h2 : y.second.n ≤ y.n + 6) (a : Tab K) (p w bit : ℕ → E) (v : E) :
    (y.claim p w bit v).Holds β y.t₂.group a ↔ ∑ x ∈ range (2 ^ (y.n + 6)), ∑ i ∈ range 8, ∑ b ∈ range 64,
      eqv (y.n + 6) p x * eqv 3 w i * bit b * (if (y.entry a x i).getLsbD b then 1 else 0) = v := by
  obtain ⟨hi, e⟩ : ∃ hi, y.n + 6 = y.second.n + hi := ⟨y.n + 6 - y.second.n, by omega⟩
  have k : y.t₂.kappa = 3 + hi := by show y.n + 9 - y.second.n = _; omega
  refine Eq.congr_left ?_
  show ∑ col ∈ range (2 ^ y.t₂.kappa), ∑ b : Fin 64, ∑ k ∈ range (2 ^ y.second.n), eqv y.t₂.kappa _ col * bit b *
    eqv y.second.n p k * bitE β (a col k) b = _
  simp only [mul_assoc, ← mul_sum]
  rw [k, Bottom.split_sum, e, sum_eqv_add]
  refine sum_congr rfl fun h _ => ?_
  simp only [mul_sum]
  rw [show (2 : ℕ) ^ 3 = 8 from rfl, sum_comm (s := range (2 ^ y.second.n))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => _)]
  refine sum_congr rfl fun b _ => ?_
  rw [entry, bit_word, (split_at (mem_range.1 hl)).1, (split_at (mem_range.1 hl)).2, add_comm i]
  show _ = eqv _ p l * eqv hi (drop y.second.n p) h * _
  ring

theorem cols_le (hl : y.lo ≤ y.n) {s : ℕ} (hs : s ≤ 2 ^ y.n) : y.cols s ≤ 2 ^ y.t₁.kappa := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)
  have e : 2 ^ y.t₁.kappa * 2 ^ y.lo = 2 ^ y.n := by rw [← pow_add]; exact congrArg _ (Nat.sub_add_cancel hl)
  have : 0 < 2 ^ y.lo := by positivity
  rw [Nat.succ_mul, e]
  omega
end Sys

/-! ## Steps and trees -/

section
variable {el : Decode E} (hel : el.Uniform) {lst : ∀ n, Decode (Fin n → E)} (hl : ∀ n, Function.Surjective (lst n).run)
include hel
omit [CharP E 2] [Algebra K E] in
theorem follows_then (low : ℕ) : ∀ m (h : E) pt,
    Follows (bindThen low m h pt) (bindSteps el m ++ [.msg (el.pair el), .draw (el.pair el)])
  | 0, _, _ => follows_send (pair_onto (Keeps.surjective hel) (Keeps.surjective hel)) fun _ =>
      follows_draw (pair_uniform hel hel) fun _ => follows_ret _
  | m + 1, _, _ => by
    rw [bindSteps, flatMap_const_succ]
    exact follows_send (pair_onto (Keeps.surjective hel) (Keeps.surjective hel)) fun _ =>
      follows_draw hel fun _ => follows_then low m _ _
omit [CharP E 2] in
theorem follows_switched (t ids pr pc sl) : Follows (switched (E := E) β t ids pr pc sl) (switchSteps el t) :=
  follows_draw (pair_uniform hel hel) fun _ => follows_map (follows_then hel _ _ _ _) _
include hl
omit [CharP E 2] in
theorem follows_both (t₀ t₁ ids c cs) : Follows (both (E := E) β t₀ t₁ ids c cs) (bothSteps el lst t₀ t₁) :=
  follows_send (hl 64) fun _ => follows_check (follows_bind (fun _ => follows_bind (fun _ => follows_send (hl 64) fun _ =>
    follows_check (follows_map (follows_switched hel _ _ _ _ _) _)) (follows_bindE hel _ _ _ _)) (follows_switched hel _ _ _ _ _))

end

theorem places_uniform {c c' : Open.Code} (h : c.n + c.rate ≤ 32) (h' : c'.n + c'.rate ≤ 32) : (places c c').Uniform :=
  ((Keeps.prodMap (Keeps.piMap (keeps_cut h)) (Keeps.piMap (keeps_cut h'))).comp
    (keeps_equiv (Fin.appendEquiv c.queries c'.queries).symm)).comp (rows_uniform _ le_rfl)

/-- Each end of a tree meets `P`. -/
def Ends {T : Type} (P : T → Prop) : Prot T → Prop
  | .done o => ∀ t ∈ o, P t
  | .send _ k => ∀ m, Ends P (k m)
  | .chal _ _ k => ∀ c, Ends P (k c)
theorem Ends.bind {T T' : Type} {P : T → Prop} {P' : T' → Prop} {q : T → Prot T'} (hq : ∀ t, P t → Ends P' (q t)) :
    ∀ {p : Prot T}, Ends P p → Ends P' (p.bind q)
  | .done none, _ => fun _ h => nomatch h
  | .done (some t), h => hq t (h t rfl)
  | .send _ _, h => fun m => Ends.bind hq (h m)
  | .chal _ _ _, h => fun c => Ends.bind hq (h c)
theorem ends_true {T : Type} : ∀ p : Prot T, Ends (fun _ => True) p
  | .done _ => fun _ _ => trivial
  | .send _ k => fun m => ends_true (k m)
  | .chal _ _ k => fun c => ends_true (k c)
theorem ends_check {T : Type} {P : T → Prop} {b : Prop} [Decidable b] {p : Prot T} (h : Ends P p) : Ends P (check b p) := by
  unfold check; split
  · exact h
  · exact fun _ h => nomatch h
omit [CharP E 2] in
theorem ends_both (t₀ t₁ ids c cs) :
    Ends (fun o => o.1.code = t₀.code ∧ o.2.1.code = t₁.code) (both (E := E) β t₀ t₁ ids c cs) := by
  have one : ∀ t ids pr pc sl, Ends (fun o => o.1.code = t.code) (switched (E := E) β t ids pr pc sl) :=
    fun _ _ _ _ _ _ => Ends.bind (P := fun _ => True) (fun _ _ _ h => by cases h; rfl) (ends_true _)
  refine fun _ => ends_check (Ends.bind (fun _ a => ?_) (one _ _ _ _ _))
  refine Ends.bind (P := fun _ => True) (fun _ _ => ?_) (ends_true _)
  intro _
  refine ends_check ?_
  exact Ends.bind (fun _ b _ h => by cases h; exact ⟨a, b⟩) (one _ _ _ _ _)
theorem followsQ_ends [Flat3.Frame] {Row S T : Type} {P : T → Prop} {g : T → Iop Row S} {rest : List Step}
    (hg : ∀ t, P t → FollowsQ (g t) rest) :
    ∀ {p : Prot T} {ss : List Step}, Ends P p → Follows p ss → FollowsQ (Iop.after p g) (ss ++ rest)
  | .done none, _, _, _ => by rw [Iop.after, FollowsQ]; trivial
  | .done (some s), _, e, h => by obtain rfl : _ = [] := h; exact hg s (e s rfl)
  | .send _ _, _, e, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
    exact ⟨rfl, h1, fun m => followsQ_ends hg (e m) (h2 m)⟩
  | .chal _ _ _, _, e, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_chal_inv h
    exact ⟨⟨rfl, h1⟩, fun c => followsQ_ends hg (e c) (h2 c)⟩
theorem keeps_ends {Row S T : Type} {Q : T → Prop} {P : Plan} {g : T → Iop Row S} {c o : ℕ} : ∀ {p : Prot T} {a r : ℕ},
    Ends Q p → Rounds p a → (∀ t, Q t → P.Keeps (g t) (r + a) c o) → P.Keeps (Iop.after p g) r c o
  | .done none, _, _, _, _, _ => trivial
  | .done (some s), _, _, e, h, hg => by obtain rfl : _ = 0 := h; exact hg s (e s rfl)
  | .send _ _, _, _, e, h, hg => fun m => keeps_ends (e m) (h m) hg
  | .chal _ _ _, a, r, e, h, hg => fun x => keeps_ends (e x) (h.2 x) fun t ht => by
      rw [show r + 1 + (a - 1) = r + a by have := h.1; omega]; exact hg t ht

/-! ## The systems of a category -/

namespace Coins
variable {c : Coins E} (h : c.Ok) {y : Sys} (hy : y ∈ c.classes)
include h hy

theorem shape : ∃ lv rest g gs, y.levels = lv :: rest ∧ y.pow = g :: gs ∧
    OpeningOk (Fintype.card E) c.κ y.t₁ y.t₂ (lv :: rest) (g :: gs) := by
  have := (h.2 y hy).1
  rcases e : y.levels with _ | ⟨lv, rest⟩ <;> rcases e' : y.pow with _ | ⟨g, gs⟩ <;> rw [e, e'] at this
  exacts [this.elim, this.elim, this.elim, ⟨_, _, _, _, rfl, rfl, this⟩]
theorem near₁_encard (s : ℕ) (f : Tab K) : (y.near₁ s f).encard ≤ y.first.L :=
  have ⟨_, _, _, _, _, _, ok⟩ := shape h hy; listAt_encard cantor_ok y.t₁.group 0 y.first.mp ok.1.2.2.1 _ f
theorem near₂_encard (f : Tab K) : (y.near₂ f).encard ≤ y.second.L :=
  have ⟨_, _, _, _, _, _, ok⟩ := shape h hy; listAt_encard cantor_ok y.t₂.group 0 y.second.mp ok.1.2.2.2.1 _ f

/-- The sample of the first table is true of one table of its list at most. -/
theorem pins₁ {s : ℕ} (hs : s ≤ 2 ^ y.n) (f : Tab K) : chance {d : Fin (y.n + 13) → E | ∃ a ∈ y.near₁ s f, ∃ a' ∈ y.near₁ s f,
    a ≠ a' ∧ ∃ v, Sampled y.n (point d) v (y.slot a) ∧ Sampled y.n (point d) v (y.slot a')} ≤ c.κ := by
  obtain ⟨-, h1, hl, -, -, line, -⟩ := h.2 y hy
  refine le_trans (chance_mono ?_) ((chance_pair_le _ (near₁_encard h hy s f) (fun a (d : Fin (y.n + 13) → E) =>
    ∑ i ∈ range (2 ^ 13), ∑ j ∈ range (2 ^ y.n), eqv y.n (point d) j * eqv 13 (drop y.n (point d)) i *
      algebraMap K E (Fields.word (y.slot a j i).toNat)) (y := ((y.n + 13 : ℕ) : ℚ) / Fintype.card E) (by positivity)
    fun a ha a' ha' hne => ?_).trans (le_trans ?_ line))
  · rintro d ⟨a, ha, a', ha', hne, v, e, e'⟩
    refine ⟨a, ha, a', ha', hne, ?_⟩
    have := e.trans e'.symm
    simp only [mul_sum] at this
    simpa only [mul_comm (eqv y.n _ _) (eqv 13 _ _), mul_assoc] using this
  · obtain ⟨col, hc⟩ := Function.ne_iff.1 hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    have inside : col < y.cols s ∧ k < 2 ^ y.first.n := by
      by_contra hn
      have : col ∉ range (y.cols s) ∨ 2 ^ y.first.n ≤ k := by rw [mem_range]; omega
      exact hk ((ha.1 col k this).trans (ha'.1 col k this).symm)
    have p0 : 0 < 2 ^ y.lo := by positivity
    have m := Nat.mod_lt k p0
    have i1 : k / 2 ^ y.lo < 2 ^ 13 := by rw [Nat.div_lt_iff_lt_mul p0, ← pow_add, add_comm, ← h1]; exact inside.2
    refine chance_words _ _ _ _ (j := 2 ^ y.lo * col + k % 2 ^ y.lo) ?_ i1 ?_
    · have := Nat.mul_le_mul_left (2 ^ y.lo) (Nat.succ_le_of_lt (inside.1.trans_le (y.cols_le hl hs)))
      rw [← pow_add, show y.lo + y.t₁.kappa = y.n from Nat.add_sub_cancel' hl, Nat.mul_succ] at this
      omega
    · simp only [Sys.slot, if_pos i1, word_word, (split_at m).1, (split_at m).2, Nat.mod_add_div]
      exact fun e => hk ((algebraMap K E).injective e)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left _ (by omega)) (by positivity)

/-- The sample of the second table is true of one table of its list at most. -/
theorem pins₂ (f : Tab K) : chance {d : Fin (y.n + 6 + 3) → E | ∃ a ∈ y.near₂ f, ∃ a' ∈ y.near₂ f,
    a ≠ a' ∧ ∃ v, y.Sampled₂ (point d) v (y.entry a) ∧ y.Sampled₂ (point d) v (y.entry a')} ≤ c.κ := by
  obtain ⟨-, -, -, h2, -, -, line, -⟩ := h.2 y hy
  refine le_trans (chance_mono ?_) ((chance_pair_le _ (near₂_encard h hy f) (fun a (d : Fin (y.n + 6 + 3) → E) =>
    ∑ i ∈ range (2 ^ 3), ∑ j ∈ range (2 ^ (y.n + 6)), eqv (y.n + 6) (point d) j * eqv 3 (drop (y.n + 6) (point d)) i *
      algebraMap K E (Fields.word (y.entry a j i).toNat)) (y := ((y.n + 6 + 3 : ℕ) : ℚ) / Fintype.card E) (by positivity)
    fun a ha a' ha' hne => ?_).trans (le_trans ?_ line))
  · rintro d ⟨a, ha, a', ha', hne, v, e, e'⟩
    exact ⟨a, ha, a', ha', hne, sum_comm.trans ((e.trans e'.symm).trans sum_comm)⟩
  · obtain ⟨col, hc⟩ := Function.ne_iff.1 hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    have inside : col < 2 ^ y.t₂.kappa ∧ k < 2 ^ y.second.n := by
      by_contra hn
      have : col ∉ range (2 ^ y.t₂.kappa) ∨ 2 ^ y.second.n ≤ k := by rw [mem_range]; omega
      exact hk ((ha.1 col k this).trans (ha'.1 col k this).symm)
    obtain ⟨hi, e⟩ : ∃ hi, y.n + 6 = y.second.n + hi := ⟨y.n + 6 - y.second.n, by omega⟩
    rw [show y.t₂.kappa = hi + 3 by show y.n + 9 - y.second.n = _; omega, pow_add] at inside
    refine chance_words _ _ _ _ (j := 2 ^ y.second.n * (col / 8) + k) (i := col % 8) ?_ (Nat.mod_lt _ (by norm_num)) ?_
    · have := Nat.mul_le_mul_left (2 ^ y.second.n) (show col / 8 + 1 ≤ 2 ^ hi by omega)
      rw [← pow_add, ← e, Nat.mul_succ] at this
      omega
    · simp only [Sys.entry, word_word, (split_at inside.2).1, (split_at inside.2).2, Nat.mod_add_div]
      exact fun e => hk ((algebraMap K E).injective e)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left _ (by omega)) (by positivity)

/-- **The zerocheck over the list of first tables.** -/
theorem boolean_list {s : ℕ} (hs : s ≤ 2 ^ y.n) (s' : ℕ) (w : ℕ → W) (l : Link E) (p₁ : ℕ → E) (v₁ : E) (f : Tab K)
    (hbad : ∀ a ∈ y.near₁ s' f, ¬ (OnBlock y.n l (y.slot a) ∧ Sampled y.n p₁ v₁ (y.slot a) ∧
      ∀ j < s, ((bool8 c.Y s w).inSlot j).check (y.slot a j))) :
    Doomed (ENNReal.ofReal c.κ) (fun o => ∃ a ∈ y.near₁ s' f, o.Holds β y.t₁.group a)
      (boolean c.Y y.n s y.lo w l p₁ v₁) := by
  obtain ⟨-, h1, hl, -, hn, -, -, line⟩ := h.2 y hy
  have hL := near₁_encard h hy s' f
  have hfin := Set.finite_of_encard_le_coe hL
  have hcard : hfin.toFinset.card ≤ y.first.L := by rw [hfin.encard_eq_coe_toFinset_card] at hL; exact_mod_cast hL
  refine (Doomed.list hfin.toFinset (fun _ => _) (fun a => Left y.n y.lo (y.slot a)) fun a ha =>
    booleanSound E c.Y y.n s y.lo w l p₁ v₁ _ _ h.1 (by omega) hs le_rfl (fun _ _ h => if_neg (not_lt.2 h))
      (hbad a (hfin.mem_toFinset.1 ha))).mono ?_ fun o ⟨a, ha, e⟩ => ⟨a, hfin.mem_toFinset.2 ha, fun zo q e1 e2 e3 => ?_⟩
  · rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((hfin.toFinset.card : ℚ)) * (127 / Fintype.card E) ≤ c.κ := le_trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ hcard) (by positivity)) line
    exact_mod_cast this
  · obtain ⟨a1, a2, a3, a4⟩ := o
    obtain rfl : a1 = _ := e1
    obtain rfl : a2 = _ := e2
    obtain rfl : a3 = _ := e3
    exact (y.holds_iff h1 hl a zo q a4).1 e

/-- **The opening of each system is sound.** -/
theorem opening_doomed {s : ℕ} (hs : s ≤ 2 ^ y.n) {o : PointClaim E} {p : ℕ → E} {v : E} {k r : OnEntries E}
    {f₁ f₂ : Tab K} {ws : ℕ → ℕ → ℕ → E} (w₁ : ∀ x t, ws 1 x t = algebraMap K E (f₁ x t))
    (w₂ : ∀ x t, ws 2 x t = algebraMap K E (f₂ x t))
    (hd : ∀ a ∈ y.near₁ s f₁, ∀ b ∈ y.near₂ f₂, ¬ (o.Holds β y.t₁.group a ∧ y.Sampled₂ p v (y.entry b) ∧
      k.Holds (y.n + 6) (y.entry b) ∧ r.Holds (y.n + 6) (y.entry b))) :
    Doomed (ENNReal.ofReal c.κ) (fun _ => True) ((y.opening s o p v k r).tree ws) := by
  obtain ⟨ok, -, hl, h2, -⟩ := h.2 y hy
  refine open_sound K E _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ o _ ws cantor_ok ok (range_subset_range.2 (y.cols_le hl hs)) (by norm_num)
    (by norm_num) (fun x t _ => w₁ x t) (fun x t _ => w₂ x t) fun a ha b hb e => hd a ha b hb
      ⟨e.1, ?_, (y.claim_iff h2 b _ _ _ _).1 (e.2 1), (y.claim_iff h2 b _ _ _ _).1 (e.2 2)⟩
  refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_) ((y.claim_iff h2 b _ _ _ _).1 (e.2 0))
  rw [← word_bits, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem follows_opening [Flat3.Frame] (hr : ∀ {Row S : Type} i (k : Unit → Iop Row S) ss, (∀ m, FollowsQ (k m) ss) →
    FollowsQ (.commit i Unit k) (.msg c.root :: ss)) (s o p v k r) : FollowsQ (y.opening (E := E) s o p v k r) (c.openSteps y) := by
  obtain ⟨lv, rest, g, gs, e, e', ok⟩ := shape h hy
  have hel := elemOf_uniform c.limbs
  rw [Sys.opening, openSteps, e, e', openingSteps, openingOf, List.append_assoc]
  refine followsQ_ends (fun ⟨A, G, zj⟩ ⟨a, b⟩ => ?_) (ends_both _ _ _ _ _) (follows_both hel (listOf_onto _) _ _ _ _ _)
  dsimp only at a b
  have hl := ok.2.2.2.2.2.2.2.2.2
  have u := places_uniform ok.1.2.2.1.2.2.2.2.2.1 ok.1.2.2.2.1.2.2.2.2.2.1 (c := y.t₁.code) (c' := y.t₂.code)
  rw [← a] at hl
  rw [← a, ← b] at u ⊢
  refine hr _ _ _ fun _ => followsQ_after (ss := [_]) (fun _ => ?_) (follows_draw hel fun _ => follows_ret _)
  refine ⟨rfl, Keeps.surjective hel, fun _ => followsQ_after (ss := [_]) (fun _ => followsQ_read fun _ =>
    followsQ_read fun _ => ?_) (follows_ground (pair_uniform word_uniform (pair_uniform u hel)) fun _ => follows_ret _)⟩
  refine followsQ_after (fun _ => ?_) (follows_bindE hel _ _ _ _)
  refine followsQ_after (ss := []) (fun _ => ?_) (follows_check (follows_ret _))
  exact follows_later hel (listOf_onto _) hr gs rest _ _ hl

/-- With trees 0 to 2 committed and tree 0 opened, the opening commits and opens the trees in turn. -/
theorem keeps_opening {P : Plan} {r₀ : ℕ} (hP : y.Planned P r₀) (s o p v k r) :
    P.Keeps (y.opening (E := E) s o p v k r) r₀ 3 1 := by
  obtain ⟨lv, rest, g, gs, e, e', ok⟩ := shape h hy
  obtain ⟨p1, p2, p3⟩ := hP
  have hel := elemOf_uniform c.limbs
  have ro := fun ids o cs => follows_rounds (follows_both hel (listOf_onto c.limbs) y.t₁ y.t₂ ids o cs)
  have steps : ∀ m, WordReading.rounds (bindSteps c.el m) = m := fun m => by
    rw [bindSteps, rounds_flatMap (c := 1) fun _ => rfl, mul_one]
  have len : WordReading.rounds (bothSteps c.el c.list y.t₁ y.t₂) = y.lead := by
    have a := ok.1.1
    have b := ok.1.2.1
    have d := (h.2 y hy).2.2.2.1
    have k2 : y.t₂.kappa = y.n + 9 - y.second.n := rfl
    have k3 : y.t₂.code.n = y.second.n := rfl
    simp only [bothSteps, switchSteps, WordReading.rounds, rounds_append, steps, Sys.lead, List.cons_append]
    omega
  rw [Sys.treeCodes, e] at p2
  rw [e] at p1 p3
  rw [Sys.opening, e, e', openingOf]
  refine keeps_ends (ends_both _ _ _ _ _) (len ▸ ro _ _ _) fun ⟨A, G, zj⟩ ⟨a, b⟩ => ?_
  replace a : A.code = y.first := a
  replace b : G.code = y.second := b
  rw [← a, ← b] at p2
  exact ⟨rfl, by simp at p1; omega, p3 0 _ rfl, fun _ => keeps_after rounds_draw fun _ _ =>
    keeps_after Flat3.rounds_ground fun d =>
    ⟨rfl, by omega, (p2 0 _ rfl).2.ge, fun i => (d.1.1 i).2.trans_eq (congrArg _ (p2 0 _ rfl).1.symm), fun _ =>
    ⟨rfl, by omega, (p2 1 _ rfl).2.ge, fun i => (d.1.2 i).2.trans_eq (congrArg _ (p2 1 _ rfl).1.symm), fun _ =>
      keeps_after (rounds_bindE _ _ _ _) fun _ => keeps_after (a := 0) (Front.rounds_check rfl) fun _ =>
        keeps_later gs rest 3 _ _ (by simp at p1; omega)
          (fun j x z => by rw [show 3 + j = 1 + (j + 2) by omega]; exact p2 (j + 2) x z)
          fun j x z => p3 (j + 1) x z⟩⟩⟩
end Coins

end Aggregate.Registered
