import Aggregate.Flat3.Proof.Bool
import Aggregate.Flat3.Proof.Fields
import Aggregate.Flat3.Proof.OpenShape
import Aggregate.Half.Proof.Ring
import Aggregate.Inner.Proof.Verifier.Samples
open Aggregate.Flat Aggregate.Flat3 Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof Aggregate.Iop.Inner.Open Compressed

/-! # The half aggregate: link, opening and the join over the list of tables -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.BoolProof Aggregate.Iop.Inner.Open Aggregate.Flat
open Aggregate.Flat3 (Sys sums small el els two4 list4 el_uniform els_uniform nine five FollowsQ followsQ_after keeps_after)
open Aggregate.Flat (OnBlock)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

/-! ## The link -/

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G) {H : Data}

theorem sums_le (h : H.Ok) (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (o : Sums F G) (z : ℕ → ℕ → W) (y t : ℕ) :
    sums H.toDigested (H.power A B o) z y t ≤ 2 ^ 63 := by
  let c (π : ℕ) : ℕ := if t < A.d then (if π < 220 then place (π / 20) (π % 20) else 0) * 2 ^ 23
    else (if π < 100 then 2 ^ (π % 7) else 0) * 2 ^ 41
  have one : ∀ l, H.power A B o l t ≤ c (l % 4 + 4 * (l / 2 ^ H.wide)) := fun l => by
    unfold Data.power c
    dsimp only
    split_ifs
    all_goals first
      | exact Nat.mul_le_mul_left _ ((hA.2.1 _ _).le.trans (by norm_num))
      | exact Nat.mul_le_mul_left _ ((hB.2.1 _ _).le.trans (by norm_num))
      | exact Nat.zero_le _
  have tot : ∑ b ∈ range 64, ∑ d ∈ range 4, c (d + 4 * b) ≤ 2 ^ 52 := by
    by_cases e : t < A.d <;> simp only [c, e, if_true, if_false] <;> decide +kernel
  exact Flat3.sums_of h c one tot z y

/-- The claim on the planes at three points. -/
abbrev onPlanes (sp wp bt : ℕ → E4) (v : E4) : Link E4 := ⟨sp, fun b i => eqv 10 wp i * eqv 6 bt b, v⟩
variable {R : Link E4 × (ℕ → E4) × (ℕ → E4) × E4 → Prop}

theorem link_any (o : Sums F G) (hR : ∀ sp wp bt v, chance {u | R (onPlanes sp wp bt v, wp, bt, u)} ≤ 1 / 2 ^ 203) :
    Doomed Flat3.κ R (H.link A B o) :=
  doomed_ground_of (by norm_num) ∅ (x := 0) (by simp [chance]) (by norm_num) fun _ _ =>
    BoolProof.all_bind _ fun _ => BoolProof.all_bind _ fun _ => (Flat3.leaves_any (hR _ _ _ _)).map fun _ e => e

theorem link_sound (h : H.Ok) (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (hd : A.d + B.d ≤ 14) (o : Sums F G) (z : ℕ → ℕ → W)
    (hV : ∀ y t, o.V y t < 2 ^ 64) (hne : ¬ Summed H z A B o) (hR : ∀ sp wp bt v, ¬ OnBlock H.n (onPlanes sp wp bt v) z →
      chance {u | R (onPlanes sp wp bt v, wp, bt, u)} ≤ 1 / 2 ^ 203) : Doomed Flat3.κ R (H.link A B o) := by
  obtain ⟨h4, h7, -⟩ := Flat3.sizes h
  obtain ⟨y, hy, t, ht, hyt⟩ : ∃ y < 2 ^ H.r, ∃ t < A.d + B.d, o.V y t ≠ sums H.toDigested (H.power A B o) z y t := by
    by_contra hn
    push Not at hn
    exact hne hn
  have hs := sums_le A B h hA hB o z
  unfold Data.link
  generalize H.power A B o = e at *
  refine doomed_ground_of (by norm_num) _ (Flat3.chance_roots hd h7 o.V (sums H.toDigested e z) hy ht hyt (hV y) (hs y))
    (by norm_num [Iop.pass, eighths]) fun d hd' => ?_
  simp only [zero_add]
  refine Flat3.trees_doomed h hd' fun b hb => ?_
  by_cases h1 : b.BitHolds H.r H.wide (H.data z)
  · refine (Flat3.leaves_sound fun e => hb ⟨h1, ?_⟩).map fun _ _ => trivial
    simpa only [← prod_range_add] using e
  · exact (Flat3.leaves_any (hR _ _ _ _ fun e => h1 ((Flat3.onBlock_bits h z b).1 e))).map fun _ e => e

/-! ## Claims on the table, by slots -/

variable {y : Flat3.Sys}
theorem slot_bit (a : Tab K) (j : ℕ) {i : ℕ} (hi : i < 1024) (b : Fin 64) :
    (if (slot y a j (7168 + i)).getLsbD b then 1 else 0 : E4) =
      bitE Fields.β (a (i / 128 + 8 * (j / 2 ^ y.lo)) (j % 2 ^ y.lo + 2 ^ y.lo * (i % 128))) b := by
  rw [bitE, slot, if_pos (show 7168 ≤ 7168 + i ∧ 7168 + i < 8192 by omega), BitVec.getLsbD_ofNat, testBit_word, Nat.add_sub_cancel_left,
    show (7168 + i) % 128 = i % 128 by omega]
  simp

theorem claim_val (hl : y.lo ≤ y.n) (a : Tab K) (sp wp wbit : ℕ → E4) (v : E4) :
    claimVal Fields.β (group y) (claim y sp wp wbit v) a = ∑ j ∈ range (2 ^ y.n), ∑ i ∈ range 1024, ∑ b ∈ range 64,
      eqv y.n sp j * (eqv 10 wp i * wbit b) * if (slot y a j (7168 + i)).getLsbD b then 1 else 0 := by
  obtain ⟨hi, e⟩ : ∃ hi, y.n = y.lo + hi := ⟨y.n - y.lo, by omega⟩
  let T (c k : ℕ) : E4 := ∑ b : Fin 64, wbit b * bitE Fields.β (a c k) b
  have left : claimVal Fields.β (group y) (claim y sp wp wbit v) a = ∑ c ∈ range (2 ^ (3 + hi)),
      eqv (3 + hi) (cat 3 (drop 7 wp) (drop y.lo sp)) c * ∑ k ∈ range (2 ^ (y.lo + 7)), eqv (y.lo + 7) (cat y.lo sp wp) k * T c k := by
    simp only [claimVal, claim, group, e, Nat.add_sub_cancel_left, T, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
  have right : ∀ j, ∀ i ∈ range (2 ^ (7 + 3)), (∑ b ∈ range 64,
      eqv y.n sp j * (eqv 10 wp i * wbit b) * if (slot y a j (7168 + i)).getLsbD b then 1 else 0) =
      eqv (7 + 3) wp i * (eqv y.n sp j * T (i / 128 + 8 * (j / 2 ^ y.lo)) (j % 2 ^ y.lo + 2 ^ y.lo * (i % 128))) := fun j i hi => by
    rw [sum_range, mul_sum, mul_sum]
    exact sum_congr rfl fun b _ => by rw [slot_bit a j (mem_range.1 hi)]; ring
  rw [left, sum_congr rfl fun j _ => (sum_congr rfl (right j) : ∑ i ∈ range 1024, _ = _)]
  simp only [Flat3.split_sum]
  simp only [e, sum_pow_add y.lo hi, mul_sum]
  refine sum_congr rfl fun j1 _ => ?_
  rw [sum_congr rfl fun i1 _ => sum_comm, sum_comm]
  refine sum_congr rfl fun j0 h0 => ?_
  rw [show (1024 : ℕ) = 2 ^ (7 + 3) by norm_num, sum_pow_add 7 3]
  refine sum_congr rfl fun i1 h1 => sum_congr rfl fun i0 h2 => ?_
  have h0 := mem_range.1 h0
  have h1 := mem_range.1 h1
  have h2 := mem_range.1 h2
  rw [Sum.eqv_add h2, Sum.eqv_add h0, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h0, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h0, show (2 ^ 7 * i1 + i0) / 128 = i1 by omega, show (2 ^ 7 * i1 + i0) % 128 = i0 by omega, add_comm i1,
    add_comm j0]
  rw [show 8 * j1 = 2 ^ 3 * j1 by norm_num]
  unfold drop
  ring

/-- The value of the sample on a table. -/
def valueAt (n : ℕ) (y : Flat3.Sys) (a : Tab K) (d : Fin (n + 10) → E4) : E4 := claimVal Fields.β (group y)
  (claim y (point d) (drop n (point d)) (fun b => algebraMap K E4 (Fields.word (2 ^ b))) 0) a

theorem chance_value {n : ℕ} (hn : n = y.n) (hl : y.lo ≤ y.n) {s : ℕ} (hs : listed y s ⊆ range (2 ^ (group y).kappa))
    {f a a' : Tab K} (ha : a ∈ near y s f) (ha' : a' ∈ near y s f) (hne : a ≠ a') :
    chance {d | valueAt n y a d = valueAt n y a' d} ≤ ((n + 10 : ℕ) : ℚ) / Fintype.card E4 := by
  subst hn
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have inside : c ∈ listed y s ∧ k < 2 ^ (y.lo + 7) := by
    by_contra hn
    have : c ∉ listed y s ∨ 2 ^ (group y).logMsg ≤ k := by
      rw [not_and_or, not_lt] at hn; exact hn
    exact hk ((ha.1 c k this).trans (ha'.1 c k this).symm)
  obtain ⟨hi, e⟩ : ∃ hi, y.n = y.lo + hi := ⟨y.n - y.lo, by omega⟩
  have p0 : 0 < 2 ^ y.lo := by positivity
  have c1 : c / 8 < 2 ^ hi := by
    have := mem_range.1 (hs inside.1)
    rw [group, e, Nat.add_sub_cancel_left, pow_add] at this
    omega
  have m := Nat.mod_lt k p0
  have i1 : k / 2 ^ y.lo < 128 := by rw [Nat.div_lt_iff_lt_mul p0, mul_comm]; exact inside.2.trans_eq (pow_add _ _ _)
  have j1 : 2 ^ y.lo * (c / 8) + k % 2 ^ y.lo < 2 ^ y.n := by
    rw [e, pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ y.lo) (Nat.succ_le_of_lt c1)]
  let w (a : Tab K) (j i : ℕ) : E4 := algebraMap K E4 (a (i / 128 + 8 * (j / 2 ^ y.lo)) (j % 2 ^ y.lo + 2 ^ y.lo * (i % 128)))
  have val (a : Tab K) (d) : valueAt y.n y a d =
      ∑ x ∈ range (2 ^ (y.n + 10)), eqv (y.n + 10) (point d) x * w a (x % 2 ^ y.n) (x / 2 ^ y.n) := by
    rw [valueAt, claim_val hl, sum_eqv_add, sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    simp only [w, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (show 0 < 2 ^ y.n by positivity),
      Nat.div_eq_of_lt hj, add_zero]
    rw [word_sum Fields.β β_apply, sum_range, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [slot_bit a j (mem_range.1 hi), Flat.Boolean.word_pow b.2, map_pow]
    show _ = eqv y.n (point d) j * eqv 10 (drop y.n (point d)) i * _
    ring
  refine le_trans (chance_mono fun d hd => ?_) (Flat3.chance_table (k := y.n + 10)
    (fun x => w a (x % 2 ^ y.n) (x / 2 ^ y.n) - w a' (x % 2 ^ y.n) (x / 2 ^ y.n))
    (x := 2 ^ y.n * (k / 2 ^ y.lo + 128 * (c % 8)) + (2 ^ y.lo * (c / 8) + k % 2 ^ y.lo)) (by
      rw [pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ y.n) (show k / 2 ^ y.lo + 128 * (c % 8) + 1 ≤ 2 ^ 10 by omega)]) ?_)
  · simp only [Set.mem_setOf_eq, mul_sub, sum_sub_distrib, ← val, sub_eq_zero]
    exact hd
  · have a1 : ∀ q < 128, (q + 128 * (c % 8)) / 128 = c % 8 ∧ (q + 128 * (c % 8)) % 128 = q := fun q h => by omega
    simp only [w, Nat.mul_add_mod, Nat.mod_eq_of_lt j1, Nat.mul_add_div (show 0 < 2 ^ y.n by positivity),
      Nat.div_eq_of_lt j1, add_zero, Nat.mul_add_div p0, Nat.div_eq_of_lt m, Nat.mod_mod, sub_ne_zero,
      (a1 _ i1).1, (a1 _ i1).2, Nat.mod_add_div]
    exact fun e => hk ((algebraMap K E4).injective e)

/-! ## The four systems -/

/-- Each line of the opening meets 2^-203, and the list of tables has 2,032 members at most. -/
theorem lines : ∀ x ∈ systems, Open.Code.Ok { code x.2 with queries := 0 } ∧
    ((2 ^ 32 + 2 ^ 31) * (code x.2).L : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 203 ∧ (code x.2).fold (2 ^ 256) ≤ 1 / 2 ^ 203 ∧
    Flat3.BoundariesOk (2 ^ 256) (1 / 2 ^ 203) x.2.pow x.2.levels (code x.2) ∧ (code x.2).L ≤ 2032 ∧ x.2.lo ≤ x.2.n := by
  decide +kernel

variable {x : ℕ × Flat3.Sys} (hx : x ∈ systems)
include hx
theorem listed_sub {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) : listed x.2 s ⊆ range (2 ^ (group x.2).kappa) := by
  have e : 2 ^ (x.2.n - x.2.lo) * 2 ^ x.2.lo = 2 ^ x.2.n := by
    rw [← pow_add]; exact congrArg _ (Nat.sub_add_cancel (lines x hx).2.2.2.2.2)
  have : 0 < 2 ^ x.2.lo := by positivity
  have : x.2.cols s ≤ 2 ^ (x.2.n - x.2.lo) := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul this).2 (by rw [Nat.succ_mul, e]; omega))
  refine (filter_subset _ _).trans (range_subset_range.2 ?_)
  rw [group, pow_add]; omega
theorem near_encard (s : ℕ) (f : Tab K) : (near x.2 s f).encard ≤ (2032 : ℕ) :=
  (listAt_encard cantor_ok (group x.2) 0 x.2.mp (lines x hx).1 _ _).trans (Nat.cast_le.2 (lines x hx).2.2.2.2.1)

/-- Two claims among nine. -/
def pad (cs : Fin 2 → Claim E4) (t : Fin 9) : Claim E4 := if h : t.val < 2 then cs ⟨t, h⟩ else ⟨0, 0, 0, 0⟩

theorem opening_doomed {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) {c : (Fin 2 → Claim E4) × E4} {f : Tab K} {ws : ℕ → ℕ → ℕ → E4}
    (hw : ∀ r t, ws 0 r t = algebraMap K E4 (f r t)) (h : ∀ a ∈ near x.2 s f, claimVal Fields.β (group x.2) (c.1 0) a +
      c.2 * claimVal Fields.β (group x.2) (c.1 1) a ≠ (c.1 0).val + c.2 * (c.1 1).val) :
    Doomed Flat3.κ (fun _ => True) ((opening x.2 s c).tree ws) := by
  obtain ⟨hc, h1, h2, hb, -⟩ := lines x hx
  have hids := listed_sub hx hs
  have hL := near_encard hx s f
  rw [← card_E4, Nat.card_eq_fintype_card] at h1 h2 hb
  set g := group x.2
  set f' : Tab K := fun r c => f r (stored c)
  have hκ : (0 : ℚ) ≤ 1 / 2 ^ 203 := by positivity
  have al (pt) : alignW g (pad c.1) c.2 pt = ∑ t : Fin 2, c.2 ^ t.val * eqPt g.logMsg (c.1 t).prow (drop (6 + g.kappa) pt) *
      Open.ext g.kappa (c.1 t).wcol (drop 6 pt) * Open.ext 6 (c.1 t).wbit pt := by
    simp [alignW, pad, Fin.sum_univ_succ, Open.ext]
  show Doomed _ _ ((Iop.after _ _).tree ws)
  rw [Local.tree_after]
  refine Flat3.doomed_bind hκ _ _ _ 0 0 (rounds_plain (near x.2 s f) hL (aff_alignW g (pad c.1) c.2)
    (by rw [← mul_div_assoc]; exact_mod_cast small (2032 * 2)) _ (fun a => bitsTab E4 Fields.β g.kappa a) _ _ _
    (fun a ha e => h a ha ?_) fun h' pt _ _ hne sl => ?_)
  · rw [val_mix (aff_alignW g (pad c.1) c.2), val_align] at e
    simpa [pad, Fin.sum_univ_succ, claimVal] using e
  show Doomed _ _ ((Iop.after _ _).tree ws)
  rw [Local.tree_after, Flat3.check_bind]
  refine doomed_check.2 fun hsl => ?_
  have hB := chance_family (near x.2 s f) (listAt_encard cantor_ok g 0 x.2.mp hc _ _)
    (fun a => {ch : E4 × E4 | ringClaim Fields.β ch sl =
      ringClaim Fields.β ch (slices Fields.β g.logMsg g.kappa (drop (6 + g.kappa) pt) (drop 6 pt) a)})
    (p := (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E4 : ℚ)) (by positivity)
    fun a ha => ring_parts Fields.β fun e => hne a ha (by rw [ext_bitsTab, ← e, al]; exact hsl.symm)
  refine doomed_draw_of _ (hB.trans (le_trans (le_of_eq ?_) h1)) fun ch hch => ?_
  · show ((code x.2).L : ℚ) * _ = _
    push_cast; ring
  show Doomed _ _ ((Iop.after (Flat3.bind _ _ _ 0) _).tree ws)
  rw [Local.tree_after]
  have hw' := aff_ringWeight (g.logMsg + g.kappa) ch
    (Open.mix g.logMsg (drop (6 + g.kappa) pt) fun b => drop 6 pt (b - g.logMsg))
  refine Flat3.doomed_bind hκ _ _ _ 0 0 ((rounds_fold cantor_ok hc hw' le_rfl ((add_zero _).trans_le h2) g.kappa
    (wordE E4 (listed x.2 s) f') _ 0 ?_ fun h' pt' _ hD => chance_le_of_none le_rfl fun _ => ?_).2 (Nat.le_add_right_of_le (by norm_num)) 0)
  · intro T hT e
    obtain ⟨a, ha, rfl⟩ := inL_group cantor_ok g 0 x.2.mp hc hids f' T hT
    refine hch ⟨a, ha, ?_⟩
    have e' : Open.val (g.logMsg + g.kappa) (fun r => ringWeight (g.logMsg + g.kappa) ch
        (Open.mix g.logMsg (drop (6 + g.kappa) pt) fun b => drop 6 pt (b - g.logMsg)) (Open.mix (g.logMsg + g.kappa) r 0))
        (flat E4 g.logMsg g.kappa a) = ringClaim Fields.β ch sl := e
    rw [val_mix hw', ← ringClaim_slices] at e'
    exact e'.symm
  · refine Flat3.boundaries_sound cantor_ok hκ _ _ 0 _ ws hc (aff_mix hw' _ pt') hb fun T hT =>
      hD T (inL_congr (F := fun r _ => ∑ col ∈ listed x.2 s, eqv g.kappa (drop g.logMsg pt') col * ws 0 r (stored col))
        (fun r j _ => ?_) hT)
    exact (sum_congr rfl fun col _ => by rw [hw]; rfl).trans (ext_wordE hids f' r _).symm

theorem follows_opening (s c) : FollowsQ (opening x.2 s c) (openSteps x.2) := by
  refine followsQ_after (fun _ => ?_) (Flat3.follows_bind' _ _ _ _)
  refine ⟨rfl, Flat3.list4_onto _, fun _ => ?_⟩
  refine followsQ_after (ss := [_]) (fun _ => ?_)
    (follows_check (follows_draw (pair_uniform el_uniform el_uniform) fun _ => follows_ret _))
  refine followsQ_after (fun _ => ?_) (Flat3.follows_bind' _ _ _ _)
  exact Flat3.follows_boundaries _ _ _ _ (lines x hx).2.2.2.1

omit hx in
theorem keeps_opening (y : Flat3.Sys) (s r₀ c) : (plan y s r₀).Keeps (opening y s c) r₀ 1 0 :=
  keeps_after (Flat3.rounds_bind _ _ _ _) fun _ _ => keeps_after (Flat3.rounds_check Flat3.rounds_draw) fun _ =>
    keeps_after (Flat3.rounds_bind _ _ _ _) fun _ =>
    Flat3.keeps_boundaries (P := plan y s r₀) _ y.levels 0 _ _ (Nat.lt_succ_of_le (Nat.zero_add _).le) (fun j c e => by
      have e : (Flat3.codes (code y) y.levels)[j]? = some c := e
      simp [plan, e]) fun j a e => by
      have e : (Flat3.starts (r₀ + (6 + (group y).kappa + (group y).logMsg) + 1 + (group y).kappa) y.levels)[j]? = some a := e
      simp [plan, e]

omit hx in
theorem follows_link (h : H.Ok) (o) : Follows (H.link A B o) ((Flat3.linkSteps A B H.toDigested).dropLast ++ [.draw two4]) := by
  have one {M : Type} (d : Decode M) : Flat3.many 1 d = [.msg d, .draw el] := rfl
  rw [Flat3.linkSteps, List.dropLast_append_of_ne_nil (by simp)]
  simp only [one, List.append_assoc, List.cons_append, List.nil_append, List.dropLast_cons₂, List.dropLast_singleton]
  refine follows_ground (pair_uniform word_uniform (pair_uniform (els_uniform _) (els_uniform _))) fun d => ?_
  refine follows_bind (fun c => ?_) (Flat3.follows_layers (by have := Flat3.sizes h; omega) _ _ _)
  have := fun H₁ H₂ (g : BotOut E4 → E4 → Link E4 × (ℕ → E4) × (ℕ → E4) × E4) => follows_bind (fun b =>
    follows_map (Flat3.follows_leaves H.wide H₁ H₂ el_uniform b) (g b)) (Flat3.follows_bottom H.r H.wide c)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this
  exact this _ _ _

omit hx in
attribute [local irreducible] Data.rounds Data.link Flat3.linkSteps Digested.roundSteps in
theorem follows_front (h : H.Ok) (y) : Follows (H.front A B y) (H.steps A B) := by
  have w (n) := pi_uniform n word_uniform
  rw [Data.steps, List.append_assoc, List.append_assoc]
  refine follows_draw (els_uniform _) fun _ => follows_send Flat3.el_onto fun _ => follows_ground
    (pair_uniform word_uniform (pair_uniform (pi_uniform _ (w _)) (pair_uniform (pi_uniform _ (w _)) (w _)))) fun _ => ?_
  exact follows_bind (fun o => follows_map (follows_link A B h o) _) (follows_rounds A B H _ _ _)

omit hx in
theorem ground_then {S T C : Type} [Fintype C] [Nonempty C] {ε : ENNReal} {g} {R : S → Prop} {R' : T → Prop} {k : C → Prot S}
    {q : S → Prot T} (hq : ∀ s, ¬ R s → Doomed ε R' (q s)) (h : Doomed ε R (ground g C k)) :
    Doomed ε R' (ground g C fun c => (k c).bind q) := by
  have e : (ground g C k).bind q = ground g C fun c => (k c).bind q :=
    congrArg (Prot.chal _ _) (funext fun c => Flat3.check_bind _ _ _)
  exact e ▸ Doomed.bind hq h

/-- The coin keeps one of two claims false, for each table of the list. -/
theorem chance_batch (s f) (c₀ c₁ : Tab K → E4) (v₀ v₁ : E4) (h : ∀ a ∈ near x.2 s f, c₀ a = v₀ → c₁ a ≠ v₁) :
    chance {u : E4 | ∃ a ∈ near x.2 s f, c₀ a + u * c₁ a = v₀ + u * v₁} ≤ 1 / 2 ^ 203 := by
  refine (chance_family _ (near_encard hx s f) (fun a => {u : E4 | c₀ a + u * c₁ a = v₀ + u * v₁})
    (p := (1 : ℕ) / (Fintype.card E4 : ℚ)) (by positivity) fun a ha => ?_).trans
    (by rw [← mul_div_assoc]; exact_mod_cast small (2032 * 1))
  refine le_trans (chance_mono fun u hu => ?_) (Inner.chance_roots (Polynomial.C (c₀ a - v₀) +
    Polynomial.C (c₁ a - v₁) * Polynomial.X) (fun e => ?_) (by compute_degree))
  · have hu : c₀ a + u * c₁ a = v₀ + u * v₁ := hu
    show Polynomial.eval u _ = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hu
  · have e0 := congrArg (Polynomial.coeff · 0) e
    have e1 := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero,
      add_zero, Polynomial.coeff_zero, Polynomial.coeff_C_succ, Polynomial.coeff_mul_X, zero_add] at e0 e1
    exact h a ha (sub_eq_zero.1 e0) (sub_eq_zero.1 e1)

omit hx in
theorem val_zero (y sp wp wb v a) : claimVal Fields.β (group y) (claim y sp wp wb 0) a =
    claimVal Fields.β (group y) (claim y sp wp wb v) a := rfl

omit hx in
attribute [local irreducible] near Data.rounds Data.link claimVal in
theorem Proof.sound : Sound := by
  intro x hx H f ws hS hn hsl hw hW
  have hl := (lines x hx).2.2.2.2.2
  have eA := Flat3.nine_small
  have eB := Flat3.five_small
  obtain ⟨-, -, -, -, n10, -⟩ := Flat3.sizes hS
  have hs : H.s + x.2.spare ≤ 2 ^ x.2.n := hsl ▸ hn ▸ hS.2.2
  have hL := near_encard hx H.s f
  rw [Local.tree_after]
  refine Doomed.bind (fun c hc => opening_doomed hx hs hw fun a ha e => hc ⟨a, ha, e⟩)
    (R := fun c => ∃ a ∈ near x.2 H.s f, claimVal Fields.β (group x.2) (c.1 0) a +
      c.2 * claimVal Fields.β (group x.2) (c.1 1) a = (c.1 0).val + c.2 * (c.1 1).val) ?_
  unfold Data.front
  refine doomed_draw_of _ ((chance_pair_le _ hL (valueAt H.n x.2) (by positivity)
    fun a ha a' ha' hne => chance_value hn hl (listed_sub hx hs) ha ha' hne).trans ?_) fun d hd v => ?_
  · refine le_trans ?_ (small (2 ^ 24 * 20))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (2032 : ℕ).choose 2 ≤ 2 ^ 24 := (Nat.choose_le_pow _ _).trans (by norm_num)
    have := Nat.mul_le_mul this (show H.n + 10 ≤ 20 from Nat.add_le_add_right n10 10)
    generalize (2032 : ℕ).choose 2 = c at this ⊢
    exact_mod_cast this
  let R (l : Link E4 × (ℕ → E4) × (ℕ → E4) × E4) : Prop := ∃ a ∈ near x.2 H.s f, valueAt H.n x.2 a d + l.2.2.2 *
    claimVal Fields.β (group x.2) (claim x.2 l.1.pl l.2.1 (eqv 6 l.2.2.1) l.1.val) a = v + l.2.2.2 * l.1.val
  have key (l : Link E4 × (ℕ → E4) × (ℕ → E4) × E4) (c₀ c₁ : Claim E4)
      (e₀ : c₀ = claim x.2 (point d) (drop H.n (point d)) (fun b => algebraMap K E4 (Fields.word (2 ^ b))) v)
      (e₁ : c₁ = claim x.2 l.1.pl l.2.1 (eqv 6 l.2.2.1) l.1.val) (e : ∃ a ∈ near x.2 H.s f, claimVal Fields.β (group x.2) c₀ a +
        l.2.2.2 * claimVal Fields.β (group x.2) c₁ a = c₀.val + l.2.2.2 * c₁.val) : R l := by
    subst e₀ e₁
    simp only [R, valueAt, val_zero _ _ _ _ v]
    exact e
  have bad (sp wp bt v') (h : ∀ a ∈ near x.2 H.s f, valueAt H.n x.2 a d = v →
      claimVal Fields.β (group x.2) (claim x.2 sp wp (eqv 6 bt) v') a ≠ v') :
      chance {u | R (onPlanes sp wp bt v', wp, bt, u)} ≤ 1 / 2 ^ 203 :=
    chance_batch hx H.s f (fun a => valueAt H.n x.2 a d)
      (fun a => claimVal Fields.β (group x.2) (claim x.2 sp wp (eqv 6 bt) v') a) v v' h
  by_cases hv : ∃ a ∈ near x.2 H.s f, valueAt H.n x.2 a d = v
  swap
  · exact ground_then (R := fun _ => False) (fun o _ =>
      (link_any (R := R) nine five o fun sp wp bt v' => bad sp wp bt v' fun a ha e _ => hv ⟨a, ha, e⟩).map
        fun l e => key l _ _ rfl rfl e) (doomed_of_false _ _)
  obtain ⟨a, ha, hv⟩ := hv
  have pass : Iop.pass 11 = 1 / 2 ^ 11 := by norm_num [Iop.pass, eighths]
  have ring := ring_sound (κ := 1 / 2 ^ 203) Flat3.nine_ok Flat3.five_ok hS
    (by linarith [show (2 : ℚ) * (1 / 2 ^ 206) ≤ 1 / 2 ^ 203 by norm_num])
    (by linarith [show (2 : ℚ) * (1 / 2 ^ 204) ≤ 1 / 2 ^ 203 by norm_num])
    (by rw [pass]; linarith [show (18 : ℚ) * (1 / 2 ^ 206) * (1 / 2 ^ 11) ≤ 1 / 2 ^ 203 by norm_num])
    (by rw [pass]; linarith [show (4095 : ℚ) * (1 / 2 ^ 204) * (1 / 2 ^ 11) ≤ 1 / 2 ^ 203 by norm_num]) (hW a ha)
  refine ground_then (fun o ho => (link_sound (R := R) nine five hS Flat3.nine_ok Flat3.five_ok le_rfl o (slot x.2 a)
    (by_contra fun e => ho fun b => (e b).elim) (fun e => ho fun _ => e) fun sp wp bt v hb =>
      bad sp wp bt v fun a' ha' e e' => ?_).map
        fun l e => key l _ _ rfl rfl e) ring
  obtain rfl : a' = a := by_contra fun hne => hd ⟨a', ha', a, ha, hne, e.trans hv.symm⟩
  rw [claim_val hl, ← hn] at e'
  exact hb e'

end Aggregate.Half
