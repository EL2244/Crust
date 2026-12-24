import Aggregate.Flat3.Witness.Accepts
import Aggregate.Flat3.Witness.Opening
import Aggregate.Flat3.Witness.Rounds
import Aggregate.Half.Proof.Bounds
import Aggregate.Half.Proof.Relax
open Aggregate.Flat3 Aggregate.Iop Aggregate.Iop.Fields

/-! # The half aggregate: controls -/

noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Open Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Flat.Boolean (lucky0 lucky1)
open Aggregate.Flat3 (Sys nine five F9 G5 sums nine_ok five_ok)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

/-- A table that an honest prover commits: it is a witness, it is not zero, and slots of no signer hold digits alone. -/
def Honest (y : Flat3.Sys) (H : Data) (a : Tab K) : Prop := H.Ok ∧ H.n = y.n ∧ H.slots = H.s + y.spare ∧ On (group y) (listed y H.s) a ∧
  a ≠ 0 ∧ H.Witness (slot y a) ∧ ∀ j, H.s ≤ j → Spare (slot y a j)
/-- **An honest table passes.** Some prover passes each round of the whole check with a chance above 2^-23, where the
longest nonce has 22 bits. Honest tables exist in each system, on zero matrices. -/
def Live : Prop := ∀ x ∈ systems, (∃ H a, Honest x.2 H a) ∧ ∀ H a (f : Tab K) (ws : ℕ → ℕ → ℕ → E4), Honest x.2 H a →
  Commits cm (group x.2) (listed x.2 H.s) a (fun r c => f r (stored c)) → (∀ r t, ws 0 r t = algebraMap K E4 (f r t)) →
  ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True) ((whole x.2 H).tree ws)

variable {H : Data} {z : ℕ → ℕ → W}
section
variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
theorem rows_zero (hw : H.Witness z) (hs : ∀ j, H.s ≤ j → Spare (z j)) (j i) : rows A H z j i = 0 := by
  rcases lt_or_ge j H.s with hj | hj
  · rw [rows_eq hj]
    exact sum_eq_zero fun k hk => by
      rw [gap, dif_pos (mem_range.1 hk), sub_eq_zero.2 (hw.1 j hj ⟨k, mem_range.1 hk⟩ i), map_zero, zero_mul]
  · refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (sum_eq_zero fun m _ => ?_)
    by_cases h6 : m < 6
    · refine mul_eq_zero_of_left ?_ _
      simp only [DigestRing.fac, if_neg hj.not_gt]
      split_ifs <;> first | rfl | exact neg_zero | omega
    · have : seg (Decode.blk (z j)) (m - 1) u = 0 := sum_eq_zero fun e _ => by
        rw [Decode.plane, Decode.blk, hs j hj _ (by omega)]; simp [Compact.bit]
      simp [tab, used, set, hj.not_gt, this, show ¬ m < 5 by omega, show m ≠ 5 by omega]

theorem rounds_pass (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (rA : Function.Surjective A.read)
    (rB : Function.Surjective B.read) (hS : H.Ok) (hw : H.Witness z) (hsp : ∀ j, H.s ≤ j → Spare (z j)) (t r : ℕ → F) (ρ : G) :
    ¬ Doomed lucky (Summed H z A B) (H.rounds A B t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := DigestRing.sizes hS
  have hΦ : Deg 2 fun xs => cube (last H z A r xs) 8 0 := Deg.sum _ fun u _ => deg_xs r _
  have s₂ := start_eq B H.toDigested (fun j => low (z j)) hS.2.2 ρ
  rw [sum_eq_zero (s := range 4096) (f := fun v => (_ + _) * ρ ^ v) fun v hv => by
    rw [sub_eq_zero.2 (show _ + (err H.toDigested (fun j => low (z j)) 0 v : ZMod p) = conv H.toDigested (fun j => low (z j)) 0 v from hw.2 0 v (mem_range.1 hv)),
      sub_eq_zero.2 (show _ + (err H.toDigested (fun j => low (z j)) 1 v : ZMod p) = conv H.toDigested (fun j => low (z j)) 1 v from hw.2 1 v (mem_range.1 hv))]
    simp, sub_eq_zero] at s₂
  have right := fun o => summed_right (H := H) (z := z) (A := A) (o := o) hB h4 hn
  generalize (digits G H.toDigested fun j => low (z j)) = D at s₂ right
  have first := both_pass (g := none) rA rB (by simp) (keeps_slots hΦ t)
    (keeps_plain (deg_onPlaces (n := H.n) (T := H.factor B ρ) (T' := D))) H.n 0 0
  have s₁ : cube (fun q => both H.n t q * cube (last H z A r q) 8 0) H.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [last_bool hs r (mem_range.1 hj)]
    simp [rows_zero hw hsp]
  beta_reduce at first
  rw [s₁, ← s₂] at first
  refine nd_bind (fun a ha => ?_) first
  rw [cube_zero, cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha.1, ha.2]
  refine nd_bind (fun b hb => ?_) (both_pass (g := none) rA rB (by simp) (keeps_plain (deg_xu (H := H) (z := z) (A := A) r a.1.2))
    (keeps_plain (deg_onDigits (n := H.n) (T := H.factor B ρ) (T' := D) a.2.2)) 8 0 0)
  rw [cube_zero, cube_zero] at hb
  rw [hb.2]
  refine nd_bind (fun c hc => ?_) (digits_pass rB (keeps_plain ((deg_yg (n := H.n) (T := H.factor B ρ) a.2.2 b.2.2).mul
    (deg_yg (n := H.n) (T := D) a.2.2 b.2.2))) 4 0)
  let w (m : ℕ) := if m < 5 then H.weight A r a.1.2 b.1.2 m else 32 * H.weight A r a.1.2 b.1.2 (m + 1)
  let o : Sums F G := ⟨0, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
  let v : Fin (2 ^ H.r) → Fin (A.d + B.d) → Word := fun y t =>
    ⟨_, (sums_le A B hS hA hB o z y t).trans_lt (by norm_num)⟩
  have hv : Summed H z A B ⟨fun y t => (point (point v y) t).val, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩ :=
    fun y hy t ht => by
      simp only [point, dif_pos hy, dif_pos ht, v]
      rfl
  have l := summed_left hA h4 hn hv
  have l' := right _ hv
  dsimp only at l l'
  refine nd_send v (nd_check ?_ (nd_check ?_ fun e => e hv))
  · rw [l, hb.1, last_eq hs]; ring
  · rw [l', hc, cube_zero]; rfl

end

theorem link_pass (h : H.Ok) {o : Sums F9 G5} (hs : Summed H z nine five o) : ¬ Doomed lucky
    (fun l : Inner.Link E4 × (ℕ → E4) × (ℕ → E4) × E4 => ∃ sp, l.1 = onPlanes sp l.2.1 l.2.2.1 l.1.val ∧ Flat3.OnBlock H.n l.1 z) (H.link nine five o) := by
  replace hs : ∀ y < 2 ^ H.r, ∀ t < nine.d + five.d, o.V y t = sums H.toDigested (H.power nine five o) z y t := hs
  unfold Data.link
  generalize H.power nine five o = e at *
  refine Boolean.nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun d => ?_
  simp only [zero_add]
  refine Flat3.trees_pass h lucky0 (by rw [Link.card4]; norm_num) (sum_congr rfl fun i hi => congrArg _
    (prod_congr rfl fun t ht => by rw [hs i (mem_range.1 hi) t (mem_range.1 ht)])) fun b hb => ?_
  refine nd_bind (R := fun _ => True) (fun x _ e => doomed_ret.1 e ⟨_, rfl, (Flat3.onBlock_bits h z b).2 hb.1⟩)
    (Flat3.leaves_live ?_ hb.2.2)
  simpa only [← prod_range_add] using hb.2.1

theorem pad_val (g : Inner.Group) (cs : Fin 2 → Inner.Claim E4) (u : E4) (a : Tab K) :
    ∑ t : Fin 9, u ^ t.val * claimVal Fields.β g (pad cs t) a = claimVal Fields.β g (cs 0) a + u * claimVal Fields.β g (cs 1) a := by
  have z : claimVal Fields.β g (⟨0, 0, 0, 0⟩ : Inner.Claim E4) a = 0 := by simp [claimVal]
  simp [pad, Fin.sum_univ_succ, z]

theorem opening_pass {x} (hx : x ∈ systems) {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) {a f : Tab K} {ws : ℕ → ℕ → ℕ → E4}
    (ha : On (group x.2) (listed x.2 s) a) (h0 : a ≠ 0) (hf : Commits cm (group x.2) (listed x.2 s) a fun r c => f r (stored c))
    (hw : ∀ r t, ws 0 r t = algebraMap K E4 (f r t)) (c : (Fin 2 → Inner.Claim E4) × E4)
    (hc : ∀ t, claimVal Fields.β (group x.2) (c.1 t) a = (c.1 t).val) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True) ((opening x.2 s c).tree ws) := by
  have hb := (lines x hx).2.2.2.1
  have hids := listed_sub hx hs
  rw [← card_E4, Nat.card_eq_fintype_card] at hb
  have hδ : (0 : ℚ) ≤ 1 / 2 ^ 23 := by positivity
  have hQ : (1 / 2 ^ 23 : ℚ) < 1 - 3 / Fintype.card E4 := by rw [Link.card4]; norm_num
  let g := group x.2
  have hal := aff_alignW g (pad c.1) c.2
  show ¬ Doomed _ _ ((Iop.after _ _).tree ws)
  rw [Local.tree_after, show (c.1 0).val + c.2 * (c.1 1).val = Open.val (0 + (6 + g.kappa + g.logMsg))
      (fun r => alignW g (pad c.1) c.2 (Open.mix (0 + (6 + g.kappa + g.logMsg)) r 0))
      (fun v => if v < 2 ^ (6 + g.kappa + g.logMsg) then bitsTab E4 Fields.β g.kappa a v else 0) by
    rw [zero_add, val_mix hal, Open.Live.val_congr _ (T' := bitsTab E4 Fields.β g.kappa a) fun v hv => if_pos hv, val_align,
      ← hc 0, ← hc 1]
    exact (pad_val _ _ _ _).symm]
  refine mt (Flat3.rounds_of_bind hδ _ _ _ 0 0) (Open.Live.rounds_live hδ hQ 0 hal _ _ 0 0 _
    (fun v hv => if_neg (by rw [zero_add] at hv; exact not_lt.2 hv)) fun pt _ _ _ _ => ?_)
  refine nd_send (slices Fields.β g.logMsg g.kappa (drop (6 + g.kappa) pt) (drop 6 pt) a) ?_
  show ¬ Doomed _ _ ((Iop.after _ _).tree ws)
  rw [Local.tree_after, Flat3.check_bind]
  refine nd_check ?_ (Open.Live.draw_live hδ hQ _ fun ch => ?_)
  · dsimp only
    rw [Open.val_zero, Open.Live.ext_foldAll, ← ext_bitsTab]
    exact congrArg₂ (· * ·) (by simp [alignW, pad, Fin.sum_univ_succ, Open.ext, g])
      (sum_congr rfl fun v hv => by simp only [if_pos (mem_range.1 hv)]; rfl)
  show ¬ Doomed _ _ ((Iop.after (Flat3.bind _ _ _ 0) _).tree ws)
  have haff := aff_ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg (drop (6 + g.kappa) pt) fun b => drop 6 pt (b - g.logMsg))
  rw [Local.tree_after, ringClaim_slices, ← val_mix haff 0]
  refine mt (Flat3.rounds_of_bind hδ _ _ _ 0 0) (Open.Live.rounds_live hδ hQ _ haff _ _ 0 0 _ (fun u hu => if_neg (not_lt.2 hu))
    fun pt' _ _ _ hz => Flat3.boundaries_live cantor_ok hδ hQ _ _ 0 _ ws _ hb
      (fun g hg => one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num)
        ((by decide : ∀ x ∈ systems, ∀ g ∈ x.2.pow, g < 23) x hx g hg))) (aff_mix haff _ pt') (Open.Live.sized_foldAll _ _ _ _)
      (hz (Open.Live.flat_ne_zero hids ha h0)) rfl fun r hr => ?_)
  exact (sum_congr rfl fun col _ => by rw [hw]).trans (Flat3.row_flat hids ha hf pt' hr)

theorem live : Live := fun x hx => by
  have hl := (lines x hx).2.2.2.2.2
  refine ⟨?_, fun H a f ws ⟨hS, hn, hsl, on, h0, hw, hsp⟩ hf hws => ?_⟩
  · let a : Tab K := fun c k => if c = 0 ∧ k = 0 then 1 else 0
    have zero (j i) (h : j ≠ 0 ∨ i ≠ 7168) : slot x.2 a j i = 0 := by
      unfold slot
      split_ifs with hi
      · have p0 : 0 < 2 ^ x.2.lo := by positivity
        simp only [a]
        rw [if_neg fun e => ?_]
        · simp [wordNat, Iop.bit]
        have e1 := Nat.div_add_mod j (2 ^ x.2.lo)
        have e2 := (Nat.mul_eq_zero.1 (Nat.add_eq_zero_iff.1 e.2).2).resolve_left p0.ne'
        rw [show j / 2 ^ x.2.lo = 0 by omega, (Nat.add_eq_zero_iff.1 e.2).1] at e1
        omega
      · rfl
    obtain ⟨h1, h2, h3⟩ := (by decide : ∀ x ∈ systems, ((x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧
      1 + (if decide (x.2.spare ≠ 0) then 10 else 0) ≤ 2 ^ x.2.n) ∧
      (1 + if decide (x.2.spare ≠ 0) then 10 else 0) = 1 + x.2.spare ∧ 0 ∈ listed x.2 1) x hx
    refine ⟨⟨⟨⟨x.2.n, x.2.r, 1, 0, 0, 0⟩, x.2.spare ≠ 0, 0, 0⟩, 0, fun _ _ _ => -16 * 523777⟩, a, ⟨h1.1, le_rfl, h1.2⟩, rfl, h2,
      fun c k h => if_neg fun e => ?_, fun e => by simpa [a] using congrFun₂ e 0 0, ⟨fun j _ k i => ?_, fun h v _ => ?_⟩,
      fun j hj i _ => zero j i (.inl (by show j ≠ 0; have : 1 ≤ j := hj; omega))⟩
    · rw [e.1, e.2] at h
      exact h.elim (· h3) (Nat.two_pow_pos _).not_ge
    · have : ∀ u, seg (Decode.blk (slot x.2 a j)) (5 + k) u = 0 := fun u => sum_eq_zero fun e _ => by
        rw [Decode.plane, Decode.blk, zero _ _ (.inr (by omega))]; simp [Compact.bit]
      simp only [this, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, Flat.transform_form]
      exact (sum_eq_zero fun u _ => mul_eq_zero_of_left (by decide +kernel) _).symm
    · have : ∀ f w, digit7 (Decode.blk (low (slot x.2 a (1 + f)))) w = 0 := fun f w => sum_eq_zero fun e _ => by
        rw [Decode.plane, Decode.blk, low, zero _ _ (.inl (by omega))]; simp [Compact.bit]
      simp [this]
  have hs : H.s + x.2.spare ≤ 2 ^ x.2.n := hsl ▸ hn ▸ hS.2.2
  rw [whole, Local.tree_after]
  refine nd_bind (fun c hc => opening_pass hx hs on h0 hf hws c hc) (mt (Doomed.mono
    (ENNReal.ofReal_le_ofReal (by norm_num) : _ ≤ lucky) fun _ h => h) ?_)
  refine BoolProof.nd_all lucky0 lucky1 fun d => nd_send (valueAt H.n x.2 a d) (nd_nonce (by norm_num) fun e =>
    nd_bind (fun o ho => nd_bind (fun l ⟨sp, e1, e2⟩ h => doomed_ret.1 h fun t => ?_) (link_pass hS ho))
      (rounds_pass nine_ok five_ok Flat3.nine_onto Flat3.five_onto hS hw hsp _ _ _))
  fin_cases t
  · exact (val_zero _ _ _ _ _ _).symm
  · show claimVal _ _ (claim x.2 l.1.pl l.2.1 (eqv 6 l.2.2.1) l.1.val) a = l.1.val
    rw [claim_val hl, ← hn]
    rw [e1] at e2 ⊢
    exact e2

/-- A control on the lines: with one bit less of grinding at any one boundary, a system misses 2^-203. -/
theorem lines_tight : ∀ x ∈ systems, ∀ l ∈ List.range x.2.pow.length,
    ¬ Flat3.BoundariesOk (2 ^ 256) (1 / 2 ^ 203) (x.2.pow.modify l (· - 1)) x.2.levels (code x.2) := by
  decide +kernel

/-! ## The check accepts on some values of the hash -/

set_option maxRecDepth 100000 in
theorem ball_ends : Fips204.Twin.hash (List.replicate 1952 0) 64 (fun tr => Fips204.Twin.hash (tr ++ []) 64 fun mu =>
    Fips204.Twin.hash (mu ++ List.replicate 768 0) 48 fun ct =>
      Fips204.Twin.ball Fips204.ml65 Fips204.Twin.zetasN ct fun _ => true) = true := by decide +kernel

open Aggregate.Flat3.Live in
theorem can_whole {b y} (hm : (b, y) ∈ systems) (H : Data) : Can (fun _ => True) (whole y H) := by
  obtain ⟨h1, h2, h3, h4⟩ := (by decide +kernel : ∀ x ∈ systems, x.2.pow.length = x.2.levels.length + 1 ∧
    (∀ g ∈ x.2.pow, g < 64) ∧ (∀ c ∈ Flat3.codes (code x.2) x.2.levels, 0 < c.queries ∧ 5 ≤ c.n) ∧
    ∀ l ∈ x.2.levels, 0 < l.fold ∧ l.fold ≤ 5) _ hm
  refine can_after (Q := fun _ => True) (fun c _ => can_after (fun o ho => ?_)
    (m_ones 1 0 0 0 _ _ _ (fun b _ h => by omega) fun e => by omega)) ?_
  · exact ⟨0, can_after (Q := fun _ => True) (fun ch _ => can_after (fun o _ => can_boundaries _ _ _ _ h1 h2 h3 h4)
      (m_ones 1 _ 0 0 _ _ _ (fun b _ h => by omega) fun e => by simp [group] at e))
      (m_check (by rw [ho.1]; simp) (m_draw 0 (m_ret trivial)))⟩
  refine m_draw 0 (m_send 0 (m_ground (by norm_num) 0 (m_bind (Q := fun _ => True) (fun o _ =>
    m_bind (Q := fun _ => True) (fun _ _ => m_ret trivial) ?_) ?_)))
  · refine m_ground (by norm_num) (0, 0) ?_
    exact m_bind (fun c h => m_bind (fun b hb => m_bind (fun _ _ => m_ret trivial) (m_leaves _ _ _ _ hb)) (m_bottom _ _ c h))
      (m_layers _ _ _ _ (point0 _))
  · refine m_bind (fun a _ => m_bind (fun b _ => m_bind (fun c hc => ?_) (m_digit _ _ (by simp))) (m_both _ _ _)) (m_both _ _ _)
    exact m_send _ (m_check ((m_rows H.r _).choose_spec.1 _) (m_check (by rw [hc, (m_rows H.r _).choose_spec.2, mul_zero])
      (m_ret trivial)))

open Aggregate.Flat3.Live Aggregate.Flat3 in
theorem accepts : Accepts := by
  refine ⟨⟨⟨⟨⟨[List.replicate 1952 0], {0}, fun _ => [], true⟩, List.replicate 1920 0⟩, fun _ => List.replicate 768 0⟩,
    ⟨by decide, singleton_nonempty 0, singleton_subset_iff.2 (mem_range.2 one_pos), fun pk h => ?_⟩,
    fun a ha b hb _ => (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm, List.length_replicate,
    fun i hi => ⟨List.length_replicate, ?_⟩⟩, fun T x ⟨h1, h2, h3, h4⟩ => ?_⟩
  · obtain rfl := List.mem_singleton.1 h
    obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec Flat.Live.matrix_ends
    exact ⟨List.length_replicate, _, by
      rw [show (Fips204.pkDecode Fips204.ml65 (List.replicate 1952 0)).1 = List.replicate 32 0 by rw [Fips204.pkDecode]; decide +kernel, hA]; rfl⟩
  · obtain rfl := mem_singleton.1 hi
    have h := ball_ends
    simp only [Fips204.Twin.hash_eq] at h
    obtain ⟨c, -, e, -⟩ := Fips204.Twin.ball_spec h
    exact Option.isSome_iff_exists.2 ⟨c, challenge_of (by decide) e⟩
  obtain ⟨y, hy⟩ : ∃ y, Half.systems.lookup x.byte.val = some y := by
    unfold Shown.byte Flat3.byte; split_ifs <;> exact ⟨_, rfl⟩
  have hm := Half.mem_of_lookup hy
  have hc : x.ct.length = y.digestWords := by
    rw [h3, (Half.byte_facts h1 hy).2, Sys.digestWords]
    by_cases h : y.spare = 0 <;> simp [h]
  obtain ⟨-, q1, q2, -⟩ := Half.shapes _ hm
  have ok := data_ok (T := T) h1 hy (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j)) (fun j => x.w₁ (x.index j)) x.ct
  obtain ⟨ws, U, _, h⟩ := t_play (p := trees y #x.signers) (r := 0) (gs := grindsOf y) (follows_whole hm ok) (can_whole hm _)
    (_root_.Aggregate.Flat3.fit_of _ q1) ((by decide +kernel : ∀ x ∈ Half.systems, (grindsOf x.2).length = rounds (before x.2 ++ Half.openSteps x.2)) _ hm)
    (by have : WordReading.rounds (before y ++ Half.openSteps y) ≤ 400 := q2; omega)
  obtain ⟨_, t1, a1, rfl, b1, c1⟩ := t_recv (U := U) (r := 0) (List.replicate 10 0) List.length_replicate
    ⟨⟨x.byte, none, 0, x.known 0⟩, List.replicate 10 0 ++ ws, fun _ _ => none, fun _ => none⟩ _ rfl rfl
  obtain ⟨_, t2, a2, -, b2, -⟩ := h U (fun _ _ _ => rfl) t1 [] (by simpa using b1) c1
  refine (Outer.ends_named Half.core (·.2.hashes) cv (x := (T, x)) (π := List.replicate 10 0 ++ ws) ⟨fun c => some (Live.hash U c.2), (0 : Val),
    rfl, U 0, rfl, ends_keyed _ _ ?_⟩).imp fun _ h => ⟨_, h⟩
  show Outer.Ends _ (Half.verify T x _ 0) True
  unfold Half.verify
  rw [hy, Option.elim_some, if_pos ⟨h1, h2, hc, h4⟩]
  refine ends_bind'.2 ⟨some ((), t2), yields_bind.2 ⟨_, t1, a1, ?_⟩, by simp [Outer.Ends, pure]⟩
  simp only [zeros_getD]
  exact yields_bind.2 ⟨_, t2, a2, yields_need.2 ⟨b2, rfl⟩⟩

end Aggregate.Half
