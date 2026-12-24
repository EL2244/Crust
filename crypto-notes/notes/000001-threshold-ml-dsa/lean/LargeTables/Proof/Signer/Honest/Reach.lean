import LargeTables.Proof.Signer.Honest.Run
import MoulinTables.Proof.Honest.Reach

/-! # One point at which all tests pass, and its values in the supports of the ideal steps -/
noncomputable section
namespace LargeTables.Signer.Honest
open MoulinTables
open MoulinTables.Honest (still still_int quiet digits_near four_small small_digit app_offset ranked_zero firstRank_zero point mem_indep
  zero_table level_mem circle_mem zero_ratio)
open Common Common.KeyOnly Common.Gauss Function Classical
open Finset hiding image
open MoulinCores (Chal bits commitment Valid signature)
open Moulin (Digits phase bucket offsetBy column ranked score)
variable {p : Profile}

/-- At this point the offset of rank 0 is number 0, and its candidate is 0. -/
theorem quiet_candidate (hp : p.rank = ranked) {r : ℕ} {A : Mat} {μ : Vec 5 Fq} {d : List (Vec 6 Fq)} (hT : digitError r d.length ≤ 40000)
    (hd : d.sum = (quiet A μ).2) {w : Digits} (hw : w = committed r A (quiet A μ).1 d) :
    p.base.chosen A w still 0 = 0 ∧ p.base.candidate A w still 0 = 0 := by
  have small (i) : ∃ m : ℤ, |m| ≤ 104 ∧ offsetBy A (w + phase (A.app (modq still.int))) 0 i = m := by
    obtain ⟨ε, hε, e⟩ := digits_near r i d
    rw [digitError] at hT
    rw [offsetBy, hw, committed]
    refine four_small _ _ _ _ i (ε := ε) ?_ (hε.trans (by omega))
    have o := congrFun (app_offset A 0) i
    have z : A.app (quiet A μ).1 i = -A.app (offset 0) i - A.app μ i := by
      rw [quiet, app_sub, ← zero_sub, app_sub, app_zero]; simp
    simp only [Pi.add_apply] at o ⊢
    rw [e, hd, z, still_int, app_zero, add_assoc, ← o, quiet]; simp only [Pi.zero_apply]; ring
  have r0 : p.base.chosen A w still 0 = 0 := by
    show p.rank A _ 0 = 0
    rw [hp]
    exact ranked_zero (sum_eq_zero fun i _ => by obtain ⟨m, a, b⟩ := small i; rw [(small_digit a b).2]; rfl)
  refine ⟨r0, funext fun i => ?_⟩
  obtain ⟨m, a, b⟩ := small i
  show bucket (offsetBy A _ (p.base.chosen A w still 0)) i = 0
  rw [r0]; exact (small_digit a b).1

section
variable (hp : p.rank = ranked) {r : ℕ} {H : Bytes → Out} {key : Key} {V : Vault p} {l : Listing p} {x : Position}
  {d : List (Vec 6 Fq)} (hT : digitError r d.length ≤ 40000) (hd : d.sum = (quiet key.1.2 (V.masks x.attempt)).2)
  (hw : x.commit = committed r key.1.2 (quiet key.1.2 (V.masks x.attempt)).1 d)
include hp hT hd hw
theorem quiet_chal : chalAt H key l x still 0 = sampleInBall (H (commitment H key.pub.pk l.msg 0)) := by
  rw [chalAt, hashAt, (quiet_candidate hp hT hd hw).2]
theorem quiet_rank (hc : Admitted (sampleInBall (H (commitment H key.pub.pk l.msg 0)))) : firstRank (chalAt H key l x still) = some 0 :=
  firstRank_zero (by rwa [quiet_chal hp hT hd hw])
/-- The tests of the format hold. -/
theorem quiet_formed (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) : let s := quiet key.1.2 (V.masks x.attempt)
    Formed key V (digitError r d.length) x (chalAt H key l x still 0) s (sigAt H key V l x still 0 s) := by
  intro s
  obtain ⟨r0, c0⟩ := quiet_candidate hp hT hd hw
  set c := chalAt H key l x still 0 with hc
  have z : V.masks x.attempt + modq (scale c key.2.1) + s.1 + modq still.int + offset 0 = modq (scale c key.2.1) := by
    rw [still_int]; simp only [s, quiet]; abel
  have σ : sigAt H key V l x still 0 s = signature key.pub (hashAt H key l x still 0) c 0 (modq (scale c key.2.1)) := by
    rw [sigAt, MoulinTables.Profile.assemble, ← hc]
    exact congrArg₂ _ c0 (by rw [show p.base.chosen key.pub.1.2 x.commit still 0 = 0 from r0]; exact z)
  have gap : size (centred (modq (scale c (low key.pub.2) - scale c key.2.2))) ≤ 200704 + 196 :=
    (size_centred_modq _).trans ((size_sub_le _ _).trans (add_le_add (size_scale_challenge_int _ (size_low_le _)) (size_scale_challenge_int _ h2)))
  have low0 : size (lowBits 0) = 0 := Nat.le_zero.1 (size_le_iff.2 fun i => (by decide +kernel : (decompose 0).2.natAbs ≤ 0))
  have high0 : highBits 0 = 0 := funext fun i => (by decide +kernel : useHint false 0 = 0)
  rw [σ]
  refine ⟨((size_centred_modq _).trans (size_scale_challenge_int _ h1)).trans_lt (by norm_num), ?_, ?_⟩
  · rw [show s.2 - key.1.2.app (V.masks x.attempt) = 0 from sub_self _, sub_zero]; omega
  · have e := point key c 0 0 0 0 0
    simp only [app_zero, add_zero, zero_add, sub_zero] at e
    have hb := highBits_stable (w := 0) (s := modq (scale c (low key.pub.2) - scale c key.2.2)) (by omega)
    rw [zero_add, high0, ← e] at hb
    have : (signature key.pub (hashAt H key l x still 0) c 0 (modq (scale c key.2.1))).h = fun _ => false := funext fun i => by
      simp only [signature, decide_eq_false_iff_not, not_not]; exact congrFun hb i
    rw [this]; simp [weight]
end

/-! ## Commit -/
theorem dev_ne (ok : p.Ok) : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := by
  obtain ⟨-, -, a, b⟩ := ok.widths
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  exact ⟨fun e => by rw [e] at a; nlinarith, fun e => by rw [e] at b; nlinarith⟩
theorem honest_member {S C : Finset p.Party} (h : p.f + 1 ≤ #S) (hC : #C ≤ p.f) : ∃ j, j ∈ S ∧ j ∉ C :=
  exists_mem_notMem_of_card_lt_card (by omega)
/-- Each total noise is possible. -/
theorem commit_reaches (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (y : Pair) :
    ((modq y.1 - V.masks a, modq y.2 + key.1.2.app (V.masks a)), V) ∈ (Vault.answer key (.commit a C s) V).support := by
  choose g hg using fun i => honest_member (S := p.wide a i) (((ok.panels a).1 i).symm ▸ ok.sizes.2.1) hC
  choose g' hg' using fun i => honest_member (S := p.narrow a i) (((ok.panels a).2 i).symm ▸ ok.sizes.2.2) hC
  let z (j : p.Party) : Pair := (fun i => if j = g i then y.1 i else 0, fun i => if j = g' i then y.2 i else 0)
  have total : ∑ j, z j = y := Prod.ext (funext fun i => by simp [z, Prod.fst_sum]) (funext fun i => by simp [z, Prod.snd_sum])
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨z, LowBits.mem_support_each.2 fun j => ?_, (PMF.mem_support_pure_iff _ _).2 (by rw [total])⟩
  split_ifs with h
  · refine (PMF.mem_support_pure_iff _ _).2 (Prod.ext (funext fun i => if_neg ?_) (funext fun i => if_neg ?_))
    · rintro rfl; exact (hg i).2 h
    · rintro rfl; exact (hg' i).2 h
  · refine mem_indep (fun i => ?_) fun i => ?_ <;> split_ifs with m
    · exact mem_support_gauss (dev_ne ok).1 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg i).1))
    · exact mem_support_gauss (dev_ne ok).2 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg' i).1))
/-- Beside each noise of the corrupt parties, the sums of the point are possible. -/
theorem commit_quiet (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (help : Pair) :
    ∃ e : Sums, (e, V) ∈ (Vault.answer key (.commit a C s) V).support ∧ e + (modq help.1, modq help.2) = quiet key.1.2 (V.masks a) :=
  ⟨_, commit_reaches ok hC key a s V (centred (-offset 0) - help.1, -help.2), by
    simp only [quiet, modq_sub, modq_neg, modq_centred, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> abel⟩
theorem nonce_reaches (key : Key) (a : Name) (V : Vault p) :
    ((), { V with nonces := update V.nonces a 0, masks := update V.masks a 0 }) ∈ (Vault.answer key (.nonce a) V).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_table, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩

/-! ## A kit that passes, and one that refuses -/
theorem bits_small (x : ℝ) (h : 7 ≤ x) : bits x ≤ 0.01 :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two (show -x ≤ -7 by linarith)).trans (by rw [Real.rpow_neg two_pos.le]; norm_num)
theorem margin_le : margin ≤ 0.02 := by
  obtain ⟨c0, c1⟩ := circle_mem; obtain ⟨l0, l1⟩ := level_mem
  have b := bits_small 30 (by norm_num); have b0 : 0 < bits 30 := Real.rpow_pos_of_pos two_pos _
  have u : (lead : ℝ) < 2 ^ 64 * (Row.three.level + bits 30) / Row.three.circle + 1 := Nat.ceil_lt_add_one (by positivity)
  have := mul_lt_mul_of_pos_left u (show 0 < Row.three.circle by linarith)
  rw [mul_add, mul_div_cancel₀ _ (by linarith)] at this
  rw [margin, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith
/-- An event of a chance between 0 and 1 may hold and may fail. -/
theorem either {α : Type} {μ : PMF α} {G : Set α} (lo : 0 < (μ.toOuterMeasure G).toReal) (up : (μ.toOuterMeasure G).toReal < 1) (pass : Prop) :
    ∃ y ∈ μ.support, (y ∈ G ↔ pass) := by
  by_contra none
  by_cases h : pass
  · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun y a g => none ⟨y, a, iff_of_true g h⟩)] at lo
    simp at lo
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y a => by_contra fun g => none ⟨y, a, iff_of_false g h⟩] at up
    simp at up
/-- At the nonce zero and a fit challenge, a new kit may pass and may refuse. -/
theorem kit_reaches (hv : Verdict) (key : Key) {c : Chal} (hc : Fit c) (hs : ShortShift (shift c key.2)) (κ : Name) (V : Vault p) (pass : Prop) :
    ∃ k : Kit, ((), { V with kits := update V.kits κ k }) ∈ (Vault.answer key (.kit κ) V).support ∧
      (k.Passes (index (statistic key.2 0 c + k.mask)) ↔ pass) := by
  have b (x : ℝ) (h : 0 < x) : 0 < bits x ∧ bits x < 1 := ⟨Real.rpow_pos_of_pos two_pos _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩
  obtain ⟨⟨-, top⟩, rest⟩ := (hv key.2 0 c hc hs).2 0
  obtain ⟨l0, l1⟩ := level_mem; obtain ⟨c0, c1⟩ := circle_mem; obtain ⟨θ0, θ1⟩ := zero_ratio hs
  have mg := margin_le
  obtain ⟨up, lo, -⟩ := rest (by
    have := bits_small 14 (by norm_num)
    simp only [Row.farEnd, widest, Row.top, Row.cells, Row.k₀]; norm_num; linarith)
  replace lo := lo (by linarith [bits_small 15 (by norm_num)])
  have e1 : Real.exp (-Row.three.level) ≤ 0.7 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp Row.three.level]
  have e4 := mul_le_mul (mul_le_mul (top.trans e1) (Real.exp_le_one_iff.2 θ1) (Real.exp_pos _).le (by norm_num))
    (add_le_add_right (bits_small 40.4 (by norm_num)) 1) (by linarith [(b 40.4 (by norm_num)).1]) (by norm_num)
  obtain ⟨y, hy, e⟩ := either (lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.2 (b 40.4 (by norm_num)).2)) lo)
    (lt_of_le_of_lt up (by linarith)) pass
  obtain ⟨U, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨E, hE, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  refine ⟨_, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨U, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
      ⟨E, hE, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩, (PMF.mem_support_pure_iff _ _).2 rfl⟩, Iff.trans (iff_of_eq (congrArg _ (congrArg _ ?_))) e⟩
  simp only [Kit.mask]; ring

end LargeTables.Signer.Honest
