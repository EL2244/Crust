import RobustTables.Proof.Rate.PlanSigns
import RobustTables.Proof.Rate.Walk
import RobustTables.Proof.Rate.Pick

/-! # The mean of the second walk on a list whose coin and kits were not read -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open scoped ENNReal
namespace SignWalk
variable {p : Profile} {key : Key} {s : Faces p} {l : Listing p} {κ : Toss} {mu : Bytes}

theorem gain_le (x c) : gain' p key x c ≤ 1 := mul_le_one' (Worth.gain_le ..) (ind_le_one _)
theorem worth_le (x) : worth' p key x ≤ 1 := mean_le_one _ (gain_le x)
theorem even_pick (x) : mean pickLaw (fun c => c.elim 0 (gain' p key x)) = mean pickLaw fun c => c.elim 0 fun _ => worth' p key x := by
  obtain ⟨κ, hκ⟩ := Worth.first_law ballLaw Admitted 16
  simp only [pickLaw, Common.mean_map', firstAdmitted]
  rw [hκ, hκ, ← mul_mean_given, ← mul_mean_given, mean_const]; rfl
theorem ofReal_lowMiss (key : Key) :
    ENNReal.ofReal (lowMiss key) = mean Row.three.table fun x => mean (given ballLaw Admitted) fun c => ind (¬ NearLow key x c) := by
  rw [lowMiss, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  simp only [mean_bind', mean_pure']
theorem rate_le (h : ENNReal.ofReal 0.56 ≤ mean Row.three.table (worth p key.2)) : rate key ≤ mean Row.three.table (worth' p key) := by
  rw [rate, ENNReal.ofReal_sub _ (show 0 ≤ lowMiss key from ENNReal.toReal_nonneg), tsub_le_iff_right]
  refine h.trans (le_of_le_of_eq ?_ (congrArg _ (ofReal_lowMiss key).symm))
  rw [← mean_add]
  refine mean_mono _ fun x _ => ?_
  rw [worth, worth', ← mean_add]
  refine mean_mono _ fun c _ => ?_
  by_cases n : NearLow key x c
  · rw [gain', ind_pos n, mul_one]; exact le_self_add
  · rw [ind_pos n]; exact (Worth.gain_le ..).trans le_add_self

theorem only_walk (ps : List Position) (h : ∀ x ∈ ps, x ∈ l.positions) (i : ℕ) : Only (Look.In l) (walk' key l κ mu ps i) := by
  induction ps generalizing i with
  | nil => trivial
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    have items : Look.In l (.nonce x.attempt) ∧ Look.In l (.kit x.kit) := ⟨List.mem_flatMap.2 ⟨x, hx, by simp⟩, List.mem_flatMap.2 ⟨x, hx, by simp⟩⟩
    rw [walk']
    refine Only.bind (Only.call items.1) fun n => Only.bind (only_pickAt ..) fun o => ?_
    cases o with
    | none => trivial
    | some c =>
      refine Only.bind (Only.call items.2) fun φ => ?_
      split_ifs
      · trivial
      · exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _).map _
theorem leaves_walk (ps : List Position) (i : ℕ) : Leaves (· ≤ (ps.length : ℝ≥0∞) + 1) (walk' key l κ mu ps i) := by
  induction ps generalizing i with
  | nil => exact le_add_self
  | cons x rest ih =>
    rw [walk']
    have step {α : Type} {u : ℝ≥0∞ → Prop} (c : Reader p α) (k : α → Reader p ℝ≥0∞) (h : ∀ a, Leaves u (k a)) : Leaves u (c >>= k) := leaves_bind c h
    generalize pickAt key.1.2 l κ mu i x.commit = c
    refine step _ _ fun n => ?_
    refine step c _ fun o => ?_
    cases o with
    | none => exact le_add_self
    | some c =>
      refine step _ _ fun φ => ?_
      split_ifs
      · refine (add_le_add (worth_le _) (ind_le_one _)).trans (add_le_add_left ?_ _)
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      · refine leaves_map (u := (· ≤ (rest.length : ℝ≥0∞) + 1)) (fun a ha => ?_) (ih _)
        refine (add_le_add (worth_le _) ha).trans (le_of_eq ?_)
        push_cast [List.length_cons]; ring

variable (f : FreshPick) (ok : p.Ok) (use : Usable key) (test : KeyTest key.2) (len : mu.length = 64)
include f ok use test len in
theorem walk_le (M : ℕ) (ps : List Position) (i N : ℕ) (T : Tab (Cell.Val (p := p))) (hN : N + 35 * ps.length ≤ M) (hT : Tab.size T ≤ N)
    (sh : ∀ j, i ≤ j → T (.shift κ l j) = none) (nd : (ps.map (·.kit)).Nodup)
    (un : ∀ x ∈ ps, s.covers x.attempt ≠ none ∧ (∃ φ ∈ s.faces x.kit, φ.Small) ∧ T (.kit x.kit) = none) :
    expect key s T (walk' key l κ mu ps i) ≤ 1 + ps.length * (2 * .ofReal (M * bits 378)) := by
  induction ps generalizing i N T with
  | nil => exact (expect_pure ..).le.trans le_self_add
  | cons x rest ih =>
    obtain ⟨-, -, -, g3⟩ := worths p key.2 ok use.2.1 use.2.2 test
    obtain ⟨cov, ⟨φ, hφ, small⟩, kit⟩ := un x List.mem_cons_self
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 cov
    rw [List.length_cons] at hN
    rw [List.map_cons, List.nodup_cons] at nd
    set δ := ENNReal.ofReal (M * bits 378)
    set R : ℝ≥0∞ := rest.length * (2 * δ)
    rw [walk', expect_bind, see, via_call, fromCells, hr, Option.elim, mean_lawWith_map, cell, lawWith_call]
    refine mean_le _ fun a ha => ?_
    have e₁ := (mem_ro _ ha).1
    have s₁ : Tab.size a.2 ≤ (N + 1 : ℕ) := (ro_size _ ha).trans (by push_cast; exact add_le_add_left hT _)
    obtain ⟨fresh, frame⟩ := f p key s a.2 l κ mu i x.commit (N + 1)
    set w := worth' p key a.1.1
    have hw : w ≤ 1 := worth_le _
    rw [expect_bind]
    refine le_trans (mean_mono _ (g' := fun o => 2 * (2⁻¹ * o.1.elim 1 fun c => w + (1 - gain' p key a.1.1 c)) + R) fun o ho => ?_) ?_
    · obtain ⟨s₂, same, fit⟩ := frame o ho
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      obtain ⟨c, T₂⟩ := o
      cases c with
      | none => exact (expect_pure ..).le.trans le_self_add
      | some c =>
        have stay (z : Cell p) (h₁ : ∀ x, z ≠ .hash x) (h₂ : z ≠ .shift κ l i) (h₃ : z ≠ .nonce x.attempt) : T₂ z = T z :=
          (same z h₁ h₂).trans (e₁ ▸ update_of_ne h₃ ..)
        have k₂ (y) (hy : T (.kit y) = none) : T₂ (.kit y) = none := (stay (.kit y) (fun _ => nofun) nofun nofun).trans hy
        simp only [Option.elim]
        rw [expect_bind, see, via_call, fromCells, show s.faces x.kit = some φ from hφ, Option.elim, mean_lawWith_map, cell, lawWith_call,
          ro_none _ (k₂ _ kit), mean_map]
        have pass := g3 r a.1 φ c (fit c rfl) small
        set P : (Fp × Fp) × ℕ × ℕ → Prop := fun y =>
          (Kit.mk φ y.1 y.2).Passes .three (index p.seeds (statistic key.2 (nonceOf key.2 r a.1) c + (Kit.mk φ y.1 y.2).mask))
        refine le_trans (mean_mono _ (g' := fun y => w + ind (¬ (P y ∧ NearLow key a.1.1 c)) + R) fun y _ => ?_) ?_
        · by_cases h : P y
          · rw [if_pos h]
            exact (expect_pure ..).le.trans (le_add_right (add_le_add_right (ind_mono fun n e => n e.2) _))
          · rw [if_neg h, expect_add, ind_pos fun e : P y ∧ _ => h e.1, add_assoc]
            refine add_le_add_right (ih (i + 1) (N + 35) _ (by omega) ?_ (fun j hj => ?_) nd.2 fun z hz => ?_) _
            · refine (Tab.size_update_le ..).trans ((add_le_add_left (s₂.trans (add_le_add_left s₁ _)) _).trans (le_of_eq ?_))
              push_cast; ring
            · exact (update_of_ne (a := Cell.shift κ l j) (a' := .kit x.kit) nofun ..).trans
                ((stay (.shift κ l j) (fun _ => nofun) (by intro e; cases e; omega) nofun).trans (sh j (by omega)))
            · obtain ⟨u₁, u₂, u₃⟩ := un z (List.mem_cons_of_mem _ hz)
              exact ⟨u₁, u₂, (update_of_ne (a := Cell.kit z.kit) (a' := .kit x.kit)
                (fun e => nd.1 (Cell.kit.inj e ▸ List.mem_map_of_mem hz)) ..).trans (k₂ _ u₃)⟩
        · rw [mean_add_const, mean_add, mean_const]
          refine add_le_add_left (add_le_add_right (ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (gain_le ..)) ?_) _) _
          refine (add_le_add_left ?_ _).trans (mean_ind_add_not _ fun y => P y ∧ NearLow key a.1.1 c).le
          simp only [ind_and, mean_mul_const]
          exact mul_le_mul_left pass _
    · rw [mean_add_const, mean_mul]
      have top (c : Option Chal) : 2⁻¹ * (c.elim 1 fun c => w + (1 - gain' p key a.1.1 c)) ≤ 1 := by
        refine (mul_le_mul_right (c := 2) ?_ _).trans (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).le
        cases c with
        | none => exact one_le_two
        | some c => exact (add_le_add hw tsub_le_self).trans one_add_one_eq_two.le
      have := fresh ok use.1 len s₁ (e₁ ▸ (update_of_ne (a := Cell.shift κ l i) (a' := .nonce x.attempt) nofun ..).trans (sh i le_rfl)) _ top
      rw [mean_mul pickLaw, Walk.even hw (gain_le _) (even_pick _), mul_one] at this
      have small : ENNReal.ofReal (((N + 1 : ℕ) + 33) * bits 378) ≤ δ :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + 1 + 33 ≤ M)) (Honest.bits_pos _).le)
      refine (add_le_add_left (mul_le_mul_right (this.trans (add_le_add_right small _)) _) _).trans (le_of_eq ?_)
      rw [mul_add, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      simp only [R, List.length_cons]; push_cast; ring
end SignWalk
open SignWalk

theorem signOk : SignOk := fun p key N ok use test st => by
  have f := freshPick
  obtain ⟨-, g, -⟩ := worths p key.2 ok use.2.1 use.2.2 test
  have top (l : Listing p) (h : l.positions.length ≤ 16) (κ mu) : Leaves (· ≤ 17) (walk' key l κ mu l.positions 0) := by
    have le : (l.positions.length : ℝ≥0∞) + 1 ≤ 17 := by exact_mod_cast Nat.succ_le_succ h
    have := leaves_map (f := id) (v := (· ≤ (17 : ℝ≥0∞))) (fun a ha => ha.trans le) (leaves_walk (key := key) (l := l) (κ := κ) (mu := mu) l.positions 0)
    rwa [id_map] at this
  refine ⟨⟨fun _ => tsub_le_self, tsub_le_self, ?_⟩, ⟨(add_le_add_right st _).trans (by norm_num), fun l h => leaves_onList _ _ (top l h)⟩,
    fun l => only_onList _ _ fun _ _ => only_walk _ (fun _ h => h) _, fun s T l hT un => ?_⟩
  · have : mean Row.three.table (fun x => 1 - worth' p key x) + mean Row.three.table (worth' p key) = 1 := by
      rw [← mean_add, ← mean_const Row.three.table 1]
      exact mean_congr _ fun x _ => by rw [mean_const]; exact tsub_add_cancel_of_le (worth_le _)
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add_right (rate_le g) _).trans this.le)
  · obtain ⟨c₁, c₂, len, nd, items⟩ := un
    have kits : (l.positions.map (·.kit)).Nodup := by
      refine List.pairwise_map.2 ((List.nodup_flatMap.1 nd).2.imp fun {a b} h e => ?_)
      exact @h (.kit a.kit) (by simp) (by simp [e])
    refine (onList_le key s T (b := 1 + 16 * (2 * .ofReal ((N + 600 : ℕ) * bits 378))) hT c₁ c₂ (top l len) fun κ mu T' lm sz sh same => ?_).trans ?_
    · refine (walk_le f ok use test lm (N + 600) _ 0 (N + 3) T' (by omega) sz (fun j _ => sh j) kits fun x hx => ?_).trans ?_
      · exact ⟨(items x hx).1, (items x hx).2.1, (same (.kit x.kit) (fun _ => nofun) nofun).trans (items x hx).2.2⟩
      · gcongr; exact_mod_cast len
    · show _ ≤ 1 + stale N
      rw [add_assoc, stale]
      refine add_le_add_right ?_ _
      have b1 : bits 378 = bits 370 / 256 := by
        rw [bits, bits, show (-378 : ℝ) = -370 - (8 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]; norm_num
      have b2 : bits 512 ≤ bits 370 / 256 := b1 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have b0 := Honest.bits_pos 370
      have b3 := Honest.bits_pos 512
      rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 17, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by rw [b1]; positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [b1]; push_cast
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith [mul_le_mul_of_nonneg_left b2 this, mul_nonneg this b0.le]

end RobustTables.Rate
