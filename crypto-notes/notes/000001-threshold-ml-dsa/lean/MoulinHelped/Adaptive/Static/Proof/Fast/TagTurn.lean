-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagTurn`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalRare
import MoulinHelped.Adaptive.Static.Proof.Simulation.TidyBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C C' : Crowd G} {j : Party G}
  {d : Transcript G} {ε : Elt} {v : Vals}

variable (C ε) in
def turnRow : Vals := row (Pi.single C.coinAt ε)
theorem coin_place : 6 ≤ C.coinAt ∧ C.coinAt < 8 := by unfold Crowd.coinAt; split <;> decide
theorem turnRow_at : element (turnRow C ε) C.coinAt = ε := by rw [turnRow, element_row _ coin_place.2, Pi.single_eq_same]
theorem turnRow_low {m : ℕ} (h : m < 6) : element (turnRow C ε) m = 0 := by
  have := coin_place (C := C)
  rw [turnRow, element_row _ (by omega), Pi.single_eq_of_ne (by omega)]
theorem turnRow_cut : cut (48, 96) (turnRow C ε) = 0 := by
  have := coin_place (C := C)
  funext i
  refine Prod.ext ?_ ?_
  · show (if i < 48 then (turnRow C ε i).1 else 0) = 0
    split_ifs with h
    · rw [turnRow, row_fst, if_pos (by omega), Pi.single_eq_of_ne (by omega)]; simp
    · rfl
  · show (if i < 96 then (turnRow C ε i).2 else 0) = 0
    split_ifs with h
    · rw [turnRow, row_snd, if_pos (by omega), Pi.single_eq_of_ne (by omega)]; simp
    · rfl
variable (hG : G.Ok) (ok : C.t.Ok) (ht : Tests C)
include ok in
theorem turned_at (hj : j ∈ C.t.parties ∪ C.t.receivers) : (turned v C).E j = C.E j + lump C.t v j := congrArg (C.E j + ·) (fill_bump ok hj v)
include hG ok ht
theorem fit_turned (h : Fit (turned v C)) : Fit C := h.imp id fun f => by
  have e (j) (hj : j ∈ C.t.testers \ G.corrupt) : dealt (turned v C) j = dealt C j + vanishing (land C.t) j • cat (5912, 2608) 0 v := by
    rw [dealt, turned_E ok ht (mem_sdiff.1 hj).1, dealt, ← cat_smul, ← cat_add]
    simp
  change Fitted G.point (C.t.testers \ G.corrupt) (C.t.degree true) _ at f
  rw [(testers_land ok ht).2] at f ⊢
  obtain ⟨c, hc⟩ := curve_Z hG (-cut (5960, 2704) (cat (5912, 2608) 0 v)) f
  exact ⟨c, fun j hj => by
    rw [← hc j hj, e j hj, ← cutL_apply, ← cutL_apply, ← cutL_apply, map_add, map_smul, smul_neg, add_neg_cancel_right]⟩
theorem hides_turned (h : Hides s C Γ w) (hv : cut (48, 96) v = 0) {s' : State G} {w' : World G} (e : s'.fast = s.fast) (e' : w'.runs = w.runs) :
    Hides s' (turned v C) Γ w' := by
  have dr : drew s' = drew s := by funext a b; rw [drew, e]; rfl
  have nt : notes s' = notes s := by funext a; rw [notes, dr]; rfl
  have fl : filled s' (turned v C) Γ = filled s C Γ := by funext x j; rw [filled, keyGap, dr]; rfl
  have ba (j) : Barred C.base w' j = Barred C.base w j := by simp only [Barred, World.Parted, World.KeysDiffer, World.peerRun, e']
  have kg : keyGap s' = keyGap s := by funext a b c; rw [keyGap, dr]; rfl
  refine ⟨fun x j hj nb o h1 h2 => ?_, fun m => ⟨(h.make m).1, fun x j hj y a b => ?_⟩, fun m => by rw [dr, fl, kg]; exact h.hand m, fun x => by rw [fl]; exact h.test x,
    fun a f => h.prod a (fit_turned hG ok ht f), fun a => (h.stuck a).imp fun j x => ⟨x.1, ba j ▸ x.2⟩⟩
  · rw [fl]
    have t := turned_at (v := v) ok (mem_sdiff.1 hj).1
    refine h.sum x j hj (ba j ▸ nb) o (fun y hy => (h1 y hy).trans ?_) (h2.trans ?_)
    · rw [t, Pi.add_apply, lump_ne _ _ _ (by rintro rfl; simp at hy), add_zero]
    · have z : cut (48, 96) (lump C.t v j .tagTest) = 0 := by
        unfold lump; split_ifs
        · rw [Pi.single_eq_same, ← cutL_apply, map_smul, cutL_apply, hv, smul_zero]
        · exact map_zero (cutL _)
      rw [t, nt, add_sub_right_comm, Pi.add_apply, ← cutL_apply, map_add, cutL_apply, cutL_apply, z, add_zero]; rfl
  · have k : keyWithMasks (turned v C).totT = keyWithMasks C.totT := by
      unfold keyWithMasks; rw [turned_totT hG ok ht]; simp
    rw [fl, (h.make m).2 x j hj y a b, makeGap, makeGap, k]; rfl
theorem root_turned (h : RootAt s (turned (turnRow C ε) C) d) : Root (errs s C d) (C.r + ε) ∨
    C.t.receivers ≠ ∅ ∧ Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) (C.r + ε) := by
  have r : (turned (turnRow C ε) C).r = C.r + ε := by
    show wide (narrow (element ((turned (turnRow C ε) C).totT .tagTest) C.coinAt)) = wide (narrow (element (C.totT .tagTest) C.coinAt)) + ε
    rw [turned_test hG ok ht, turnRow_at, wide_narrow, wide_narrow]
  have e : errs s (turned (turnRow C ε) C) d = errs s C d := by
    show errors (C.record d _) ((drew s C.keyNo 0).getD (cut _ (C.record d _))) (_ + element (C.sums d) 0) = _
    rw [turned_record hG ok ht, turned_test hG ok ht, turnRow_low (by decide), add_zero]; rfl
  rw [RootAt, r, e] at h
  exact h.imp id fun x => ⟨x.1, hidden_turned hG ok ht x.2⟩
theorem root_chance : avg (unif Elt) (fun ε => if RootAt s (turned (turnRow C ε) C) d then 1 else 0) ≤ 192 / 2 ^ 346 := by
  have h2 := hidden_rare (x := G.point) (s := C.t.testers \ G.corrupt) (by
      rw [(testers_land ok ht).1]; exact (point_injOn hG _).mono fun _ h => (mem_sdiff.1 h).1) (fun j _ => (point_le hG j).2)
    (honest_testers hG ok ht) (dealt C) C.r
  have h1 := root_rare (C.record d C.totT) (first s C d) (element (C.totT .tagTest) 2 + element (C.sums d) 0) C.r
  simp only [ite_ind] at h1 h2 ⊢
  refine (chance_or _ _ (fun ε x => (root_turned hG ok ht x).imp id And.right) h1 h2).trans ?_
  rw [← ENNReal.add_div, show (2 : ℝ≥0∞) ^ 346 = 32 * 2 ^ 341 by norm_num, show (192 : ℝ≥0∞) = 32 * (1 + 5) by norm_num,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
omit hG ok ht

variable (good : Good s Γ g w ds) (hC : (crowds s w ds)[C.no]? = some C) (sh : Shut s C Γ)
include good in
theorem crowds_turn (e : ℕ → Vals) (m : ℕ) :
    (crowds ((shift w e).state s) ((shift w e).world w) ds)[m]? = (crowds s w ds)[m]?.map (turned (e m)) := by
  rw [crowds, virt_shift, crowds_shift good.well.owes]
include hG good hC sh in
theorem shut_undrawn {k : ℕ} (hk : k ≠ 0) : drew s C.no k = none := by
  cases e : drew s C.no k with
  | none => rfl
  | some v =>
    have m := List.mem_of_getElem? hC
    obtain ⟨h1, t, i, d, re, st, -⟩ := good.drawn m hk e
    exact absurd (some_tag hG good.well.tidy m t re (k := 2) (by decide) (st.2 ▸ lag_lt (by decide) (by have := mem_Icc.1 h1; omega))) sh.2.2
include good hC in
theorem turn_cases (v : Vals) {m : ℕ} (h : (crowds ((shift w (Pi.single C.no v)).state s) ((shift w (Pi.single C.no v)).world w) ds)[m]? = some C') :
    m = C.no ∧ C' = turned v C ∨ m ≠ C.no ∧ (crowds s w ds)[m]? = some C' := by
  rw [crowds_turn good] at h
  obtain ⟨C₀, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  by_cases c : m = C.no
  · subst c; obtain rfl := Option.some.inj (hC.symm.trans h0); exact .inl ⟨rfl, by rw [Pi.single_eq_same]⟩
  · exact .inr ⟨c, by rw [Pi.single_eq_of_ne c, turned_zero]; exact h0⟩
include good in
theorem turn_other (v : Vals) {m : ℕ} (c : m ≠ C.no) :
    (crowds ((shift w (Pi.single C.no v)).state s) ((shift w (Pi.single C.no v)).world w) ds)[m]? = (crowds s w ds)[m]? := by
  rw [crowds_turn good, Pi.single_eq_of_ne c]
  cases (crowds s w ds)[m]?
  exacts [rfl, congrArg some (turned_zero _)]
include good hC in
theorem turn_self (v : Vals) :
    (crowds ((shift w (Pi.single C.no v)).state s) ((shift w (Pi.single C.no v)).world w) ds)[C.no]? = some (turned v C) := by
  rw [crowds_turn good, hC, Pi.single_eq_same]; rfl
include hG good hC sh
theorem good_turn (ε : Elt) : let S := shift w (Pi.single C.no (turnRow C ε)); Good (S.state s) Γ g (S.world w) ds := by
  intro S
  have mC := List.mem_of_getElem? hC
  have ok := good.ok mC
  have N := good.noted
  have un {k} (hk : k ≠ 0) := shut_undrawn hG good hC sh hk
  have each {P : Crowd G → Prop} (h1 : P (turned (turnRow C ε) C)) (h2 : ∀ C' ∈ crowds s w ds, P C') : ∀ C' ∈ crowds (S.state s) (S.world w) ds, P C' :=
    fun C' h => by
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
      rcases turn_cases good hC _ hm with ⟨-, rfl⟩ | ⟨-, h⟩
      exacts [h1, h2 C' (List.mem_of_getElem? h)]
  refine ⟨?_, good.len, ⟨fun no k v h => ?_, each (N.sent C mC) N.sent, each (fun _ => ⟨fun k hk => ?_, fun m => ?_⟩) N.zero,
    each (fun m v h => absurd (N.base C mC m v h).1 (by rw [un (by decide)]; nofun)) N.base, each (N.based C mC) N.based, fun of v h => ?_⟩,
    each ?_ fun C' h => ?_⟩
  · rw [virt_shift]
    have := well_shift (ε := Pi.single C.no (turnRow C ε)) hG good.well (fun n C' h => ?_) s.fast.drawn
    · rwa [show shift (virt w s) _ = S from shift_world ..] at this ⊢
    by_cases c : n = C.no
    · subst c
      obtain rfl := Option.some.inj (hC.symm.trans h)
      rw [Pi.single_eq_same]
      exact .inr ⟨2, sh.1, by decide, fun τ hτ x => sh.2.2 ⟨τ, hτ, x⟩, ⟨by omega, by omega, by omega⟩, .inl turnRow_cut⟩
    · exact .inl (Pi.single_eq_of_ne c _)
  · refine (N.drawn no k v h).imp id fun ⟨hk, C', hC', t, i, d, re, rest⟩ => ⟨hk, C', ?_, t, i, d, re.mono fun _ => id, rest⟩
    refine (turn_other good _ fun c => ?_).trans hC'
    rw [show drew (S.state s) no k = drew s no k from rfl, c, un (by have := mem_Icc.1 hk; omega)] at h
    cases h
  · rw [turned_test hG ok sh.1, turnRow_low (by simp at hk; omega), add_zero]
    exact (N.zero C mC sh.1).1 k hk
  · rw [turned_totT hG ok sh.1, Pi.add_apply, Pi.single_eq_of_ne (by nofun), add_zero]
    exact (N.zero C mC sh.1).2 m
  · obtain ⟨C', h', m, o⟩ := N.made of v h
    exact ⟨turned _ C', List.mem_of_getElem? ((crowds_turn good _ C'.no).trans (by rw [good.at h']; rfl)), m, o⟩
  · exact (if_pos (show Tests (turned _ C) from sh.1)).symm ▸ hides_turned hG ok sh.1 (good.hid mC sh.1) turnRow_cut rfl rfl
  · have := good.hides C' h
    split_ifs at this ⊢
    exacts [⟨this.1, this.2, this.3, this.4, this.5, this.6⟩, this]
theorem bad_turn (v : Vals) : let S := shift w (Pi.single C.no v); Bad (S.state s) Γ (S.world w) ds ↔ Bad s Γ w ds := by
  intro S
  have five := shut_undrawn hG good hC sh (k := 5) (by decide)
  refine ⟨fun ⟨C', h, st, x⟩ => ?_, fun ⟨C', h, st, x⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
    rcases turn_cases good hC _ hm with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact x.elim (fun x => absurd x.2.1 sh.2.2) fun x => absurd x.1 (by rw [show drew (S.state s) (turned v C).no 5 = _ from five]; nofun)
    · exact ⟨C', List.mem_of_getElem? h, st, x⟩
  · refine ⟨C', List.mem_of_getElem? ((turn_other good _ fun c => ?_).trans (good.at h)), st, x⟩
    obtain rfl := Option.some.inj ((c ▸ good.at h).symm.trans hC)
    exact x.elim (fun x => sh.2.2 x.2.1) fun x => absurd x.1 (by rw [five]; nofun)
theorem gap_turn (v : Vals) (n : Noise G) : let S := shift w (Pi.single C.no v)
    realGap (S.state s) Γ (crowds (S.state s) (S.world w) ds) n = realGap s Γ (crowds s w ds) n := by
  intro S
  have un (k) (hk : k ≠ 0) : (drew s C.no k).isSome = false := by rw [shut_undrawn hG good hC sh hk]; rfl
  have l : loc (S.state s) (turned v C) Γ n = loc s C Γ n := by
    have u (k) : drew (S.state s) (turned v C).no k = drew s C.no k := rfl
    simp only [loc, u, un 3 (by decide), un 4 (by decide), un 5 (by decide), Bool.false_eq_true, if_false]; rfl
  have m (x) : mend (S.state s) (turned v C) Γ x = mend s C Γ x :=
    (if_neg (by rw [show drew (S.state s) (turned v C).no 5 = drew s C.no 5 from rfl, un 5 (by decide)]; nofun)).trans (if_neg (by rw [un 5 (by decide)]; nofun)).symm
  unfold realGap
  congr 1
  · funext no
    by_cases c : no = C.no
    · rw [c, turn_self good hC, hC]; exact congrArg _ l
    · rw [turn_other good _ c]; rfl
  · funext no j
    by_cases c : no = C.no
    · rw [c, turn_self good hC, hC]
      simp only [Option.elim, l, m]; rfl
    · rw [turn_other good _ c]; rfl
omit hG good hC sh
theorem turns : Turns := by
  intro G g s Γ w ds C d hG good hC sh S cs
  have ok := good.ok (List.mem_of_getElem? hC)
  refine ⟨fun ε => ⟨good_turn hG good hC sh ε, ⟨?_, (bad_turn hG good hC sh _).1⟩, ⟨_, turn_self good hC _, rfl, rfl, sh, fun i d h =>
    flow_turned hG ok sh.1 (k := 2) ⟨by omega, by omega, by omega⟩ h (by decide)⟩, fun n => ⟨gap_turn hG good hC sh _ n, funext fun m => ?_⟩⟩, ?_⟩
  · refine congrArg₂ (fun a (b : ℕ) => a + b * (1 / 2 ^ 346 : ℝ≥0∞)) (if_congr (bad_turn hG good hC sh _) rfl rfl)
      (congrArg _ (sum_congr rfl fun m _ => ?_))
    rw [crowds_turn good]
    cases (crowds s w ds)[m]? <;> rfl
  · rw [mask, mask, crowds_turn good]
    cases (crowds s w ds)[m]? <;> rfl
  · refine le_trans (le_of_eq (congrArg _ (funext fun ε => if_congr ?_ rfl rfl))) (root_chance (s := s) (d := d) hG ok sh.1)
    exact ⟨fun ⟨C', h, x⟩ => Option.some.inj ((turn_self good hC _).symm.trans h) ▸ x, fun x => ⟨_, turn_self good hC _, x⟩⟩
end MoulinHelped.Adaptive.Tags
