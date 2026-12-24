import Block.Proof.Core.Seed
import Block.Sets.Statement
import Block.Sets.Proof.Core.Check
/-! # The calls `oracle` and `seed` -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps}

theorem step_oracle (z : Oracle) : Step (.oracle z) := fun O Q => by
  have hr (p u) : real O Q (.oracle z) (p, u) = PMF.pure (O z, p, u) := rfl
  have hb (J : Joint) : both O Q (.oracle z) J = PMF.pure (O z, J) := PMF.pure_map ..
  refine ⟨fun J _ ν G h => couples_of_refused O Q J ν h _ (hr _) (hb J), fun J F r m => ?_, fun p u u' a G h => ?_⟩
  · rw [hb] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨F, (add_zero _).le⟩
  · rw [hr, hr, mean_pure, mean_pure]; exact h.agree _ _ _ _ a

variable {sid : ℕ} {D : Auth} {sd : LateSeed} {τ : Finset F} {gen : Bool}
theorem real_seed {p : Public} (h : p.keying sid = some (gen, .started)) (u : Secrets) :
    real O Q (.seed sid D sd τ) (p, u) = let x := u.keying sid; let δ := (x.total u.s).seedCheck gen sd D
      let g := O (.weights (label sid) sd)
      PMF.pure (if Cancels Q τ δ then (some (δ, some ((x.total u.s).opened gen g (O (.expandA sd.rho)),
        listing g (modq x.wide.1, fun l => x.wide.2 l))), p.stage sid gen (.seeded sd), u)
      else (some (δ, none), p.stage sid gen .ended, u)) := by
  simp only [real, answer, h]
  split_ifs <;> rfl
theorem real_seed_no {p : Public} (h : ∀ g, p.keying sid ≠ some (g, .started)) (u : Secrets) :
    real O Q (.seed sid D sd τ) (p, u) = PMF.pure (none, p, u) := by
  simp only [real, answer]; rfl
theorem both_seed_no {J : Joint} (h : ∀ g, J.p.keying sid ≠ some (g, .started)) :
    both O Q (.seed sid D sd τ) J = PMF.pure (none, J) := by
  simp only [both_eq, simulate]; exact PMF.pure_map ..
/-- The state after the call. -/
def Joint.seed (J : Joint) (sid : ℕ) (gen : Bool) (D : Auth) (st : KeyingStage) : Joint :=
  ⟨J.p.stage sid gen st, if gen then J.n else J.n.guess (D - (J.n.keying sid).ref), J.s, J.box⟩
theorem both_seed_ok {J : Joint} (h : J.p.keying sid = some (gen, .started))
    (ok : sd = (J.n.keying sid).sd ∧ (gen ∨ D = (J.n.keying sid).ref)) :
    both O Q (.seed sid D sd τ) J = let x := J.n.keying sid; let g := O (.weights (label sid) sd)
      PMF.pure (if Cancels Q τ 0 then (some (0, some (Field.opened.of (fun ι => group (x.X g) ι,
          if gen then (bitsOf x.b, slotsAt x.t) else 0), fun l => x.Xi l - ∑ k, (cw g l k : Fq) * x.D k)), J.seed sid gen D (.seeded sd))
        else (some (0, none), J.seed sid gen D .ended)) := by
  simp only [both_eq, simulate, h, srv_bind, srv_checkValue, if_pos ok, PMF.pure_map, PMF.pure_bind, and_iff_right ok]
  by_cases c : Cancels Q τ 0
  · simp only [if_pos c]; exact PMF.pure_map ..
  · simp only [if_neg c]; exact PMF.pure_map ..
theorem both_seed_bad {J : Joint} (h : J.p.keying sid = some (gen, .started))
    (ok : ¬ (sd = (J.n.keying sid).sd ∧ (gen ∨ D = (J.n.keying sid).ref))) :
    both O Q (.seed sid D sd τ) J = (unif F).map fun δ => (some (δ, none), J.seed sid gen D .ended) := by
  simp only [both_eq, simulate, h, srv_bind, srv_checkValue, ok, if_false, false_and, PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun δ => PMF.pure_map ..)
theorem Joint.plus_seed (J : Joint) (st χ ν) : (J.seed sid gen D st).plus O χ ν = J.plus O χ ν := by cases gen <;> rfl
theorem Joint.Facts.seed {J : Joint} (F : J.Facts O Q) (h : J.p.keying sid = some (gen, .started)) {st : KeyingStage}
    (hs : ∀ y, st = .seeded y → y = (J.n.keying sid).sd) (hk : st ≠ .kept) : (J.seed sid gen D st).Facts O Q := by
  cases gen
  · exact F.stage h (by simp) J.p.key _ hs (.inl ⟨rfl, fun _ => hk⟩)
  · exact F.stage h (by simp) J.p.key J.n.guesses hs (.inl ⟨rfl, fun _ => hk⟩)
/-- The true values of the conversion rows, in the simulator's notes. -/
theorem Joint.keying_X (J : Joint) (χ : F) (Δ) : (J.keying O χ sid Δ).X (O (.weights (label sid) (J.n.keying sid).sd)) =
    (J.n.keying sid).X (O (.weights (label sid) (J.n.keying sid).sd)) := funext fun l => by
  simp only [Keying.X, KeyingNote.X, Joint.keying, authOf, Prod.fst_sub, KeyVec.s1_sub, s1_keyVec, Pi.sub_apply, Pi.add_apply,
    Int.cast_sub, weigh_cast, mul_sub, sum_sub_distrib]
  ring
theorem Joint.Facts.masked {J : Joint} (F : J.Facts O Q) {st} (h : J.p.keying sid = some (true, st)) (χ Δ) :
    maskedImage (O (.expandA (J.n.keying sid).sd.rho)) J.s (J.keying O χ sid Δ).κ = (J.n.keying sid).t := by
  have e := (F.gen sid st h).2.2.1
  simp only [Joint.keying, maskOf, dif_pos e]; exact e.choose_spec
/-- A guess from shifts that give the key vector is a valid key. -/
theorem Joint.Facts.found {J : Joint} (F : J.Facts O Q) (hk : J.p.key.isSome) {p' : Public} {x : Auth}
    (e : keyVec J.s = fun j => x.2.2 j / x.2.1) : Joint.Found ⟨p', J.n.guess x, J.s, J.box⟩ := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  refine ⟨_, F.key k hk, _, List.mem_cons_self, ?_⟩
  rw [← e, pair_keyVec F.short]; exact ⟨F.short, rfl⟩

theorem couples_seed : Couples O Q (.seed sid D sd τ) := fun J F ν G fair => by
  by_cases act : ∃ g, J.p.keying sid = some (g, .started)
  swap
  · exact couples_of_refused O Q J ν fair none (real_seed_no (not_exists.1 act)) (both_seed_no (not_exists.1 act))
  obtain ⟨gen, h⟩ := act
  simp only [real_seed h, mean_pure, Call.sid]
  by_cases ok : sd = (J.n.keying sid).sd ∧ (gen ∨ D = (J.n.keying sid).ref)
  · rw [both_seed_ok h ok, mean_pure]
    obtain ⟨rfl, b⟩ := ok
    have zero (χ ν) : (((J.plus O χ ν).keying sid).total (J.plus O χ ν).s).seedCheck gen (J.n.keying sid).sd D = 0 := by
      rw [Keying.seedCheck_total]
      obtain b | b := b
      · simp [Joint.plus, Joint.keying, b]
      · simp [Joint.plus, Joint.keying, b, keyError_true]
    simp only [zero]
    refine le_trans (le_of_eq ?_) ((le_after O fair ν sid _).trans le_self_add)
    refine congrArg _ (funext fun e => ?_)
    by_cases c : Cancels Q τ 0
    · simp only [if_pos c, Joint.plus_seed]
      refine congrArg (fun y => G (some (0, some y), J.p.stage sid gen _, J.plus O e.1 (update ν sid e.2)))
        (Prod.ext ?_ (funext fun l => ?_))
      · simp only [Keying.opened_total, Joint.plus, Joint.keying_X]
        cases gen
        · simp only [Bool.false_eq_true, if_false]
        · simp only [F.masked h, (F.gen sid _ h).2.1]
      · refine (listing_wide _ J.s.1 _ _ l).trans ?_
        simp only [Joint.plus, Joint.keying, add_sub_cancel, sub_sub_cancel]
    · simp only [if_neg c, Joint.plus_seed]; rfl
  · rw [both_seed_bad h ok, mean_map]
    by_cases fd : (J.seed sid gen D .ended).Found
    · simp only [after, if_pos fd, mean_const]
      exact (mean_le_one _ fun _ => fair.le _).trans le_self_add
    simp only [after, if_neg fd, Joint.plus_seed]
    let x := J.n.keying sid
    let B (χ : Moulin.F) : Prop := sd = x.sd ∧ gen = false ∧ ∀ j, keyError (authOf J.s χ - x.ref) D j = 0
    have main {ε} (hε) := false_check (Q := Q) (K := KeyingKeys) (R := (Fin 982 → Moulin.F) × (Slot → Keys AttemptRow)) τ
      (fun χ Δ => ∑ ι, Δ.2.2.1 ι * (group x.sd ι - group sd ι) + if gen then 0 else ∑ j, Δ.1 j * keyError (authOf J.s χ - x.ref) D j)
      (fun χ a b => by split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib] <;> ring)
      (fun χ c a => by
        split_ifs <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc, mul_zero])
      B (fun χ n => ?_)
      (fun e => mean (real O Q (.seed sid D sd τ) (J.p, J.plus O e.1 (update ν sid e.2))) G) (fun _ => mean_le_one _ fair.le)
      (fun δ χ ρ => G (some (δ, none), J.p.stage sid gen .ended, J.plus O χ (update ν sid (0, ρ)))) (fun _ _ _ => fair.le _)
      (fun χ a ρ n => ?_) (ε := ε) hε
    · have same (δ) (e : Moulin.F × Noise) : G (some (δ, none), J.p.stage sid gen .ended, J.plus O e.1 (update ν sid (0, e.2.2))) =
          G (some (δ, none), (J.seed sid gen D .ended).p, J.plus O e.1 (update ν sid e.2)) :=
        fair.agree _ _ _ _ (agree_done J _ _ ν (update_self ..) (.inr rfl) _ _ _)
      simp only [real_seed h, mean_pure, same] at main
      cases gen
      · refine (main (mean_one_key B fun a b ha hb => ?_)).trans (by simp only [cost, h, add_mul, one_mul]; rfl)
        simp only [B, keyError_ref] at ha hb
        by_cases z : (D - x.ref).1 = 0
        · have ne : ((D - x.ref).2.1, (D - x.ref).2.2) ≠ 0 := fun e => ok ⟨ha.1, .inr (sub_eq_zero.1 (Prod.ext z e))⟩
          exact absurd (F.found (F.kept sid _ _ h (.inl rfl)) ((Cover.loading _ _).2.2 a _ _ ne (z ▸ ha.2.2))) fd
        · exact (Cover.loading _ _).2.1 _ _ _ z a b ha.2.2 hb.2.2
      · refine (main fun G G' a b => no_key G G' a fun χ _ => b χ fun c => by simp [B] at c).trans
          (by simp only [cost, h, add_zero]; rfl)
    · by_cases e : sd = x.sd
      · have g : gen = false := by cases gen; exacts [rfl, absurd ⟨e, .inl rfl⟩ ok]
        obtain ⟨j, hj⟩ := not_forall.1 fun c => n ⟨e, g, c⟩
        exact ⟨(Pi.single j 1, 0), by simpa [g, Pi.single_apply] using hj⟩
      · obtain ⟨ι, hι⟩ := not_forall.1 fun c => e ((group_eq_iff (n := 4) (by norm_num)).1 c).symm
        exact ⟨(0, 0, Pi.single ι 1, 0), by simpa [Pi.single_apply] using hι⟩
    · simp only [real_seed h, mean_pure, Keying.seedCheck_total]
      simp only [Joint.plus, update_self, Joint.keying] at n ⊢
      rw [if_neg n]
      exact fair.agree _ _ _ _ (agree_done J _ χ ν (update_self ..) (.inr rfl) _ _ _)

theorem keeps_seed : Keeps O Q (.seed sid D sd τ) := fun J F r m => by
  by_cases act : ∃ g, J.p.keying sid = some (g, .started)
  swap
  · rw [both_seed_no (not_exists.1 act)] at m; cases (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨F, le_of_eq ?_⟩
    simp only [cost]; split <;> first | exact absurd ⟨_, ‹_›⟩ act | exact add_zero _
  obtain ⟨gen, h⟩ := act
  have bad : (J.seed sid gen D .ended).Facts O Q ∧ budget Q (J.seed sid gen D .ended).p + cost Q J.p (.seed sid D sd τ) ≤ budget Q J.p := by
    refine ⟨F.seed h (by simp) (by simp), budget_stage J.p gen _ J.p.key ?_⟩
    cases gen <;> simp only [cost, h, keyingCredit, zero_add] <;> rw [two_mul]
    exacts [add_le_add le_self_add le_rfl, le_self_add]
  by_cases ok : sd = (J.n.keying sid).sd ∧ (gen ∨ D = (J.n.keying sid).ref)
  · rw [both_seed_ok h ok] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    by_cases c : Cancels Q τ 0
    · rw [if_pos c]
      refine ⟨F.seed h (fun y e => by cases e; exact ok.1) (by simp), budget_stage J.p gen _ J.p.key ?_⟩
      cases gen <;> simp only [cost, h, keyingCredit] <;> exact le_of_eq (by ring)
    · rw [if_neg c]; exact bad
  · rw [both_seed_bad h ok] at m
    obtain ⟨δ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exact bad

theorem steady_seed : Steady O Q (.seed sid D sd τ) := fun p u u' a G fair => by
  by_cases act : ∃ g, p.keying sid = some (g, .started)
  swap
  · rw [real_seed_no (not_exists.1 act), real_seed_no (not_exists.1 act), mean_pure, mean_pure]; exact fair.agree _ _ _ _ a
  obtain ⟨gen, h⟩ := act
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := a.keying sid _ h
  have κ : (if gen then (bitsOf (testBits u'.s), slotsAt (maskedImage (O (.expandA sd.rho)) u'.s (u.keying sid).κ)) else 0) =
      if gen then (bitsOf (testBits u'.s), slotsAt (maskedImage (O (.expandA sd.rho)) u'.s (u'.keying sid).κ)) else 0 := by
    split_ifs with g; exacts [by rw [e₅ g], rfl]
  have X (g) : (u.keying sid).X g = (u'.keying sid).X g := funext fun l => by simp only [Keying.X, e₁, e₂]
  simp only [real_seed h, mean_pure, Keying.seedCheck_total, Keying.opened_total, a.s, e₁, e₃, e₄, show _ = _ from e₆, κ, X]
  split_ifs <;> exact fair.agree _ _ _ _ (a.stage h (.inl rfl) p.key)
theorem step_seed : Step (.seed sid D sd τ) := fun _ _ => ⟨couples_seed, keeps_seed, steady_seed⟩
end Block.Sets.Core
