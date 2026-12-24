import Refine.MoulinMajorityFull.Proof.CheckExchange
import Rust.MoulinMajorityFull.Funs.CoordinatorRun
open MoulinMajority
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable [MoulinMajority.Rust.Ext] {X : Tables} {G : Setup} {S : Type} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (n : ℕ)
  (p : Role G S) (line : Relay → Line)

structure Boards (X : Tables) (At : ℕ → Relay → S → Prop) : Prop where
  first : ∀ L σ x, At 0 L σ → check.coins true ⦃ fs => Lands p line X (Relay.exchange L fs) (lists i t.dealers.toFinset ∅ x) σ
    (line L) fun d L' _ l σ' => At 1 L' σ' ∧ Listed1 t d l ⦄
  coin : ∀ c L σ x, c = 2 ∨ c = 4 → At c L σ → check.coins false ⦃ fs => Lands p line X (Relay.exchange L fs)
    (lists i t.dealers.toFinset ∅ x) σ (line L) fun d L' _ l σ' => At (c + 1) L' σ' ∧ Listed t d l ⦄
  sum : ∀ c m (k : Usize) L σ x, c = 1 ∧ m = 16 * P.k1 - 16 ∨ c = 3 ∧ m = 16 * P.k2 → 8 * k.val = m → At c L σ → check.summed k ⦃ fs =>
    Lands p line X (Relay.exchange L fs) (shows t i (n + c) m x) σ (line L) fun _ L' _ _ σ' => At (c + 1) L' σ' ⦄
  gate : ∀ L σ x, At 5 L σ → check.gate ⦃ fs => Lands p line X (Relay.exchange L fs) (lists i t.parties t.parties x) σ (line L)
    fun d L' _ l σ' => At 6 L' σ' ∧ Gated t d l ⦄
variable {P t i n p line}

theorem follow_meets (hP : Sized P) (hD : Apart t.dealers t.f) {At : ℕ → Relay → S → Prop}
    (F : Boards P t i n p line X At) {L : Relay} {σ : S} (h0 : At 0 L σ) {prog : program.Program}
    (hc : program.Program.closed prog ⦃ r => r.val = P.products ⦄) (seen : List OpenedRelation) :
    Meets X line endKind (check.follow L prog) ((earlyP p (P.check t i seen n)).run σ) (line L)
      fun r L' v => r = .Ok () ∧ v.1 = .done () ∧ At 6 L' v.2 := by
  have hb := hP.bounds
  rw [check_eq]; unfold check.follow c1
  refine meets_step hc fun pr hpr => ?_
  simp only [core.mem.drop, bind_tc_ok]
  refine meets_step (sums_spec pr hpr hP) ?_
  rintro counts ⟨k1, k2, ec, e1, e2⟩
  obtain ⟨fs, e, hfs⟩ := spec_imp_exists (F.first L σ (fun o => narrow (quadAt (own P t i o) 0, (wide (P.points t i o false)).2)) h0)
  simp only [e, bind_tc_ok]
  refine meets_round hfs (fun d L σ' l σ ⟨h1, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (first_coins_spec hD hl.1 hl.2.1 hl.2.2) fun r hr => ?_
  cases e₀ : coinOf t l with
  | none => rw [e₀] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₀ =>
  rw [e₀] at hr
  obtain ⟨a, b, rfl, -, -⟩ := hr
  simp only [branch_ok, bind_tc_ok, Option.elim, c2]
  refine meets_step (Q := (· = k1)) (by step as ⟨j, hj⟩; simpa [ec] using hj) ?_
  rintro _ rfl
  refine meets_step (F.sum 1 _ _ L σ (fun o => P.second.masked (claim1 P t i seen r₀ o) fun m => quadAt (own P t i o) (24 + 8 * m))
    (.inl ⟨rfl, rfl⟩) (by omega) h1) fun fs hfs => ?_
  refine meets_round hfs (fun d₂ L r₂ _ σ h2 => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok, c3]
  refine meets_step (F.coin 2 L σ (fun o => narrow (quadAt (own P t i o) 8, 0)) (.inl rfl) h2) fun fs hfs => ?_
  refine meets_round hfs (fun d L _ l σ ⟨h3, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (coin_spec hD hl.1 hl.2) fun r hr => ?_
  cases e₁ : coinOf t l with
  | none => rw [e₁] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₁ =>
  rw [e₁] at hr
  obtain ⟨a, rfl, -⟩ := hr
  simp only [branch_ok, bind_tc_ok, Option.elim, c4]
  refine meets_step (Q := (· = k2)) (by step as ⟨j, hj⟩; simpa [ec] using hj) ?_
  rintro _ rfl
  refine meets_step (F.sum 3 _ _ L σ (fun o => P.fourth.masked (claim3 P t i seen r₀ (sumsOf r₂) r₁.1 o)
    fun m => quadAt (own P t i o) (16 * P.k1 + 24 + 8 * m)) (.inr ⟨rfl, rfl⟩) (by omega) h3) fun fs hfs => ?_
  refine meets_round hfs (fun d₄ L r₄ _ σ h4 => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok, c5]
  refine meets_step (F.coin 4 L σ (fun o => narrow (quadAt (own P t i o) 16, 0)) (.inr rfl) h4) fun fs hfs => ?_
  refine meets_round hfs (fun d L _ l σ ⟨h5, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (last_coin_spec hP _ hpr hD hl.1 hl.2) fun r hr => ?_
  cases e₂ : coinOf t l with
  | none => rw [e₂] at hr; simpa [show r = _ from hr] using meets_fail (by simp) L σ
  | some r₂' =>
  rw [e₂] at hr
  simp only [Option.elim] at hr ⊢
  split_ifs at hr ⊢
  swap
  · simpa [hr] using meets_fail (by simp) L σ
  obtain ⟨a, rfl, -⟩ := hr
  simp only [branch_ok, bind_tc_ok, c6]
  refine meets_step (F.gate L σ (gateOf P t i seen r₀ (sumsOf r₂) r₁.1 (sumsOf r₄) r₂'.1) h5) fun fs hfs => ?_
  refine meets_round hfs (fun d L _ l σ ⟨h6, hl⟩ => ?_) fun _ _ => by simp
  simp only [branch_ok, bind_tc_ok]
  refine meets_step (test_spec hD hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2) fun r hr => ?_
  by_cases hp : Passes t l
  · rw [if_pos hp, show r = _ from hr, if_pos hp]; exact meets_done ⟨rfl, rfl, h6⟩
  · rw [if_neg hp, show r = _ from hr, if_neg hp]; exact meets_fail (by split_ifs <;> simp) L σ
end Refine.MoulinMajorityFull.Check
