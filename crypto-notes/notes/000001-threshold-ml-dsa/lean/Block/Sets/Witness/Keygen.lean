import Block.Sets.Witness.Moves
import Moulin.IdealSigner.Strong.Witness.Ranked
/-! # Key generation through the relay -/
noncomputable section
namespace Block.Sets.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open BlockSigner (KeySet Rule Params)
open Block.Witness hiding caps table
open Block.Witness.Stops (Keeps shows)
open Block.Middle (Table fixed_bind' law_then law_ora law_digest law_plain blank fetched fetched_got)
open Middle (real law_pick noDraw_pickOf noDraw_assemble plain_assemble)
open Moulin.IdealSigner.Strong.Witness (spot spot_at mono_inj)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

/-- A constant hash whose challenge passes the filter, and a matrix on which all offsets differ. -/
def table : Table | .hash _ => Moulin.Witness.answer | .expandA _ => spot | .weights .. => 0
def prep0 : Prep := (Prep.empty.name caps bad 0 gen named0).give 0 0 false (deliver bad gen named0 ⟨keying0.total 0, 0, keying0.wide, 0⟩ 0)
theorem name0 : Prep.empty.name caps bad 0 gen named0 = { Prep.empty with named := update Prep.empty.named 0 (gen, named0), count := (1, 0, 0) } :=
  if_pos ⟨rfl, fit, ⟨le_rfl, le_rfl, Nat.zero_le _⟩, trivial⟩
theorem km_step' (L x) : step 0 0 (km L) (.inr x) = (km L).keying 0 0 0 gen (x :: L) := by simp only [step, km, set_runs]
omit U in
theorem image_zero' (A) : maskedImage A 0 0 = 0 := funext fun _ => by simp [maskedImage, ringMul]
section
variable (z : Prep × Pair) (B : Board rounds)
theorem k₀ : Run0 table ((fetched .init 0 false got0).keying 0 0 0 gen []) z B =
    Run0 table (km []).quiet z (B.act bad 0 (.send (Place.at ⟨0, gen, none, []⟩) 0)).2 := by
  have this (h : Auth) : got0.keying.first true got0.wide (gen.weight Fp 0 • h) = 0 := by
    simp only [got0, Keying.first_total, if_true, zero_add, keying0, Prod.fst_zero, KeyVec.s1_zero]
    exact (congrArg _ (by ext <;> simp)).trans (Field.of_zero _)
  exact run_send 0 (by rw [show (fetched .init 0 false got0).got 0 false = got0 by simp [fetched_got]]; exact this _) _
theorem k₁ : Run0 table (step 0 0 (km []) (.inr (.sums 0 0 0))) z B =
    Run0 table (km [.sums 0 0 0]).quiet z (B.act bad 0 (.send (Place.at ⟨0, gen, none, [.sums 0 0 0]⟩) 0)).2 := by
  have : got0.keying.seed = 0 := by
    simp only [got0, Keying.seed_total, keying0, group_zero]; exact Field.of_zero _
  rw [km_step', ← km_next [] [.sums 0 0 0]]; exact run_send 0 (by rw [km_got, this]) _
theorem k₂ : Run0 table (step 0 0 (km [.sums 0 0 0]) (.inr (.seed 0))) z B =
    Run0 table (km view₂).quiet z (B.act bad 0 (.commit (Place.at ⟨0, gen, none, view₂⟩) 0)).2 := by
  have : got0.keying.seedCheck true 0 0 = 0 := by simp [got0, Keying.seedCheck_total, keying0]
  rw [km_step', ← km_next [.sums 0 0 0] view₂]; exact run_commit (by rw [km_got]; exact this) _
theorem k₃ (L) : step 0 0 (km L) (.inr .committed) = (km L).given (act (.release (Place.at ⟨0, gen, none, L⟩))) (km (.committed :: L)).quiet := by
  rw [km_step', ← km_next L (.committed :: L)]; rfl
theorem k₄ (p : (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₂⟩))).1) :
    Run0 table (step 0 0 (km (.committed :: view₂)) (.inr .go)) z B = .pure (((some (0, 0, 0), []), km (.go :: .committed :: view₂)), z,
      ((B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₂⟩))).2.act bad 0
        (.send (Place.at ⟨0, gen, none, .go :: .committed :: view₂⟩) (Field.opened.of (0, bits, slotsAt 0)))).2) := by
  have e : got0.keying.opened true 0 spot = Field.opened.of (0, bits, slotsAt 0) := by
    simp only [got0, Keying.opened_total, X_zero, group_zero, if_true, bits_zero, show keying0.κ = 0 from rfl, image_zero']; rfl
  have l : listing 0 got0.dealt.2 = 0 := funext fun _ => by simp [listing, got0]
  rw [km_step']
  refine (run_passes p).trans ((run_ora ..).trans ((run_ora ..).trans ((run_send (Field.opened.of (0, bits, slotsAt 0)) ?_ _).trans ?_)))
  · simp only [km_got, table, if_true, shift_zero, group_zero, e]
    rw [show Field.opened.of ((fun _ => 0), 0) = 0 from Field.of_zero _, ite_self, add_zero]
  · simp only [km_got, km_next, table, if_true, l]; rfl
theorem k₅ : Run0 table (step 0 0 (km (.go :: .committed :: view₂)) (.inr (.opened 0 bits 0))) z B =
    Run0 table (km view₅).quiet z (B.act bad 0 (.commit (Place.at ⟨0, gen, none, view₅⟩) 0)).2 := by
  have this (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : got0.keying.openedCheck true 0 spot X b t = 0 := by simp [got0, Keying.openedCheck_total, keying0]
  rw [km_step']
  refine (run_ora ..).trans ((run_ora ..).trans ((run_commit (by rw [km_got]; exact this ..) _).trans ?_))
  rw [km_next]
theorem k₆ (p : (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₅⟩))).1) :
    Run0 table (step 0 0 (km (.committed :: view₅)) (.inr (.listed fun j => if j = 0 then 0 else 0))) z B =
      .pure (((none, [.key key0]), held), z, (B.act bad 0 (.passes (Place.at ⟨0, gen, none, view₅⟩))).2) := by
  have ok : Accepted bits 0 ∧ Conforms com (table (.weights (label 0) 0)) 0 (dqOf 0 0) fun j => if j = 0 then 0 else 0 :=
    ⟨⟨rfl, rfl, fun _ => by simp [q]⟩, fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp⟩⟩
  rw [km_step']
  refine (run_passes p).trans ((run_ora ..).trans ((congrArg (Run0 table · z _) (if_pos ok)).trans ?_))
  rw [dq_zero, show (km _).store 0 0 _ = held by simp only [km, held, Machine.store, set_set]; rfl]; rfl
end
abbrev runs0 : Runs := [(0, .keygen com (.keygen 0))]
theorem sure_keygen {K c} (A : At K c [] [] .init .empty (.init _)) :
    Sure table keygen c fun r c' => r = (key0, 0) ∧ ∃ B, Fresh B 16 ∧ At K c' runs0 [(0, .key key0)] held prep0 B := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .conv = 0 ∧ (0 : Val) .seed = 0 := ⟨rfl, rfl, rfl⟩
  have few : (tried runs0).length ≤ 2 := Nat.zero_le _
  refine .bind ((sure_name A 0 gen).mono fun _ _ A => .bind ((sure_round (o := none) (l := []) (m' := km []) (b' := prep0) (v := 0)
    (B₀ := .init _) A ⟨few, .inr ⟨_, rfl, nofun, rfl⟩⟩ (pair0 _) (fun _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl ?_).mono ?_))
  · refine mem_fetch ?_ (name0 ▸ rfl) (mem_map keying0 zero_keying rfl) ?_
    · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
    · rw [deliver0]; exact mem_of_eq (k₀ ..)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, Prod.fst_zero, Prod.snd_zero]
  refine .bind ((sure_round A ⟨few, .inl ⟨rfl, rfl⟩⟩ (pair0 _) F rfl (mem_of_eq (k₁ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, ungroup_zero]
  refine .bind ((sure_vow A few (pair0 _) F rfl rfl (k₂ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_round A ⟨few, .inl ⟨rfl, rfl⟩⟩ (pair0 _) (F.mono (j' := 4) (Nat.le_of_ble_eq_true rfl)) rfl (mem_of_eq (k₄ _ _ p))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective 0]
  refine .bind ((sure_vow A few (pair0 _) F rfl rfl (k₅ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  exact .bind ((sure_go A ⟨few, .inl ⟨rfl, rfl⟩⟩ (mem_of_eq (k₆ _ _ p))).mono fun _ _ ⟨_, A⟩ =>
    .pure ⟨by rw [dq_zero]; rfl, _, F.mono (Nat.le_of_ble_eq_true rfl), A⟩)
end Block.Sets.Witness
