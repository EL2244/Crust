import Graupel.Keygen.Links.Statement.Prices
import Graupel.Keygen.Links.Proof.PricesMoves
import Graupel.Keygen.Links.Proof.Own.Calls
import MoulinUnaided.Active.Written
/-! # The prices of the keys, the calls of their solvers, and the figures -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.OnKem
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire
open Counts
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {K₀ Z : Type} {κ : Capsule K₀} {σ : Slots} {A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ Z Key)}
  {D : Crossed.Reader J.plan κ σ (Outer J) Outer.Ans Z Key Broad} (hD : D ∈ [reading L n A, Own.reading L n A])
abbrev Paying (J : Joint (Program.setup T N C R)) (loads) (F : Primitives E) (Q) (κ : Capsule K₀) (σ Z) :=
  Charges (J := J) (loads := loads) (F := F) (Q := Q) (X := Crossed.Asks J.plan κ σ Z)
attribute [local irreducible] Cut.opened ownGame reading Own.reading
include hD
theorem calls_reading {o o' a p l e k c} (h : Paying J loads F Q κ σ Z o a p l e) (hA : ∀ y, EngineWire.Costs (charge a p l e) (A y) k)
    (ho : ∀ y, (bySide (RX := Crossed.Asks.Ans J.plan κ σ Z Key) y).Calls o' (1 * (o y).toNat)) (le : k + Q * (a * 4) ≤ c) :
    D.Calls o' c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl <;> [rw [(reading_eq A).1]; rw [(reading_eq A).2]]
  exacts [(Prog.Calls.via ho (h.opened hA)).mono ((one_mul _).trans_le le), (Prog.Calls.via ho (h.game hA)).mono ((one_mul _).trans_le le)]
theorem rising : Written.Rising (π := J.plan) D := by
  have pays : Paying J loads F Q κ σ Z (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun r => r.2.isRight && misread (O := Unit) (.inr r)))
      0 0 0 fun _ => false.toNat := ⟨fun _ => le_rfl, fun _ _ => .none _ _, fun ρ L s y w => ((forgets _ _ _ _ ρ L s y w).2.of_le (by
        rintro (_ | _); exacts [id, fun h => (Bool.and_eq_true_iff.1 h).2])).mono (Nat.zero_le _), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  refine calls_reading hD pays (k := 0) (fun _ => charged_further ((Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id)))
    (fun y => ?_) (by simp)
  have no (x : J.Plain) {m i} (h : ∀ k ∈ J.plan.root x, k.1.2.1 ≤ k.1.2.2) :
      (@decide (∃ k ∈ J.plan.root x, (J.plan.ends (J.plan.origin k.1)).2 < (J.plan.ends (J.plan.origin k.1)).1) i).toNat ≤ m :=
    (le_of_eq (congrArg Bool.toNat (@decide_eq_false _ i fun ⟨k, hk, q⟩ => not_lt.2 (h k hk) q))).trans (Nat.zero_le _)
  rcases y with (_ | y | _) | _ | ⟨i, (y | y) | ⟨a, b, d⟩⟩ <;> refine ⟨?_, fun _ => trivial⟩ <;> try exact le_rfl
  · refine no (.inr y.2) fun k hk => ?_
    simp only [Sum.elim_inr, pairIn] at hk
    split_ifs at hk <;> cases hk
    exact min_le_max
  · exact no (.inl (.inl (.inl y))) fun k hk => by cases hk; exact min_le_max
  · exact no (.inl (.inl (.inr y))) fun k hk => by cases hk; exact min_le_max
  · by_cases c : a < b
    · exact no (.inl (.inr (a, b, d))) fun k hk => by cases hk; exact c.le
    · exact (Bool.toNat_le _).trans (by simp [misread, Plain.handle, c])
/-- The calls of the public oracles, of coins, of streams and of decapsulations. -/
theorem asking {qH q₂ M m d} (h : ∀ y a p l, EngineWire.Costs (charge a p l fun _ => 0) (A y) (a * qH + a * q₂ + p * M + l * m))
    (h' : ∀ y j, (A y).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) : let k := qH + q₂ + 8960 * M + 4 * Q
    D.Calls (Sum.elim (Sum.elim Sum.isLeft fun _ => false) fun _ => false) k ∧
    D.Calls (Sum.elim (Sum.elim Sum.isRight fun _ => false) fun _ => false) M ∧
    Crossed.Asking (π := J.plan) D (k + M) (384 * M + 1280 * m) d := by
  have oracles : Paying J loads F Q κ σ Z (· matches .inl (.inl _)) 1 8960 0 fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_move (b := 0) (d := 0) (e := 0) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) le_rfl, fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl,
      .inl fun _ _ => rfl⟩
  have coins : Paying J loads F Q κ σ Z (· matches .inl (.inr (.inr _))) 0 1 0 fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_move (b := 0) (d := 1) (e := 1) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) (by simp), fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le (by rintro (_ | _) <;> exact id), fun _ => le_rfl,
      .inl fun _ _ => rfl⟩
  have streams : Paying J loads F Q κ σ Z (· matches .inl (.inr (.inl _)) | .inr (.inr _)) 0 384 1280 fun _ => 0 :=
    ⟨fun _ => le_rfl, calls_move (b := 1) (d := 0) (e := 0) (k := 256) (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl)
      (by simp [Rates.Fits, paid]) (by simp), fun ρ L s y w => (reads_lines _ ρ L s y w).of_le (by rintro (_ | _) <;> exact id),
      fun _ => le_rfl, .inr (by simp)⟩
  have opens (j) : Paying J loads F Q κ σ Z (Sum.elim (fun _ => false) (Sum.elim (Crossed.Asks.opens j) fun _ => false)) 0 0 0
      fun z => (z.opens j).toNat := ⟨fun _ => le_rfl, fun _ _ => .none _ _, fun _ _ _ _ _ => (Prog.Calls.none _ _).of_le
        (by rintro (_ | _) <;> exact id), fun _ => le_rfl, .inl fun _ _ => rfl⟩
  refine (fun u v w z => ⟨u, v, (u.or v).of_le (by rintro (((_ | _) | _) | _) <;> exact id), w, z⟩)
    (calls_reading hD oracles (h · _ _ _) (fun y => ?_) (by omega)) (calls_reading hD coins (h · _ _ _) (fun y => ?_) (by omega))
    (calls_reading hD streams (h · _ _ _) (fun y => ?_) (by omega))
    fun j => calls_reading hD (opens j) (fun y => charged_further (h' y j)) (fun y => ?_) (by omega)
  all_goals rcases y with (_ | _ | _) | _ | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
omit hD

theorem priced : Priced := by
  intro T N C R J loads E F Q L n K₀ κ σ _ _ _ party G A inj hon ε ε' D hD O a b
  rcases Nat.eq_zero_or_pos σ.n with z | z
  · have : IsEmpty (Fin σ.n) := z ▸ inferInstance
    rw [crossed_counts]
    simp [z, oneKey]
  obtain ⟨⟨c, -⟩, -⟩ := (κ.encaps κ.keygen.support_nonempty.some.1).support_nonempty
  refine ((written_priced _ _ _ _ _ _ J.plan (format J) κ σ party G J.prf J.flat D O (.inl (⟨0, z⟩, c, c))
    ⟨fun _ _ _ e => Fin.ext (Nat.succ_injective e), fun _ _ => Prod.ext, inj, hon⟩ (rising hD) ε ε' b).1 a).trans (add_le_of_nonpos_right ?_)
  refine le_of_eq ((congrArg O.Pr (bind_congr (g := fun _ => pure False) fun y => congrArg pure (eq_false fun q => q.1 q.2))).trans ?_)
  rw [bind_pure_comp, Env.Pr, Env.law_map, show (fun _ => False) = const _ False from rfl, PMF.map_const]
  simp
theorem solvers : Solvers := by
  intro T N C R J loads E F Q L n K₀ κ σ _ _ _ party G A qH q₂ M m d _ h₁ h₂ h₃ h₄ h'
  have h {D} (hD : D ∈ [reading L n A, Own.reading L n A]) := asking hD (fun y => charged (h₁ y) (h₂ y) (h₃ y)
    ((h₄ y).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id))) h'
  have own := h (.tail _ (.head _))
  exact ⟨fun _ hD => crossed_solvers _ _ _ _ _ _ _ J.plan κ σ party _ J.prf J.flat _ _ _ _ _ (h hD).2.2,
    Own.calls_real _ _ _ _ own.1.law, Own.calls_real _ _ _ _ own.2.1.law⟩
set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  intro T N C R J loads E F Q L n K₀ κ σ _ _ _ party G A m q M hm hq hM
  have a : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
  have b : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have c : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hM
  have e : (Fintype.card J.engine.Tag : ℝ) = 2 ^ 256 := by simp [Key]; norm_num
  refine ⟨fun u v w => (crossed_numbers _ κ σ _ w).2 u v le_rfl, ?_, ?_, ?_, by norm_num⟩
  · calc _ ≤ 256 * (2 : ℝ) ^ 64 / 2 ^ 256 + 6 * (2 ^ 180 + 520 * 2 ^ 64) ^ 2 / 2 ^ 512 + 768 * 2 ^ 64 / 2 ^ 256 := by
          rw [EngineWire.guesses, e]; gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 256 * (2 : ℝ) ^ 64 / 2 ^ 256 + 6 * (544 * 2 ^ 180 + 520 * 2 ^ 64) ^ 2 / 2 ^ 512 + 768 * 2 ^ 64 / 2 ^ 256 := by
          rw [EngineWire.guesses, e]; push_cast; gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 128 * (2 : ℝ) ^ 64 / 2 ^ 256 + 3 * (2 ^ 180 + 256 * 2 ^ 64 + 256 * 2 ^ 64) ^ 2 / 2 ^ 512 := by
          rw [Links.guesses]; push_cast; gcongr
      _ ≤ _ := by norm_num
end Graupel.Keygen.Links.OnKem
