import MoulinTables.Proof.Engine.Runs.ToRuns
import MoulinCores.Proof.Engine.Runs.Joined
import MoulinCores.Proof.Join.Figures

/-! # The calls of both translators, the engine's error in numbers, and the joined bound -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinCores (Costs costs_iff bits)
open MoulinCores.Run.Swap (costs_each costs_forM costs_aside)

namespace Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {α : Type} (u v w : ℕ)
/-- The weights `u`, `v` and `w` for calls of `H`, of `Hash` and of the game. -/
def onWire : Bytes ⊕ Wire.Move F.R → ℕ | .inl _ => u | .inr (.hash _) => v | _ => w
/-- The price of a move of the adversary of the functionality. -/
def onRun : Bytes ⊕ F.Turn C C' (F.setting C C').Adv → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine _) => 0 | .inr (.start ..) | .inr (.read _) | .inr (.collect ..) => 3 * F.most * w | _ => w
/-- The price of a move on messages. -/
def onMail : Bytes ⊕ F.Turn C C' (F.Mail C C') → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine (.hash _)) => 0
  | .inr (.start ..) | .inr (.read _) | .inr (.collect ..) => w + 6 * F.most * w | _ => w

theorem costs_through {P : F.MailPlayer C C' α} {n} (h : Costs (onMail u v w) P n) : Costs (onRun u v w) (through X P) n := by
  have sim {β : Type} (x : (F.setting C C').Acts β) (k) : Costs (onRun (F := F) (C := C) (C' := C') u v w)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))) k := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x k)
    exact fun z => Costs.call (le_refl 0)
  have b : 3 * F.most * w + 3 * F.most * w ≤ w + 6 * F.most * w := by rw [Nat.mul_assoc, Nat.mul_assoc 6]; omega
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z | _ | _ | _) s
  case inr.start =>
    refine Costs.bind (b := 3 * F.most * w) (Costs.call le_rfl) (fun a => ?_) b
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (b := 0) (Costs.call le_rfl) (fun _ => (sim ..).map) le_rfl
  all_goals first
    | exact sim ..
    | (refine Costs.map (Costs.call ?_); first | exact le_rfl | exact (Nat.le_add_right ..).trans b)

/-- The weights on the calls of the translator's code. -/
abbrev inRelay : (Bytes ⊕ Wire.Move F.R) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (onWire u v w) fun _ => 0
theorem costs_ideal (x named) : Costs (inRelay u v w) (ideal' (F := F) (C := C) (C' := C') x named) w := Costs.map (Costs.call le_rfl)
theorem costs_inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (n) : Costs (inRelay u v w) (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem costs_touch (s : F.Copy C C') (rid) : Costs (inRelay u v w) (s.touch rid) (3 * F.most * w) := by
  unfold Copy.touch
  refine Costs.ite trivial ((costs_each fun _ => (costs_ideal ..).map).bind (b := F.most * w + F.most * w) (fun _ => ?_) (by rw [Nat.mul_assoc]; omega))
  refine (costs_each fun _ => (costs_ideal ..).map).bind (b := F.most * w) (fun _ => ?_) le_rfl
  exact (costs_each (k := w) fun a => costs_ideal u v w (.coin (F.name rid a)) _).bind (b := 0) (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind
    (fun _ => Costs.pure _ 0) le_rfl) le_rfl) le_rfl
theorem length_items (o : F.Order) (rid) : (o.items rid).length ≤ 3 * F.most := by
  rw [Order.items, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 3 fun x hx => ?_).trans (by simp [Nat.mul_comm])
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  simp only [List.length_append]
  split_ifs <;> simp

theorem costs_translate {P : F.RunPlayer C C' α} {n} (h : Costs (onRun u v w) P n) : Costs (onWire u v w) (translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move, onRun]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((costs_ideal ..).bind (fun _ => Costs.pure _ 0) (by omega))
  · trivial
  · exact Costs.ite (costs_touch ..).map trivial
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ((costs_inner u v w _ 0).bind (b := 3 * F.most * w) (fun r => ?_) (by omega)) trivial
    split
    exacts [(costs_touch ..).map, trivial]
  · split
    · exact ((costs_forM (fun _ => costs_ideal ..) _).le (Nat.mul_le_mul_right _ (length_items ..))).map
    · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (costs_inner ..).map
end Swap

theorem joinedCalls : JoinedCalls := fun p F C C' X _ P h h' h'' m b hP => by
  have k (u v w) : Costs (Swap.onWire u v w) (translate X (through X P)) (u * h + v * h' + w * m + 6 * F.most * w * b) :=
    Swap.costs_translate X u v w (Swap.costs_through X u v w
      ((((((Costs.of_calls hP.1).times u).add ((Costs.of_calls hP.2.1).times v)).add ((Costs.of_calls hP.2.2.2.1).times w)).add
        ((Costs.of_calls hP.2.2.2.2).times _)).mono
        (by rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | _ | z | _ | _ | _) <;> simp [Swap.onMail]) le_rfl))
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 1 0).mono ?_ (by simp)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals rintro (z | z | _ | _ | _) <;> simp [Swap.onWire]

set_option exponentiation.threshold 600 in
theorem engineNumbers : EngineNumbers := fun p F h h' m b hN dg mac hK hR hS hh hh' hm hb => by
  refine ⟨?_, ?_⟩
  swap
  · have : h' + (m + 6 * F.most * b) ≤ 2 ^ 129 := by rw [Nat.mul_assoc]; omega
    have : (h' : ℝ) + (m + 6 * F.most * b : ℕ) ≤ 2 ^ 129 := by exact_mod_cast this
    rw [MoulinCores.Join.bits_ofNat 256, MoulinCores.Join.bits_ofNat 126]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by positivity)).trans (by norm_num)
  have c : h + (2 + (p.N + 1) * parts 0) * m ≤ 2 ^ 128 + 2 ^ 121 := by simp only [parts]; omega
  have a : (p.N + 3) * (h + (2 + (p.N + 1) * parts 0) * m) + m ≤ 2 ^ 134 :=
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hN 3) c) hm).trans (by norm_num)
  have k : 1 / (Fintype.card F.R.K : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK)
  have r : 1 / (residues F.words.check.Λ : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hR)
  have s : 1 / (residues F.small.check.Λ : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hS)
  simp only [error]
  generalize h + (2 + (p.N + 1) * parts 0) * m = n at c a
  generalize (p.N + 3) * n + m = t at a
  have c' : (n : ℝ) ≤ 2 ^ 128 + 2 ^ 121 := by exact_mod_cast c
  have a' : (t : ℝ) ≤ 2 ^ 134 := by exact_mod_cast a
  have m' : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hm
  rw [dg, mac, MoulinCores.Join.bits_ofNat 122, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := 3 * (2 ^ 134 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 120 * (1 / 2 ^ 256 + 1 / 2 ^ 256) +
    (2 ^ 128 + 2 ^ 121) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 256))) ?_ (by norm_num)
  gcongr

theorem onEngine (toRuns : ToRuns) (overRuns : OverRuns) (calls : JoinedCalls) (wire : Wire.UnforgeableOnMessages)
    (numbers : Wire.NumbersOnMessages) : UnforgeableOnEngine := fun p F C C' X N P k h h' h'' m b₀ ε a J cap hP => by
  have a₁ := toRuns p F C C' X N P k h h' h'' m b₀ ε J hP
  have b := overRuns p F C C' X N (through X P) k ε J
  have n := calls p F C C' X _ P h h' h'' m b₀ hP
  have c := wire p F.R C C'.1 N _ _ _ _ ε J.profile J.rings J.sets.2 C'.2 cap n
  have d := numbers p F.R C C'.1 N _ _ _ _ ε a J.profile J.rings J.sets.2 C'.2 cap n
  intro m' A
  simp only [m', A] at *
  constructor <;> linarith

end MoulinTables.Run
