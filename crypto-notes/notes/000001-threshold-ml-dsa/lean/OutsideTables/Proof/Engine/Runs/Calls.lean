import OutsideTables.Proof.Engine.Runs.Names
import OutsideTables.Proof.Engine.Basic
import MoulinCores.Proof.Engine.Runs.Joined
import MoulinCores.Proof.Join.Figures

/-! # The calls of both translators, and the added terms in numbers -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinCores (Costs costs_iff bits)
open MoulinCores.Run.Swap (costs_each costs_forM costs_aside)

namespace Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (X : F.Rules C C') {α : Type} (u v w t : ℕ)
/-- The weights `u`, `v` and `w` for calls of `H`, of `G` and of the game, and `t` more for a hand-off or a test. -/
def onWire : Bytes ⊕ Move F.R → ℕ
  | .inl _ => u | .inr (.oracle _) => v | .inr (.hand ..) | .inr (.take ..) | .inr (.seeds ..) | .inr (.show ..) => w + t | _ => w
/-- The price of a move of the adversary of the functionality. -/
def onRun : Bytes ⊕ F.Turn C C' (F.setting C C').Adv → ℕ
  | .inl _ => u | .inr (.late (.hand ..)) => w | .inr (.late x) => onWire u v w t (.inr x) | .inr (.hand ..) => w + t | .inr (.engine _) => 0
  | .inr (.start ..) => w + 2 * p.most * w | .inr (.read _) => 2 * p.most * w | .inr (.join ..) => w + w | _ => w
/-- The price of a move on messages. -/
def onMail : Bytes ⊕ F.Turn C C' (F.Mail C C') → ℕ
  | .inl _ => u | .inr (.late (.hand ..)) => w | .inr (.late x) => onWire u v w t (.inr x) | .inr (.hand ..) => w + t | .inr (.engine (.hash _)) => 0
  | .inr (.start ..) | .inr (.read _) | .inr (.join ..) => w + (4 * p.most + 1) * w | _ => w

theorem costs_through {P : F.MailPlayer C C' α} {n} (h : Costs (onMail u v w t) P n) : Costs (onRun u v w t) (through X P) n := by
  have sim {β : Type} (x : (F.setting C C').Acts β) (k) : Costs (onRun (F := F) (C := C) (C' := C') u v w t)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))) k := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x k)
    exact fun z => Costs.call (le_refl 0)
  have e : (4 * p.most + 1) * w = 2 * p.most * w + 2 * p.most * w + w := by ring
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | x | z | _ | _ | _) s
  case inr.late => exact Costs.map (Costs.call (by cases x <;> exact le_rfl))
  case inr.start =>
    refine Costs.bind (b := 2 * p.most * w) (Costs.call le_rfl) (fun a => ?_) (by simp only [onRun, onMail]; omega)
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (b := 0) (Costs.call le_rfl) (fun _ => (sim ..).map) le_rfl
  all_goals first
    | exact sim ..
    | (refine Costs.map (Costs.call ?_); first | exact le_rfl | (simp only [onRun, onMail]; omega))

/-- The mark of `Names`, on the moves of both adversaries. -/
def namesRun : Bytes ⊕ F.Turn C C' (F.setting C C').Adv → Bool
  | .inr (.engine (.hash (.name _))) | .inr (.start ..) | .inr (.join ..) => true | _ => false
def namesMail : Bytes ⊕ F.Turn C C' (F.Mail C C') → ℕ | .inr (.engine (.hash _)) | .inr (.start ..) | .inr (.join ..) => 1 | _ => 0
theorem names_through {P : F.MailPlayer C C' α} {n} (h : Costs namesMail P n) : Costs (fun x => (namesRun x).toNat) (through X P) n := by
  have sim {β : Type} {x : (F.setting C C').Acts β} (hx : x.Calls Names.isName 0) (k) : Costs (fun x => (namesRun (F := F) (C := C) (C' := C') x).toNat)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))) k := by
    refine Costs.le (Costs.via ?_ (Costs.of_calls hx)) (Nat.zero_le _)
    rintro ((_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> exact Costs.call le_rfl
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | z | _ | _ | _) s
  case inr.start =>
    refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun _ => (sim (Names.started_calls ..) _).map) le_rfl
  case inr.engine.hash => exact Costs.map (Costs.call (Bool.toNat_le _))
  case inr.engine.join => exact sim (Names.join_calls ..) _
  case inr.engine.reply => exact sim (Names.reply_calls ..) _
  case inr.engine.verdict => exact sim (Names.verdict_calls ..) _
  all_goals exact Costs.map (Costs.call le_rfl)

/-- The weights on the calls of the translator's code. -/
abbrev inRelay : (Bytes ⊕ Move F.R) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (onWire u v w t) fun _ => 0
theorem costs_ideal (x) : Costs (inRelay u v w t) (ideal' (F := F) (C := C) (C' := C') x) w := Costs.map (Costs.call le_rfl)
theorem costs_inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (n) : Costs (inRelay u v w t) (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem costs_touch (s : F.Copy C C') (rid) : Costs (inRelay u v w t) (s.touch rid) (2 * p.most * w) := by
  unfold Copy.touch
  refine Costs.ite trivial ((costs_each fun _ => (costs_ideal ..).map).bind (b := p.most * w) (fun _ => ?_) (by rw [Nat.mul_assoc]; omega))
  exact (costs_each fun _ => (costs_ideal ..).map).bind (b := 0) (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind
    (fun _ => Costs.pure _ 0) le_rfl) le_rfl) le_rfl

theorem costs_translate {P : F.RunPlayer C C' α} {n} (h : Costs (onRun u v w t) P n) : Costs (onWire u v w t) (Frame.translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | x | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move, onRun]
  · exact Costs.bind (b := 0) (Costs.call le_rfl) (fun _ => Costs.pure _ 0) le_rfl
  · trivial
  · exact Costs.ite (costs_touch ..).map trivial
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ((costs_inner u v w t _ 0).bind (b := w + 2 * p.most * w) (fun r => ?_) (by omega)) trivial
    split
    exacts [(costs_ideal ..).bind (fun _ => (costs_touch ..).map) le_rfl, trivial]
  · split
    exacts [Costs.map (Costs.call le_rfl), trivial]
  · exact Costs.ite trivial ((costs_inner u v w t _ 0).bind (b := w + w) (fun _ => (costs_ideal ..).bind (fun _ => (costs_ideal ..).map) le_rfl) (by omega))
  · cases x
    case hand => split; exacts [False.elim ‹_›, trivial]
    all_goals exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (costs_inner ..).map
end Swap

theorem joinedCalls : JoinedCalls := fun p F C C' X _ P h g h' m u b hP => by
  have k (a c w t) : Costs (Swap.onWire a c w t) (Frame.translate X (through X P)) (a * h + c * g + w * m + t * u + (4 * p.most + 1) * w * b) :=
    Swap.costs_translate X a c w t (Swap.costs_through X a c w t
      (((((((Costs.of_calls hP.1).times a).add ((Costs.of_calls hP.2.1).times c)).add ((Costs.of_calls hP.2.2.2.1).times w)).add
        ((Costs.of_calls hP.2.2.2.2.1).times t)).add ((Costs.of_calls hP.2.2.2.2.2).times _)).mono
        (by rintro (z | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) | z | _ | _ | _) <;> simp [Swap.onMail, Swap.onWire]) le_rfl))
  refine ⟨⟨costs_iff.1 ((k 1 0 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 1 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 0 1 0).mono ?_ (by simp)),
    costs_iff.1 ((k 0 0 0 1).mono ?_ (by simp))⟩, costs_iff.1 ((Swap.names_through X
      (((Costs.of_calls hP.2.2.1).add (Costs.of_calls hP.2.2.2.2.2)).mono ?_ le_rfl)).mono (fun x => ?_) le_rfl)⟩
  case refine_5 => rintro (z | _ | _ | _ | _ | _ | _ | _ | _ | z | _ | _ | _) <;> simp [Swap.namesMail]
  case refine_6 => rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> exact le_rfl
  all_goals rintro (z | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Swap.onWire]

set_option exponentiation.threshold 800 in
theorem engineNumbers : EngineNumbers := fun p F cap g h' m u b hM hh hmost dg mac hK hR hc hg hh' hm hu hb => by
  refine ⟨?_, ?_⟩
  swap
  · have a : (4 * p.most + 1) * b ≤ (4 * 2 ^ 19 + 1) * 2 ^ 100 := Nat.mul_le_mul (by omega) hb
    have a' : p.most * u ≤ 2 ^ 19 * 2 ^ 100 := Nat.mul_le_mul hmost hu
    have c : ((3 * (m + (4 * p.most + 1) * b) + p.most * u : ℕ) : ℝ) ≤ 2 ^ 124 := by exact_mod_cast (by omega : 3 * (m + (4 * p.most + 1) * b) + p.most * u ≤ 2 ^ 124)
    have g' : (g : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hg
    have u' : (u : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hu
    have c' : (cap : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hc
    have h₁ : (p.h : ℝ) ≤ 12 := by exact_mod_cast hh
    have q : (MoulinTables.prime : ℝ) = 506115506930881 := by norm_num
    simp only [layer]
    rw [MoulinCores.Join.bits_ofNat 256, MoulinCores.Join.bits_ofNat 511, MoulinCores.Join.bits_ofNat 125, q]
    refine le_trans (b := (2 * (2 ^ 128 + (12 + 1) * 2 ^ 100) + 2 ^ 100 + 2 ^ 65 + 1) * (1 / 2 ^ 256) + 2 ^ 65 * (1 / 506115506930881 ^ 4) +
      (2 ^ 128 + (12 + 1) * 2 ^ 100 + 1) ^ 2 * (1 / 2 ^ 511) + 2 ^ 124 * (1 / 2 ^ 256 : ℝ)) ?_ (by norm_num)
    gcongr
  have c : h' + b + (2 + (p.M + 1) * SeedEngine.parts 0) * m ≤ 2 ^ 128 + 2 ^ 122 := by simp only [SeedEngine.parts]; omega
  have a : (p.M + 3) * (h' + b + (2 + (p.M + 1) * SeedEngine.parts 0) * m) + m ≤ 2 ^ 134 :=
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hM 3) c) hm).trans (by norm_num)
  have k : 1 / (Fintype.card F.R.K : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK)
  have r : 1 / (residues F.words.check.Λ : ℝ) ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hR)
  have d : ((h' + b : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast (by omega : h' + b ≤ 2 ^ 129)
  simp only [error]
  generalize h' + b + (2 + (p.M + 1) * SeedEngine.parts 0) * m = n at c a
  generalize (p.M + 3) * n + m = t at a
  have c' : (n : ℝ) ≤ 2 ^ 128 + 2 ^ 122 := by exact_mod_cast c
  have a' : (t : ℝ) ≤ 2 ^ 134 := by exact_mod_cast a
  have m' : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hm
  rw [dg, mac, MoulinCores.Join.bits_ofNat 122, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := 3 * (2 ^ 134 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 120 * (1 / 2 ^ 256 + 1 / 2 ^ 256) +
    (2 ^ 128 + 2 ^ 122) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256)) + (2 ^ 129) ^ 2 / 2 ^ 512) ?_ (by norm_num)
  gcongr

end OutsideTables.Run
