import Rime.Proof.Game.MassMarkBase
import Rime.Proof.Game.MassWork
import Rime.Proof.Game.RareOf
import Rime.Proof.Shake.FullGuardKey
import Rime.Proof.Shake.FullGuardSess
import Rime.Proof.Shake.FullPassBase
import Rime.Proof.Shake.TurnString
open Common.Hop Rime.Encoding Rime.Model Rime.Shake.Guarding
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
namespace Guarding
section
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop} {P : α → Prop}
  (never : ∀ x r, good x → ¬ rare x r)
include never
theorem via_same {t t' : (x : Q) → Prog Z V (R x)} (e : ∀ x, good x → t x = t' x) {p : Prog Q R α} (h : Fine good rare P p) :
    p.via t = p.via t' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    exact congrArg₂ Prog.bind (e x h.1) (funext fun r => ih r ((h.2 r).resolve_left (never x r h.1)))
theorem via_leaves (t : (x : Q) → Prog Z V (R x)) {p : Prog Q R α} (h : Fine good rare P p) : Leaves P (p.via t) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (t x)) fun r _ => ih r ((h.2 r).resolve_left (never x r h.1))
end
variable {ρ : Row} {W : World ρ.n} {α : Type} {D : Bytes → Prop} {hd : Bytes}
theorem good_ite {P : α → Prop} {b : Prop} {d : Decidable b} {p q : X (signer ρ W) α} (h : Good D hd P p) (h' : Good D hd P q) :
    Good D hd P (@ite _ b d p q) := by split_ifs; exacts [h, h']
def Inv (s : Model.State ρ W) : Prop := ∀ m, Kept (s.kept m)
theorem fine_opening : Good D hd (fun r => Inv r.2) (setup (ρ := ρ) (W := W)) := by
  refine Fine.bind (P := fun _ => True) (fun _ => trivial) fun seed _ =>
    Fine.bind (fine_each (P := fun _ => True) fun j => ?_) fun _ _ _ _ _ e => nomatch e
  exact good_ite (quiet_H _) trivial
theorem fine_answer (long : Long D hd) (x y) {s : Model.State ρ W} (h : Inv s) : Good D hd (fun r => Inv r.2) (Model.answer x y s) := by
  cases y <;> simp only [Model.answer]
  · show Inv _
    split_ifs <;> exact h
  · split
    · exact good_ite (Fine.bind (quiet_round1 ..) fun _ _ => h) h
    · exact h
  · split
    · exact Fine.bind (quiet_round ..) fun _ _ => h
    · exact h
  · split
    · exact good_ite (Fine.bind (quiet_recover ..) fun _ _ => h) h
    · exact h
  · exact good_ite (fun _ => Fine.map (quiet_sign ..) fun _ _ => h) h
  · split
    · rename_i m y _ g a _
      refine Fine.map (Fine.via (fun z u => ?_) (fine_session long g a.toShare y (h m))) fun r u m' => ?_
      · cases z
        · exact And.intro trivial fun _ => .inr id
        · exact And.intro u fun o => Classical.em (take 64 o = hd)
        · exact id
        · exact id
      · by_cases c : m' = m
        · subst c; simpa using u
        · simpa [update_of_ne c] using h m'
    · exact h
theorem fine_final (long : Long D hd) (k least weak f) (s : Model.State ρ W) :
    Good D hd (fun _ => True) (Model.final k least weak f s) := by
  unfold Model.final
  cases s.description
  · trivial
  refine Fine.bind (quiet_check ..) fun o _ => ?_
  cases o
  · trivial
  · refine Fine.bind (fine_pointOf long (fun y u => ?_) ..) fun _ _ => trivial
    exact And.intro u fun o => Classical.em (take 64 o = hd)

variable (C : Whole.Coding (signer ρ W))
abbrev head : Bytes := padded "rime/keygen/description"
theorem long_described (fits : C.w.Fits) (n : 1 ≤ ρ.n) : Long (Described C) head := fun _ d =>
  ⟨described_take d, by have := Shake.described_long fits n d; omega⟩
def rareAt (L : ℕ) : (z : Hash) → Set (Ans L z)
  | .inl _ => ∅ | .inr _ => {o | take 64 ((Whole.stream o).cut 0 256) = head}
theorem rare_mass {L : ℕ} (h : 64 ≤ L) (z : Hash) (_ : z.isRight) : (law L z).toOuterMeasure (rareAt L z) ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with y | y
  · simp [rareAt]
  have small : ENNReal.ofReal (1 / 2 ^ 512) = ((2 ^ 512 : ℕ) : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, Nat.cast_pow, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  rw [small]
  refine le_trans (MeasureTheory.measure_mono fun o ho => ?_) (slot_mass (X := B L) (S := Dig) (fun o i => o ⟨i, i.2.trans_le h⟩)
    (fun o s j => if e : j.val < 64 then s ⟨j, e⟩ else o j) (fun _ _ => funext fun i => by simp)
    (fun _ _ => funext fun j => by by_cases e : j.val < 64 <;> simp [e]) (fun i => head.getD i 0)
    (by rw [Whole.card_B, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]) (by positivity))
  funext i
  have u : i.val < 256 := i.2.trans (by omega)
  have ho : take 64 ((Whole.stream o).cut 0 256) = head := ho
  rw [← ho, take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2, List.getElem?_ofFn, dif_pos u, Option.getD_some]
  show _ = Whole.stream o (0 + i)
  rw [Nat.zero_add, Whole.stream, dif_pos (i.2.trans_le h)]
abbrev Bad (L : ℕ) (z : Hash) (r : Ans L z) : Prop := z.isRight ∧ r ∈ rareAt L z
theorem guarded_eq (z : Ora (signer ρ W)) (h : goodO (Described C) z) : guarded C z = text C z := by
  cases z
  case f y => exact if_neg h
  all_goals rfl
theorem text_till (z : Ora (signer ρ W)) : Till (Bad C.L) (fun a => ¬ rareO head z a) (text C z) (text C z) := by
  cases z
  case f y =>
    refine Till.ask (V := Ans C.L) (Sum.inr y) _ _ fun o n => ?_
    exact Till.ret _ fun e => n ⟨rfl, e⟩
  all_goals exact .refl (leaves_true _ |> fun h => by simpa only [rareO, not_false_eq_true] using h)
theorem till_up {P : α → Prop} {p : X (signer ρ W) α} (h : Good (Described C) head P p) :
    Till (Bad C.L) P (p.via (text C)) (p.via (guarded C)) := h.till fun z u => (guarded_eq C z u).symm ▸ text_till C z
theorem till_down {P : α → Prop} {p : X (signer ρ W) α} (h : Good (Described C) head P p) :
    Till (Bad C.L) P (p.via (guarded C)) (p.via (text C)) := h.till fun z u => (guarded_eq C z u).symm ▸ text_till C z
theorem text_one (z : Ora (signer ρ W)) : Law.Calls Sum.isRight (text C z) 1 := by
  cases z
  case a rho =>
    refine Law.calls_mono (n := 0) (calls_add (m := 0) (n := 0) ?_ fun _ => trivial) (by omega)
    exact calls_each (n := 0) fun _ => calls_each (n := 0) fun _ => And.intro le_rfl fun _ => trivial
  all_goals exact And.intro le_rfl fun _ => trivial
theorem guarded_one (z : Ora (signer ρ W)) : Law.Calls Sum.isRight (guarded C z) 1 := by
  cases z
  case f y => exact calls_ite trivial (text_one C _)
  all_goals exact text_one C _
theorem few {t : (z : Ora (signer ρ W)) → Code C.L z.Ans} (one : ∀ z, Law.Calls Sum.isRight (t z) 1) {p : X (signer ρ W) α} {n m : ℕ}
    (h : Law.Calls (fun _ => true) p n) (l : n ≤ m) : Law.Calls Sum.isRight (p.via t) m :=
  Law.calls_mono (calls_via (k := 1) h fun z => by simpa using one z) (by omega)
theorem no_rare (z : Ora (signer ρ W)) (r) (h : goodO (fun _ => True) z) : ¬ rareO hd z r := by
  cases z
  case f y => exact (h trivial).elim
  all_goals exact id
theorem ans_countable (L : ℕ) (z : Hash) : Countable (Ans L z) := by cases z <;> infer_instance
theorem rows_pos : ∀ ρ ∈ allowed, 1 ≤ ρ.n := by decide +kernel
theorem long_stream (w : Wire (setting ρ W)) : 64 ≤ (code w).L := by
  show 64 ≤ reach _ _
  unfold reach; omega
end Guarding
open Rime.Shake.Guarding
theorem guardDown : Plan.GuardDown := by
  intro ρ hρ W₀ VK σ lab w S c hw ok x k least weak Y v M b n
  obtain ⟨a, a', a''⟩ := work_holds ρ hρ (marked W₀ lab σ)
  have long := long_described (code w) hw.1 (rows_pos ρ hρ)
  have := ans_countable (code w).L
  have e : setup.via (text (code w)) = setup.via (guarded (code w)) :=
    via_same (no_rare (hd := [])) (fun z u => by cases z <;> first | rfl | exact (u trivial).elim) fine_opening
  unfold chance Model.game
  refine (Rarely.chance_map ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (Rarely.chance_map ..).symm))
  refine le_of_le_of_eq ?_ (congrArg (fun f => (Game.on _ f _ _).chance Y + _) e.symm)
  refine (till_le Sum.isRight (rareAt _) (o := Sum.isLeft) (Inv := Shake.Guarding.Inv) (fun y s h i => ?_) (fun y s h i => ?_)
    (fun f s _ => till_down _ (fine_final long ..)) _ (via_leaves (no_rare (hd := [])) _ fine_opening) Y).trans (add_le_add le_rfl
    (Rarely.seldom (by positivity) (rare_mass (long_stream w)) (fun y h => ?_) (few _ (guarded_one _) a (Nat.le_add_right ..))
      (fun y s h => ?_) (fun f s => few _ (guarded_one _) (a'' ..) (Nat.le_add_right ..)) b n))
  all_goals rcases y with z | y
  · exact ⟨rfl, fun _ => i⟩
  · exact nomatch h
  · exact (h rfl).elim
  · exact till_down _ (fine_answer long x y i)
  · exact ⟨z, id, fun _ => rfl⟩
  · exact nomatch h
  · exact (h rfl).elim
  · exact few _ (guarded_one _) (a' x y s) (Nat.le_add_right ..)
theorem guardUp : Plan.GuardUp := by
  intro ρ hρ W₀ VK σ lab w S c hw ok x k least weak X v M b n
  obtain ⟨a, a', a''⟩ := work_holds ρ hρ (marked W₀ lab σ)
  have pos := rows_pos ρ hρ
  have long := long_described (code w) hw.1 pos
  have := ans_countable (code w).L
  have big : ρ.n ≤ work (setting ρ (marked W₀ lab σ)) (Share.work ρ) := by
    have : ρ.n ≤ (setting ρ (marked W₀ lab σ)).width := Nat.le_add_right ..
    unfold work; nlinarith
  unfold middle
  refine (till_le Sum.isRight (rareAt _) (o := Plan.onHash) (Inv := Shake.Guarding.Inv) (fun y s h i => ?_) (fun y s h i => ?_)
    (fun f s _ => till_up _ (fine_final long ..)) _ ?_ X).trans (add_le_add le_rfl
    (Rarely.seldom (by positivity) (rare_mass (long_stream w)) (fun y h => ?_) ?_
      (fun y s h => ?_) (fun f s => few _ (text_one _) (a'' ..) (Nat.le_add_right ..)) b n))
  · rcases y with (z | y) | y
    exacts [⟨rfl, fun _ => i⟩, (nomatch h), (nomatch h)]
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    exacts [(h rfl).elim, till_up _ (fine_answer long x y i), .refl (leaves_map _ fun _ => i)]
  · have u : Leaves (fun r => Shake.Guarding.Inv r.2.base) (Shake.opening (code w) S) :=
      leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ _ _ _ e => nomatch e
    exact leaves_bind u fun _ u => u
  · rcases y with (z | y) | y
    exacts [⟨z, id, fun _ => rfl⟩, (nomatch h), (nomatch h)]
  · refine Law.calls_map.2 (calls_le (n := 0) (calls_sample _) (fun seed => calls_add (m := 0) (calls_each (n := 1 + c) fun j => calls_ite
      (Law.calls_map.2 (calls_add (text_one _ _) fun _ => Passing.calls_any (ok.costs.1 _))) trivial) fun _ => trivial) ?_)
    rw [Nat.mul_add]; omega
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · exact (h rfl).elim
    · exact few _ (text_one _) (a' x y s) (Nat.le_add_right ..)
    · refine Law.calls_map.2 (calls_ite trivial (calls_le (text_one _ _) (fun _ => Passing.calls_any (ok.costs.2.1 ..)) ?_))
      have := Nat.le_mul_of_pos_left c pos
      omega
end Rime.Shake
