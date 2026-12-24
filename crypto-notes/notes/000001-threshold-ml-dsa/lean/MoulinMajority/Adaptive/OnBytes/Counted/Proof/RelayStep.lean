import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFacts
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFall
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayHeavy
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayKem
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRun
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelaySource
/-! # One call of the safe -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {z : Seen G} {u : Val} {x : SecretCall G} {g : Code} (k : Kit G)

def kept (β j p : ℕ) : Rep (HiddenStore G × Memo) := fun z w => facts ⟨z.1.fixed, z.2⟩ w.fst ∧ store β j p z.1 w.snd
/-- The facts in the input of a call, one step on. -/
abbrev factsCode : Code := .comp .snd (.comp .fst (.comp .snd .fst))
abbrev lightCode (g : Code) : Code := .comp (.pair (.comp .fst .snd) (.pair factsCode (.comp .snd .snd))) (.pair .id g)
theorem once_eq (e : ¬ x matches .fall ..) (y) : Stored.once k x y = Stored.answer k x y := by cases x <;> first | rfl | exact absurd rfl e
theorem ex_light {J : Port _ UniformCell.Ans} (e : heavy x = false) (hu : sees z u)
    (h : Cost.Ex E δ J (pair v (pair u w)) (direct k x z) (Cost.both (secReply b x) (store β j p)) g n) :
    Cost.Ex E δ J (pair v (pair u w)) (Stored.once k x (z.s, z.m)) (Cost.both (secReply b x) (kept β j p)) (lightCode g) (n + 20) := by
  rw [once_eq k (by cases x <;> first | exact Bool.false_ne_true | cases e), answer_eq hu.filled k x (by cases x <;> first | exact Bool.false_ne_true | cases e)]
  refine exLe (exBind (m := 15) (Ex.leaves h (light_fixed k x e)) fun y => ?_) (by omega)
  rw [y.ok.2, List.drop_length]
  exact exPure ⟨pair y.w.fst (pair u.snd y.w.snd), _, rfl, ⟨y.ok.1.1, y.ok.2.symm ▸ hu.2, y.ok.1.2⟩, le_rfl⟩
abbrev heavyCode (g : Code) : Code := .comp (.comp (.pair (.comp (placeCode 0) (.comp .snd .fst)) (.pair .snd (.comp (placeCode 1) (.comp .snd .fst))))
  (.pair .id (.comp state_made.code (.pair factsCode (.comp (placeCode 2) .snd))))) (.pair .id g)
theorem ex_heavy [Dice E] [Flips E] {a a' : ℕ} (e : ¬ Linking.Sec.isOra x) (hu : sees z u) (h : Cost.Ex E δ (near true (2 ^ 15) f) (pair v (pair u w))
    (direct k x z) (stating β (secReply b x) j p z.s.fixed a a') g n) (l : a + a' < 2 ^ 330) : Cost.Ex E δ (near true (2 ^ 15) f) (pair v (pair u w))
      (Stored.answer k x (z.s, z.m)) (Cost.both (secReply b x) (kept β j p)) (heavyCode g) (n + a * (8 * big β) + a' * (2 ^ 37 + f) + 2 ^ 9) := by
  rw [answer_eq hu.filled k x e]
  refine exLe (exBind (m := a * (8 * big β) + a' * (2 ^ 37 + f) + 2 ^ 8 + 36) h fun y => ?_) (by omega)
  obtain ⟨h₁, h₂, L, h₃, h₄, h₅, h₆⟩ := y.ok
  rw [h₃, List.drop_left]
  refine exLe (exMap (m := 17) ((state_made.spec E δ β f ⟨z.s.fixed, z.m⟩ L a a' _ _ hu.2 h₄ h₅ h₆ l).after (k := 15) rfl)
    fun m' => ⟨pair (place 0 y.w) (pair m'.w (place 1 y.w)), 15, rfl, ⟨h₁, ?_, h₂⟩, by decide⟩) (by omega)
  change facts ⟨y.a.2.fixed, _⟩ _
  rw [h₃]; exact m'.ok
abbrev idle : Dig × List (Bytes × Bytes × ℕ) × List Bytes × List Bytes := (0, [], [], [])
abbrev dropCode : Code := .ite (ap .get (getCode 21 (.comp .snd .snd)) (.comp (placeCode 1) .fst))
  (.pair (quote (code idle)) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd))) (heavyCode (.comp (fall_made k).code (.pair .fst (.comp .snd .snd))))
def safeCodes : List Code := List.replicate 10 (.num 0) ++ [lightCode (hash_made k).code, lightCode (hedge_made k).code, lightCode (host_made k).code,
  lightCode (nonce_made k).code, lightCode (seed_made k).code, lightCode (enc_made k).code, lightCode (pair_made k).code,
  lightCode (outside_made k).code, lightCode (run_made k).code, lightCode (tag_made k).code, lightCode (check_made k).code,
  lightCode (commit_made k).code, heavyCode (pad_made k).code, heavyCode (draws_made k).code, heavyCode (dither_made k).code,
  heavyCode (wide_made k).code, heavyCode (disclose_made k).code, heavyCode (refused_made k).code, dropCode k]
abbrev safeCode : Code := Cost.pick (.comp .fst .fst) (safeCodes k) 0
theorem picked {J : Port _ UniformCell.Ans} {q : OnCells α} {r : Rep α} (i : ℕ) (e : (safeCodes k)[i]? = some g) (ht : v.fst = num i)
    (h : Cost.Ex E δ J (pair v w) q r g n) (hi : i < 32 := by decide) : Cost.Ex E δ J (pair v w) q r (safeCode k) (n + 1000) := by
  refine exLe (Ex.pick (m := 3) (congrArg (fun w => Prog.ret (w, 3)) ht) e h) ?_
  have := Nat.size_le.2 (show i < 2 ^ 5 from hi)
  have := Nat.mul_le_mul (show i + 1 ≤ 32 from hi) (show 3 + 3 * i.size + 6 ≤ 24 by omega)
  omega
variable [L : Lends E G k β π] (hv : secCall β x v) (hu : sees z u) (hw : store β j p z.s w)
include L hv hu hw
theorem light_host (e : heavy x = false) (r : Room j z.s) : Cost.Ex E δ (near false (big β + 2 ^ 13) f) (pair v (pair u w)) (Stored.once k x (z.s, z.m))
    (Cost.both (secReply b x) (kept β j (p + 4))) (safeCode k) (256 * big β + 8 * π + 2 * f + 20 + 1000) := by
  have A {P g} (h : Light k P g) (o : P x) := ex_light k e hu (h E β π δ f b j p x z v u w o hv hu hw r)
  cases x <;> cases e
  case hash => exact picked k 10 rfl hv.1 (A (hash_made k).spec rfl)
  case hedge => exact picked k 11 rfl hv.1 (A (hedge_made k).spec rfl)
  case source => exact picked k 12 rfl (hv ▸ rfl) (A (host_made k).spec rfl)
  case nonce => exact picked k 13 rfl (hv ▸ rfl) (A (nonce_made k).spec rfl)
  case seed => exact picked k 14 rfl (hv ▸ rfl) (A (seed_made k).spec rfl)
  case enc => exact picked k 15 rfl hv.1 (A (enc_made k).spec rfl)
  case pair => exact picked k 16 rfl (by obtain ⟨_, _, _, _, e, -⟩ := hv; rw [e]; rfl) (A (pair_made k).spec rfl)
  case outside => exact picked k 17 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (outside_made k).spec rfl)
  case run => exact picked k 18 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (run_made k).spec rfl)
  case tag => exact picked k 19 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (tag_made k).spec rfl)
  case check => exact picked k 20 rfl (by obtain ⟨_, _, _, e, -⟩ := hv; rw [e]; rfl) (A (check_made k).spec rfl)
  case commitHash => exact picked k 21 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (commit_made k).spec rfl)
/-- A fall spends the credit of the entries that it walks. -/
theorem heavy_host {φ : Fees} (e : heavy x = true) (o : ¬ Linking.Sec.isOra x) (lb : leakBits β j ≤ b) (l₁ : 2 ^ 39 + 2 * f ≤ φ.sec)
    (l₂ : 2 ^ 45 + 152 * f ≤ φ.show) : ∃ p' n, n + 32 * big β * p' + 2 ^ 12 ≤ secFee φ x + 32 * big β * p ∧ Cost.Ex E δ (near true (2 ^ 15) f)
      (pair v (pair u w)) (Stored.once k x (z.s, z.m)) (Cost.both (secReply b x) (kept β j p')) (safeCode k) n := by
  have A {P a A F g} (h : Heavy k P a A F g) (o' : P x) (l : 0 + a < 2 ^ 330 := by norm_num) :=
    ex_heavy k o hu (h E β π δ f b j p x z v u w o' hv hu hw) l
  cases x <;> cases e
  case ask => exact absurd rfl o
  case onlinePad => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 22 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (pad_made k).spec rfl)⟩
  case draws => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 23 rfl (by obtain ⟨_, e, -⟩ := hv; rw [e]; rfl) (A (draws_made k).spec rfl)⟩
  case dither => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 24 rfl (by obtain ⟨_, _, _, e, -⟩ := hv; rw [e]; rfl) (A (dither_made k).spec rfl)⟩
  case wide => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 25 rfl hv.1 (A (wide_made k).spec rfl)⟩
  case disclose => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 26 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (disclose_made k).spec rfl)⟩
  case refused => exact ⟨p, _, by dsimp only [secFee]; omega, picked k 27 rfl (by obtain ⟨_, _, e, -⟩ := hv; rw [e]; rfl) (A (refused_made k).spec rfl)⟩
  case fall h set pads =>
    have ⟨a, a', e, _, _, few⟩ := hv
    have t : v.fst = num 28 := by rw [e]; rfl
    have W : Ev E (pair v (pair u w)) z.s (store β j p) (.comp .snd .snd) 3 := ⟨_, _, rfl, hw, le_rfl⟩
    have H : Ev E (pair v (pair u w)) h seat (.comp (placeCode 1) .fst) 5 := ⟨code h, _, by rw [e]; rfl, Code.Safe.seat_sized (E := E) h, le_rfl⟩
    have T : Ev E (pair v (pair u w)) (h ∈ z.s.down) _ _ _ := evMem (h := inferInstance) (h' := H)
    have z₀ : (code idle).size ≤ 2 ^ 10 := by decide +kernel
    dsimp only [secFee]
    by_cases q : h ∈ z.s.down
    · refine ⟨p, _, ?_, picked k 28 rfl t (exIte (m := 2 ^ 11) (m' := 0) T (fun _ => exPure ?_) fun q' => absurd q q')⟩
      · rw [Nat.add_mul _ 1 φ.sec]; omega
      · have I : Ev E (pair v (pair u w)) () (fun _ y => y = code idle) (quote (code idle)) (2 ^ 10) := ⟨_, _, run_quote .., rfl, z₀⟩
        have F : Ev E (pair v (pair u w)) (z.s, z.m) (kept β j p) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)) 9 :=
          ⟨_, _, rfl, ⟨hu.2, hw⟩, le_rfl⟩
        exact ((I.two F).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ p ▸ ⟨⟨rfl, z₀.trans (le_trans (by unfold leakBits; nlinarith) lb)⟩, p'⟩).le (by omega)
    · have m := (mass_le q).trans hw.2.1
      have few' := mass_lt (h := h) hw
      have K := ex_heavy k (δ := δ) (f := f) (v := v) (w := w) (g := .comp _ (.pair .fst (.comp .snd .snd))) o hu (exAs _ (via_fall ..)
        (((fall_made k).spec E β π δ _ _ _ b j p h set pads z.s v w hv hw q lb).after (k := 5) rfl)) (by omega)
      refine ⟨p - mass z.s h, _, ?_, picked k 28 rfl t (exIte (m := 0) T (fun q' => absurd q' q) fun _ => K)⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le m
      have := Nat.mul_le_mul_left (set.length + pads.length + 1) l₁
      rw [Nat.add_sub_cancel_left, Nat.zero_max]
      generalize set.length + pads.length = a at *
      nlinarith
end MoulinMajority.Adaptive.OnBytes.Code.Relay
