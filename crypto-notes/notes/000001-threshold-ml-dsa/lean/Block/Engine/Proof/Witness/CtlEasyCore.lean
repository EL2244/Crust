import Block.Engine.Proof.Witness.CtlHalf
import MoulinUnaided.Proof.EngineWitness.CtlEasyCore
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (strand_sum)
export MoulinUnaided.Engine (Witness.Ctl.Easy.onCk)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
attribute [local irreducible] Z co poly strand
namespace Easy

def lp (B : Scene four) (e : ℕ) : ℕ :=
  if 12 ≤ e ∧ (e - 12) % 8 = 0 then (nth (fun l => B.c2.2 l (.inr 0) * 1) ((e - 12) / 8)).val else 0
def ckMove (B : Scene four) (γ : O) : O :=
  ∑ i ∈ range 128, Z ^ i * (if 6 ≤ i ∧ i < 42 then -(γ * (lp B (i - 6) : O)) else 0)
def easyRing (cl ck : Bool) (B : Scene four) (γ : O) : Field four → O
  | .line (.cl e) => if cl then (lp B e : O) else 0
  | .z .ck => if ck then ckMove B γ else 0
  | _ => 0
def easyPlot (cl ck : Bool) : Plot four := ⟨fun B γ _ => easyRing cl ck B γ, fun _ => 0, 0, 1⟩

theorem stride_dvd (f : Field four) : f.stride ∣ 16384 := by
  rcases f with l | _ | _ | _ | _ | _ | l | p
  any_goals cases l
  any_goals cases p
  all_goals simp only [Field.stride, Relation.stride, Part.stride]; norm_num
theorem In_lp (B : Scene four) (e : ℕ) : In 128 (lp B e : O) := by
  have := In_intCast (d := 128) (by norm_num) (lp B e : ℤ); simpa using this
theorem easy_mild (cl ck : Bool) : (easyPlot cl ck).Mild where
  ring B γ m f := by
    have z := In_zero (stride_dvd f)
    rcases f with l | _ | _ | _ | _ | _ | _ | p
    · cases l with
      | cl e => refine ⟨?_, fun _ => False.elim⟩; show In 128 (if cl then _ else 0); split_ifs; exacts [In_lp B e, z]
      | _ => exact ⟨z, fun _ _ => rfl⟩
    any_goals exact ⟨z, fun _ _ => rfl⟩
    cases p with
    | ck => exact ⟨In_all _, fun _ => False.elim⟩
    | _ => exact ⟨z, fun _ _ => rfl⟩
  zero _ _ _ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  ka _ _ _ _ := (len1_le 0).trans (by rw [size_eq_zero.2 rfl]; norm_num)
  apart B B' m m' f hf _ _ _ _ _ := by
    rcases f with l | _ | _ | _ | _ | _ | _ | p
    · cases l with
      | cl e => exact absurd hf (by simp [Field.step])
      | _ => rfl
    any_goals rfl
    cases p with
    | ck => exact absurd hf (by simp [Field.step])
    | _ => rfl

theorem lp_bridge (B : Scene four) {e : ℕ} (he : e < 12) : lp B e = 0 := by
  unfold lp; rw [if_neg (by omega)]
theorem lp_congr {B B' : Scene four} (h : B.c2 = B'.c2) : lp B = lp B' := by
  funext e; unfold lp; rw [h]
theorem ckMove_congr {B B' : Scene four} (h : B.c2 = B'.c2) (γ : O) : ckMove B γ = ckMove B' γ := by
  unfold ckMove; rw [lp_congr h]
theorem easyRing_congr (cl ck : Bool) {B B' : Scene four} {γ γ' : O} (f : Field four) (h : 6 ≤ f.step → B.c2 = B'.c2)
    (hγ : f.step = 8 → γ = γ') : easyRing cl ck B γ f = easyRing cl ck B' γ' f := by
  rcases f with l | _ | _ | _ | _ | _ | _ | p
  · cases l with
    | cl e => exact congrArg (fun y : ℕ → ℕ => if cl then (y e : O) else 0) (lp_congr (h le_rfl))
    | _ => rfl
  rotate_right
  · cases p with
    | ck => rw [hγ rfl]; exact congrArg (fun y : O => if ck then y else 0) (ckMove_congr (h (by simp [Field.step])) _)
    | _ => rfl
  all_goals rfl
theorem co_lp (B : Scene four) (e : ℕ) : co (lp B e : O) 0 = lp B e := by
  have := co_intCast (lp B e : ℤ) 0; simpa using this
theorem move_zero : (0 : Var → Fq) =
    Sum.elim (fun _ => 0) fun y => cell ((0 : Fin 728 → O) y.1) y.2 - cell ((0 : Fin 728 → O) y.1) y.2 := by
  funext v
  rcases v with _ | y
  · rw [Sum.elim_inl, Pi.zero_apply]
  · rw [Sum.elim_inr, sub_self, Pi.zero_apply]
theorem strand_ckMove (B : Scene four) {γ : O} (hγ : In 128 γ) {g : ℕ} (hg : g < 42) :
    strand 128 g (ckMove B γ) = if 6 ≤ g then -(γ * (lp B (g - 6) : O)) else 0 := by
  unfold ckMove
  rw [strand_sum (by norm_num) _ (fun i _ => ?_) (by omega)]
  · simp only [hg, and_true]
  · split_ifs
    · exact (hγ.mul (by norm_num) (In_lp B _)).neg (by norm_num)
    · exact In_zero (by norm_num)
theorem Ξ_zero (D : Scene four) (e : Fin 36) : D.Ξ e 0 0 0 0 = 0 := by
  have := Ξ_mul D (In_zero (d := 128) (by norm_num)) e 0 0 0 0
  simpa using this
theorem quad_zero (D : Scene four) (p : Fin 728) : D.quad p 0 = 0 := by
  have := quad_mul D (In_all 0) p 0
  simpa using this
theorem hide_onCk (D : Scene four) (x : O) (g : Fin 42) : D.hide (onCk x) g = low (D.s.cm * x) g := add_zero _
theorem plain_ua (D : Scene four) (x : O) (i e) : D.plain (onCk x) (.ua i e) = 0 := by simp [Scene.plain, onCk]
theorem plain_ub (D : Scene four) (x : O) (g) : D.plain (onCk x) (.ub g) = 0 := by simp [Scene.plain, onCk, strand_nil]
theorem plain_ko (D : Scene four) (x : O) (r) : D.plain (onCk x) (.ko r) = 0 := by simp [Scene.plain, onCk]
theorem secret_onCk (D : Scene four) (x : O) : D.secret (onCk x) = 0 := by
  funext s
  cases s with
  | e2 i e => exact (congrArg Neg.neg (plain_ua D x i e)).trans neg_zero
  | e3 g => exact (congrArg Neg.neg (plain_ub D x g)).trans neg_zero
  | e1 r =>
    show -(Γ • (0 : O) - D.s.ka r * 0) = 0
    rw [smul_zero, mul_zero, sub_zero, neg_zero]
  | _ => simp [Scene.secret, onCk]
theorem slip_claim (cl ck : Bool) (D : Scene four) (γ x : O) (h6 : ∀ g : Fin 6, low (D.s.cm * x) (g.castAdd 36) = 0)
    (e : Fin 36) : slip D γ (easyRing cl ck D γ) (onCk x) (.cl e) =
      γ * (if cl then (lp D e : O) else 0) + low (D.s.cm * x) (e.natAdd 6) := by
  have hs : shownSide (easyRing cl ck D γ) = 0 := by
    funext s; cases s <;> rfl
  have hh : (fun g : Fin 6 => -D.hide (onCk x) (g.castAdd 36)) = 0 := funext fun g => by
    rw [hide_onCk, h6, neg_zero]; rfl
  show 0 + γ * ((if cl then (lp D e : O) else 0) - 0 -
      if e.val < 12 then D.Ξ e 0 (shownSide (easyRing cl ck D γ)) 0 0 else 0) -
    (D.Ξ e (fun g => -D.hide (onCk x) (g.castAdd 36)) (D.secret (onCk x)) 0 0 - D.hide (onCk x) (e.natAdd 6)) = _
  rw [hs, hh, secret_onCk, Ξ_zero, hide_onCk, ite_self]; ring
theorem easy_tests (hO : OwnR) (cl ck : Bool) {D : Scene four} {τ : Tape four} {c : Coin3}
    (h : Last D 0 τ c (easyRing cl ck D (challenge c))) (hck : ck → cl ∧ D.s.cb = 0 ∧ D.s.cm = 1) :
    D.E1 ∧ (∀ r, D.Ω r = τ.os r + τ.w (.lk r) + (0 : Fin 1 → O) r) ∧ D.E6 (τ.pr D + 0) ∧
    (ck = false → D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c))) ∧
    (cl = ck → ∀ e, D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0) ∧
    ∀ r, size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  set γ := challenge c
  let x : O := if ck then ckMove D γ else 0
  have plain {l : Relation four} (hl : ∀ e, l ≠ .cl e) (hp : D.plain (onCk x) l = 0) :
      slip D γ (easyRing cl ck D γ) (onCk x) l = 0 := by
    cases l with
    | cl e => exact absurd rfl (hl e)
    | _ => exact (congrArg (0 + γ * 0 - ·) hp).trans (by ring)
  have hcb (g) : D.plain (onCk x) (.cb g) = 0 := by
    show low (D.s.cb * x) g + Θ • (0 : O) = 0
    cases ck
    · rw [show x = 0 from rfl, mul_zero, low_nil, smul_zero, add_zero]
    · rw [(hck rfl).2.1, zero_mul, low_nil, smul_zero, add_zero]
  have hlow (g : Fin 42) : low (D.s.cm * x) g = if ck ∧ 6 ≤ g.val then -(γ * (lp D (g - 6) : O)) else 0 := by
    cases ck
    · rw [show x = 0 from rfl, mul_zero, low_nil, if_neg (by simp)]
    · rw [(hck rfl).2.2, one_mul]; exact (strand_ckMove D (In_gamma c) g.2).trans (by simp [γ])
  have calm : Calmly D γ (easyRing cl ck D γ) (onCk x) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun g => plain nofun (plain_ub D x g), fun g => plain nofun (hcb g)⟩
  obtain ⟨ans, ko⟩ := h.answer hO calm fun r => ⟨(size_eq_zero.2 rfl).trans_le (Nat.zero_le _), 0,
    (size_eq_zero.2 rfl).trans_le (Nat.zero_le _), (plain (l := .ko r) nofun (plain_ko D x r)).symm ▸ Cong.refl _ _⟩
  obtain ⟨t14, hΩ⟩ := h.t14 hO fun _ => rfl
  refine ⟨t14, fun r => (hΩ r).trans (add_zero _).symm, h.t19 hO fun e he => ?_, fun hc => ?_, fun hc =>
    h.claims hO ans fun e => ?_, ko⟩
  · show co (if cl then (lp D e : O) else 0) 0 ≡ _ [ZMOD _]
    simp only [lp_bridge D he, Nat.cast_zero, ite_self, co_zero, Half.nth_nil, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]; rfl
  · subst hc
    refine h.binds hO calm ans rfl (fun i e => plain nofun (plain_ua D x i e)) (plain nofun ?_)
    exact mul_zero _
  · rw [slip_claim cl ck D γ x (fun g => by rw [hlow, if_neg]; simp) e, hlow]
    subst hc
    cases cl
    · simp only [Bool.false_eq_true, if_false, false_and, mul_zero, add_zero]; exact Cong.refl _ _
    · rw [if_pos rfl, if_pos ⟨rfl, by simp⟩, show (e.natAdd 6).val - 6 = e.val by simp, add_neg_cancel]
      exact Cong.refl _ _
end Easy
end MoulinBlock.Engine.Witness.Ctl
