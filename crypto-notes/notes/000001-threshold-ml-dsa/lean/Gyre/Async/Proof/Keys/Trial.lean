import Gyre.Async.Proof.Arith.KeyTrits
import Gyre.Async.Proof.Model.Top
import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Statement.Game.Simulator
open Common
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem part_apply (B : Com) (lo len : ℕ) (r : V L) (c : Fin 3584) :
    B.part lo len r c = if c.1 < len then nth (B.app (S := L) r) (lo + c) else 0 := by
  simp only [Com.part, LinearMap.pi_apply]
  split_ifs with h
  · unfold nth
    split_ifs with h2
    · have e1 := app_map (LinearMap.applyₗ (R := Fq) (M₂ := L) r) B
        (fun i => (LinearMap.proj (i : Fin 3584) : V L →ₗ[Fq] L)) ⟨lo + c, h2⟩
      simp only [LinearMap.applyₗ_apply_apply] at e1
      rw [e1]
      congr 1
    · simp
  · rfl
theorem ringMul_none {n : ℕ} (a : Fin 256 → Fq) (v : Vec n L) (j : Fin n) (k : Fin 256)
    (h : ∀ e, v (finProdFinEquiv (j, e)) = 0) : Arith.ringMul a v j k = 0 := by simp [Arith.ringMul, h]
theorem ringMul_unit {n : ℕ} (b : Prop) [Decidable b] (v : Vec n L) (j : Fin n) (k : Fin 256) :
    Arith.ringMul (fun e => if b ∧ e = 0 then 1 else 0) v j k = if b then v (finProdFinEquiv (j, k)) else 0 := by
  by_cases hb : b
  · simp only [Arith.ringMul, hb, true_and, if_true]
    rw [Finset.sum_eq_single k (fun e _ he => by simp [sub_eq_zero, Ne.symm he]) (by simp)]
    simp
  · simp [Arith.ringMul, hb]
theorem app_low (B : Com) (r : Vec 14 L) (h : ∀ i : Fin (14 * 256), 1536 ≤ i.1 → r i = 0) (c : Fin (6 * 256))
    (hc : 256 ≤ c.1) : B.app r c = r ⟨c, by omega⟩ := by
  have hd : c.divNat.1 ≠ 0 := by simp [Fin.divNat]; omega
  have hlt : c.divNat.1 < 14 := by have := c.divNat.2; omega
  unfold Com.app
  rw [Finset.sum_eq_single ⟨c.divNat, hlt⟩ (fun j _ hj => ?_) (by simp)]
  · have : c.divNat.1 ≤ 5 := by have := c.divNat.2; omega
    simp only [hd, this, ne_eq, not_false_eq_true, and_self, or_true, if_true]
    rw [show (fun e : Fin 256 => if True ∧ e = 0 then (1 : Fq) else 0) = fun e => if True ∧ e = 0 then 1 else 0 from rfl,
      ringMul_unit, if_pos trivial]
    congr 1
    ext; simp [finProdFinEquiv, Fin.divNat, Fin.modNat]; omega
  · by_cases h5 : j.1 ≤ 5
    · simp only [hd, h5, ne_eq, not_false_eq_true, and_self, or_true, if_true]
      rw [ringMul_unit, if_neg fun e => hj (Fin.ext e)]
    · exact ringMul_none _ _ _ _ fun e => h _ (by simp [finProdFinEquiv]; omega)
theorem app_first (B : Com) (r : Vec 14 L) (h : ∀ i : Fin (14 * 256), 256 ≤ i.1 → r i = 0) (c : Fin (6 * 256)) :
    B.app r c = if c.1 < 256 then r ⟨c, by omega⟩ else 0 := by
  unfold Com.app
  rw [Finset.sum_eq_single 0 (fun j _ hj => ringMul_none _ _ _ _ fun e => h _ (by
    have : j.1 ≠ 0 := fun e => hj (Fin.ext e)
    simp [finProdFinEquiv]; omega)) (by simp)]
  simp only [Fin.val_zero, true_or, if_true]
  rw [ringMul_unit]
  have e : (0 = c.divNat.1) ↔ c.1 < 256 := by simp [Fin.divNat]; omega
  simp only [e]
  split_ifs with hc
  · congr 1; ext; simp [finProdFinEquiv, Fin.modNat]; omega
  · rfl
theorem solve_spec (B : Com) (g : V L × V L) (h1 : ∀ c : Fin 3584, 256 ≤ c.1 → g.1 c = 0)
    (h2 : ∀ c : Fin 3584, 1280 ≤ c.1 → g.2 c = 0) :
    B.part 0 256 (solve B g) = g.1 ∧ B.part 256 1280 (solve B g) = g.2 := by
  unfold solve
  generalize hr : (fun c : Fin 3584 => if 256 ≤ c.1 ∧ c.1 < 1536 then nth g.2 (c - 256) else 0 : V L) = r
  have hz : ∀ i : Fin (14 * 256), 256 ≤ i.1 → (g.1 - B.part 0 256 r) i = 0 := fun i hi => by
    have := part_apply B 0 256 r i
    rw [if_neg (by omega)] at this
    rw [Pi.sub_apply, h1 i hi, this, sub_zero]
  have k1 : B.part 0 256 (g.1 - B.part 0 256 r) = g.1 - B.part 0 256 r := funext fun c => by
    rw [part_apply]
    split_ifs with hc
    · rw [nth, dif_pos (by omega), app_first B _ hz, if_pos (by simpa using hc)]
      exact congrArg _ (Fin.ext (by simp))
    · exact (hz c (by omega)).symm
  refine ⟨by simp only [map_add, k1]; abel, funext fun c => ?_⟩
  rw [map_add, Pi.add_apply, part_apply B 256, part_apply B 256]
  split_ifs with hc
  · rw [nth, dif_pos (by omega), nth, dif_pos (by omega), app_first B _ hz, if_neg (by simp),
      app_low B r (fun i hi => by subst hr; simp; omega) _ (by simp), add_zero]
    subst hr
    simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
    rw [if_pos (by omega), nth, dif_pos c.2]
  · rw [add_zero, h2 c (by omega)]

section Affine
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] (c : Ctx K A P)
omit [DecidableEq A] in
theorem onFirst_add (x d : Wire → A) (a : K) : onFirst (x + a • d) = onFirst x + a • onFirst d := by
  funext w; cases w <;> simp only [onFirst, Pi.add_apply, Pi.smul_apply] <;> split_ifs <;> simp
omit [DecidableEq A] [DecidableEq P] in
theorem com_moved (s : Sid P A) (η vals) (x y d : Wire → A) (a : K) (k j : ℕ) :
    c.com (c.newChunk s η vals (x + a • d) k j) +
      a • (c.com (c.newChunk s η vals y k j) - c.com (c.newChunk s η vals (y + d) k j)) =
      c.com (c.newChunk s η vals x k j) := by
  have e := onFirst_add (K := K) y d 1
  rw [one_smul, one_smul] at e
  have s1 : ∀ (l : List ℕ) (f : ℕ → Wire), (l.map fun g => (j : A) ^ g * (a • d (f g))).sum =
      a • (l.map fun g => (j : A) ^ g * d (f g)).sum := fun l f => by
    induction l with
    | nil => simp
    | cons g l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, smul_add, mul_smul_comm]
  refine Prod.ext ?_ ?_ <;>
    simp only [Ctx.com, Ctx.newChunk, Ctx.newVal, Form.ev, onFirst_add, e, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      mul_add, List.sum_map_add, s1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
  · module
  · split_ifs <;> module
end Affine

theorem trit_trade (a l : Fq) (h : a * (a * a) ≠ 0) (t : Fin 3) : ∃ k : Fin 3, let a' := Key.ω ^ k.val * a
    Key.tritOf a' = ((t.val : ℕ) : Fq) - 1 ∧ a' * (a' * a') = a * (a * a) ∧
      a' * a' - (l + (a' * a' - a * a)) = a * a - l := by
  obtain ⟨j, hj⟩ := Key.trit_moves a h
  exact ⟨t - j, by rw [hj, sub_add_cancel], Key.cube_moves _ _, by ring⟩

theorem code_inj : Function.Injective code := by
  intro a b h
  have h' := Encodable.encode_inj.1 (show Encodable.encode (α := ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (Option ℕ)) _ =
    Encodable.encode _ from h)
  clear h
  obtain ⟨w, k, ⟨ps, f, t⟩, g, n, l⟩ := a
  obtain ⟨w', k', ⟨ps', f', t'⟩, g', n', l'⟩ := b
  cases k <;> cases k' <;> simp_all
theorem sid_of_heads {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} (hG : c.Good) (hR : c.Reachable .none σ) (hL : c.NoLuck σ) :
    ∀ (n : ℕ) (s s' : Sd L), s.src.length = n → σ.Joined s → σ.Joined s' → s.hd = s'.hd →
      s.src.map (·.1) = s'.src.map (·.1) → s = s' := by
  intro n
  induction n with
  | zero =>
    rintro ⟨h, src⟩ ⟨h', src'⟩ hn - - rfl e
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.map_eq_nil_iff.1 e.symm
    rfl
  | succ n ih =>
    rintro ⟨h, _ | ⟨x, rest⟩⟩ ⟨h', _ | ⟨x', rest'⟩⟩ hn j j' rfl e <;> simp only [List.map_cons, List.map_nil,
      List.length_nil, List.length_cons, List.cons.injEq, reduceCtorEq] at hn e
    have ho := Top.heldShown c hG σ hR _ ((Top.joinedOk c hG σ hR _ j).2.2.2.1 ⟨⟨x.1, rest⟩, x.2⟩ rfl)
    have ho' := Top.heldShown c hG σ hR _ ((Top.joinedOk c hG σ hR _ j').2.2.2.1 ⟨⟨x'.1, rest'⟩, x'.2⟩ rfl)
    obtain ⟨_, -, -, sg, -⟩ := ho.2.2.2.2
    obtain ⟨_, -, -, sg', -⟩ := ho'.2.2.2.2
    have := Top.oneOutput c hG σ hR hL _ _ _ _ sg sg' (ih _ _ (by simpa using hn) ho.1 ho'.1 e.1 e.2)
    simp only [Out.mk.injEq, Sid.mk.injEq] at this
    rw [Prod.ext this.1.1 this.2, this.1.2]
end Gyre.Async.Game
