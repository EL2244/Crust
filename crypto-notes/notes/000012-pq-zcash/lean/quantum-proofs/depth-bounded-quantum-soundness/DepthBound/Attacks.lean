import DepthBound.Formats
import Mathlib.Tactic.ProxyType
/-! Attackers that fit the game: classical ones of depth 2 against a proof of two symbols, and quantum ones of depth 1. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

section perm
variable {W : Type} [Fintype W]
def perm (σ : W ≃ W) : Matrix W W ℂ := fun w' w => if w' = σ w then 1 else 0
theorem perm_ap (σ : W ≃ W) (v : W → ℂ) (w : W) : (perm σ *ᵥ v) w = v (σ.symm w) := by
  simp only [mulVec, dotProduct, perm, ← Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul]
  simp
theorem perm_con (σ : W ≃ W) (v : W → ℂ) : ∑ w, ‖(perm σ *ᵥ v) w‖ ^ 2 ≤ ∑ w, ‖v w‖ ^ 2 := by
  simp only [perm_ap]
  exact (σ.symm.sum_comp fun w => ‖v w‖ ^ 2).le
/-- A basis state. -/
def pt (a : W) : W → ℂ := fun w => if w = a then 1 else 0
theorem perm_pt (σ : W ≃ W) (a : W) : perm σ *ᵥ pt a = pt (σ a) := by
  ext w; simp only [perm_ap, pt, Equiv.symm_apply_eq]
theorem real_pt {X Y : Type} [Fintype X] [Fintype Y] (a : (X → Y) → W) (E : (X → Y) → W → Prop) :
    real (fun H => pt (a H)) E = ((univ.filter fun H => E H (a H)).card : ℝ) / Fintype.card (X → Y) := by
  unfold real
  congr 1
  rw [card_filter]
  push_cast
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (a H) (fun w _ k => by simp [pt, k]) (by simp)]
  simp [pt]
end perm

variable {X Y : Type} {n : ℕ} [Fintype X] [Fintype Y] [AddCommGroup Y]
/-- Store the answers a, and replace the queries q0 by q1 a. -/
def store1 (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) : Equiv.Perm (St ((Fin n → Y) × (Fin n → Y)) X Y n) where
  toFun w := ((w.2.2, w.1.2), Equiv.swap q0 (q1 w.2.2) w.2.1, w.1.1)
  invFun w := ((w.2.2, w.1.2), Equiv.swap q0 (q1 w.1.1) w.2.1, w.1.1)
  left_inv w := by simp
  right_inv w := by simp
def store2 : Equiv.Perm (St ((Fin n → Y) × (Fin n → Y)) X Y n) where
  toFun w := ((w.1.1, w.2.2), w.2.1, w.1.2)
  invFun w := ((w.1.1, w.2.2), w.2.1, w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
/-- A classical attacker: it asks q0, gets a, asks q1 a, and keeps both lists of answers. -/
def twoStep (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) : Attacker ((Fin n → Y) × (Fin n → Y)) X Y n where
  S := 2
  init := pt ((0, 0), q0, 0)
  stage t := perm (if t = 1 then store1 q0 q1 else if t = 2 then store2 else Equiv.refl _)
  wid _ _ := n
  init_le := by rw [Finset.sum_eq_single ((0, 0), q0, 0) (fun w _ k => by simp [pt, k]) (by simp)]; simp [pt]
  con _ := perm_con _
  keep _ _ _ _ _ _ := rfl

theorem batch_pt {M : Type} [Fintype M] (A : Attacker M X Y n) (H : X → Y) (s : ℕ) (m : M) (x : Fin n → X)
    (k : A.wid s m = n) : A.batch H s (pt (m, x, 0)) = pt (m, x, fun i => H (x i)) := by
  ext ⟨m', x', η⟩
  simp only [Attacker.batch, pt, Prod.mk.injEq]
  congr 1
  refine propext (and_congr_right fun a => and_congr_right fun b => ?_)
  subst a b
  simp [k, funext_iff, sub_eq_zero]
theorem twoStep_final (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) (H : X → Y) : (twoStep q0 q1).final H =
    pt ((fun i => H (q0 i), fun i => H (q1 (fun i => H (q0 i)) i)), q1 fun i => H (q0 i), 0) := by
  have s0 : (twoStep q0 q1).state H 0 = pt ((0, 0), q0, 0) := perm_pt _ _
  have s1 : (twoStep q0 q1).state H 1 = pt ((fun i => H (q0 i), 0), q1 fun i => H (q0 i), 0) := by
    rw [Attacker.state, s0, batch_pt _ _ _ _ _ rfl]
    exact (perm_pt _ _).trans (by simp [store1])
  show (twoStep q0 q1).state H 2 = _
  rw [Attacker.state, s1, batch_pt _ _ _ _ _ rfl]
  exact (perm_pt _ _).trans (by simp [store2])
theorem twoStep_budget (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) :
    (twoStep q0 q1).Queries (2 * n) ∧ (twoStep q0 q1).Depth 2 :=
  ⟨fun _ => by simp [twoStep], fun _ => (card_filter_le _ _).trans (by simp [twoStep])⟩

/-- The same, with a second batch of width k a. -/
def adaptive (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) (k : (Fin n → Y) → ℕ) :
    Attacker ((Fin n → Y) × (Fin n → Y)) X Y n :=
  { twoStep q0 q1 with
    wid := fun s m => if s = 1 then k m.1 else n
    keep := fun t w' w ne s l => by
      split_ifs with c
      · obtain rfl : w' = _ := by_contra fun e => ne (if_neg e)
        rw [if_neg (by omega)]
        split_ifs <;> rfl
      · rfl }
theorem adaptive_wid (q0 : Fin n → X) (q1 : (Fin n → Y) → Fin n → X) (k : (Fin n → Y) → ℕ) (H : X → Y) :
    (adaptive q0 q1 k).state H 1 = pt ((fun i => H (q0 i), 0), q1 fun i => H (q0 i), 0) := by
  have s0 : (adaptive q0 q1 k).state H 0 = pt ((0, 0), q0, 0) := perm_pt _ _
  rw [Attacker.state, s0, batch_pt _ _ _ _ _ rfl]
  exact (perm_pt _ _).trans (by simp [store1])

/-- The value at a point z H that does not depend on its own value is uniform. -/
theorem fresh_card (z : (X → Y) → X) (hz : ∀ H y, z (Function.update H (z H) y) = z H) (J : Y → Prop) :
    (univ.filter fun H : X → Y => J (H (z H))).card * Fintype.card Y
      = (univ.filter J).card * Fintype.card (X → Y) := by
  let σ : (X → Y) × Y → (X → Y) × Y := fun a => (Function.update a.1 (z a.1) a.2, a.1 (z a.1))
  have inv : Function.Involutive σ := fun a => by simp [σ, hz]
  rw [card_filter, card_filter]
  generalize hk : (fun y => if J y then 1 else 0 : Y → ℕ) = k
  simp only [show ∀ y, (if J y then 1 else 0) = k y from congrFun hk]
  have : ∑ a : (X → Y) × Y, k (a.1 (z a.1)) = ∑ a : (X → Y) × Y, k a.2 :=
    Equiv.sum_comp inv.toPerm fun a : (X → Y) × Y => k a.2
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at this
  simpa only [sum_const, card_univ, smul_eq_mul, mul_comm] using this

/-! ### Two symbols -/
/-- An input: a position, two slots and a symbol. -/
structure TwoIn (Dg Y : Type) where
  pos : Option Bool
  slot : Bool → Dg
  dat : Y
variable {Dg C : Type}
instance [Fintype Dg] : Fintype (TwoIn Dg Y) := Fintype.ofEquiv _ (proxy_equiv% (TwoIn Dg Y))
/-- Two leaves and a root. The leaf false holds the statement. -/
def two (dig : Y → Dg) : Format (Option Bool) (TwoIn Dg Y) Y Dg Y 2 0 where
  root := none
  par _ := none
  cls b := if b = none then 1 else 0
  cls_lt b k := by simp [k]
  chain := {none}
  chain_up _ _ _ := by simp
  e _ := none
  e_chain _ := by simp
  e_lt r r' k := absurd k (by omega)
  e_last := rfl
  stmt := {some false}
  pos x := x.pos
  slot x b := x.slot (b.getD false)
  dat x := x.dat
  blank := 0
  dig := dig
/-- The second symbol is a witness for the first, or lies in the class of the challenge. -/
def twoIop (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) : Iop (two dig) Unit Y :=
  guess (fun ξ => rel (ξ ⟨some false, mem_singleton_self _⟩)) (some true) (fun _ => some true) t t
theorem twoIop_errors (dig : Y → Dg) (rel : Y → Y → Prop) {t : Y → C} {ε : ℝ}
    (fl : ∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card Y) : (twoIop dig rel t).RoundErrors ε :=
  guess_errors _ _ (fun _ => .single ⟨by simp [two], rfl⟩) _ fl

variable [Fintype Dg] (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s u : Y)
def leafIn (b : Bool) (s : Y) : TwoIn Dg Y := ⟨some b, fun _ => dig 0, s⟩
def rootIn (a b : Y) : TwoIn Dg Y := ⟨none, fun c => if c then dig b else dig a, 0⟩
def twoRec (x0 x1 x2 : TwoIn Dg Y) (y0 y1 y2 : Y) :
    Record (Option Bool) (TwoIn Dg Y) Y Unit :=
  ⟨univ, fun a => a.elim x2 fun b => if b then x1 else x0, fun a => a.elim y2 fun b => if b then y1 else y0, ()⟩
/-- The prover hashes the symbols s and u, and then the two digests. -/
def prover := twoStep ![leafIn dig false s, leafIn dig true u] fun a _ => rootIn dig (a 0) (a 1)
def proof (m : (Fin 2 → Y) × (Fin 2 → Y)) :=
  twoRec (leafIn dig false s) (leafIn dig true u) (rootIn dig (m.1 0) (m.1 1)) (m.1 0) (m.1 1) (m.2 0)
/-- The cheater hashes a root first, and then puts the challenge in the second leaf. -/
def late := twoStep ![leafIn dig false s, rootIn dig 0 0] fun a _ => leafIn dig true (a 1)
def lateProof (m : (Fin 2 → Y) × (Fin 2 → Y)) :=
  twoRec (leafIn dig false s) (leafIn dig true (m.1 1)) (rootIn dig 0 0) (m.1 0) (m.2 0) (m.1 1)

theorem proof_acc (m) : (twoIop dig rel t).Accepting (proof dig s u m) ↔ rel s u ∨ t (m.2 0) = t u := by
  constructor
  · intro a
    simpa [twoIop, guess, proof, twoRec, two, leafIn] using a.acc _ fun _ _ => rfl
  · intro k
    refine ⟨subset_univ _, subset_univ _, ?_, fun _ _ _ => mem_univ _, ?_, fun f e => ?_⟩
    · rintro (_ | _ | _) - <;> rfl
    · rintro (_ | _ | _) - c
      exacts [absurd rfl c, rfl, rfl]
    · have e0 : f (some false) = s := e _ (mem_univ _)
      have e1 : f (some true) = u := e _ (mem_univ _)
      simpa [twoIop, guess, proof, twoRec, two, e0, e1] using k

theorem prover_pr : real (prover dig s u).final (fun H w => (twoIop dig rel t).Verifies H (proof dig s u w.1)) =
    ((univ.filter fun H : TwoIn Dg Y → Y => rel s u ∨
      t (H (rootIn dig (H (leafIn dig false s)) (H (leafIn dig true u)))) = t u).card : ℝ)
      / Fintype.card (TwoIn Dg Y → Y) := by
  rw [show (prover dig s u).final = _ from funext (twoStep_final _ _), real_pt]
  refine congrArg (fun c : ℕ => (c : ℝ) / _) (congrArg card (filter_congr fun H _ => ?_))
  rw [Iop.Verifies, proof_acc]
  refine and_iff_left ?_
  rintro (_ | _ | _) - <;> rfl
theorem card_fun_pos : (0 : ℝ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
theorem prover_true (k : rel s u) :
    real (prover dig s u).final (fun H w => (twoIop dig rel t).Verifies H (proof dig s u w.1)) = 1 := by
  rw [prover_pr]
  simp only [k, true_or, filter_true, card_univ]
  convert div_self (card_fun_pos (X := TwoIn Dg Y) (Y := Y)).ne'
theorem prover_false (k : ¬ rel s u) {ε : ℝ} (fl : ((univ.filter fun y => t y = t u).card : ℝ) = ε * Fintype.card Y) :
    real (prover dig s u).final (fun H w => (twoIop dig rel t).Verifies H (proof dig s u w.1)) = ε := by
  rw [prover_pr]
  have := fresh_card (fun H : TwoIn Dg Y → Y =>
    rootIn dig (H (leafIn dig false s)) (H (leafIn dig true u)))
    (fun H y => by rw [Function.update_of_ne (by simp [leafIn, rootIn]), Function.update_of_ne (by simp [leafIn, rootIn])])
    fun y => t y = t u
  have c : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [k, false_or]
  rw [div_eq_iff card_fun_pos.ne']
  refine mul_right_cancel₀ c.ne' ?_
  rw [mul_right_comm, ← fl]
  convert congrArg (Nat.cast : ℕ → ℝ) this using 1 <;> push_cast <;> congr
theorem prover_logged : (prover dig s u).Logged fun m => (proof dig s u m).pairs := fun H w k q hq => by
  rw [show (prover dig s u).final H = _ from twoStep_final _ _ H] at k
  obtain rfl : w = _ := by_contra fun c => k (if_neg c)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hq
  rcases a with _ | _ | _ <;> rfl

/-- All checks but that of the digests. -/
def NoDigests {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} {F : Format Pos X Sym Dg Y h R} (P : Iop F Last Wit)
    (H : X → Y) (π : Record Pos X Y Last) : Prop :=
  F.chain ⊆ π.I ∧ F.stmt ⊆ π.I ∧ (∀ a ∈ π.I, F.pos (π.x a) = a) ∧ (∀ b ∈ π.I, b ≠ F.root → F.par b ∈ π.I) ∧
  (∀ f, (∀ a ∈ π.I, f a = F.dat (π.x a)) → P.acc f (fun r => π.y (F.e r)) π.last) ∧ ∀ a ∈ π.I, H (π.x a) = π.y a
theorem late_wins : real (late dig s).final (fun H w => NoDigests (twoIop dig rel t) H (lateProof dig s w.1)) = 1 := by
  rw [show (late dig s).final = _ from funext (twoStep_final _ _), real_pt, filter_true_of_mem, card_univ]
  · convert div_self (card_fun_pos (X := TwoIn Dg Y) (Y := Y)).ne'
  · refine fun H _ => ⟨subset_univ _, subset_univ _, ?_, fun _ _ _ => mem_univ _, fun f e => Or.inr ⟨0, ?_⟩, ?_⟩
    · rintro (_ | _ | _) - <;> rfl
    · exact congrArg t (e (some true) (mem_univ _)).symm
    · rintro (_ | _ | _) - <;> rfl

/-! ### Queries in superposition -/
/-- One batch of width n on any state, and then any contraction V. -/
def oneBatch {M : Type} [Fintype M] (i : St M X Y n → ℂ) (hi : ∑ w, ‖i w‖ ^ 2 ≤ 1) (V : Matrix (St M X Y n) (St M X Y n) ℂ)
    (hV : ∀ v, ∑ w, ‖(V *ᵥ v) w‖ ^ 2 ≤ ∑ w, ‖v w‖ ^ 2) : Attacker M X Y n where
  S := 1
  init := i
  stage t := if t = 0 then perm (Equiv.refl _) else V
  wid _ _ := n
  init_le := hi
  con t := by split_ifs; exacts [perm_con _, hV]
  keep _ _ _ _ _ _ := rfl
theorem oneBatch_final {M : Type} [Fintype M] (i : St M X Y n → ℂ) (hi V hV) (H : X → Y) :
    (oneBatch i hi V hV).final H = V *ᵥ fun w => i (w.1, w.2.1, fun j => w.2.2 j - H (w.2.1 j)) := by
  show V *ᵥ (oneBatch i hi V hV).batch H 0 (perm (Equiv.refl _) *ᵥ i) = _
  congr 1
  ext w
  simp [Attacker.batch, perm_ap, oneBatch]
/-- Exchange the memory and the first answer register. -/
def keepFirst : Equiv.Perm (St Y X Y (n + 1)) where
  toFun w := (w.2.2 0, w.2.1, Function.update w.2.2 0 w.1)
  invFun w := (w.2.2 0, w.2.1, Function.update w.2.2 0 w.1)
  left_inv w := by simp
  right_inv w := by simp
theorem keepFirst_logged (i : St Y X Y (n + 1) → ℂ) (hi) (x0 : X) (k : ∀ w, i w ≠ 0 → w.2.1 0 = x0 ∧ w.2.2 0 = 0) :
    (oneBatch i hi (perm keepFirst) (perm_con _)).Logged fun m => {(x0, m)} := fun H w ne q hq => by
  rw [oneBatch_final, perm_ap] at ne
  obtain ⟨a, b⟩ := k _ ne
  obtain rfl := mem_singleton.1 hq
  exact a ▸ (by simpa [keepFirst] using (sub_eq_zero.1 b).symm)

end DepthBound
