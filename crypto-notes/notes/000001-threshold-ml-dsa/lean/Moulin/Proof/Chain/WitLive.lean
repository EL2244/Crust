import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.IdealSigner
import Moulin.Model.Window.Defs
import Moulin.Proof.Games.Eng.Draw
open Common Shared.Gauss Moulin.Sampler
noncomputable section
namespace Moulin.Proof.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Box
open Common.Hop (fixed_eval eval eval_bind eval_pure eval_map eval_call noDraw_bind noDraw_map noDraw_call)
attribute [local irreducible] least
variable {α β : Type}

def full : Out := fun _ => 255
def table : (z : Ora) → z.Ans | .h _ => full | .a _ => 0 | .tie .. => 0
theorem table_mem (z : Ora) : table z ∈ z.law.support := by cases z <;> exact PMF.mem_support_uniformOfFintype _
theorem ball_full : sampleInBall full = 0 := by
  have e (l : List (Fin 256)) (h : ∀ j ∈ l, j = 255) : l.foldl (fun ((c, i) : (ℕ → ℤ) × ℕ) (j : Fin 256) =>
      if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j
        (if (full (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1), i + 1) else (c, i))
      (fun _ => 0, 207) = (fun _ => 0, 207) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      obtain rfl := h j List.mem_cons_self
      exact (List.foldl_cons ..).trans (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
  funext k
  exact congrArg (·.1 k.val) (e _ fun j hj => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hj); rfl)
theorem ring_left {S : Type} [CommRing S] {n : ℕ} (v : Vec n S) (j k) : ringMul 0 v j k = 0 := by simp [ringMul]
theorem ring_right {S : Type} [CommRing S] {n : ℕ} (a : Fin 256 → S) (j k) : ringMul a (0 : Vec n S) j k = 0 := by simp [ringMul]
theorem scale_left {S : Type} [CommRing S] {n : ℕ} (v : Vec n S) : scale 0 v = 0 :=
  funext fun _ => by simp [scale, ringMul]
theorem scale_right {S : Type} [CommRing S] {n : ℕ} (c) : scale c (0 : Vec n S) = 0 := funext fun _ => ring_right ..
theorem app_zero (v : Vec 5 Fq) : (0 : Mat).app v = 0 := funext fun _ => sum_eq_zero fun _ _ => ring_left ..
theorem image_zero : Common.image 0 0 = 0 := by rw [Common.image, app_zero]; funext i; simp [modq]
theorem times_zero (b k) : times 0 b k = 0 := by simp [times]
theorem paired_zero (a b s k) : paired a b 0 s k = 0 := by
  have (n : ℕ) (j : Fin n) : part (0 : Vec n ℤ) j = 0 := rfl
  simp [paired, this, times_zero]
theorem enc_zero : enc' 14 0 = 0 := funext fun _ => by simp only [enc', Pi.zero_apply, ZMod.val_zero]; decide
theorem digits_zero : digits 0 0 0 = 0 := by
  have : pack 0 = 0 := funext fun _ => by simp [pack]
  rw [digits, enc_zero, this, add_zero, add_zero]; funext k; simp [unpack]
theorem first_zero : first (fun _ => 0) = some 0 := by
  have : Filter 0 := by simp [Filter, sides, times_zero]
  simp [first, List.finRange_succ, this]
def signs0 : Signs := (fun _ => 4, fun _ => 4)
theorem key_zero : keyOf signs0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
theorem bits_zero (r) : bits r 0 = (true, true) := by simp [bits, gram', gram, paired_zero, sides]
theorem opened_zero : opened 0 0 0 = 0 := funext fun _ => by simp [opened, ring_right]
theorem reduced_zero : reduced 0 = 0 := funext fun _ => by simp [reduced]
theorem lives_zero : Lives (true, true) 0 := ⟨rfl, fun _ => by simp⟩
theorem mem_each {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (P i).support) : v ∈ (each n P).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
theorem zero_draw : (0 : ℤ) ∈ (draw 13.2 155 16).support := by
  rw [PMF.mem_support_iff, Engine.draw_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact (one_div_pos.2 (one_pos.trans_le Engine.one_le_Z)).trans_le Engine.zero_mem.1
theorem zero_value (p : PMF ℤ) (h : 0 ∈ p.support) (ws : List ℕ) : 0 ∈ (value p ws).support := by
  unfold value
  generalize hq : (pure 0 : PMF ℤ) = a
  have ha : 0 ∈ a.support := hq ▸ (PMF.mem_support_pure_iff ..).2 rfl
  clear hq
  induction ws generalizing a with
  | nil => exact ha
  | cons k l ih =>
    exact ih _ ((PMF.mem_support_bind_iff ..).2 ⟨0, ha, (PMF.mem_support_bind_iff ..).2 ⟨0, h, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
theorem zero_dither (r) : 0 ∈ (dither r).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨0, mem_each fun _ => zero_value _ zero_draw _,
    (PMF.mem_support_bind_iff ..).2 ⟨0, mem_each fun _ => zero_value _ zero_draw _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem residue_zero (r) : residue r 0 0 = 0 := Prod.ext (funext fun _ => by simp [residue]) (funext fun _ => by simp [residue])
def coin0 : Coin := (fun i => if i = 10 then 0 else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
theorem gn_coin0 : coin0.gn = 2 ^ 41 := by decide +kernel
theorem accepts0 (cls : Class) : Accepts cls.row (2 ^ 41 : ℕ) 0 := by
  cases cls <;> simp only [Accepts, Admitted, Class.row] <;> decide +kernel
theorem tilt_zero (r x s) : logRatio r x s 0 = 0 := by simp [logRatio, times_zero, sides]
end Moulin.Proof.Chain
