import MoulinUnaided.Witness.Forced
import MoulinUnaided.Proof.Keyed.Table
import MoulinUnaided.Proof.Controls.WireTop
/-! # One path with a key, a matrix and a nonce other than 0 -/
noncomputable section
namespace MoulinUnaided.Controls
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Keyed
open IdealSigner (Oracle)
open Witness (mem_bind mem_map mem_each mem_pure mem_unif source source_value zero_dither zero_keying keying0)
open scoped ENNReal
attribute [local irreducible] ranked sampleInBall

/-- The nonce is 30 at each coefficient, and it is lifted to 3 and to 1. -/
def x1 : Pair := (fun _ => 30, fun _ => 30)
def y1 : Pair := (fun _ => 3, fun _ => 1)
def coin1 : Coin := (fun i => if i = 11 then ⟨2514429550063, by decide⟩ else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
def batch1 : Batch := ⟨0, 0, fun _ => ⟨x1, coin1.E, 0, 0, 0, 0⟩⟩
def source1 : Source := (fun k => (1276 : ℕ).testBit k, fun k => k.val < 2)
def block1 : Block := (fun i => mixer i 0 = 1, fun h => if h = 0 then source1 else source)
theorem mixed1 (i) : block1.mixed i = 30 := by
  have m : mixer i 0 = 1 ∨ mixer i 0 = -1 := by unfold mixer paley; split_ifs <;> simp
  rw [Block.mixed, sum_eq_single 0 (fun h _ e => by simp [block1, e, source_value]) (by simp),
    show (block1.2 0).value = 30 by decide +kernel]
  rcases m with m | m <;> simp [block1, m, Moulin.sign]
theorem batch1_mem : batch1 ∈ (Batch.law .small).support := by
  refine mem_bind (fun _ => ((block1, fun _ => (coin1, 0)), 0))
    (mem_each fun _ => mem_bind _ (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _) (mem_pure _))) (mem_bind 0 (mem_unif _) ?_)
  have (j : Fin 4) : block1.nonce j = x1 := Prod.ext (funext fun _ => mixed1 _) (funext fun _ => mixed1 _)
  simp only [this]; exact mem_pure _
theorem nonce1 : nonce (batch1.tries 0) = (modq y1.1, modq y1.2) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
    simp only [nonce, IdealSigner.Attempt.make, liftVec, modP, batch1, x1, y1, modq, sub_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
    decide +kernel
theorem s1_mem : s1 ∈ Stock.key.support :=
  mem_bind s1.1 (mem_map (fun i => if i = 0 then 5 else 4) (mem_unif _) (funext fun i => by simp only [s1]; split_ifs <;> rfl))
    (mem_bind 0 (mem_map (fun _ => 4) (mem_unif _) rfl) (mem_pure _))
theorem keying_mem {μ : PMF Auth} {M} (h : M ∈ μ.support) : ({ keying0 with M := M } : Keying) ∈ (Keying.law μ).support := by
  have := zero_keying
  simp only [Keying.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this ⊢
  obtain ⟨w, hw, M', -, a, ha, b, hb, e⟩ := this
  refine ⟨w, hw, M, h, a, ha, b, hb, ?_⟩
  rw [Keying.mk.injEq] at e ⊢
  exact ⟨rfl, e.2⟩
abbrev g2 : Table := tableAt (commitOf y1)
theorem small : (∀ i, |y1.1 i| ≤ 8) ∧ ∀ i, |y1.2 i| ≤ 8 := ⟨fun _ => by simp [y1], fun _ => by simp [y1]⟩
theorem key_eq (x : Keying) : key g2 s1 x = (x.sd.rho, t1) := congrArg (x.sd.rho, high ·) (reduceQ_maskedImage short_key (kept_key _))
theorem pick_eq {x : Keying} {b : Batch} (h : nonce (b.tries 0) = (modq y1.1, modq y1.2)) : pickOf g2 (key g2 s1 x) b [] = some (pickFor (commitOf y1)) := by
  rw [pickOf, key_eq, h]; exact pick_first _
/-- The event on true values: the attempt passes, with this key and this nonce. -/
def Hit (r : Trial) : Prop := r.Passes ∧ r.s = s1 ∧ nonce r.y = (modq y1.1, modq y1.2)
attribute [local irreducible] linearForm cross gram Coin.E Moulin.Accepts in
theorem accepts1 (x x') : (tr g2 [] s1 x x' batch1).Accepts ball := by
  have := abs_le.1 (form_small (x := x1) fun _ => by simp [x1])
  have e := accepts_mid (m := linearForm ball (cross .small x1 s1) (gram .small s1) + 2 ^ 42) (by omega) (by omega)
  simp only [Trial.Accepts, tr, batch1, show coin1.E = 2 ^ 42 by decide +kernel, add_zero]
  rwa [Int.cast_add, Int.cast_pow, Int.cast_ofNat, ← Nat.cast_ofNat (R := Fp), ← Nat.cast_pow] at e
attribute [local irreducible] weight hintsFor size centred bucket offsetBy phase in
theorem bounds1 (x x') : (tr g2 [] s1 x x' batch1).Bounds (pickFor (commitOf y1)) := by
  simp only [Trial.Bounds, tr, nonce1, show A0 g2 x = A1 from rfl, low_key, show s1.2 = 0 from rfl, modq_zero, scale_zero, add_zero, sub_zero]
  refine ⟨(resp_short' small.1).trans_lt (by norm_num), (size_centred_modq _).trans (size_le_iff_abs.2 fun _ => by simp [y1]), ?_⟩
  exact (congrArg weight (hints_none small.1 small.2 x.sd.rho)).trans_le (by unfold weight; simp)
attribute [local irreducible] pickOf Trial.Accepts Trial.Bounds nonce in
theorem hit_pos : 0 < fixed g2 (Hit <$> trial []) True := by
  let x : Keying := { keying0 with M := authOf s1 0 }
  have sh (M) : Short { keying0 with M := M } := ⟨fun _ => by simp [keying0], fun _ => by simp [keying0]⟩
  have ok : Hit (tr g2 [] s1 x keying0 batch1) :=
    ⟨⟨⟨⟨⟨bits_key, kept_key _⟩, sh _⟩, sh 0⟩, pickFor (commitOf y1), pick_eq nonce1, accepts1 _ _, bounds1 _ _⟩, rfl, nonce1⟩
  rw [trial_eq]
  have up {α : Type} {p : PMF α} {φ : α → ℝ≥0∞} (a) (h : a ∈ p.support) (h' : 0 < φ a) : 0 < mean p φ :=
    lt_of_lt_of_le (by exact ENNReal.mul_pos h h'.ne') (ENNReal.le_tsum a)
  exact up s1 s1_mem (up x (keying_mem (mem_map 0 (mem_unif _) rfl)) (up keying0 (keying_mem (M := 0) (mem_unif _))
    (up _ batch1_mem (by rw [ind_pos ok]; exact one_pos))))
theorem checked {s x x' b noted z} (h : Hit (tr g2 [] s x x' b)) (e : Ended g2 [] s x b noted z) : Checked g2 noted (request 2 (key g2 s x) []) z := by
  obtain ⟨-, rfl, n⟩ : _ ∧ s = s1 ∧ nonce (b.tries 0) = _ := h
  obtain ⟨⟨hs, -, f, hf, raw⟩, p, u, hp, m⟩ := e
  obtain rfl := Option.some.inj ((pick_eq n).symm.trans hp)
  refine ⟨_, f, m, hf, ?_⟩
  rw [raw, hs, show (Controls.raw b).lifted true .small 0 = _ from lifted_eq (cov := true) (chk := true) 0, n, add_right_comm]
  exact key_eq x ▸ tested_at small.1 small.2 x.sd.rho (by decide) u
theorem both {p : Prog Oracle Oracle.Answer Prop} {X : Prop} (d : fixed g2 p = .pure True) (h : X) :
    fixed g2 (p >>= fun a => pure (a ∧ X)) True = 1 := by
  refine (congrFun (congrArg _ (fixed_bind' g2 p _)) True).trans ?_
  rw [d, PMF.pure_bind, eq_true (And.intro trivial h)]
  exact PMF.pure_apply_self _
theorem forced : Forced := by
  suffices ∀ R, R = edited caps (edit true true) → 0 < fixed g2 ((capped (upon caps R) caps).game {1, 3} (fun x c => do
    pure ((← (capped _ caps).delivered x c) ∧ Checked g2 (c.log.Noted x.1.i x.1.run) x.2 c.shared.1)) (relay [])) True from ⟨g2, this _ ideal_eq⟩
  rintro _ rfl
  exact hit_pos.trans_le (reaches (fun _ h => h.1) fun s x x' b c h e d => both d (checked h e))
theorem Wire.forced : Wire.Forced := ⟨g2, fun f => hit_pos.trans_le (Wire.reaches (fun _ h => h.1) fun _ _ _ _ _ h e d => both d (checked h e))⟩
end MoulinUnaided.Controls
