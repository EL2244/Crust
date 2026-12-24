import Block.Controls.Statement.Forced
import Block.Controls.Proof.WireTop
import Block.Controls.Proof.Often
import MoulinUnaided.Proof.Keyed.Table
/-! # One path with a key, a matrix and a nonce other than 0 -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinUnaided.Keyed MoulinTracked.Lines
open MoulinTracked.Signer (Kit row noise lines18)
open IdealSigner (Oracle)
open Block.Middle (Table)
open Block.Witness (mem_bind mem_map mem_each mem_pure mem_unif zero_dither zero_keying keying0 level equal value_zero)
open scoped ENNReal
attribute [local irreducible] ranked sampleInBall
set_option linter.unusedSectionVars false

/-! ## A block on lines whose nonces have one value at all places -/
/-- All lines but line 0 have the value 0. On line 0 the first sum reads `n` signs 1 among four, and half of the second sum is 3. -/
def tilted (n : ℕ) : p18.Public := fun l k => if l.val = 0 then (if k.val < 4 then decide (k.val < n) else
  (([(true, 36), (false, 44), (true, 1), (false, 1), (true, 5), (false, 3), (true, 3)] : List (Bool × ℕ)).flatMap
    fun r => List.replicate r.2 r.1).getD (k - 4) true) else level l k
def line0 : p18.Line := ⟨0, by decide⟩
def aligned : p18.Secret := (fun _ => true, fun _ => true, fun _ => true, fun v => p18.mixer v line0 = 1)
theorem value_rest (n) (l : p18.Line) (h : l ≠ line0) : Profile.value (tilted n) aligned l = 0 := by
  have : tilted n l = level l := funext fun k => if_neg fun e => h (Fin.ext e)
  rw [← value_zero l]
  simp only [Profile.value, Profile.read, this]; rfl
theorem mixed_eq {n V} (h : Profile.value (tilted n) aligned line0 = V) (v) : Profile.mixed (tilted n) aligned v = V := by
  have m : p18.mixer v line0 = 1 ∨ p18.mixer v line0 = -1 := by
    unfold Profile.mixer; split_ifs with a b; exacts [.inl rfl, .inr rfl, absurd rfl b]
  rw [Profile.mixed, sum_eq_single line0 (fun l _ e => by rw [value_rest n l e, mul_zero]) (by simp), h]
  rcases m with m | m <;> simp [aligned, m, Moulin.sign]
theorem value_54 : Profile.value (tilted 0) aligned line0 = 54 := by
  simp only [Profile.value, Profile.weight, Profile.read, tilted, aligned, line0]; decide +kernel
theorem value_60 : Profile.value (tilted 2) aligned line0 = 60 := by
  simp only [Profile.value, Profile.weight, Profile.read, tilted, aligned, line0]; decide +kernel

variable [kit : Kit] [NeZero kit.m]
def flat (V : ℤ) : Pair := (fun _ => V, fun _ => V)
/-- The nonce can be `V` at each coefficient, and it is then lifted to 5 and to 1. -/
structure Steady (V : ℤ) : Prop where
  (occurs : ∃ κ β, ∀ j, kit.source.nonce κ β j = flat V) (small : |V| ≤ 1000)
  (one : lift kit.size.lift₁ (V : Fp) 0 = ((5 : ℤ) : Fq)) (two : lift kit.size.lift₂ (V : Fp) 0 = ((1 : ℤ) : Fq))
def y1 : Pair := (fun _ => 5, fun _ => 1)
def coin1 : Coin := (fun i => if i = 11 then ⟨2585452528077, by decide⟩ else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
def batch1 (V : ℤ) : Batch := ⟨0, 0, fun _ => ⟨flat V, noise coin1, 0, 0, 0, 0⟩⟩
variable {V : ℤ}
theorem batch1_mem (S : Steady V) : ∃ κ, batch1 V ∈ (Batch.law κ).support := by
  obtain ⟨κ, β, h⟩ := S.occurs
  refine ⟨κ, mem_bind (β, fun _ => (coin1, 0)) (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _ _) (mem_bind 0 (mem_unif _) ?_))⟩
  simp only [h]; exact mem_pure _
theorem nonce1 (S : Steady V) : nonce ((batch1 V).tries 0) = (modq y1.1, modq y1.2) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
    simp only [nonce, IdealSigner.Attempt.make, liftVec, modP, batch1, flat, y1, modq, sub_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  exacts [S.one, S.two]
theorem s1_mem : s1 ∈ Stock.key.support :=
  mem_bind s1.1 (mem_map (fun i => if i = 0 then 5 else 4) (mem_unif _) (funext fun i => by simp only [s1]; split_ifs <;> rfl))
    (mem_bind 0 (mem_map (fun _ => 4) (mem_unif _) rfl) (mem_pure _))
theorem keying_mem {μ : PMF MoulinUnaided.Auth} {M} (h : M ∈ μ.support) : ({ keying0 with M := M } : Keying) ∈ (Keying.law μ).support := by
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
  rw [pickOf, key_eq, h]; exact MoulinUnaided.Keyed.pick_first _
theorem form_le {x : Pair} (h : ∀ i, |x.1 i| ≤ 1000) : |linearForm ball (cross row x s1) (gram row s1)| ≤ 10 ^ 8 := by
  have g : row.g₁ = 5 ∨ row.g₁ = 6 := by
    show kit.size.row.g₁ = 5 ∨ kit.size.row.g₁ = 6
    cases kit.size; exacts [.inl rfl, .inr rfl]
  have c := sampleInBall_abs Moulin.Witness.answer
  have a : |∑ i, ball i * cross row x s1 i| ≤ 256 * 6000 := sum_small fun i => by
    have u := abs_le.1 (h (finProdFinEquiv (0, i)))
    have v : |cross row x s1 i| ≤ 6000 := by
      rw [cross, paired_key, abs_le]; rcases g with g | g <;> (simp only [g, elt]; push_cast at *; omega)
    rw [abs_mul]
    exact (mul_le_mul (c i) v (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b : |ball.mul ball.conj 0| ≤ 256 * 1 := sum_small fun e => by
    have u : |ball.conj e| ≤ 1 := by unfold Poly.conj; split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    have v : |if e ≤ 0 then ball (0 - e) else -ball (0 - e)| ≤ 1 := by split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    rw [abs_mul]
    exact (mul_le_mul v u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [linearForm, sides_unit _ fun k h => by rw [gram, paired_self, h, mul_zero, mul_zero], gram, paired_self, show unit 0 = 1 from rfl]
  have := abs_le.1 a; have := abs_le.1 b
  rcases g with g | g <;> (rw [g]; push_cast; exact abs_le.2 ⟨by omega, by omega⟩)
theorem accepts_near (K : Lined) {m : ℤ} (h : 2 ^ 42 - 10 ^ 8 ≤ m) (h' : m ≤ 2 ^ 42 + 10 ^ 8) : Accepts row (m : Fp) 0 := by
  have val {n : ℕ} (hn : n ≤ 2 ^ 37) : (((m : Fp) - n).val : ℤ) = m - n := by
    rw [← Int.cast_natCast (R := Fp), ← Int.cast_sub, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by rw [show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]; omega)
  have a := val (n := 137438953471) (by norm_num)
  have b := val (n := 0) (by norm_num)
  have := K.lo; have := K.hi
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, zero_add, show min (2 ^ 37) Moulin.P - 1 = 137438953471 by decide,
    show row.lo = kit.lo from rfl, show row.hi = kit.hi from rfl]
  omega
/-- The event on true values: the attempt passes, with this key and this nonce. -/
def Hit (r : Trial) : Prop := r.Passes ∧ r.s = s1 ∧ nonce r.y = (modq y1.1, modq y1.2)
attribute [local irreducible] linearForm cross gram Moulin.Accepts in
theorem accepts1 (K : Lined) (S : Steady V) (x x') : (tr g2 [] s1 x x' (batch1 V)).Accepts ball := by
  have := abs_le.1 (form_le (x := flat V) fun _ => S.small)
  have e := accepts_near K (m := linearForm ball (cross row (flat V) s1) (gram row s1) + 2 ^ 42) (by omega) (by omega)
  simp only [Trial.Accepts, tr, batch1, show noise coin1 = 2 ^ 42 by rw [noise, K.th]; decide +kernel, add_zero]
  rwa [Int.cast_add, Int.cast_pow, Int.cast_ofNat, ← Nat.cast_ofNat (R := Fp), ← Nat.cast_pow] at e
attribute [local irreducible] weight hintsFor size centred bucket offsetBy phase in
theorem bounds1 (S : Steady V) (x x') : (tr g2 [] s1 x x' (batch1 V)).Bounds (pickFor (commitOf y1)) := by
  simp only [Trial.Bounds, tr, nonce1 S, show A0 g2 x = A1 from rfl, low_key, show s1.2 = 0 from rfl, modq_zero, scale_zero, add_zero, sub_zero]
  refine ⟨(resp_short' small.1).trans_lt (by norm_num), (size_centred_modq _).trans (size_le_iff_abs.2 fun _ => by simp [y1]), ?_⟩
  exact (congrArg weight (hints_none small.1 small.2 x.sd.rho)).trans_le (by unfold weight; simp)
attribute [local irreducible] pickOf Trial.Accepts Trial.Bounds nonce in
theorem hit_pos (K : Lined) (S : Steady V) : 0 < fixed g2 (Hit <$> trial []) True := by
  let x : Keying := { keying0 with M := MoulinUnaided.authOf s1 0 }
  have sh (M) : Short { keying0 with M := M } := ⟨fun _ => by simp [keying0], fun _ => by simp [keying0]⟩
  have ok : Hit (tr g2 [] s1 x keying0 (batch1 V)) :=
    ⟨⟨⟨⟨⟨bits_key, kept_key _⟩, sh _⟩, sh 0⟩, pickFor (commitOf y1), pick_eq (nonce1 S), accepts1 K S _ _, bounds1 S _ _⟩, rfl, nonce1 S⟩
  obtain ⟨κ, hb⟩ := batch1_mem S
  rw [trial_eq]
  have up {α : Type} {p : PMF α} {φ : α → ℝ≥0∞} (a) (h : a ∈ p.support) (h' : 0 < φ a) : 0 < mean p φ :=
    lt_of_lt_of_le (by exact ENNReal.mul_pos h h'.ne') (ENNReal.le_tsum a)
  exact up s1 s1_mem (up x (keying_mem (mem_map 0 (mem_unif _) rfl)) (up keying0 (keying_mem (M := 0) (mem_unif _))
    (up κ (mem_unif _) (up _ hb (by rw [ind_pos ok]; exact one_pos)))))
theorem checked {s x x' b noted z} (h : Hit (tr g2 [] s x x' b)) (e : Ended g2 [] s x b noted z) : Checked g2 noted (request 2 (key g2 s x) []) z := by
  obtain ⟨-, rfl, n⟩ : _ ∧ s = s1 ∧ nonce (b.tries 0) = _ := h
  obtain ⟨⟨κ, hs, -, f, hf, raw⟩, p, u, hp, m⟩ := e
  obtain rfl := Option.some.inj ((pick_eq n).symm.trans hp)
  refine ⟨_, f, m, hf, ?_⟩
  rw [raw, hs, show (Controls.raw b).lifted true 0 = _ from lifted_eq (cov := true) (chk := true) 0, n, add_right_comm]
  exact key_eq x ▸ tested_at small.1 small.2 x.sd.rho (by decide) u
theorem both {p : Prog Oracle Oracle.Answer Prop} {X : Prop} (d : fixed g2 p = .pure True) (h : X) :
    fixed g2 (p >>= fun a => pure (a ∧ X)) True = 1 := by
  refine (congrFun (congrArg _ (Block.Middle.fixed_bind' g2 p _)) True).trans ?_
  rw [d, PMF.pure_bind, eq_true (And.intro trivial h)]
  exact PMF.pure_apply_self _
theorem forced (K : Lined) (S : Steady V) : Forced := by
  suffices ∀ R, R = edited caps (edit true true) → 0 < fixed g2 ((capped (upon caps R) caps).game {1, 3} (fun x c => do
    pure ((← (capped _ caps).delivered x c) ∧ Checked g2 (c.log.Noted x.1.i x.1.run) x.2 c.shared.1)) (relay [])) True from ⟨g2, this _ ideal_eq⟩
  rintro _ rfl
  exact (hit_pos K S).trans_le (reaches (fun _ h => h.1) fun s x x' b c h e d => both d (checked h e))
theorem Wire.forced (K : Lined) (S : Steady V) : Wire.Forced :=
  ⟨g2, fun _ => (hit_pos K S).trans_le (Wire.reaches (fun _ h => h.1) fun _ _ _ _ _ h e d => both d (checked h e))⟩
omit kit [NeZero kit.m]
theorem steady18 : @Steady lines18 54 := @Steady.mk lines18 _ ⟨tilted 0, aligned, fun _ =>
  Prod.ext (funext fun _ => mixed_eq value_54 _) (funext fun _ => mixed_eq value_54 _)⟩ (by decide) (by decide +kernel) (by decide +kernel)
theorem steadyWide : @Steady wide18 60 := @Steady.mk wide18 _ ⟨tilted 2, aligned, fun _ =>
  Prod.ext (funext fun _ => mixed_eq value_60 _) (funext fun _ => mixed_eq value_60 _)⟩ (by decide) (by decide +kernel) (by decide +kernel)
end Block.Controls
