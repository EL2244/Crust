import Graupel.Adaptive.Quantum.Proof.After.Numbers
import Graupel.Adaptive.Quantum.Proof.After.SignChain
import Graupel.Moves.Proof.NumJoin
import Graupel.Moves.Proof.OuterClear
import Graupel.Moves.Proof.SumTop
import Graupel.Moves.Quantum.Proof.JoinPlan
import Graupel.Moves.Quantum.Proof.NumSizes
/-! # Across resharing, with calls in superposition: the hops add up to the bound -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Num
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof Real
open Common (Sends Gains)
open Graupel.Adaptive.After (Drift Right leaves_through)
open Graupel.Adaptive.After.Steady (Chain near_of_le)
open Graupel.Falls.Steady (near_join positive)
open Graupel.Proof.Sign (eSeed)

/-- One more ε outside the root is at most one more ε under it. -/
theorem doubled {D ε a x e b c : ℝ} (D0 : 0 ≤ D) (e0 : 0 ≤ ε) (x0 : 0 ≤ x) (f0 : 0 ≤ e) :
    bound D ε a x e b c + ε ≤ bound D (2 * ε) a x e b c := by
  unfold bound
  dsimp only
  generalize hW : (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = W
  have W0 : 0 ≤ W := hW ▸ rpow_nonneg (by positivity) _
  have w : 0 ≤ ε + 2 ^ (-193 : ℝ) + e + W := by positivity
  have y0 : 0 ≤ √(D / 2 ^ 251) + D / 2 ^ 250 + x := by positivity
  rw [show 2 * ε + 2 ^ (-193 : ℝ) + e + W = ε + 2 ^ (-193 : ℝ) + e + W + ε by ring]
  simp only [add_assoc (√_)] at y0 ⊢
  generalize ε + 2 ^ (-193 : ℝ) + e + W = u at w ⊢
  generalize √(D / 2 ^ 251) + _ = y at y0 ⊢
  have := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right e0 : u ≤ u + ε)) y0
  nlinarith [sq_sqrt w, sq_sqrt (add_nonneg w e0)]
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {A : Adversary F S}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Adaptive.After.Rare Right Leaves Game.chance in
/-- The bound for each program with the gains of a quantum adversary, where X and U are the two terms of the upper part. -/
theorem limited (H : Below) (fronted : Fronted) {D : Drift S} {table} (tab : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool)
    {ε X U y₀ : ℝ} {q d h M : ℕ} (z : Sized L) (e0 : 0 ≤ ε) (right : Right S E ε) (gains : (Mixed.mixed q d h).Bounds (isOracle F) A)
    (parts : Commit.Parts (isOracle F) A (Mixed.part q d h) fun _ _ => 0) (sends : Sends (isOracle F) A M) (X0 : 0 ≤ X) (U0 : 0 ≤ U)
    (y0 : 0 ≤ y₀) (m0 : forging F S rel A ≤ advCollision F A + 1 / 2 ^ 256 + (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + y₀)
    (m1 : Common.Near y₀ (Gates.real.chance ((Wide.gated L S F.base rel).run ((front F S).run A))) X U) :
    forging F S rel A ≤ bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F A) X U
      (table rel (central F A) + Adaptive.After.advGenerator rel D (central F A) + Adaptive.After.advLock rel D (central F A))
      ((if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D (central F A)) := by
  have part0 (k n) : 0 ≤ Mixed.part q d h k n := by unfold Mixed.part Mixed.factor; positivity
  have seed : 0 ≤ eSeed := by unfold eSeed; positivity
  have tiny : (0 : ℝ) ≤ 2 ^ 64 / 2 ^ 384 ∧ (0 : ℝ) ≤ 1 / 2 ^ 505 ∧ (0 : ℝ) ≤ (2 ^ 8 * (2 ^ 23 * M + 2) : ℕ) / 2 ^ 445 ∧
    (0 : ℝ) ≤ 1 / 2 ^ 250 ∧ (0 : ℝ) ≤ 1 / 2 ^ 193 ∧ 0 ≤ if rel then 2 ^ (1.21 : ℝ) else (1 : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by split_ifs <;> positivity⟩
  have one : forging F S rel A ≤ 1 := by
    cases rel
    exacts [chance_le_one (fun _ _ _ _ _ => True) fun _ w m => ∀ y, New w (w.Released y) m,
      chance_le_one Tamper.Release.Opens fun l w m => ∀ y z, New w (Released w l y z) m]
  have col : 0 ≤ advCollision F A := ENNReal.toReal_nonneg
  unfold bound
  rcases le_total (2 ^ 250) (d * q + Adaptive.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le col (one_le_pow₀ (le_add_of_le_of_nonneg ?_ X0)))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  have hw : 2 ^ 17 * M + 3 ≤ 2 ^ 28 * M + 3 := by omega
  obtain ⟨p1, n1, counts⟩ := fronted S E L kem F
  obtain ⟨o1, c1, hint⟩ := counts A M z sends
  obtain ⟨p2, p3⟩ := H.profiles S E L F.base
  have g1 : (atWide (Mixed.mixed q d h) (2 ^ 17 * M + 3)).Bounds _ _ := (passes _ _ _ _ _ _ _ _ _ _ _ _ p1).1 n1 A _ _ o1 gains
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
  obtain ⟨o2, s2⟩ := H.imitated S E L F.base _ _ c1
  have w2 := passes _ _ _ _ _ _ _ _ _ _ _ _ p2
  have g2 : (atSums (Mixed.mixed q d h) (2 ^ 17 * M + 3) (2 ^ 23 * M)).Bounds _ _ := w2.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩)⟩ _ _ _ o2 g1
  have c2 := w2.2.1 _ _ s2
  obtain ⟨o3, s3⟩ := H.paid S E L _ _ z c2
  have w3 := passes _ _ _ _ _ _ _ _ _ _ _ _ p3
  have g3 : (atSign (Mixed.mixed q d h) (2 ^ 17 * M + 3) (2 ^ 23 * M)).Bounds _ _ := w3.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨.start 0 0, [], fun _ => none, fun _ => none⟩)⟩ _ _ _ o3 g2
  have c3 := w3.2.1 _ _ s3
  have none : Key.Hinted none := nofun
  have hint2 (i) : Leaves Key.Hinted ((Wide.Steady.imitate L S F.base).run ((front F S).run A) i) := leaves_through (fun _ => id) none hint i
  have hint3 (i) : Leaves Key.Hinted (central F A i) := leaves_through (fun _ => id) none hint2 i
  have pos := positive q d h (max · 1) (2 ^ 17 * M + 3)
  have pos3 : Sign.Positive (atSign (Mixed.mixed q d h) (2 ^ 17 * M + 3) (2 ^ 23 * M)) := fun _ _ _ _ u => pos _ _ _ _ u
  have m1' := H.calmed L S E F.base rel ((front F S).run A) z
  have m2 := H.gated L S E F.base rel _ z _ _ pos g1 c1
  have m3 := H.seals L S E F.base rel _ z _ _ pos g1 c1 (fun k n => Mixed.part q d h (max k 1) (n + k * (2 ^ 17 * M + 3))) (fun _ _ => 0) x1
    (by intro k n; exact ⟨part0 _ _, le_rfl⟩)
  have m4 := H.waits L S E F.base rel ((front F S).run A) z
  have m5 := H.tosses L S E F.base rel _ z _ _ pos g1 c1
  have m6 := H.pads L S E F.base rel ((front F S).run A) z
  have m7 := H.joins L S E F.base rel ((front F S).run A) z
  have m8 := Sums.smudged S E L (ε + 1 / 2 ^ 193) rel ((Wide.Steady.imitate L S F.base).run ((front F S).run A)) z
    (add_nonneg e0 tiny.2.2.2.2.1) (Adaptive.After.ranged S E 1 ε le_rfl (by norm_num) e0 right)
  have m8' := H.fetches S E L rel ((Wide.Steady.imitate L S F.base).run ((front F S).run A)) z
  have m9 := chain rel _ _ _ pos3 g3 c3 hint3 (small_beside q d h hw le_rfl top)
  have a2 := pos 1 (56 * (2 ^ 23 * M)) 0 _ seed
  have a3 := pos 1 (2 ^ 8 * (2 ^ 23 * M + 2)) 0 (2 ^ 64 / 2 ^ 384) tiny.1
  have a4 := pos 2 (4 * (2 ^ 23 * M)) (2 ^ 64) (1 / 2 ^ 505) tiny.2.1
  have e3 : 0 ≤ (atWide (Mixed.mixed q d h) (2 ^ 17 * M + 3)).hideE 1 (2 ^ 8 * (2 ^ 23 * M + 2)) (2 ^ 64 / 2 ^ 384) + 0 +
      max 0 ((atWide (Mixed.mixed q d h) (2 ^ 17 * M + 3)).search 1 (2 ^ 8 * (2 ^ 23 * M + 2)) (2 ^ 64 / 2 ^ 512)) +
      (2 ^ 8 * (2 ^ 23 * M + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg a3.2.2.2 le_rfl) (le_max_left ..)) tiny.2.2.1) tiny.2.2.2.1
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := inside q d h hw (le_refl (2 ^ 23 * M))
  obtain ⟨x0', f0, u, y, u0, z0, coll, out, out'⟩ := outside q d h hw (le_refl (2 ^ 23 * M))
  have low := near_join (near_join (near_of_le m1' m2) m3 (chance_nonneg ..) (chance_nonneg ..) a2.2.2.2 e3
    (add_nonneg a3.2.2.1 (part0 ..))) (near_of_le m4 m5) (chance_nonneg ..) (chance_nonneg ..) (add_nonneg a2.2.2.2 e3) a4.2.1 a4.1
  have near := near_join m1 low (chance_nonneg ..) (chance_nonneg ..) U0 f0 x0'
  have r2 : 0 ≤ Adaptive.After.advGenerator rel D (central F A) + Adaptive.After.advLock rel D (central F A) :=
    add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have j := rejection_nonneg (core := (if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D (central F A))
    (mul_nonneg tiny.2.2.2.2.2 ENNReal.toReal_nonneg)
  have k0 : 0 ≤ Actual.proved.eK := rpow_nonneg zero_le_two _
  have S0 := chance_nonneg (Adaptive.After.sign S rel) ((Sums.toSign L E S).run ((Wide.Steady.imitate L S F.base).run ((front F S).run A)))
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  dsimp only
  rw [← f3]
  exact m0.trans (closing e0 S0 (tab rel _) r2 j k0 b0 x0 s0 ins ins' (big q d h) (m8'.trans m9) (add_assoc ..) x0' f0 u0 z0 coll out out' X0 U0
    (chains.2.2.2 _ _ _ _ y0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (m6.trans (m7.trans m8)) _) le_rfl near)))
/-- A routine makes no call that is not an oracle call. -/
theorem unmarked {Q α : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R α} : ∀ {j}, Law.Plain o f j → Law.Calls (!o ·) f 0 := by
  induction f with
  | ret a => exact fun _ => trivial
  | draw p k ih => exact fun u => u.elim
  | ask x k ih => intro j u; exact ⟨by simp [u.1], fun r => by simpa [u.1] using ih r (u.2.2 r)⟩
theorem adds : Adds := fun H upper fronted S D table pos chain E L kem σ F B ε δ γ q d h M n u z e r f s caps few most => by
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps.1
  have up (rel) := upper S E L kem F B q d h M n u z caps σ rel δ γ f s few most
  have all (rel) : forging F S rel B.shadow ≤ limit F D table σ B rel ε δ γ q d h M n u := by
    obtain ⟨X0, U0, y, y0, m0, m1⟩ := up rel
    exact limited H fronted pos chain rel z e r gains parts (fun x => Quantum.calls_shadow_skel (caps.1.2 x)
      (fun _ u => unmarked u) (caps.2 x).1 _) X0 U0 y0 m0 m1
  have c : forgeBy F S Tamper.Release.Opens B.shadow ≤ _ := all true
  exact ⟨all false, (Outside.later S E L kem F _ _).trans c, (Order.answered_by F _ _).trans c, c, (Outside.cleared S E L kem F _ ε e r).trans
    ((add_le_add_left c ε).trans (doubled (by unfold Adaptive.calls; positivity) e (up true).1 (up true).2.1))⟩
open Adaptive.After in
theorem ends : Ends := fun H upper fronted =>
  ⟨fun E L kem σ F B ε δ γ q d h M n u z e ok =>
    adds H upper fronted _ _ _ dealt_nonneg Steady.chains.1 E L kem σ F B ε δ γ q d h M n u z e (premises.1 E ε ok),
  fun E L kem σ F B ε δ γ q d h M n u z e ok =>
    adds H upper fronted _ _ _ ideal_nonneg Steady.chains.2 E L kem σ F B ε δ γ q d h M n u z e (premises.2 E ε ok)⟩
end Graupel.Reshare.Moves.Steady.Num
