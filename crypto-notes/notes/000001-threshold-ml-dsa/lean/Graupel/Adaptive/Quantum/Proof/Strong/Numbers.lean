import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The strong forms under adaptive corruption: the hops add up to the bounds -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Falls.Steady Graupel.Proof Real
open Common (Sends Gains Layer)
open Graupel.Proof.Sign (eSeed eCell)
open Graupel.Falls.Signer.Steady (below)

set_option exponentiation.threshold 6000 in
theorem small_beside (M q d h : ℕ) (top : d * q + Adaptive.calls (q + h) M ≤ 2 ^ 250) :
    beside (below (Falls.Steady.atSign (Mixed.mixed q d h) M) (sent M)) ≤ 1 / 2 ^ 197 := by
  obtain ⟨k1, -, -⟩ := sizes M
  obtain ⟨n, hn, le⟩ : ∃ n, n = Falls.Steady.nearSign M (OneMore.own caps + 2 + 1 * (128 * sent M)) ∧ n ≤ 2 ^ 37 * M + 2 ^ 68 :=
    ⟨_, rfl, by have : OneMore.own caps + 2 ≤ 2 ^ 67 := by decide
                simp only [Falls.Steady.nearSign, sent]; omega⟩
  have k2 : (n : ℝ) ≤ 2 ^ 37 * M + 2 ^ 68 := by exact_mod_cast le
  have e : ∀ v : Gains, beside (below (Falls.Steady.atSign v M) (sent M)) = 3 * v.freshE 2 n (2 ^ 60) eCell +
      2 ^ 14 * v.freshX 2 n (2 ^ 60) eCell ^ 2 + (max 0 (v.search 2 (far M) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300)) := fun v => hn ▸ rfl
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ far M := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [e]
  simp only [Mixed.mixed, Gains.quantum, Adaptive.calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  have a : √((far M + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 128 := root_le_self (by positivity) (by linarith)
  have b : √(2 * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 130 := root_le_self (by positivity) (by rw [mul_assoc 2]; linarith)
  have c := pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2
  rw [max_eq_right (sq_nonneg _), sq_sqrt (by positivity)]
  linarith
set_option exponentiation.threshold 600 in
theorem small_collide (M q d h : ℕ) : let n := Adaptive.calls (q + (h + 7)) M
    (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 384) ≤ (d * q + n) * n / 2 ^ 379 := by
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  intro n
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 ^ 15 * (M + 2) : ℕ) := ⟨_, rfl⟩
  simp only [Mixed.mixed, Mixed.collide, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num, ← hu]
  push_cast at hu
  have k : 2 * (q + (u + h)) ≤ n := by simp only [n, Adaptive.calls]; push_cast; linarith
  have u0 : 0 ≤ u := by linarith
  clear_value n
  have n0 : 0 ≤ n := by linarith
  have D0 : 0 ≤ (d * q + n) * n / 2 ^ 384 := by positivity
  have s1 : √(d * q * (q + (u + h)) * (1 / 2 ^ 384)) ≤ 0.7072 * √((d * q + n) * n / 2 ^ 384) := root_le (by norm_num) (by
    have := mul_le_mul (show d * q ≤ d * q + n by linarith) (show q + (u + h) ≤ n / 2 by linarith) (by linarith) (by linarith)
    nlinarith)
  have s2 : √((u + h) * (q + (u + h)) * (1 / 2 ^ 384)) ≤ 0.5 * √((d * q + n) * n / 2 ^ 384) := root_le (by norm_num) (by
    have := mul_le_mul (show u + h ≤ (d * q + n) / 2 by linarith) (show q + (u + h) ≤ n / 2 by linarith) (by linarith) (by linarith)
    nlinarith)
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ 5.5 * √((d * q + n) * n / 2 ^ 384) by linarith [sqrt_nonneg ((d * q + n) * n / 2 ^ 384)]) 2).trans ?_
  rw [mul_pow, sq_sqrt D0]
  linarith
theorem near_of_le {a a' b x e : ℝ} (l : a ≤ a') (h : Common.Near a' b x e) : Common.Near a b x e := (sqrt_le_sqrt l).trans h
theorem plain_noted {E : Evaluator} (P κ m o) : Law.Plain (fun _ => true) (noted (E := E) P κ m o) 8 := by
  obtain ⟨_ | f, l⟩ := o
  exacts [trivial, ⟨rfl, by decide, fun _ => ⟨rfl, by decide, fun _ => trivial⟩⟩]
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary F T N}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Leaves Game.chance Sound in
theorem limited (H : Hops) {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : E.Correct ε)
    (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0)
    (sends : Sends Move.isOracle A M) (few : ∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (A x))
    (sound : Sound ((Wide.Steady.imitate F T N).run ((front F T N).run A))) :
    beyond F T N A ≤ limit F T N A (d * q + Adaptive.calls (q + h) M) ε := by
  have part0 (k n) : 0 ≤ Mixed.part q d h k n := by unfold Mixed.part Mixed.factor; positivity
  have seed : 0 ≤ eSeed := by unfold eSeed; positivity
  have tiny : (0 : ℝ) ≤ 2 ^ 64 / 2 ^ 384 ∧ (0 : ℝ) ≤ 1 / 2 ^ 505 ∧ (0 : ℝ) ≤ (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 ∧
    (0 : ℝ) ≤ 1 / 2 ^ 250 ∧ 0 ≤ (2 : ℝ) ^ (1.21 : ℝ) := ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have one : beyond F T N A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have col : 0 ≤ Adaptive.advCollision F T N A := ENNReal.toReal_nonneg
  unfold limit Adaptive.Steady.bound
  rcases le_total (2 ^ 250) (d * q + Adaptive.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le col (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨p1, p2, p3⟩ := profiles E F T N
  have n1 : Nonempty (front F T N).σ := inferInstanceAs (Nonempty (Falls.Holding F T N))
  obtain ⟨o1, s1⟩ := fronted E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 := w1.1 n1 A _ _ o1 gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).under id (2 ^ 14 * M + 3) = Falls.Steady.atWide (Mixed.mixed q d h) M by
    simp only [Falls.Steady.atWide, Gains.under, id, mul_zero, add_zero]] at g1
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
  simp only [id, mul_zero, add_zero] at x1
  obtain ⟨p4, o4, s4⟩ := H.noted E F T N _ _ c1
  have n4 : Nonempty (noting F T N).σ := ⟨(.above (Classical.arbitrary _), fun _ _ _ => none, [])⟩
  have w4 := passes _ _ _ _ _ _ _ _ _ _ _ _ p4
  have g4 := w4.1 n4 _ _ _ o4 g1
  have c4 := w4.2.1 _ _ s4
  have x4 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ n4 p4 o4 x1
  obtain ⟨w, hw⟩ : ∃ w, w = 160 * (2 ^ 21 * M) + 3 + (2 ^ 14 * M + 3) := ⟨_, rfl⟩
  have sum (n k : ℕ) : n + k * (160 * (2 ^ 21 * M) + 3) + k * (2 ^ 14 * M + 3) = n + k * w := by rw [hw]; ring
  rw [show (Falls.Steady.atWide (Mixed.mixed q d h) M).under id (160 * (2 ^ 21 * M) + 3) = (Mixed.mixed q d h).under (max · 1) w by
    simp only [Falls.Steady.atWide, Gains.under, id, sum]] at g4
  simp only [id, sum] at x4
  obtain ⟨o2, s2⟩ := imitated E F T N _ _ c1
  have w2 := passes _ _ _ _ _ _ _ _ _ _ _ _ p2
  have g2 : (atSums (Mixed.mixed q d h) M).Bounds _ _ := w2.1 ⟨(.above (Classical.arbitrary _), .start,
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩, [])⟩ _ _ _ o2 g1
  have c2 := w2.2.1 _ _ s2
  obtain ⟨o3, s3⟩ := paid E T _ _ c2
  have w3 := passes _ _ _ _ _ _ _ _ _ _ _ _ p3
  have g3 : (Falls.Steady.atSign (Mixed.mixed q d h) M).Bounds _ _ := w3.1 ⟨(.above (Classical.arbitrary _), .start,
    ⟨fun _ => none, [], fun _ => none, fun _ => none⟩)⟩ _ _ _ o3 g2
  have c3 := w3.2.1 _ _ s3
  have pos := positive q d h (max · 1) w
  have pos3 : Sign.Positive (Falls.Steady.atSign (Mixed.mixed q d h) M) := fun _ _ _ _ u => positive q d h (max · 1) _ _ _ _ _ u
  have m0 := H.outer E F T N A M t l l' sends _ gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).collide 1 (2 ^ 15 * (M + 2)) = (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) from rfl] at m0
  have m0' := H.mirrors E F T N A M t l l' sends few
  have m1 := H.keys E F T N _ noted _ t l l' plain_noted _ _ pos g4 c4
  have m2 := H.gates E F T N _ noted _ t l l' plain_noted _ _ pos g4 c4
  have m3 := H.seals E F T N _ noted _ t l l' plain_noted _ _ pos g4 c4 (fun k n => Mixed.part q d h (max k 1) (n + k * w)) (fun _ _ => 0) x4
    (by intro k n; exact ⟨part0 _ _, le_rfl⟩)
  have m4 := H.waits E F T N _ noted ((noting F T N).run ((front F T N).run A)) t l l' plain_noted
  have m5 := H.tosses E F T N _ noted _ t l l' plain_noted _ _ pos g4 c4
  have m6 := H.pads E F T N _ noted ((noting F T N).run ((front F T N).run A)) t l l' plain_noted
  have m7 := H.joins E F T N true ((front F T N).run A) t l l'
  have m7' := H.spares E F T N true ((front F T N).run A) t l l'
  have m8 := H.smudged E T ε _ t (l.trans l') e0 right sound
  have m8' := H.fetches E T ((Wide.Steady.imitate F T N).run ((front F T N).run A)) t (l.trans l')
  have m9 := H.chain _ _ _ pos3 g3 c3 (small_beside M q d h top)
  have a1 := pos 1 0 0 _ seed
  have a2 := pos 1 (56 * (2 ^ 21 * M)) 0 _ seed
  have a3 := pos 1 (2 ^ 8 * (2 ^ 21 * M + 2)) 0 (2 ^ 64 / 2 ^ 384) tiny.1
  have a4 := pos 2 (4 * (2 ^ 21 * M)) (2 ^ 64) (1 / 2 ^ 505) tiny.2.1
  have e3 : 0 ≤ ((Mixed.mixed q d h).under (max · 1) w).hideE 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 384) + 0 +
      max 0 (((Mixed.mixed q d h).under (max · 1) w).search 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 512)) +
      (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg a3.2.2.2 le_rfl) (le_max_left ..)) tiny.2.2.1) tiny.2.2.2.1
  have near := near_join (near_join (near_join m1 m2 (chance_nonneg ..) (chance_nonneg ..) a1.2.2.2 a2.2.2.2 a2.2.2.1) m3
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg a1.2.2.2 a2.2.2.2) e3 (add_nonneg a3.2.2.1 (part0 ..))) (near_of_le m4 m5)
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg (add_nonneg a1.2.2.2 a2.2.2.2) e3) a4.2.1 a4.1
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := inside M q d h
  obtain ⟨y0, f0, u, y, u0, z0, coll, out, out'⟩ := outside M q d h 0 w (Nat.zero_le _) (by omega)
  have j := rejection_nonneg (core := 2 ^ (1.21 : ℝ) * advForgery (Adaptive.Steady.central F T N A))
    (mul_nonneg tiny.2.2.2.2 ENNReal.toReal_nonneg)
  have k0 : 0 ≤ Actual.proved.eK := rpow_nonneg zero_le_two _
  have S0 := chance_nonneg sign ((Sums.toSign E T).run ((Wide.Steady.imitate F T N).run ((front F T N).run A)))
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  dsimp only
  rw [← f3]
  refine m0.trans (closing e0 S0 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
    j k0 b0 x0 s0 ins ins' (m8'.trans m9) (add_assoc ..) y0 f0 u0 z0 coll out out'
    (m0'.trans (chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left (m6.trans (m7.trans (m7'.trans m8))) _) le_rfl near))))
section
variable {I Q α : Type} {R : Q → Type} {o : Q → Bool} {X : I → Prog Q R α} {q d h k : ℕ}
/-- The gains and parts of a quantum program, read at one call or more for each call. -/
theorem raised_meets {B : Quantum.Attacker I Q R α} (caps : B.Caps o 1 q d h) : ((Mixed.mixed q d h).under (max · 1) 0).Bounds o B.shadow ∧
    Commit.Parts o B.shadow (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0 :=
  let ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps
  ⟨under_mono gains fun _ => le_max_left .., fun k n => (parts (max k 1) (n + k * 0)).mono (le_max_left ..) (Nat.le_add_right ..)
    le_rfl le_rfl le_rfl⟩
/-- The k own calls of a first layer count as classical calls. -/
theorem gains_more (g : (((Mixed.mixed q d h).under (max · 1) 0).under id k).Bounds o X) :
    ((Mixed.mixed q d (h + k)).under (max · 1) 0).Bounds o X := by
  have u := under_mono (n₀' := 0) g fun a => le_max_left a 1
  rw [← OneMore.mixed_under]
  simpa only [Gains.under, id, max_assoc, max_self, mul_zero, add_zero] using u
theorem parts_more (x : Commit.Parts o X (fun a n => Mixed.part q d h (max (id a) 1) (n + a * k + id a * 0)) fun _ _ => 0) :
    Commit.Parts o X (fun a n => Mixed.part q d (h + k) (max a 1) (n + a * 0)) fun _ _ => 0 := fun a n =>
  (x (max a 1) (n + a * 0)).mono (le_max_left ..) (Nat.le_add_right ..) le_rfl (le_of_eq (by
    simp only [Mixed.part, id, max_assoc, max_self]; push_cast; congr 1; ring)) le_rfl
end
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Layer.Own Leaves Sound in
theorem below_first (H : Hops) {α : Type} {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)} {k : ℕ}
    (p : P.Profile Move.isOracle Move.isOracle id) (some : Nonempty P.σ) {X : Threshold.Adversary (scheme F T N) α} {ε : ℝ} {q d h M : ℕ}
    (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : E.Correct ε)
    (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds Move.isOracle X)
    (parts : Commit.Parts Move.isOracle X (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0)
    (c : P.Own Move.isOracle (onBelow Move.isOracle) X k ∧ Sends Move.isOracle (P.run X) M ∧
      (∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (P.run X x)) ∧
      Sound ((Wide.Steady.imitate F T N).run ((front F T N).run (P.run X)))) :
    beyond F T N (P.run X) ≤ limit F T N (P.run X) (d * q + Adaptive.calls (q + (h + k)) M) ε :=
  limited H t l l' e0 right (gains_more ((passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 some _ _ _ c.1 gains))
    (parts_more ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ some p c.1 parts)) c.2.1 c.2.2.1 c.2.2.2
section
variable (H : Hops) {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e : 0 ≤ ε) (r : E.Correct ε)
include H t l l' e r
/-- The two bounds for each program with these gains and parts. -/
theorem points_le {X : Threshold.Adversary (scheme F T N) Many} (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds Move.isOracle X)
    (parts : Commit.Parts Move.isOracle X (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0) (sends : Sends Move.isOracle X M)
    (k : ℕ) (short : ∀ x, Leaves (·.2.2.length ≤ k) (X x)) : forgePoints F T N X ≤ World.rom.msis65 ((msis F T N k).run X) +
      limit F T N ((sorted F T N k).run X) (d * q + Adaptive.calls (q + (h + 11 * k)) M) ε :=
  let ⟨p, u, c⟩ := (H.packed E F T N).1 k
  (H.points E F T N _ M t l l' sends k short).trans (add_le_add le_rfl (below_first H p u t l l' e r gains parts (c _ M sends)))
theorem hashes_le {X : Threshold.Adversary (scheme F T N) (Forgery types × Sig)}
    (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds Move.isOracle X)
    (parts : Commit.Parts Move.isOracle X (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0) (sends : Sends Move.isOracle X M) :
    let n := Adaptive.calls (q + (h + 7)) M; let D := d * q + n
    forgeHashes F T N X ≤ World.rom.msis65 ((msisBoth F T N).run X) + D * n / 2 ^ 379 + limit F T N ((alone F T N).run X) D ε :=
  let ⟨p, u, c⟩ := (H.packed E F T N).2
  (H.hashes E F T N _ M t l l' sends _ gains).trans
    (add_le_add (add_le_add le_rfl (small_collide M q d h)) (below_first H p u t l l' e r gains parts (c _ M sends)))
end
theorem byPoints_of (H : Hops) : ByPoints := fun _ _ _ _ _ _ _ _ _ _ t l l' e r caps sends =>
  points_le H t l l' e r (raised_meets caps).1 (raised_meets caps).2 sends
theorem byHashes_of (H : Hops) : ByHashes := fun _ _ _ _ _ _ _ _ _ _ t l l' e r caps sends =>
  hashes_le H t l l' e r (raised_meets caps).1 (raised_meets caps).2 sends
end Graupel.Adaptive.Strong
