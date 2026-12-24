import GyreHelped.Engine.Witness.Relay.Wins
import GyreHelped.Engine.Witness.Relay.Tie
import GyreHelped.Engine.Witness.Relay.Live
import GyreHelped.Witness.Rate.Top
/-! # The engine's game played to a signature, by relaying

The adversary `relaySigner` is one fixed program. It relays a key generation and a signing batch of one group, has the group handed
off and runs the three rounds of one attempt on one lane, with no retry; it reads only the parties' replies, and runs the protocol for
its corrupt parties. The claims are in `Relay.Claims`. With any corrupt parties that the rules allow, room for all processes
(`M + N ≤ procs`), a lock field of degree `d ≤ 32`, `T` signers, a level that helpers hold and senders that meet both rules of a request
(more than `D₀ + h + κ' - 1` of them, and more than `(M + h)/2`):

* On every table on which batch 1 of key generation is not void and the lane is live, the circuits in the clear give a key and the
  hidden values of an attempt. If that attempt passes, every path of the relay ends in its signature, which the stock verifier
  accepts under the run's key, whatever the coins (off the nodes of the folds), the hand-off's streams, the pads, the seeds and `G`, and no
  party refuses. If it fails, each honest signer is asked round 3 and none answers. So the signature comes through what the helpers
  deal, show and list, the sharings of `s₁` and of each `σᵢ`, the levels of the keys `Kᵢ`, the tags and sums of the hand-off, the three
  rounds, the locks and `G`. Tables of both kinds exist for every key, all masks `m` and `m'` and every dither, beside any keys `Kᵢ`, blinds
  and covers and any points of the sharings at `h` helpers; and the relay lies within the counts of `Realizes` (`relay_signs`).
* The relay signs at least as often as the attempt passes in the clear, less the chance of a coin on a node (`relay_signs_chance`). The
  attempt passes in the clear exactly as often as one attempt passes on a live lane under a fresh key, so the relay signs with chance
  at least `1/21` under a premise on the load of hints and on the term for the matrix that the bounds on forgery read
  (`relay_signs_rate`), which some ExpandA meets for every hash and message
  (`Rate.met`), and at least `1/20` in the mean over a uniform table in place of ExpandA (`relay_signs_table`).

The premises on sizes hold for the design's lock field at 3 of 5 with two corrupt parties (`relay_signs_A`), and with five helpers apart,
two lanes, one corrupt helper and one corrupt holder (`relay_signs_B`), for any signers. Some setups that meet the rules have no such
senders (`tight_void`).

Limits. The batch has one group, the relay makes one attempt, and corrupt parties follow the protocol. The figures for the rate are
coarser than the rate of about 0.18 that the design measures. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (cOf Short Bounds bounds scale_modq_apply wide nonceOf)
open GyreHelped.Witness.Rate (worstRate worstRate_mem Regular)
open scoped BigOperators

/-- An attempt with `y = m` passes, for all masks and every dither, hash, matrix, short key, `D` and `μ`. -/
theorem attempt_masks_accepted (H : Bytes → Out) (A : Mat) {s e : Pair} (hs : Short s) (he : InRange e) (u : Vec 6 (ZMod 16))
    (d : Vec 6 Fq) (mu : Bytes) : ∃ σ, (tryOut H A s d mu e (wide e.1) u).2 = some σ := by
  have hu (k) : (u k).val < 16 := ZMod.val_lt _
  have hy : nonceOf (wide e.1) e.1 = 0 := funext fun i => by
    have := he.1 i
    have h : ((wide e.1 i).val : ℤ) = 8 * (523776 + e.1 i) := Common.val_of_int rfl (by omega) (by omega)
    simp only [nonceOf, Pi.zero_apply]; omega
  have hx (k) : scaled A (wide e.1) (image A e) u k = ((16 * (261888 - e.2 k) + (u k).val : ℤ) : Fq) := by
    rw [scaled_eq, hy, show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, Common.app_zero]
    push_cast
    rw [Pi.zero_apply]; ring
  have hw : rounded d (scaled A (wide e.1) (image A e) u) u = 0 := funext fun k => by
    have := offset_range (d k); have := he.2 k; have := hu k
    rw [rounded, lift_eq (hx k).symm (by omega) (by unfold q; omega), Int.cast_add, Int.cast_mul,
      show ((16 : ℤ) : ZMod 16) = 0 from rfl]
    simp
  unfold tryOut
  dsimp only
  rw [hw]
  generalize hc : cOf H mu 0 = c
  have hb : Bounds c s (image A s) := hc ▸ bounds _ hs _
  have e2 (k) : (((viewOf A s (image A e) d (wide e.1) u c).2.2 k).val : ℤ) = 16 * (261888 - e.2 k - scale c s.2 k) + (u k).val := by
    have := abs_le.1 (hb.two k); have := he.2 k; have := hu k
    refine Common.val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, Pi.sub_apply, Pi.smul_apply, hx, scale_modq_apply]
    rw [nsmul_eq_mul]; push_cast; ring
  have e1 (k) : ((viewOf A s (image A e) d (wide e.1) u c).1 k).val = 0 := by
    rw [show (viewOf A s (image A e) d (wide e.1) u c).1 = _ from hw]; rfl
  have e3 (i) : (((viewOf A s (image A e) d (wide e.1) u c).2.1 i).val : ℤ) = 8 * (523776 + e.1 i + scale c s.1 i) := by
    have := abs_le.1 (hb.one i); have := he.1 i
    refine Common.val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, wide, modq, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, scale_modq_apply]; push_cast; ring
  have hv (k) : vOf (viewOf A s (image A e) d (wide e.1) u c) k = - e.2 k - scale c s.2 k := by
    have := e2 k; have := e1 k; have := abs_le.1 (hb.two k); have := he.2 k; have := hu k
    unfold vOf; omega
  refine ⟨_, congrArg Prod.snd (if_pos ⟨fun k => ?_, fun k => ?_, ?_, fun i => ?_⟩)⟩
  · have := e2 k; have := abs_le.1 (hb.two k); have := offset_range (d k); have := he.2 k; have := hu k
    unfold q; omega
  · have := hv k; have := abs_le.1 (hb.two k); have := he.2 k
    change -261683 ≤ vOf _ k ∧ vOf _ k ≤ 261682
    omega
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    have := abs_le.1 (hb.two k); have := abs_le.1 (hb.low k); have := hv k; have := he.2 k
    change ¬ (261888 < vOf _ k + 9 + _ ∨ vOf _ k - 8 + _ ≤ -261888)
    omega
  · have := e3 i; have := abs_le.1 (hb.one i); have := he.1 i
    unfold q; omega

/-- No product of a challenge with a short polynomial has all its coefficients at the bound 196. -/
theorem not_all_top {c : Fin 256 → ℤ} (hc : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) (hs : ∑ k, |c k| ≤ 49) {v : Fin 256 → ℤ}
    (hv : ∀ e, |v e| ≤ 4) : ¬ ∀ k : Fin 256, ∑ e, (if e ≤ k then c (k - e) else -c (k - e)) * v e = 196 := by
  intro h
  have le (k e : Fin 256) : (if e ≤ k then c (k - e) else -c (k - e)) * v e ≤ 4 * |c (k - e)| := by
    have := abs_le.1 (hv e)
    rcases hc (k - e) with a | a | a <;> rw [a] <;> split_ifs <;> simp <;> omega
  have tot (k : Fin 256) : ∑ e, 4 * |c (k - e)| = 4 * ∑ e, |c e| := by
    rw [← mul_sum]; exact congrArg _ ((Equiv.subLeft k).sum_comp fun e => |c e|)
  have full : ∑ e, |c e| = 49 := by
    have := sum_le_sum (s := univ) fun e _ => le 0 e
    rw [h, tot] at this
    omega
  have term (k e : Fin 256) : (if e ≤ k then c (k - e) else -c (k - e)) * v e = 4 * |c (k - e)| :=
    (sum_eq_sum_iff_of_le fun e _ => le k e).1 (by rw [h, tot, full]; rfl) e (mem_univ e)
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 256, i < j ∧ c i ≠ 0 ∧ c j ≠ 0 := by
    by_contra hn
    have one : #{k | c k ≠ 0} ≤ 1 := card_le_one.2 fun a ha b hb => by
      rcases lt_trichotomy a b with l | l | l
      · exact (hn ⟨a, b, l, (mem_filter.1 ha).2, (mem_filter.1 hb).2⟩).elim
      · exact l
      · exact (hn ⟨b, a, l, (mem_filter.1 hb).2, (mem_filter.1 ha).2⟩).elim
    have : ∑ e, |c e| ≤ #{k | c k ≠ 0} := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      exact sum_le_sum fun k _ => by rcases hc k with a | a | a <;> simp [a]
    omega
  have a1 := term i 0
  have a2 := term j 0
  have a3 := term (i - j) (-j)
  have a4 := term 0 (-j)
  have hj0 : j ≠ 0 := fun e => by rw [e] at hij; exact absurd hij (by simp)
  have l3 : -j ≤ i - j := by
    rw [Fin.le_def, Fin.sub_def, Fin.val_neg', Fin.lt_def] at *
    have := j.2; have := i.2; have : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
    simp only
    omega
  have l4 : ¬ -j ≤ 0 := fun e => hj0 (neg_eq_zero.1 (Fin.le_zero_iff.1 e))
  rw [if_pos (Fin.zero_le _), sub_zero] at a1 a2
  rw [if_pos l3, sub_neg_eq_add, sub_add_cancel] at a3
  rw [if_neg l4, sub_neg_eq_add, zero_add] at a4
  clear l3 l4 term full tot le h hs hv
  rcases hc i with b | b | b <;> rcases hc j with b' | b' | b' <;> rw [b] at a1 a3 hi <;> rw [b'] at a2 a4 hj <;>
    simp only [abs_neg, abs_one, abs_zero] at a1 a2 a3 a4 <;> omega

/-- An attempt with `ξ = 0` fails, for all masks and every dither, hash, matrix, short key, `D` and `μ`. -/
theorem attempt_low_rejected (H : Bytes → Out) (A : Mat) {s : Pair} (hs : Short s) (e : Pair) (u : Vec 6 (ZMod 16))
    (d : Vec 6 Fq) (mu : Bytes) : (tryOut H A s d mu e 0 u).2 = none := by
  unfold tryOut
  dsimp only
  generalize rounded d (scaled A 0 (image A e) u) u = w1
  have hb : Bounds (cOf H mu w1) s (image A s) := bounds _ hs _
  refine congrArg Prod.snd (if_neg fun ok => not_all_top (c := cOf H mu w1) (sampleInBall_trit _) (sampleInBall_sum _)
    (v := fun e => s.1 (finProdFinEquiv ((0 : Fin 5), e))) (fun e => ?_) fun k => ?_)
  · have : (s.1 (finProdFinEquiv ((0 : Fin 5), e))).natAbs ≤ 4 := (Finset.le_sup (f := fun i => (s.1 i).natAbs) (mem_univ _)).trans hs.1
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · have h := ok.2.2.2 (finProdFinEquiv ((0 : Fin 5), k))
    have b := abs_le.1 (hb.one (finProdFinEquiv ((0 : Fin 5), k)))
    have e' : scale (cOf H mu w1) s.1 (finProdFinEquiv ((0 : Fin 5), k)) = ∑ e, (if e ≤ k then cOf H mu w1 (k - e)
        else -cOf H mu w1 (k - e)) * s.1 (finProdFinEquiv ((0 : Fin 5), e)) := by
      simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Int.cast_id]
    rw [← e']
    simp only [viewOf, zero_add, Pi.smul_apply] at h
    rw [nsmul_eq_mul, scale_modq_apply] at h
    generalize scale (cOf H mu w1) s.1 (finProdFinEquiv ((0 : Fin 5), k)) = x at h b ⊢
    have hv : ((((8 : ℕ) : Fq) * (x : Fq)).val : ℤ) = (8 * x) % 8380417 := by
      rw [show ((8 : ℕ) : Fq) * (x : Fq) = ((8 * x : ℤ) : Fq) by push_cast; rfl]; exact ZMod.val_intCast _
    have hk : 8 * x / 8380417 = 0 ∨ 8 * x / 8380417 = -1 := by omega
    unfold q at h
    rcases hk with hk | hk <;> omega

variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (w : Own p L)

/-- The attempt passes in the clear at least `97/100` as often as one attempt after the worst `D`. -/
theorem pass_ge (hp : p.Ok) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val) (l : Fin p.κ) (msg : Bytes) :
    97 / 100 * worstRate H E msg ≤ passChance H E w r t h0 l msg := by
  have h1 := laneRate_ge H E msg l (fun A => lane_live p.κ A l) (by norm_num)
  have h2 : (99 / 100 : ℝ) ≤ keyLive := le_trans (by norm_num [q]) key_live
  have h3 := (worstRate_mem H E msg).1
  rw [passChance, passing_tie H E w hp r ht h0 l msg]
  nlinarith
/-- Under the premise on the hash and ExpandA, the attempt passes in the clear with chance at least `1/21 + 2^-20`. -/
theorem pass_regular (hp : p.Ok) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val) (l : Fin p.κ) {msg : Bytes}
    (h : Regular H E msg) : 1 / 21 + 1 / 2 ^ 20 ≤ passChance H E w r t h0 l msg := by
  have h1 := pass_ge H E w hp r ht h0 l msg
  have h2 := GyreHelped.Witness.Rate.floor H E msg
  have h3 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 20 := by gcongr <;> norm_num
  have := h.1
  have := h.2
  norm_num at *
  linarith

section Main
variable (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val)
  {S : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} (hS : #S = p.T) (hl : level ∈ p.levels)
  (h1 : p.D₀ + p.h + level - 1 < #senders) (h2 : p.M + p.h < 2 * #senders) (l : Fin p.κ) (msg : Bytes)
include hp hM hd ht hS hl h1 h2

attribute [local irreducible] Circuit.groups Key.circuit in
/-- **The relay signs**, with any corrupt parties that the rules allow, room for all processes, `d ≤ 32`, a batch of one group, `T` signers,
a level that helpers hold and senders that meet both rules. -/
theorem relay_signs : RelaySigns H E sl w r t h0 S level senders l msg := by
  have hK := key_relays H E sl w hp hM hd r
  refine ⟨fun ω h => (exists_drawsKey h).imp fun k hk => ⟨hk, fun hv => ?_⟩, relay_signs_of hp hM hK ht hS hl h1 h2 l msg h0,
    relay_refuses_of hp hM hK ht hS hl h1 h2 l msg h0, fun ω₁ k m m' u => ⟨?_, ?_⟩,
    ((relay_signs_of hp hM hK ht hS hl h1 h2 l msg h0).chance hp ht).1, relaySigner_bounded hp r t hS level senders l msg⟩
  · obtain ⟨t, ht'⟩ := t
    obtain rfl : t = 1 := ht
    exact (exists_drawsLane _ _ l hv).imp fun δ h => ⟨hk, h⟩
  · obtain ⟨ω, a1, a2, a3⟩ := exists_table w hp ω₁ (relayRid w r t) ht E k (maskDraw m m' u)
    obtain ⟨σ, hσ⟩ := attempt_masks_accepted H (E k.2.2) (draw_short k) (hid_range (maskDraw m m' u)) u
      (fun c => (clearOut w ω r t h0 (E k.2.2)).d c l) (Gyre.Online.muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg)
    exact ⟨ω, σ, a1, ⟨a2, a3 l⟩, hσ⟩
  · obtain ⟨ω, a1, a2, a3⟩ := exists_table w hp ω₁ (relayRid w r t) ht E k (0, m, m', u)
    exact ⟨ω, a1, ⟨a2, a3 l⟩, attempt_low_rejected H _ (draw_short k) _ _ _ _⟩

/-- **The chance of signing** is at least the chance that the attempt passes in the clear, less the chance of a coin on a node. -/
theorem relay_signs_chance : SignsAsOften H E sl w r t h0 S level senders l msg :=
  ((relay_signs_of hp hM (key_relays H E sl w hp hM hd r) ht hS hl h1 h2 l msg h0).chance hp ht).2

/-- **The rate of signing** is that of one attempt on a live lane under a fresh key. -/
theorem relay_signs_rate : SignsAtRate H E sl w r t h0 S level senders l msg := by
  have a1 := relay_signs_chance H E sl w hp hM hd r ht h0 hS hl h1 h2 l msg
  have a2 := pass_ge H E w hp r ht h0 l msg
  have a3 := GyreHelped.Witness.Rate.floor H E msg
  have a4 : nodeTerm p ≤ 1 / 2 ^ 20 := (nodeTerm_le hp).trans (by gcongr <;> norm_num)
  unfold SignsAsOften at a1
  exact ⟨passing_tie H E w hp r ht h0 l msg, a2, by linarith, fun h => by linarith [pass_regular H E w hp r ht h0 l h]⟩

omit E in
/-- **Over a uniform table in place of ExpandA**, the relay signs with chance at least `1/20` in the mean. -/
theorem relay_signs_table : SignsOverTable H sl w r t S level senders l msg := by
  have a4 : nodeTerm p ≤ 1 / 2 ^ 20 := (nodeTerm_le hp).trans (by gcongr <;> norm_num)
  have a (E : Rho → Mat) : 97 / 100 * worstRate H E msg - 1 / 2 ^ 20 ≤ signChance H E sl w r t S level senders l msg := by
    have a1 := relay_signs_chance H E sl w hp hM hd r ht (by omega) hS hl h1 h2 l msg
    have a2 := pass_ge H E w hp r ht (by omega) l msg
    unfold SignsAsOften at a1
    linarith
  have b := expect_le_expect (s := univ) fun E _ => a E
  rw [expect_sub_distrib, ← mul_expect, Fintype.expect_const] at b
  have c := (GyreHelped.Witness.Rate.table H msg).2
  unfold SignsOverTable
  generalize 𝔼 E, worstRate H E msg = x at b c
  generalize 𝔼 E, signChance H E sl w r t S level senders l msg = y at b ⊢
  norm_num at *
  linarith
end Main

/-- **The relay signs at 3 of 5**, two of them corrupt, with the design's lock field, any three signers and all five senders. -/
theorem relay_signs_A (w : Own badA GyreHelped.Witness.designLock) {S : Finset (Fin 5)} (hS : #S = 3) (msg : Bytes) :
    RelaySigns H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg ∧
      SignsAtRate H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 1 (univ : Finset (Fin 5)) (0 : Fin 1) msg :=
  ⟨relay_signs H E Key.designSlots w badA_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) _ msg,
    relay_signs_rate H E Key.designSlots w badA_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) _ msg⟩
/-- **The same with helpers apart**, one helper and one holder corrupt, any two signers and either lane. -/
theorem relay_signs_B (w : Own badB GyreHelped.Witness.designLock) {S : Finset (Fin 3)} (hS : #S = 2) (l : Fin 2) (msg : Bytes) :
    RelaySigns H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 2 (univ : Finset (Fin 5)) l msg ∧
      SignsAtRate H E Key.designSlots w (0 : Fin 1) (1 : Fin 2) Nat.one_pos S 2 (univ : Finset (Fin 5)) l msg :=
  ⟨relay_signs H E Key.designSlots w badB_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) l msg,
    relay_signs_rate H E Key.designSlots w badB_ok (by decide) (by decide) _ rfl _ hS (by decide) (by decide) (by decide) l msg⟩
end GyreHelped.Engine.Witness
