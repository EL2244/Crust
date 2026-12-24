import MoulinHelped.Proof.Correct.Fast
import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Witness.NonzeroKey.Run
import MoulinHelped.Witness.NonzeroKeyFast.Batch
import MoulinHelped.Witness.NonzeroKeyFast.Key
import MoulinHelped.Witness.NonzeroKeyFast.Phase
import MoulinHelped.Witness.NonzeroKeyFast.Verify
import MoulinHelped.Witness.Spec.NonzeroKeyFast
open Common Common.Hop Moulin MoulinMajority MoulinHelped.Correct MoulinHelped.MacField MoulinHelped.Witness.Keyed
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

section
variable (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (h : Party G)
def bodyAt (f : Party G → Outgoing G OutputShares) (i : Party G) : Vals := ((f i).body (additiveShares t i (keeperKeep t p o i))).sum
def trueSum (f : Party G → Outgoing G OutputShares) : Vals := ∑ i ∈ t.signers, (f i).shown (bodyAt t p o f i) + ((f h).body (hubKeep t p o)).sum
theorem shown_all (l n x st holds) (K : OutputShares) : let f := briefSent (G := G) l n x st (fun _ => False) holds
    f.shown (f.body K).sum = (f.body K).sum := by
  refine Eq.trans ?_ (cut_rows l n (x K))
  simp only [briefSent, if_false, Brief.rows]
theorem true_sums {c : ℕ → OutputShares} {ch : ℕ → Option Shared.Gauss.Chal} (hG : G.Ok) (ht : t.Ok) (hb : ∃ S key K, t = .batch S key K ∧ K.slots = 0)
    (h0 : 0 < t.attempts) (fit : ∀ j ∈ t.holders, ∀ x, Reads x → o j x = curve t.f c (G.point j) x) (pad : ∑ j ∈ t.holders, o j .pad = 0)
    (hl : [0].filter (ch · ≠ none) = [0]) {W Xs Y : Vals} (eW : W = trueSum t p o h fun _ => sentW p.A [0] (p.on [0]))
    (eX : Xs = trueSum t p o h fun _ => sentGv t p.maskedKey ch [0] [0] W) (eY : Y = trueSum t p o h fun i => sentAcc t i ch [0] Xs) :
    (∀ k < 1536, (W k).2 = imaged p.A 0 (c 0) k) ∧ (Xs 0).1 = testShare t p.maskedKey ((ch 0).getD 0) 0 (c 0) ∧
    (∀ j ∈ t.signers, ∀ k, ownAt t j [0] k → (Y k).2 + (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) j k).2 = 0) ∧
    (∑ j ∈ range 120 with Admitted t.row (Xs 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 → ∀ k : Fin (5 * 256),
      (((trueSum t p o h (fun i => sentShut t i ch [0] Xs Y) k).1.val : ℕ) : Fq) =
        (c 0 (.nonce 0) k).2 + scale ((ch 0).getD 0) (fun k => (c 0 .key k).2) k) := by
  have C := complete G t p c o [0] ch h hG ht hb (fun τ hτ => List.mem_singleton.1 hτ ▸ h0) fit pad
  dsimp only at C
  rw [hl] at C
  have e1 : (replied t p o h fun _ K => ((sentW (G := G) p.A [0] (p.on [0])).body K).sum) = W := by
    rw [eW]; exact congrArg (· + _) (sum_congr rfl fun i _ => (shown_all ..).symm)
  rw [e1] at C
  have e2 : (replied t p o h fun _ K => ((sentGv t p.maskedKey ch [0] [0] W).body K).sum) = Xs := by
    rw [eX]; exact congrArg (· + _) (sum_congr rfl fun i _ => (shown_all ..).symm)
  rw [e2] at C
  obtain ⟨h1, h2, h3, h4⟩ := C
  have m := List.mem_singleton_self 0
  refine ⟨fun k hk => by simpa using h1 0 m k hk, h2 0 m, fun j hj k hk => ?_, fun acc k => ?_⟩
  · have z := h3 k hk.1
    have e : ∑ i ∈ t.signers, ((sentAcc t i ch [0] Xs).shown (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) i) k).2 +
        (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) j k).2 = ∑ i ∈ t.signers, (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) i k).2 := by
      rw [← add_sum_erase _ _ hj, ← add_sum_erase _ (fun i => (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) i k).2) hj, add_comm,
        show ((sentAcc t j ch [0] Xs).shown (bodyAt t p o (fun i => sentAcc t i ch [0] Xs) j) k).2 = 0 from (if_pos hk.1).trans (if_pos hk), zero_add]
      refine congrArg _ (sum_congr rfl fun i hi => (if_pos hk.1).trans (if_neg fun hi' => (mem_erase.1 hi).1 ?_))
      exact (List.idxOf_inj ((mem_sort _).2 (mem_erase.1 hi).2)).1 (hi'.2.symm.trans hk.2)
    rw [eY]
    simp only [trueSum, replied, Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum] at z ⊢
    rw [add_right_comm, e]; exact z
  · have ey : (MacField.element Y ([0].idxOf 0)).1 =
        (MacField.element (replied t p o h fun i K => ((sentAcc t i ch [0] Xs).body K).sum) ([0].idxOf 0)).1 := by
      refine congrArg ofCoords (funext fun a => ?_)
      show (Y (4 * 0 + a)).1 = (replied t p o h (fun i K => ((sentAcc t i ch [0] Xs).body K).sum) (4 * 0 + a)).1
      rw [eY]
      simp only [trueSum, replied, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum]
      exact congrArg (· + _) (sum_congr rfl fun i _ => if_pos (show 4 * 0 + a.val < 4 * 1 by omega))
    have one (y K i) : (((sentShut t i ch [0] Xs y).body K).sum (1280 * 0 + k)).1 = (fieldShut t ch [0] y K 0 k).1 :=
      rows_one (l := [0]) (1280, 0) _ rfl k.2
    refine Eq.trans (congrArg (fun x : Fp => ((x.val : ℕ) : Fq)) ?_) (h4 0 m acc k)
    have e : trueSum t p o h (fun i => sentShut t i ch [0] Xs Y) = replied t p o h fun i K => ((sentShut t i ch [0] Xs Y).body K).sum :=
      congrArg (· + _) (sum_congr rfl fun i _ => shown_all ..)
    rw [e]
    refine (congrArg (fun n => (replied t p o h _ n).1) (show (k : ℕ) = 1280 * 0 + k by omega)).trans ?_
    show _ = (replied t p o h _ (1280 * 0 + k)).1
    simp only [replied, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, one, Correct.shut_congr t ch [0] ey]
end

theorem hub_shut (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (ch : ℕ → Option Shared.Gauss.Chal) (y : Vals) (k : ℕ) :
    (fieldShut t ch [0] y (hubKeep t p o) 0 k).1 = ((∑ j ∈ t.holders \ t.signers, depositShare t j p (o j)) (2020 + k)).1 := by
  have z (x) (h : x ≠ .part) : hubKeep t p o x = 0 := by simp only [hubKeep, if_neg h]
  have l : lifted ((ch 0).getD 0) 0 (hubKeep t p o) = 0 := funext fun k => by
    simp only [lifted, ofP, Engine.nth, z (.nonce 0) nofun, z .key nofun, Pi.zero_apply, Prod.snd_zero,
      show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl, Chain.scale_right]
    split_ifs <;> simp
  have gd (x) : macTimes t 0 (hubKeep t p o) x = 0 :=
    (show _ = macTimes t 0 0 x by simp only [macTimes, macOf, z .macKeys nofun, Pi.zero_apply]).trans (lin_guarded ..).map_zero
  rw [fieldShut, l, gd, zero_add, add_zero]
  simp only [skip, depositOf, hubKeep, if_true, show 512 + 2788 * 0 + (1508 + k) = 2020 + k by omega]
theorem helper_term (key : KeyInfo) (p : ReadyBatch) {o : Party duo0 → OutputShares} (pad : ∀ j, o j .pad = 0)
    (gd : ∀ j, ∀ k < 4 + 1284 * 4, (o j .macKeys k).1 = if 5 ≤ k ∧ k ≤ 7 then 0 else 1) {k : ℕ} (hk : k < 1280) :
    ((∑ j ∈ (tD key).holders \ (tD key).signers, depositShare (tD key) j p (o j)) (2020 + k)).1 = 1 := by
  let j₂ : Party duo0 := ⟨2, by decide⟩
  have one : (tD key).holders \ (tD key).signers = {j₂} := by
    ext ⟨j, hj⟩
    have : j < 3 := hj
    simp only [show (tD key).holders = univ from duo0_on0, Task.signers, duo0_on0, mem_sdiff, mem_univ, mem_filter, true_and, mem_singleton,
      Fin.ext_iff, j₂]
    interval_cases j <;> simp [duo0]
  have w : (weightIn (tD key).dealers.toFinset j₂).1 = 1 := by
    have two : (2 : Fp) ≠ 0 := by decide +kernel
    rw [show (tD key).dealers.toFinset = univ from tD_rounders key, weightIn, if_pos (mem_univ _), MoulinMajority.weight, ← prod_filter_ne]
    refine (congrArg Prod.fst (Fin.prod_univ_three (M := Twin) _)).trans ?_
    simp [duo0, j₂, Fin.ext_iff]; norm_num; field_simp
  have unit : (MacField.wide (macOf (tD key) 0 (o j₂))).1 = 1 := by
    have b0 : (basisK 0 : MacField.K) = 1 := by simp [basisK]; exact pow_zero _
    have e : (fun c : Fin 4 => (macOf (tD key) 0 (o j₂) c).1) = Pi.single 0 1 := funext fun c => by
      refine (gd j₂ (4 + 1284 * 0 + c) (by omega)).trans ?_
      fin_cases c <;> simp
    rw [MacField.wide]
    dsimp only
    rw [e, ← b0]
    exact (LinearEquiv.symm_apply_eq _).2 (funext fun c => by simp [MacField.coords, Pi.single_apply, eq_comm])
  have ones : (MacField.element (macOf (tD key) 0 (o j₂)) (k % 320 + 1)).1 = ofCoords fun _ => 1 :=
    congrArg ofCoords (funext fun c => (gd j₂ (4 + 1284 * 0 + (4 * (k % 320 + 1) + c)) (by omega)).trans (if_neg (by omega)))
  rw [one, sum_singleton, depositShare]
  refine (if_pos (show 2020 + k < 512 + 2788 * 4 by omega)).trans ?_
  rw [pad, add_zero, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, w, one_mul,
    depositProducts]
  refine (if_neg (show ¬ 2020 + k < 512 by omega)).trans ?_
  dsimp only
  rw [show (2020 + k - 512) / 2788 = 0 by omega, show (2020 + k - 512) % 2788 = 1508 + k by omega, attemptProducts]
  refine (if_neg (show ¬ 1508 + k < 1508 by omega)).trans ?_
  dsimp only
  rw [Nat.add_sub_cancel_left, macTimes, MacField.byCoef]
  refine (if_pos (show k < 4 * 320 by omega)).trans ?_
  dsimp only
  rw [Prod.fst_mul, unit, mul_one, ones, LinearEquiv.apply_symm_apply]
  exact dif_pos (show k / 320 < 4 by omega)

attribute [local irreducible] pickOffset least Up.Table.pick
theorem chOf_at (g : Oracles) (r : Row) (A : Mat) (mu : Bytes) (p : ReadyBatch) (w : Vals) {P : Pick}
    (h : Up.Table.pick g r A mu (enc' 14 fun k => (w (1536 * 0 + k)).2 + p.on [0] 0 k) = some P) :
    chOf (pickAt g r A mu (tildes p [0] w)) = fun τ => if τ = 0 then some P.c else none := by
  funext τ
  by_cases h0 : τ = 0
  · subst h0
    have hd : tildes p [0] w 0 = some (enc' 14 fun k => (w (1536 * 0 + k)).2 + p.on [0] 0 k) := rfl
    simp only [chOf, pickAt, dif_pos (show 0 < 32 by norm_num), eval_each, hd, Option.elim, eval_steer, h, Option.map_some, if_true]
  · have hd : tildes p [0] w τ = none := by
      simp only [tildes, Option.map_eq_none_iff, List.idxOf?_eq_none_iff, List.mem_singleton]; exact h0
    simp only [chOf, pickAt, if_neg h0]
    split_ifs
    · simp only [eval_each, hd, Option.elim, eval_pure, Option.map_none]
    · rfl

def Whole (b : FastPhase G) (g : Oracles) (z : GameState G) (A : Mat) (a : PrepRun G) (o : Party G → OutputShares) (p : Pick) (σ : Sig) : Prop :=
  let r := rounded b.phase.d.task ((b.phase.told b.phase.τ).getD 0) 0
  (a.transcript.task.slots = 0 ∧ b.phase.pub = both (roundedSum z.1 a.transcript b.phase.τ) + (modq r.1, modq r.2)) ∧
  b.phase.Tested g z A a o p σ True ∧ ∀ n, σ.z = b.formed p n (∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄) →
    ∀ x ∈ [∑ j ∈ b.d.task.signers, b.m₄ j, b.h₄], Refused g (b.phase.key.pk A) b.phase.msg σ.ct (b.formed p n x)
theorem keyed_run {good : ∀ G : Setup, FastPhase G → Oracles → GameState G → Mat → PrepRun G → (Party G → OutputShares) → Pick → Sig → Prop → Prop}
    (hgood : ∀ G b g z A a o p σ, Whole b g z A a o p σ → ¬ good G b g z A a o p σ True) :
    ∃ (G : Setup) (g : Oracles) (z : Play G) (b : FastPhase G) (S K ts m past sid : _), G.Ok ∧ G.corrupt = ∅ ∧ MoulinHelped.Witness.Reached g z ∧
      Threshold.Plays g (z.1, z.2.1) ∧ b.d.task.signers ≠ b.d.task.parties ∧ b.d = ⟨.batch S b.key K, { request := (ts, m), fast := true } :: past⟩ ∧
      b.d.task.Ok ∧ b.d.sid = some sid ∧ z.2.1.Signed b.d ∧ fixed g (fails b.phase b.Completed (good G b g) (z.1, z.2.1)) = .pure true := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := verifies_odd
  obtain ⟨xs, key, w₀, s₀, Kr, ⟨hp₀, u₀⟩, hst, hP0, hhome, hT, hK0, tags, hrec, hline⟩ :=
    key_start duo0_ok mk0D_ok duo0_hon_ne (by rw [mk0D_hon]; decide) (by decide) (by decide) g rng hbits sizeD
  obtain ⟨ys, w, s, ⟨_, past⟩, T, r, N, no, κ, x, pool, V, o, d, a, ⟨hp₁, u₁⟩, rfl, hsuf, hword, hN, hno, htab, hruns, hx, hx30, ha, hpk, hpA, hpd,
    hpim, ho, hpad, hgd, hu0, hm0, hn0, h0, hj, hfields, hshare⟩ := batch_ready g hhome hst hline hP0
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  have hG := duo0_ok
  have ht : (tD key).Ok := duo0_tb_ok key hhome
  have rnd (u : ℕ → Fp) (hu : ∀ k < 2816, u k = 30) : modq (rounded (tD key) u 0).1 = modq ρ₁.1 ∧ modq (rounded (tD key) u 0).2 = modq ρ₁.2 :=
    batch_made.2 key u fun k hk => by rw [hu k hk, flat_x₁ hk]; norm_num
  rw [hA₁] at hT hpA hpim
  have hpk' : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk'] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Shared.Gauss.Live.fineOut, Shared.Gauss.Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Shared.Gauss.Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Party duo0 := ⟨0, by decide⟩
  let D₁ : Transcript duo0 := ⟨tD key, past⟩
  let c (m : ℕ) : OutputShares := withKey (match m with | 0 => V | _ => 0) (cut (2944, 1280) (Kr m))
  have onc (j y) (hy : y ≠ .pad) : o j y = curve 1 (c · y) (duo0.point j) := by
    by_cases e : y = .key
    · subst e; rw [(ho j).1, cut_curveC]; rfl
    · have off (K v) : withKey K v y = K y := by cases y <;> first | rfl | exact absurd rfl e
      rw [(ho j).2 y e hy]; simp [c, off, curve, sum_range_succ]
  have cK : c 0 .key = keyAndGram Class.c32.row s₁ := hK0
  have tot (y) (h1 : y ≠ .pad) (h2 : y ≠ .part) : secretOf (tD key).parties (tD key).f (keeperKeep (tD key) pool o) y = c 0 y :=
    (curve_total hG ht rfl (E := keeperKeep (tD key) pool o) (Lin.name y) (c := (c · y)) fun j _ =>
      by rw [keeperKeep, update_of_ne h2]; exact onc j y h1).symm
  have hall := PathN.append g hp₀ hp₁
  have hsane : w.Sane Task.plan := sane_reached hG ⟨_, hall.1⟩
  let a₀ := runAt (tD key) T δ₁ r N j₀
  have adg : a₀.transcript = D (tD key) T δ₁ r N := runAt_dg ..
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have arid : a₀.transcript.sid = some (rid₀ (tD key) T δ₁ r) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns j₀).1
  have four : 4 ≤ N := by
    have := (Later.kept_long hG (hsane.runs ca a₀ hca) (hruns j₀).2).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript duo0) (h : (D (tD key) T δ₁ r N).past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tD key) T δ₁ r N).reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_of hword _ _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tD key) x 0) = Common.image A₁ ρ₁ := by simp only [Common.image, (rnd x hx30).1, (rnd x hx30).2]
  have img : pool.image 0 = some (Common.image A₁ ρ₁) := by
    rw [hpim]
    simp only [hx, word _ (List.suffix_refl _), Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  let ch : ℕ → Option Shared.Gauss.Chal := fun τ => if τ = 0 then some P.c else none
  have hl : [0].filter (ch · ≠ none) = [0] := List.filter_cons_of_pos (by simp [ch])
  obtain ⟨W, eW⟩ : ∃ W, W = trueSum (tD key) pool o j₀ fun _ => sentW pool.A [0] (pool.on [0]) := ⟨_, rfl⟩
  obtain ⟨Xs, eX⟩ : ∃ Xs, Xs = trueSum (tD key) pool o j₀ fun _ => sentGv (tD key) pool.maskedKey ch [0] [0] W := ⟨_, rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y, Y = trueSum (tD key) pool o j₀ fun i => sentAcc (tD key) i ch [0] Xs := ⟨_, rfl⟩
  obtain ⟨vW, vX, vY, vZ⟩ := true_sums (tD key) pool o j₀ (c := c) hG ht ⟨_, _, _, rfl, rfl⟩ (show 0 < 4 by norm_num)
    (fun j _ y hy => (onc j y (by rcases hy with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact nofun)).trans (by
      show _ = curve 1 c _ y
      simp only [curve, Finset.sum_apply, Pi.smul_apply]))
    (sum_eq_zero fun j _ => hpad j) hl eW eX eY
  have nq : both (fun k => (c 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
    · show (V (.nonce 0) i).2 = _; rw [hn0 i (by omega), flat, if_pos (by omega), nth_fin]; rfl
    · show (V (.nonce 0) (1280 + i)).2 = _; rw [hn0 _ (by omega), flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  have W0 : (enc' 14 fun k : Fin (6 * 256) => (W (1536 * 0 + k)).2 + Common.image A₁ ρ₁ k : Digits) = wt := by
    rw [← hwt, Keyed.image_sum]
    refine congrArg (enc' 14) (funext fun k => congrArg (· + _) ?_)
    rw [mul_zero, zero_add, vW k k.2, hpA]
    simp only [imaged, nth_fin, imageOf, nq]; rfl
  have hch : chOf (pickAt g (tD key).row pool.A (muOf g pool msg₁) (tildes pool [0] W)) = ch := chOf_at g _ _ _ _ _ (by
    simp only [ReadyBatch.on, List.mem_singleton, if_true, img, Option.getD_some, W0, muOf, hpk, hpA]; exact pick)
  have adm : Admitted (tD key).row (Xs 0).1 0 := by
    have e := gv_true (tD key) x₁ s₁ (m := fun _ => 0) (d := pool.maskedKey) (o := c 0) (τ := 0)
      (fun k hk => by
        simp only [hpd, cut_fst, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
      (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP, x₁]; split_ifs <;> first | omega | simp))
      (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
        rw [cK]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Shared.Gauss.Live.fineBall
    rw [vX, show (ch 0).getD 0 = P.c from rfl, ← Pc, e, show (c 0 (.noise 0) 0).1 = _ from h0]
    exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have one : ∑ j ∈ range 120 with Admitted (tD key).row (Xs 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 := by
    rw [sum_congr rfl fun j _ => show (c 0 (.noise 0) (1 + j)).1 = _ from hj j, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, adm⟩) h
  have hside : s.fast = {} := side_pathN hG hall ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl
  obtain ⟨zs, s', ⟨hpw, u₂, -, marks⟩, hother, hpz, -, -, hsent⟩ := keepers_go g pool msg₁ W Xs Y D₁ d a w false (by rw [img]; nofun) hch hl
    ((tD key).signers.sort (· ≤ ·)) s (sort_nodup _ _) (fun j hj => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := ha j
      exact ⟨h1, h2, h3, h4, (mem_sort _).1 hj, by rw [h5]; exact vY j ((mem_sort _).1 hj)⟩)
    (by rw [show s.attemptsSpent = 0 from PathN.met g hall, length_sort, zero_add]; exact (card_le_univ _).trans (by rw [Fintype.card_fin]; decide))
    (by rw [hside]; nofun)
  let f₁ : Party duo0 → Outgoing duo0 OutputShares := fun _ => sentW pool.A [0] (pool.on [0])
  let f₂ : Party duo0 → Outgoing duo0 OutputShares := fun _ => sentGv (tD key) pool.maskedKey ch [0] [0] W
  let f₃ : Party duo0 → Outgoing duo0 OutputShares := fun i => sentAcc (tD key) i ch [0] Xs
  let f₄ : Party duo0 → Outgoing duo0 OutputShares := fun i => sentShut (tD key) i ch [0] Xs Y
  let m (f : Party duo0 → Outgoing duo0 OutputShares) (i) : Vals := (f i).shown (bodyAt (tD key) pool o f i)
  let u (f : Party duo0 → Outgoing duo0 OutputShares) : Vals := ((f j₀).body (hubKeep (tD key) pool o)).sum
  let b : FastPhase duo0 := ⟨no, key, firstDg D₁ msg₁, 0, κ.revealed, (modq ρ₁.1, modq ρ₁.2), { sum := W }, { sum := Xs }, { sum := Y },
    m f₁, m f₂, m f₃, m f₄, u f₁, u f₂, u f₃, u f₄⟩
  have vimg : b.phase.image A₁ 0 = Common.image A₁ ρ₁ := funext fun k => by
    simp only [Phase.image, word b.phase.d (hsuf.trans (List.suffix_cons _ _)), show b.phase.told 0 = some x from hx, Option.getD_some,
      show b.phase.d.task = tD key from rfl, rho]
    exact zero_add _
  have dig : b.phase.digits A₁ 0 = some wt := by
    show some (enc' 14 fun k => (W (1536 * 0 + k)).2 + b.phase.image A₁ 0 k) = _
    rw [vimg, W0]
  have gA : g (Ora.a b.phase.key.rho) = A₁ := hA₁ _
  have pk : Correct.picksAt g b.phase 0 = some P := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), gA, dig, Option.bind_some]
    exact pick
  have tk : b.phase.taken (Correct.picksAt g b.phase) = [0] := by
    have l : b.phase.attempts.filter (Correct.picksAt g b.phase · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true rfl)
  have later := Path.append g hp₁.1 hpw
  have H : b.Completed (w, s') A₁ (Correct.picksAt g b.phase) a₀ (keeperKeep (tD key) pool o) := by
    refine ⟨⟨⟨by rw [adg]; rfl, _, _, rfl⟩, ⟨j₀, reports_path later _ (hrec j₀ (honD key j₀)).2⟩,
      ⟨(hruns j₀).1, by rw [arid]; rfl, by rw [arid]; exact hno, κ, (hruns j₀).2, rfl⟩, vimg⟩, disjoint_empty_right _,
      fun j hj => ?_, fun j hj => ?_, ⟨eW, eX, eY⟩, ?_⟩
    · obtain ⟨n, e, he, hes, hed, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ := hsent j ((mem_sort _).2 hj)
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] :=
        match e.log, (by simpa [flightsAt] using congrArg List.length hfl : e.log.length = 4) with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      rw [(ha j).2.2.2.2] at hown hsh
      have pad {d y f} (hd : d ∈ [firstDg D₁ msg₁, ⟨D₁.task, { sum := W } :: (firstDg D₁ msg₁).past⟩,
          ⟨D₁.task, { sum := Xs } :: { sum := W } :: (firstDg D₁ msg₁).past⟩, e.transcript]) (ht : d.task = tD key) (hy : y ∈ e.log) (hf : y.1 = f j) :
          Correct.Padded s' j (keeperKeep (tD key) pool o j) d y (m f j) := by
        obtain ⟨v, hv⟩ : ∃ v, s'.fast.pads.lookup d = some v := by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hds d hd)
          exact Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨x, hx, by simp⟩)
        refine ⟨v, hv, by rw [hsh y hy, hf]; rfl, ?_⟩
        rw [show v = 0 from hpz _ (Up.lookup_mem hv), Pi.zero_apply, add_zero, ht, hf]; rfl
      rw [lg] at hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsAt] at hfl
      have hub : b.coordinator (keeperKeep (tD key) pool o) = hubKeep (tD key) pool o := funext fun y => by
        simp only [FastPhase.coordinator, hubKeep, keeperKeep, update_self]; rfl
      refine ⟨n, e, kw, he, hkw, hes, hown, hed, y₁, y₂, y₃, y₄, lg, pad (f := f₁) List.mem_cons_self rfl (by simp [lg]) hfl.2.2.2,
        pad (f := f₂) (List.mem_cons_of_mem _ List.mem_cons_self) rfl (by simp [lg]) hfl.2.2.1,
        pad (f := f₃) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (by simp [lg]) hfl.2.1,
        pad (f := f₄) (by simp) (by rw [hed]) (by simp [lg]) hfl.1, ?_⟩
      simp only [List.map_cons, List.map_nil, hub, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]; rfl
    · obtain ⟨h1, h2, -, h4, h5⟩ := ha j
      have hr := hother (d j) (List.getElem?_eq_some_iff.1 h1).1 fun i hi e => by
        have h := (ha i).1
        rw [← e, h1] at h
        exact (mem_sdiff.1 hj).2 ((show j = i by rw [← h2, Option.some.inj h, (ha i).2.1]) ▸ (mem_sort _).1 hi)
      exact ⟨a j, List.mem_of_getElem? (hr.trans h1), h2, h5, pool, h4⟩
    · show ∑ j ∈ range 120 with Admitted (tD key).row (Xs ((b.phase.taken _).idxOf 0)).1 j,
        (secretOf (tD key).parties (tD key).f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, tot (.noise 0) nofun nofun]; exact one
  have y1 : (b.phase.y (keeperKeep (tD key) pool o)).1 = modq μ₁.1 + modq ρ₁.1 := by
    show (both fun k => (secretOf (tD key).parties (tD key).f _ (.nonce 0) k).2).1 + _ = _
    rw [tot (.nonce 0) nofun nofun, nq]; rfl
  have sum1 : modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 := funext fun _ => Int.cast_add _ _
  have vz : b.phase.z (Correct.picksAt g b.phase) P = modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (c 0 .key k).2) = modq s₁.1 := funext fun k => by
      have := k.2
      rw [cK]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    show (((trueSum (tD key) pool o j₀ f₄ (1280 * 0 + k)).1.val : ℕ) : Fq) + Correct.offset P.k k + modq ρ₁.1 k = _
    rw [mul_zero, zero_add, vZ one k, e, show (c 0 (.nonce 0) k).2 = modq μ₁.1 k from congrFun (congrArg (·.1) nq) k]
    show _ + scale P.c _ k + _ + _ = _
    simp only [Pi.add_apply]; ring
  have sums : ∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄ = trueSum (tD key) pool o j₀ f₄ := rfl
  have h4 (k : Fin (5 * 256)) : (b.h₄ (1280 * 0 + k)).1 = 1 :=
    (rows_one (l := [0]) (1280, 0) _ rfl k.2).trans ((hub_shut ..).trans
      (helper_term key pool hpad (fun j k c => by rw [(ho j).2 .macKeys nofun nofun]; exact hgd k c) k.2))
  have e (k : Fin (5 * 256)) : (((trueSum (tD key) pool o j₀ f₄ (1280 * 0 + k)).1.val : ℕ) : Fq) = modq μ₁.1 k + scale P.c (modq s₁.1) k := by
    have := congrFun vz k
    rw [Phase.z, tk, sum1] at this
    change (((trueSum (tD key) pool o j₀ f₄ (1280 * 0 + k)).1.val : ℕ) : Fq) + Correct.offset P.k k + modq ρ₁.1 k = _ at this
    simp only [Pi.add_apply] at this
    linear_combination this
  have at512 : modq μ₁.1 ⟨512, by norm_num⟩ + scale P.c (modq s₁.1) ⟨512, by norm_num⟩ = 3 := by
    rw [← Pc, ← Common.modq_scale, modq, modq, scale_key, if_neg (by decide)]; simp [μ₁]
  have alone (n) (hn : modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1) = b.formed P n (∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄)) :
      ∀ x ∈ [∑ j ∈ b.d.task.signers, b.m₄ j, b.h₄], Correct.Refused g (key.pk A₁) msg₁ P.ct (b.formed P n x) := by
    obtain rfl : n = 0 := by
      by_contra ne
      have := congrFun hn ⟨512, by norm_num⟩
      have z : (trueSum (tD key) pool o j₀ f₄ (1280 * n + 512)).1 = 0 := by
        simp only [trueSum, f₄, sentShut, briefSent, cut, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, List.length_singleton,
          if_neg (show ¬ 1280 * n + 512 < 1280 * 1 by omega), sum_const_zero, add_zero]
      change _ = (((trueSum (tD key) pool o j₀ f₄ (1280 * n + 512)).1.val : ℕ) : Fq) + Correct.offset P.k ⟨512, _⟩ + modq ρ₁.1 ⟨512, _⟩ at this
      rw [z, sum1] at this
      simp only [Pi.add_apply, ZMod.val_zero, Nat.cast_zero] at this
      exact absurd (show (3 : Fq) = 0 by linear_combination this - at512) (by decide +kernel)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · let S (k : Fin (5 * 256)) : Fp := (trueSum (tD key) pool o j₀ f₄ (1280 * 0 + k)).1
      have := less (fun k => if S k = 0 then 0 else 1) (fun i => by split_ifs <;> norm_num) ⟨⟨512, by norm_num⟩, by
        rw [if_neg fun c => absurd ((e _).trans at512) (by rw [show (trueSum _ _ _ _ _ _).1 = 0 from c]; decide +kernel)]; exact odd_one⟩
      refine (congrArg (Correct.Refused g (key.pk A₁) msg₁ P.ct) (funext fun k => ?_)).mpr this
      have m : ((∑ j ∈ b.d.task.signers, b.m₄ j) (1280 * 0 + k)).1 = S k - 1 := eq_sub_of_add_eq (by rw [← h4 k]; rfl)
      simp only [FastPhase.formed, Pi.add_apply, Pi.sub_apply, m, val_pred, sum1, show b.pub.1 = modq ρ₁.1 from rfl]
      rw [show ((S k).val : Fq) = _ from e k]; simp only [modq]; ring
    · have := less (μ₁.1 + scale Shared.Gauss.Live.fineBall s₁.1 - 1) (fun i => by
        have := abs_le.1 (scale_le i)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, μ₁, abs_le]; split_ifs <;> omega) ⟨⟨1024, by norm_num⟩, by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, scale_key, μ₁]; decide⟩
      refine (congrArg (Correct.Refused g (key.pk A₁) msg₁ P.ct) (funext fun k => ?_)).mpr this
      rw [Keyed.modq_sub, Keyed.modq_add (μ₁.1), Common.modq_scale, Pc]
      simp only [FastPhase.formed, Pi.add_apply, Pi.sub_apply, h4, ZMod.val_one, sum1, show b.pub.1 = modq ρ₁.1 from rfl, modq, Pi.one_apply]
      push_cast; ring
  have at' : a₀.transcript.task = tD key := by rw [adg]; rfl
  have mate (i) := mate_runAt hsane hN (hruns i).1 at' (by rw [adg])
  have f0 : roundedSum w a₀.transcript 0 = 0 := funext fun k => by
    refine Eq.trans (sum_congr (by rw [at']) fun i _ => ?_) (hfields (2816 * roundingPair a₀.transcript 0 + k))
    have long := log_long hsane hN (hruns i).1
    rw [mate, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
      told_runAt rfl rfl hsane hN (hruns i).1 htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
  obtain ⟨sid, hsid⟩ : ∃ sid, b.d.sid = some sid := by
    unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (l := b.d.past) (List.cons_ne_nil _ _)]; exact ⟨_, rfl⟩
  refine ⟨duo0, g, (w, (s', false)), b, _, _, [0], msg₁, past, sid, hG, rfl, ⟨_, Path.append g hall.1 hpw⟩,
    Walks.plays_path g hpw u₂ (Walks.plays_path g hall.1 (fun x m => (List.mem_append.1 m).elim (u₀ x) (u₁ x)) .init), fun e => ?_, rfl, ht, hsid,
    fun j hj => .inr (marks j ((mem_sort _).2 (mem_sdiff.1 hj).1)), ?_⟩
  · have := (mem_filter.1 ((show (tD key).signers = (tD key).parties from e).ge (on0 ⟨2, by decide⟩))).2
    revert this; decide
  rw [Correct.fails_eq, show b.phase.τ = 0 from rfl, pk, gA, dig]
  dsimp only
  rw [vz, Up.fixed_bind, show fixed g (KeyOnly.accepts hash 55 (b.phase.key.pk A₁) b.phase.msg (Correct.assemble (b.phase.key.pk A₁) wt P _)) = _
    from acc, PMF.pure_bind, Up.fixed_pure]
  refine congrArg PMF.pure (decide_eq_true ⟨by rw [tk]; simp, a₀, _, H, hgood _ _ _ _ _ _ _ _ _ ⟨⟨by rw [at']; rfl, ?_⟩, ⟨trivial, by rw [show b.phase.key = key from rfl, hpk', ← Pc]; exact t1,
    Pc ▸ Shared.Gauss.Live.fine_weight, disjoint_empty_right _, ?_, others, s₁, ⟨rng, pass, hT, Kr, hK0, tags, fun j _ => ?_⟩, s2,
    by rw [y1, ← sum1]; rfl, fun l ne hl => ?_⟩, alone⟩⟩)
  · show _ = both (roundedSum w a₀.transcript 0) + (modq (rounded (tD key) ((b.phase.told 0).getD 0) 0).1, modq (rounded (tD key) ((b.phase.told 0).getD 0) 0).2)
    rw [f0, show b.phase.told 0 = some x from hx, Option.getD_some, (rnd x hx30).1, (rnd x hx30).2]
    exact (zero_add _).symm
  · have m0 (k) (hk : k < 2816) : Correct.mask w a₀.transcript 0 k = 0 := sum_eq_zero fun i _ => by
      have ho : w.own (runAt (tD key) T δ₁ r N i) = own' (tD key) T δ₁ i := by
        rw [← own_ge_two (tD key) T δ₁ r rfl (n := N) (by omega) i, hn]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      have lt : roundingPair a₀.transcript 0 < 2 * 4 := by
        rw [roundingPair, at']; exact live_lt (tD key) _ (show 0 < 4 by norm_num) 0 rfl
      rw [mate, Option.elim_some, ho, at', hshare _ _ (by omega)]
    obtain ⟨e1, e2⟩ := rnd (fun k => b.phase.x (keeperKeep (tD key) pool o) k - Correct.mask w a₀.transcript 0 k) fun k hk => by
      rw [m0 k hk, sub_zero]
      show (secretOf (tD key).parties (tD key).f _ (.nonce 0) k).1 = _
      rw [tot (.nonce 0) nofun nofun]; exact congrArg (·.1) (hn0 k hk)
    show _ = both (roundedSum w a₀.transcript 0) + _
    rw [f0, at', show b.phase.τ = 0 from rfl, e1, e2]
    exact (zero_add _).symm
  · exact recs_path' later _ (hrec j (honD key j)).1
  · rw [y1, show b.phase.pub.1 = modq ρ₁.1 from rfl, add_sub_cancel_right, ← Pc] at hl
    obtain ⟨v, sv, bv, dv⟩ := sum_odd P.k ne hl
    exact sv ▸ less v bv dv
theorem _root_.MoulinHelped.Correct.nonzeroKeyFast : NonzeroKeyFast :=
  let ⟨G, g, z, b, _, _, _, _, _, _, hG, _, h, _, ne, _, _, _, _, u⟩ := keyed_run (good := fun _ b g z A a o p σ ok => ¬ (b.phase.Tested g z A a o p σ ok ∧
    ∀ n, σ.z = b.formed p n (∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄) → ∀ x ∈ [∑ j ∈ b.d.task.signers, b.m₄ j, b.h₄],
      Refused g (b.phase.key.pk A) b.phase.msg σ.ct (b.formed p n x))) fun _ _ _ _ _ _ _ _ _ w => not_not.2 w.2
  ⟨G, g, z, b, hG, h, ne, u⟩
end MoulinHelped.Fast.Witness
