import MoulinHelped.Witness.NonzeroKeyBeside.Batch
import MoulinHelped.Witness.NonzeroKeyBeside.Phase
import MoulinHelped.Witness.NonzeroKeyFast.All
import MoulinHelped.Witness.Spec.NonzeroKeyBeside
/-! # Four rounds beside a corrupt signer end in a valid signature under a key other than 0 -/
open Common Common.Hop Moulin MoulinMajority MoulinHelped.Correct MoulinHelped.MacField MoulinHelped.Witness.Keyed
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem deposit_keeper (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (i : Party G) :
    depositShare t i p (keeperKeep t p o i) = depositShare t i p (o i) := by
  have d : depositProducts t p (keeperKeep t p o i) = depositProducts t p (o i) := by
    simp [keeperKeep, depositProducts, attemptProducts, macTimes, macOf, authenticated, imaged]
  rw [depositShare, d, keeperKeep, update_of_ne (show Output.pad ≠ .part from nofun), depositShare]
/-- Two messages under opposite vectors sum to the messages without them. -/
theorem under_pair (l n y st holds) (K K' : OutputShares) (x : Vals) : let f := briefSent (G := G) l n y st (fun _ => False) holds
    under f K (-x) + under f K' x = f.shown (f.body K).sum + f.shown (f.body K').sum := by
  funext k
  simp only [under, briefSent, cut, if_false, Pi.add_apply, Pi.neg_apply]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> split_ifs <;> ring

attribute [local irreducible] pickOffset least Up.Table.pick
set_option maxHeartbeats 400000 in
theorem _root_.MoulinHelped.SumsOpen.signsNonzeroKey : SumsOpen.SignsNonzeroKey := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  let msg : Bytes := List.replicate 65 0
  obtain ⟨g, hA₁, t1, hver⟩ := verifies_at msg (List.length_replicate ..)
  obtain ⟨xs, key, w₀, s₀, Kr, ⟨hp₀, -⟩, hst, hP0, hhome, hT, hK0, tags, hrec, hline⟩ :=
    key_start duoC_ok mkC_ok duoC_hon_ne (by rw [show hon (Task.keygen 0 : Task duoC) = _ from mkC_hon]; decide) (by decide) (by decide) g rng hbits sizeD
  obtain ⟨ys, w, s, ⟨_, past⟩, T, r, N, no, κ, x, pool, c, o, d, a, hp₁, rfl, hsuf, hword, hN, hno, htab, hTC, hruns, hx, hx30, ha, hpk, hpA, hpd,
    hpim, onc, cK, hpad, hu0, hm0, hn0, h0, hj, hround⟩ := batch_beside g hhome hst hline hP0
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  have hG := duoC_ok
  have ht : (tC key).Ok := duoC_tb_ok key hhome
  have rnd (u : ℕ → Fp) (hu : ∀ k < 2816, u k = (flat x₁ k : ℤ) - mask₂ k) :
      modq (rounded (tC key) u 0).1 = modq ρ₂.1 ∧ modq (rounded (tC key) u 0).2 = modq ρ₂.2 := rounds₂ key u hu
  rw [hA₁] at hT hpA hpim
  have hpk' : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk'] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Shared.Gauss.Live.fineOut, Shared.Gauss.Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Shared.Gauss.Live.fineBall = P.c := congrArg (·.c) hP
  let i₀ : Party duoC := ⟨0, by decide⟩
  let j₀ : Party duoC := ⟨1, by decide⟩
  let j₂ : Party duoC := ⟨2, by decide⟩
  have ci₀ : i₀ ∈ duoC.corrupt := bad_iff.2 rfl
  have h₀ : j₀ ∉ duoC.corrupt := by rw [bad_iff]; decide
  have h₂ : j₂ ∉ duoC.corrupt := by rw [bad_iff]; decide
  have only {i} (hi : i ∈ duoC.corrupt) : i = i₀ := Fin.ext (bad_iff.1 hi)
  have kp : (tC key).signers = {i₀, j₀} := by simp only [Task.signers, duoC_on0]; decide
  have pair {M : Type} [AddCommMonoid M] (f : Party duoC → M) : ∑ j ∈ (tC key).signers, f j = f i₀ + f j₀ := by
    rw [kp, sum_pair (by decide)]
  let D₁ : Transcript duoC := ⟨tC key, past⟩
  replace cK : c 0 .key = keyAndGram Class.c32.row s₁ := cK.trans hK0
  let E := keeperKeep (tC key) pool o
  have Eo (j y) (h : y ≠ .part) : E j y = o j y := by simp only [E, keeperKeep, update_of_ne h]
  have tot (y) (h1 : y ≠ .pad) (h2 : y ≠ .part) : secretOf (tC key).parties (tC key).f E y = c 0 y :=
    (curve_total hG ht rfl (E := E) (Lin.name y) (c := (c · y)) fun j _ => (Eo j y h2).trans (onc j y h1)).symm
  have hall := PathN.append g hp₀ hp₁
  have hsane : w.Sane Task.plan := sane_reached hG ⟨_, hall.1⟩
  let a₀ := runAt (tC key) T (fun _ => 0) r N j₀
  have adg : a₀.transcript = D (tC key) T (fun _ => 0) r N := runAt_dg ..
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have arid : a₀.transcript.sid = some (rid₀ (tC key) T (fun _ => 0) r) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns j₀ h₀).1
  have four : 4 ≤ N := by
    have := (Later.kept_long hG (hsane.runs ca a₀ hca) (hruns j₀ h₀).2).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript duoC) (h : (D (tC key) T (fun _ => 0) r N).past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tC key) T (fun _ => 0) r N).reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_of hword _ _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tC key) x 0) = Common.image A₁ ρ₂ := by simp only [Common.image, (rnd x hx30).1, (rnd x hx30).2]
  have img : pool.image 0 = some (Common.image A₁ ρ₂) := by
    rw [hpim]
    simp only [hx, word _ (List.suffix_refl _), Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  let ch : ℕ → Option Shared.Gauss.Chal := fun τ => if τ = 0 then some P.c else none
  have hl : [0].filter (ch · ≠ none) = [0] := List.filter_cons_of_pos (by simp [ch])
  obtain ⟨W, eW⟩ : ∃ W, W = trueSum (tC key) pool o j₀ fun _ => sentW pool.A [0] (pool.on [0]) := ⟨_, rfl⟩
  obtain ⟨Xs, eX⟩ : ∃ Xs, Xs = trueSum (tC key) pool o j₀ fun _ => sentGv (tC key) pool.maskedKey ch [0] [0] W := ⟨_, rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y, Y = trueSum (tC key) pool o j₀ fun i => sentAcc (tC key) i ch [0] Xs := ⟨_, rfl⟩
  obtain ⟨vW, vX, vY, vZ⟩ := true_sums (tC key) pool o j₀ (c := c) hG ht ⟨_, _, _, rfl, rfl⟩ (show 0 < 4 by norm_num)
    (fun j _ y hy => (onc j y (by rcases hy with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact nofun)).trans (by
      show _ = curve 1 c _ y
      simp only [curve, Finset.sum_apply, Pi.smul_apply]))
    (by
      rw [show (tC key).holders = univ from duoC_on0]
      refine (Fin.sum_univ_three (M := Vals) _).trans (funext fun k => ?_)
      show o i₀ .pad k + o j₀ .pad k + o j₂ .pad k = 0
      simp only [hpad, i₀, j₀, j₂]
      split_ifs <;> simp_all) hl eW eX eY
  have nq : both (fun k => (c 0 (.nonce 0) k).2) = (modq μ₁.1, modq μ₁.2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
    · show (c 0 (.nonce 0) i).2 = _; rw [(hn0 i (by omega)).1, flat, if_pos (by omega), nth_fin]; rfl
    · show (c 0 (.nonce 0) (1280 + i)).2 = _; rw [(hn0 _ (by omega)).1, flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  have W0 : (enc' 14 fun k : Fin (6 * 256) => (W (1536 * 0 + k)).2 + Common.image A₁ ρ₂ k : Digits) = wt := by
    rw [← hwt, Keyed.image_sum]
    refine congrArg (enc' 14) (funext fun k => congrArg (· + _) ?_)
    rw [mul_zero, zero_add, vW k k.2, hpA]
    simp only [imaged, nth_fin, imageOf, nq]; rfl
  have hch : chOf (pickAt g (tC key).row pool.A (muOf g pool msg) (tildes pool [0] W)) = ch := chOf_at g _ _ _ _ _ (by
    simp only [ReadyBatch.on, List.mem_singleton, if_true, img, Option.getD_some, W0, muOf, hpk, hpA]; exact pick)
  have adm : Admitted (tC key).row (Xs 0).1 0 := by
    have e := gv_true (tC key) x₁ s₁ (m := fun _ => 0) (d := pool.maskedKey) (o := c 0) (τ := 0)
      (fun k hk => by
        simp only [hpd, cut_fst, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, cK, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
      (fun k hk => (congrArg (·.1) (hn0 k hk).1).trans (by simp only [flat, nth_eq, modP, x₁]; split_ifs <;> first | omega | simp))
      (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
        rw [cK]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Shared.Gauss.Live.fineBall
    rw [vX, show (ch 0).getD 0 = P.c from rfl, ← Pc, e, show (c 0 (.noise 0) 0).1 = _ from h0]
    exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have one : ∑ j ∈ range 120 with Admitted (tC key).row (Xs 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 := by
    rw [sum_congr rfl fun j _ => show (c 0 (.noise 0) (1 + j)).1 = _ from hj j, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, adm⟩) h
  have hside : s.fast = {} := side_pathN hG hall ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl
  let named (j : Party duoC) : Vals := if j = j₀ then 1 else -1
  let K (j) := additiveShares (tC key) j (E j)
  let f₁ : Outgoing duoC OutputShares := sentW pool.A [0] (pool.on [0])
  let f₂ : Outgoing duoC OutputShares := sentGv (tC key) pool.maskedKey ch [0] [0] W
  let f₃ : Outgoing duoC OutputShares := sentAcc (tC key) j₀ ch [0] Xs
  let u (f : Outgoing duoC OutputShares) : Vals := (f.body (hubKeep (tC key) pool o)).sum
  let m₃ (j) : Vals := if j = j₀ then under f₃ (K j) 1 else (f₃.body (K j)).sum + -1
  obtain ⟨Y', eY'⟩ : ∃ Y', Y' = ∑ j ∈ (tC key).signers, m₃ j + u f₃ := ⟨_, rfl⟩
  let f₄ : Outgoing duoC OutputShares := sentShut (tC key) j₀ ch [0] Xs Y'
  have ne₀ : i₀ ≠ j₀ := by decide
  have sumY (k) : Y' k = (f₃.body (K i₀)).sum k + -1 + f₃.shown ((f₃.body (K j₀)).sum + 1) k + u f₃ k := by
    rw [eY', pair]; simp only [m₃, if_neg ne₀, if_true]; rfl
  have sumY₀ (k) : Y k = (sentAcc (tC key) i₀ ch [0] Xs).shown (f₃.body (K i₀)).sum k + f₃.shown (f₃.body (K j₀)).sum k + u f₃ k := by
    rw [eY, trueSum, pair]; rfl
  obtain ⟨hc₀, hs₀, hd₀, hk₀, ho₀⟩ := ha j₀ h₀
  obtain ⟨zs, s', hpw, hother, e, he, hes, hed, hfl, hown, ⟨kw, hkw⟩, q₁, q₂, q₃, q₄, formed, tr⟩ := signer_notes g pool msg (ch := ch) W Xs Y' 1 w false s (d j₀) (a j₀)
    hc₀ hk₀ (by rw [img]; nofun) (by rw [show s.attemptsSpent = 0 from PathN.met g hall]; decide) (by rw [hd₀, hs₀, kp]; simp) (by rw [hd₀]; exact hch) hl
    (by
      rw [hd₀, hs₀, ho₀]
      intro k hk
      have z := vY j₀ (by rw [kp]; simp) k hk
      have other : ¬ ownAt (tC key) i₀ [0] k := fun h => ne₀ ((List.idxOf_inj ((mem_sort _).2 (by rw [kp]; simp))).1 (h.2.symm.trans hk.2))
      have s₁ (v : Vals) : (f₃.shown v k).2 = 0 := (if_pos hk.1).trans (if_pos hk)
      have s₂ (v : Vals) : ((sentAcc (tC key) i₀ ch [0] Xs).shown v k).2 = (v k).2 := (if_pos hk.1).trans (if_neg other)
      rw [sumY₀, Prod.snd_add, Prod.snd_add, s₁, s₂] at z
      rw [sumY, Prod.snd_add, Prod.snd_add, s₁]
      change _ + ((f₃.body (K j₀)).sum k).2 = 0 at z
      change _ + ((f₃.body (K j₀)).sum k + 1).2 = 0
      simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_one]
      linear_combination z)
    (by rw [hside]; nofun)
  rw [hd₀, hs₀, ho₀] at tr formed
  rw [hd₀, hs₀] at hfl
  rw [hd₀] at hed
  let m (f : Outgoing duoC OutputShares) (j) : Vals := under f (K j) (named j)
  let b : SumsOpen.Phase duoC := ⟨⟨no, key, firstDg D₁ msg, 0, κ.revealed, (modq ρ₂.1, modq ρ₂.2), { sum := W }, { sum := Xs }, { sum := Y' },
    m f₁, m f₂, m₃, m f₄, u f₁, u f₂, u f₃, u f₄⟩, named, named, named, named⟩
  have whole (l n y st holds) : let f := briefSent (G := duoC) l n y st (fun _ => False) holds
      ∑ j ∈ (tC key).signers, m f j + u f = trueSum (tC key) pool o j₀ fun _ => f := by
    intro f
    rw [trueSum, pair, pair]
    simp only [m, named, if_neg ne₀, if_true]
    exact congrArg (· + _) (under_pair ..)
  have vimg : b.phase.image A₁ 0 = Common.image A₁ ρ₂ := funext fun k => by
    simp only [Phase.image, word b.phase.d (hsuf.trans (List.suffix_cons _ _)), show b.phase.told 0 = some x from hx, Option.getD_some,
      show b.phase.d.task = tC key from rfl, rho]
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
  obtain ⟨nl, tr₀⟩ := path_trace hall.1 rfl []
  have at' : a₀.transcript.task = tC key := by rw [adg]; rfl
  have mate (i) (hi : i ∉ duoC.corrupt) := mate_runAt hsane hN (hruns i hi).1 at' (by rw [adg])
  have none₀ : w.peerRun a₀.transcript i₀ = none := by
    cases h : w.peerRun a₀.transcript i₀ with
    | none => rfl
    | some y =>
      obtain ⟨hy, e, -⟩ := mate_spec h
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hy
      exact absurd (e ▸ ci₀) (mem_sdiff.1 (hsane.runs c y hc).task.2).2
  have ho (i) : w.own (runAt (tC key) T (fun _ => 0) r N i) = own' (tC key) T (fun _ => 0) i := by
    rw [← own_ge_twoC (tC key) T (fun _ => 0) r hTC (n := N) (by omega) i rfl, hn]
    simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
  have stay : a j₂ ∈ s'.runs := by
    obtain ⟨h1, h2, -⟩ := ha j₂ h₂
    exact List.mem_of_getElem? ((hother (d j₂) (fun e => by
      rw [e, hc₀] at h1; exact absurd (hs₀.symm.trans (Option.some.inj h1 ▸ h2)) (by decide)) (List.getElem?_eq_some_iff.1 h1).1).trans h1)
  have H : b.Completed ([⟨e, 1, m f₄ j₀, q₄⟩, ⟨SumsOpen.back e 1, 1, m₃ j₀, q₃⟩, ⟨SumsOpen.back e 2, 1, m f₂ j₀, q₂⟩, ⟨SumsOpen.back e 3, 1, m f₁ j₀, q₁⟩] ++ (nl ++ []))
      (w, s') A₁ (Correct.picksAt g b.phase) a₀ E := by
    refine ⟨⟨⟨by rw [adg]; rfl, _, _, rfl⟩, ⟨j₀, reports_path later _ (hrec j₀ (honC key h₀)).2⟩,
      ⟨(hruns j₀ h₀).1, by rw [arid]; rfl, by rw [arid]; exact hno, κ, (hruns j₀ h₀).2, rfl⟩, vimg⟩, fun j hj => ?_, fun j hj => ?_,
      ⟨fun j hj y hy => ?_, ⟨a j₂, stay, congrArg (·.1) (ha j₂ h₂).2.2.2.2, pool, (ha j₂ h₂).2.2.2.1, fun j _ => ?_⟩, ?_⟩, fun y hy => ?_,
      ⟨eW.trans (whole ..).symm, eX.trans (whole ..).symm, eY'⟩, ?_⟩
    · obtain rfl : j = j₀ := by
        have h := mem_sdiff.1 hj
        have h1 : j ∈ (tC key).signers := h.1
        rw [kp, mem_insert, mem_singleton] at h1
        exact h1.resolve_left fun e => h.2 (e ▸ ci₀)
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] :=
        match e.log, (by simpa [flightsAt] using congrArg List.length hfl : e.log.length = 4) with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      rw [lg] at hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsAt] at hfl
      have hub : b.coordinator E = hubKeep (tC key) pool o := funext fun y => by
        simp only [FastPhase.coordinator, hubKeep, E, keeperKeep, update_self]; rfl
      refine ⟨_, e, kw, he, hkw, hes.trans hs₀, hown.trans ho₀, hed, y₁, y₂, y₃, y₄, q₁, q₂, q₃, q₄, lg, List.sublist_append_left .., ?_, fun i hi => ?_⟩
      · simp only [List.map_cons, List.map_nil, hub, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]; rfl
      · obtain rfl := only (mem_inter.1 hi).2
        dsimp only
        rw [hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]
        exact ⟨rfl, rfl, rfl, fun k => ⟨rfl, fun _ => rfl⟩⟩
    · obtain rfl : j = j₂ := by
        have h := mem_sdiff.1 hj
        have h1 : j ∉ (tC key).signers := (mem_sdiff.1 h.1).2
        have lt : j.val < 3 := j.2
        rw [kp, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff] at h1
        exact Fin.ext (by simp only [i₀, j₀, j₂] at h1 ⊢; omega)
      exact ⟨a j₂, stay, (ha j₂ h₂).2.1, (ha j₂ h₂).2.2.2.2, pool, (ha j₂ h₂).2.2.2.1⟩
    · have y1 : y ≠ .pad ∧ y ≠ .part := by rcases hy with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact ⟨nofun, nofun⟩
      have sub := coreOf_subset (tC key).parties (tC key).f
      have := MoulinMajority.through_curve (x := duoC.point) (s := coreOf (tC key).parties (tC key).f)
        ((old_injOn hG ht).mono fun j hj => (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2) (f := 1)
        (coreOf_card (honest_more hG ht rfl)).ge (c · y) (duoC.point j)
      rw [Eo j y y1.2, onc j y y1.1, ← this]
      show _ = MoulinMajority.through duoC.point (coreOf (tC key).parties (tC key).f) E (duoC.point j) y
      simp only [MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, Eo _ y y1.2, onc _ y y1.1]
    · exact (update_self ..).trans (deposit_keeper ..).symm
    · rw [sum_eq_zero fun j hj => by
        rw [only (mem_inter.1 hj).2, Eo _ .pad nofun, hpad]; funext k; simp [i₀], eq_comm, neg_eq_zero]
      refine sum_eq_zero fun j hj => ?_
      have cj := (mem_sdiff.1 hj).2
      rw [mate j cj, Option.elim_some, ho, padOver, if_pos (mem_insert_self ..)]
      refine sum_eq_zero fun i hi => ?_
      have ci : i ∈ duoC.corrupt := (mem_inter.1 ((mem_insert.1 (mem_erase.1 hi).2).resolve_left (mem_erase.1 hi).1)).2
      simp only [own', ownOf, (hTC j i ci).1, (hTC j i ci).2, Pi.zero_apply, Witness.nth_zero', neg_zero, ite_self]
    · obtain rfl : y = named := by simpa [b] using hy
      exact (pair named).trans (by simp [named, ne₀])
    · show ∑ j ∈ range 120 with Admitted (tC key).row (Xs ((b.phase.taken _).idxOf 0)).1 j,
        (secretOf (tC key).parties (tC key).f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, tot (.noise 0) nofun nofun]; exact one
  have y1 : (b.phase.y E).1 = modq μ₁.1 + modq ρ₂.1 := by
    show (both fun k => (secretOf (tC key).parties (tC key).f _ (.nonce 0) k).2).1 + _ = _
    rw [tot (.nonce 0) nofun nofun, nq]; rfl
  have sum1 : modq (μ₁ + ρ₂).1 = modq μ₁.1 + modq ρ₂.1 := funext fun _ => Int.cast_add _ _
  have ey : (MacField.element Y' ([0].idxOf 0)).1 = (MacField.element Y ([0].idxOf 0)).1 := by
    refine congrArg ofCoords (funext fun a => ?_)
    have lt : 4 * 0 + a.val < 4 * 1 := by omega
    have s₁ (i) (v : Vals) : ((sentAcc (tC key) i ch [0] Xs).shown v (4 * 0 + a)).1 = (v (4 * 0 + a)).1 := if_pos lt
    show (Y' (4 * 0 + a)).1 = (Y (4 * 0 + a)).1
    rw [sumY, sumY₀]
    simp only [Prod.fst_add, f₃, s₁, Pi.add_apply, Prod.fst_neg, Pi.one_apply, Prod.fst_one]
    ring
  have vz : b.phase.z (Correct.picksAt g b.phase) P = modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (c 0 .key k).2) = modq s₁.1 := funext fun k => by
      have := k.2
      rw [cK]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    have body (y i K) : (((sentShut (tC key) i ch [0] Xs y).body K).sum (1280 * 0 + k)).1 = (fieldShut (tC key) ch [0] y K 0 k).1 :=
      rows_one (l := [0]) (1280, 0) _ rfl k.2
    have shown (y i v) : ((sentShut (tC key) i ch [0] Xs y).shown v (1280 * 0 + k)).1 = (v (1280 * 0 + k)).1 :=
      if_pos (show 1280 * 0 + k.val < 1280 * 1 by omega)
    have same : ((∑ j ∈ (tC key).signers, m f₄ j + u f₄) (1280 * 0 + k)).1 =
        (trueSum (tC key) pool o j₀ (fun i => sentShut (tC key) i ch [0] Xs Y) (1280 * 0 + k)).1 := by
      rw [show ∑ j ∈ (tC key).signers, m f₄ j + u f₄ = trueSum (tC key) pool o j₀ fun _ => f₄ from whole ..]
      simp only [trueSum, bodyAt, f₄, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, shown, body, Correct.shut_congr (tC key) ch [0] ey]
    show ((((∑ j ∈ (tC key).signers, m f₄ j + u f₄) (1280 * 0 + k)).1.val : ℕ) : Fq) + Correct.offset P.k k + modq ρ₂.1 k = _
    rw [same, mul_zero, zero_add, vZ one k, e, show (c 0 (.nonce 0) k).2 = modq μ₁.1 k from congrFun (congrArg (·.1) nq) k]
    show _ + scale P.c _ k + _ + _ = _
    simp only [Pi.add_apply]; ring
  have f0 : roundedSum w a₀.transcript 0 = 0 := funext fun k => sum_eq_zero fun i _ => by
    by_cases hi : i ∈ duoC.corrupt
    · rw [only hi, none₀]; rfl
    have long := log_long hsane hN (hruns i hi).1
    rw [mate i hi, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
      told_runAtC hTC rfl hsane hN (hruns i hi).1 htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
    exact (hround i).1 _
  refine ⟨duoC, g, ((w, s'), _), b, hG, tr₀.trans (tr _), ⟨i₀, mem_inter.2 ⟨by show i₀ ∈ (tC key).signers; rw [kp]; simp, ci₀⟩⟩, fun e => ?_, fun j hj => ?_, ?_⟩
  · have := (show (tC key).signers = (tC key).parties from e).ge (onC j₂)
    rw [kp] at this; revert this; decide
  · obtain rfl : j = j₀ := by
      have h := mem_sdiff.1 hj
      have h1 : j ∈ (tC key).signers := h.1
      rw [kp, mem_insert, mem_singleton] at h1
      exact h1.resolve_left fun e => h.2 (e ▸ ci₀)
    exact ⟨_, List.mem_cons_self, hes.trans hs₀, hed, rfl, rfl, formed⟩
  rw [Correct.fails_eq, show b.phase.τ = 0 from rfl, pk, gA, dig]
  dsimp only
  rw [vz, Up.fixed_bind, show fixed g (KeyOnly.accepts hash 55 (b.phase.key.pk A₁) b.phase.msg (Correct.assemble (b.phase.key.pk A₁) wt P _)) = _
    from acc, PMF.pure_bind, Up.fixed_pure]
  refine congrArg PMF.pure (decide_eq_true ⟨by rw [tk]; simp, a₀, _, H, not_not.2 ⟨trivial, by rw [show b.phase.key = key from rfl, hpk', ← Pc]; exact t1,
    Pc ▸ Shared.Gauss.Live.fine_weight, ?_, others, ⟨s₁, ⟨rng, pass, hT, Kr, hK0, tags, fun j hj => ?_⟩, s2,
    by rw [y1, ← sum1]; rfl, fun l ne hl => ?_⟩, fun j hj => ?_, fun j _ y hy => ?_, j₀, honC key h₀, j₂, honC key h₂, 512, ?_⟩⟩)
  · refine ⟨by rw [at']; rfl, T, dithOf (tC key) fun _ => 0, fun j e he => ?_, fun i _ => by funext c; simp [dithOf], ?_⟩
    · by_cases hj : j ∈ duoC.corrupt
      · rw [only hj, none₀] at he; cases he
      cases (mate j hj).symm.trans he
      rw [at']; exact ho j
    have z0 (i n) : ((tC key).plan.roundingMessage (tC key) i (Threshold.holds (tC key) T (dithOf (tC key) fun _ => 0) i) n).2 = 0 := (hround i).1 n
    show _ = both (fun k => roundedSum w a₀.transcript 0 k + _) + (modq (rounded (tC key) ((b.phase.told 0).getD 0) 0).1,
      modq (rounded (tC key) ((b.phase.told 0).getD 0) 0).2)
    rw [f0, show b.phase.told 0 = some x from hx, Option.getD_some, (rnd x hx30).1, (rnd x hx30).2]
    simp only [at', z0, sum_const_zero, Pi.zero_apply, add_zero]
    exact (zero_add _).symm
  · exact recs_path' later _ (hrec j (hhome ▸ hj)).1
  · rw [y1, show b.phase.pub.1 = modq ρ₂.1 from rfl, add_sub_cancel_right] at hl
    exact less l ne hl
  · have := mt bad_iff.2 (mem_sdiff.1 hj).2
    rw [Eo j .pad nofun, hpad]
    simp only [if_neg this, show (0 : ℕ) < 2 ^ 21 by norm_num, if_true]
    split_ifs <;> simp
  · obtain rfl : y = named := by simpa [b] using hy
    simp only [named]; split_ifs <;> simp
  · have e (j) : (E j (.nonce 0) 512).2 = 3 - 3 * (duoC.point j : Fq) := by
      rw [Eo j (.nonce 0) nofun, onc j (.nonce 0) nofun, vals_curve_snd]
      simp only [sum_range_succ, range_zero, sum_empty, (hn0 512 (by norm_num)).1, (hn0 512 (by norm_num)).2, flat_μ₁]
      simp; ring
    show (E j₀ (.nonce 0) 512).2 ≠ (E j₂ (.nonce 0) 512).2
    rw [e, e]; decide +kernel
end MoulinHelped.Fast.Witness
