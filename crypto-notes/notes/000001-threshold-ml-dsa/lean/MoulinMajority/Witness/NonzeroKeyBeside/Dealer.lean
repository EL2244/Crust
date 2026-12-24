import MoulinMajority.Witness.NonzeroKeyBeside.All
import MoulinMajority.Witness.NonzeroKeyBeside.DealerValues
/-! # The run at 3 of 3 beside a corrupt party that deals and rounds -/
open Common Common.Hop Shared.Gauss MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside.Dealer
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common MoulinMajority.Witness.More
open MoulinMajority.Packed.Wit (PathW waveQG)
open Moulin.Proof.Box (Ora X)

theorem no_words (key : KeyInfo) (o) : ∀ n, ∀ r ∈ replies (tq key) o (repliesQ key) n, r.word = 0
  | 0, _, h => nomatch h
  | n + 1, r, h => by
    rcases List.mem_append.1 h with h | h
    · exact no_words key o n r h
    · rw [List.mem_singleton.1 h]
      show (repliesQ key n).word = 0
      unfold repliesQ; split_ifs <;> rfl
theorem rounds (key : KeyInfo) (u : ℕ → Moulin.Fp) (h : ∀ k < 2816, u k = (flat x₁ k : ℤ) - mask₂ k) :
    modq (rounded (tq key) u 0).1 = modq ρ₂.1 ∧ modq (rounded (tq key) u 0).2 = modq ρ₂.2 := rounds₂ key u h

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem _root_.MoulinMajority.Correct.nonzeroKeyBesideDealer : Correct.NonzeroKeyBesideDealer := by
  let msg : Bytes := List.replicate 65 0
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := verifies_at msg (List.length_replicate ..)
  have all₀ : (Task.keygen 0 : Task third).parties = univ := third_on
  obtain ⟨xs₀, key, w₀, st, hk₀, hk⟩ := key_beside third_ok (.keygen 0) rfl
    ⟨subset_rfl, ⟨⟨0, by decide⟩, all₀ ▸ mem_univ _⟩, by rw [all₀]; decide, trivial⟩ (card_pos.1 (by rw [hon_card all₀]; norm_num))
    (by rw [hon_card all₀]; decide) (by decide) g rng hbits
  have hT := hk.image
  have hok := tq_ok key hk.home
  obtain ⟨T', n, κ', apart, long, calm, done, ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, differ, hfields, hshare⟩ := batch_beside key hk.home
  have card : (tq key).f + 1 ≤ #(tq key).parties := by rw [tq_f]; show 1 + 1 ≤ #(univ : Finset (Fin 3)); simp
  obtain ⟨xs₁, w, s, D₀, no, own, Ky, hp₀, hK0, hrec, hrep, hown, ht, hsuf, hruns₀, htab, hpass, loads⟩ := ready_beside third_ok rfl hk₀ hk rfl hok
    (by rw [hon, hon, all₀]; rfl) (card_pos.1 (by rw [hon_card rfl]; norm_num)) card (by rw [hon_card rfl]; decide) (by decide)
    (fun row => (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, nth_zero'⟩) apart
    (by omega) calm done (fun j hj => by
      rw [hon_card rfl]
      refine ⟨if_pos hj, fun i m e => ?_⟩
      simp only [repliesQ, if_true] at e
      split_ifs at e with c
      have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 c)
      rw [length_sort, hon_card rfl] at this
      cases e; rw [numberedC]; omega) fun j => by rw [tq_f]; exact hK j .keyMask
  let p (_ : Party third) := loaded g (tq key) key (D (tq key) T' (fun _ => 0) (repliesQ key) (n + 1)) κ'.revealed (Ky 0 - K 0 .keyMask)
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := rounds key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => hA₁ _
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₂)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Party third := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have hold : D₀.task.parties = univ := by rw [ht]; rfl
  have hf : D₀.task.f = 1 := by rw [ht, tq_f]
  have inj : Set.InjOn third.point D₀.task.parties := fun a _ b _ h => trio_point_inj (mem_univ a) (mem_univ b) h
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [ht]; exact card
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j) x = curve 1 (K · x) (third.point j) :=
    ((hown j).2 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x)
  have onY (j) : (own j) .key = curve 1 Ky (third.point j) := by rw [← tq_f key]; exact (hown j).1
  have onc (j) : ∀ x ∈ read4, (own j) x = curve 1 (K' · x) (third.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), onY j]
  have hsane : w.Sane Task.plan := sane_reached third_ok (z := (w, (s, false))) ⟨_, hp₀.1⟩
  have h₀ : j₀ ∈ hon (tq key) := (mem_hon rfl _).2 (show 0 < 2 by norm_num)
  have hN' : 3 ≤ n + 1 := by omega
  let a := runAt (tq key) T' (fun _ => 0) (repliesQ key) (n + 1) j₀
  have adg : a.transcript = D (tq key) T' (fun _ => 0) (repliesQ key) (n + 1) := runAt_dg ..
  have akept : a.result = some κ' := by simp only [a, runAt, done j₀]
  have arid : a.transcript.sid = some (rid₀ (tq key) T' (fun _ => 0) (repliesQ key)) := by rw [adg]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀ h₀)
  have four : 4 ≤ n + 1 := by
    have := (Later.kept_long third_ok (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript third) (h : (D (tq key) T' (fun _ => 0) (repliesQ key) (n + 1)).past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tq key) T' (fun _ => 0) (repliesQ key) (n + 1)).reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact no_words key _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tq key) u 0) = Common.image A₁ ρ₂ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₂) := by
    simp only [p, loaded, hu, word _ (List.suffix_refl _), hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hgo : ∀ j, GoesAt g own p D₀ msg P j := fun j => by
    refine wave_fits_at D₀.task D₀.task.parties own p (fun j => muAt g (p j) msg) msg subset_rfl inj (fun a _ => (third_ok.1 a).2)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) (fun _ => rfl) (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQG g p D₀ [0] msg) (fun _ => rfl) j
    · rw [pickW_eq, hc, img j, hA j, ht, ← pick, ← hwt, image_sum]
      refine congrArg₂ (Up.Table.pick g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, hA j]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have hhon : hon D₀.task = hon (tq key) := by rw [ht]
  have idx : Injective (numberedC (tq key) st.runs.length) := fun a b h => by
    have e := Nat.add_left_cancel h
    by_cases ha : a ∈ hon (tq key)
    · exact (List.idxOf_inj ((mem_sort _).2 ha)).1 e
    by_cases hb : b ∈ hon (tq key)
    · exact ((List.idxOf_inj ((mem_sort _).2 hb)).1 e.symm).symm
    rw [mem_hon rfl] at ha hb
    have := show a.val < 3 from a.2
    have := show b.val < 3 from b.2
    exact Fin.ext (by omega)
  have hL : ((hon (tq key)).sort (· ≤ ·)).length = 2 := by rw [length_sort, hon_card rfl]
  obtain ⟨xs, s₁', hp₁, -, -, -, htag, -, -, hruns⟩ := waves_only g D₀ (numberedC (tq key) st.runs.length)
    idx (fun j => (no, own j)) p [0] msg (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; rw [img j]; nofun) w false
    ((hon (tq key)).sort (· ≤ ·)) s (sort_nodup _ _) (fun j hj => loads j ((mem_sort _).1 hj))
    (by rw [hL, show s.attemptsSpent = 0 from PathW.met g hp₀]; decide)
  obtain ⟨ys, s₂, hp₂, lb, cb, hlb, hcb, hsent⟩ := sent_beside g no own p D₀ msg hgo j₀ w s₁' false (numberedC (tq key) s.runs.length)
    (hhon ▸ numberedC_inj _ _) (fun j hj => by
      have m := (mem_sort (· ≤ ·)).2 (hhon ▸ hj)
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns _ (List.idxOf_lt_length_of_mem m)
      rw [List.getElem_idxOf] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j hj => htag j ((mem_sort _).2 (hhon ▸ hj)) (mem_sdiff.1 hj).1
  have late := Path.append g hp₁ hp₂
  have hend : Reached g (w, (s₂, false)) := ⟨_, Path.append g hp₀.1 late⟩
  have wl (j) (_ : j ∈ D₀.task.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j)) =
      curve D₀.task.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) (third.point j) := by
    rw [hA j, hf, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique inj (fun a _ => (third_ok.1 a).2) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ D₀.task.parties) : zAt P.c (own j) = curve D₀.task.f (fun m => zAt P.c (K' m)) (third.point j) := by
    rw [hf]; exact lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = zAt P.c (K' 0) := fit_unique inj (fun a _ => (third_ok.1 a).2) many hcz zl 0 (Nat.zero_le _)
  let v : Phase third := ⟨no, key, waveDg D₀ [0] msg, 0, κ'.revealed, fun j => cut (0, 1536 * 1) (signW (p j).A [0] (own j)), lb,
    fun j => zAt P.c (own j), cw, cb, cz, (modq ρ₂.1, modq ρ₂.2)⟩
  have hdt : v.d.task = tq key := ht
  have vimg : v.image A₁ 0 = Common.image A₁ ρ₂ := funext fun k => by
    simp only [Phase.image, word v.d (hsuf.trans (List.suffix_cons _ _)), show v.told 0 = some u from hu, Option.getD_some, hdt, rho]
    exact zero_add _
  have H (pick) : v.Completed (w, s₂) A₁ pick a own := ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩,
    ⟨j₀, reports_path late _ (hrep j₀ h₀)⟩, ⟨hruns₀ j₀ h₀, by rw [arid]; rfl, by rw [arid]; exact hpass, κ', akept, rfl⟩,
    vimg⟩,
    fun j hj => by
      obtain ⟨b, h1, h2, h3, h4⟩ := hsent j hj
      exact ⟨b, h1, h2, h3, h4⟩,
    ⟨hcw, hlb, hcz⟩⟩
  have dig : v.digits A₁ 0 = some wt := by
    show some (enc' 14 fun k => (cw 0 (1536 * 0 + k)).2 + v.image A₁ 0 k) = _
    rw [vimg, cw0, ← hwt, image_sum]
    exact congrArg (some ∘ enc' 14) (funext fun k => congrArg (· + _) (by rw [mul_zero, zero_add]; exact W0 k))
  have gA : g (Box.Ora.a v.key.rho) = A₁ := hA₁ _
  have pk : Correct.picksAt g v 0 = some P := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), gA, dig, Option.bind_some, hdt]
    exact pick
  have tk : v.taken (Correct.picksAt g v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt g v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using hcb)
  have tot : secretOf v.d.task.parties v.d.task.f own (.nonce 0) = K 0 (.nonce 0) :=
    (curve_total third_ok (hdt ▸ hok) (Lin.name (.nonce 0)) (c := (K · (.nonce 0)))
      fun j _ => by rw [show v.d.task.f = 1 from hf]; exact onK j _ (by simp)).symm
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have y1 : (v.y own).1 = modq μ₁.1 + modq ρ₂.1 := funext fun k => by
    show (secretOf v.d.task.parties v.d.task.f own (.nonce 0) k).2 + _ = _
    rw [tot, low]; rfl
  have sum1 : modq (μ₁ + ρ₂).1 = modq μ₁.1 + modq ρ₂.1 := funext fun _ => Int.cast_add _ _
  have vz : v.z (Correct.picksAt g v) P = modq (μ₁ + ρ₂).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    show (cz 0 (1280 * 0 + k)).2 + Correct.offset P.k k + modq ρ₂.1 k = _
    rw [mul_zero, zero_add, cz0, zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]
    simp only [Pi.add_apply]; ring
  refine ⟨third, g, (w, (s₂, false)), v, third_ok, hend, ⟨⟨2, by decide⟩, mem_inter.2 ⟨by rw [hdt, tq_rounders]; exact mem_univ _, mem_singleton_self _⟩⟩,
    fails_of (a := a) (o := own) pk (gA ▸ dig) (by rw [tk]; simp [v])
    (gA ▸ H _) (by rw [gA, vz]; exact acc) ?_⟩
  rw [gA, vz]
  have at' : a.transcript.task = tq key := by rw [adg]; rfl
  refine not_not.2 ⟨⟨trivial, by rw [show v.key = key from rfl, hpk, ← Pc]; exact t1, Pc ▸ Live.fine_weight, ?_, others, s₁, ⟨rng, pass, hT, Ky, hK0, fun j hj => ?_⟩, s2,
    by rw [y1, ← sum1]; rfl, fun l ne hl => less l ne ?_⟩, j₀, (mem_hon hold _).2 (by decide), ⟨1, by decide⟩, (mem_hon hold _).2 (by decide),
    512, by norm_num, by rw [show v.τ = 0 from rfl, (hown j₀).2 (.nonce 0) nofun nofun, (hown ⟨1, by decide⟩).2 (.nonce 0) nofun nofun]; exact differ⟩
  · have mate (i) (hi : i ∈ hon (tq key)) := mate_runAt hsane hN' (hruns₀ i hi) at' (by rw [adg])
    have away (i) (hi : i ∉ hon (tq key)) : w.peerRun a.transcript i = none := List.find?_eq_none.2 fun b hb e => by
      obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
      exact hi (mem_sdiff.2 ⟨mem_univ _, (of_decide_eq_true e).1 ▸ (mem_sdiff.1 (hsane.runs c b hc).task.2).2⟩)
    have f0 : roundedSum w a.transcript 0 = 0 := funext fun k => sum_eq_zero fun i _ => by
      by_cases hi : i ∈ hon (tq key)
      swap
      · rw [away i hi]; rfl
      have long := log_long hsane hN' (hruns₀ i hi)
      rw [mate i hi, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
        told_beside apart rfl hsane hN' (hruns₀ i hi) htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)), hfields i]
    refine ⟨by rw [at']; rfl, T', dithOf (tq key) fun _ => 0, fun j e he => ?_, fun i _ => by funext c; simp [dithOf], ?_⟩
    · by_cases hj : j ∈ hon (tq key)
      swap
      · rw [away j hj] at he; cases he
      cases (mate j hj).symm.trans he
      rw [at']; show _ = own' (tq key) T' (fun _ => 0) j
      rw [← own_ge_twoC (tq key) T' (fun _ => 0) (repliesQ key) apart (n := n + 1) (by omega) j]
      simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
    have z0 (i n) : ((tq key).plan.roundingMessage (tq key) i (Correct.holds (tq key) T' (dithOf (tq key) fun _ => 0) i) n).2 = 0 := hfields i n
    show _ = both (fun k => roundedSum w a.transcript 0 k + _) + (modq (rounded v.d.task ((v.told 0).getD 0) 0).1,
      modq (rounded v.d.task ((v.told 0).getD 0) 0).2)
    rw [f0, show v.told 0 = some u from hu, Option.getD_some, hdt, r1, r2]
    simp only [at', z0, sum_const_zero, Pi.zero_apply, add_zero]
    exact (zero_add _).symm
  · exact recs_path g late _ (hrec j (mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩))
  · rwa [y1, show v.pub.1 = modq ρ₂.1 from rfl, add_sub_cancel_right] at hl
end MoulinMajority.Witness.Keyed.Beside.Dealer
