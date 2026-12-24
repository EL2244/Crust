import MoulinHelped.Witness.NonzeroKey.Phase
import MoulinHelped.Witness.NonzeroKey.Plan
import MoulinHelped.Witness.NonzeroKey.Ready
open Common Common.Hop Shared.Gauss MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem eval_steer (g : Oracles) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    Hop.eval g (pickOffset r hash A mu wt) = Up.Table.pick g r A mu wt := by
  simp only [pickOffset, eval_bind, eval_each, eval_map, eval_pure]; rfl
attribute [local irreducible] pickOffset least Up.Table.pick in
theorem pickW_eq (g : Oracles) (t : Task G) (p : ReadyBatch) (mu : Bytes) (c : ℕ → Vals) : pickW g t p [0] mu c 0 =
    Up.Table.pick g t.row p.A mu (enc' 14 fun k => (wOf t [0] c k).2 + (p.image 0).getD 0 k) := by
  unfold pickW Ask.at Ask.code
  rw [eval_map, eval_each]
  simp only [show (0 : ℕ) < 32 by norm_num, dif_pos, List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some,
    Option.elim, eval_steer, mul_zero, zero_add, List.mem_singleton]
theorem zAt_reads (c) (o o' : OutputShares) (h : ∀ x ∈ read4, o x = o' x) : zAt c o = zAt c o' := by
  refine congrArg ofQ (funext fun k => ?_)
  rw [byTry_one, byTry_one]
  unfold signZ
  rw [h (.nonce 0) (by simp [read4]), h .key (by simp [read4])]
theorem zAt_at (c) (o : OutputShares) (k : Fin (5 * 256)) : (zAt c o k).2 = (o (.nonce 0) k).2 + scale c (fun k => (o .key k).2) k := by
  have := k.2
  simp only [zAt, ofQ, byTry_one, Nat.div_eq_of_lt (show k.val < 1280 by omega), Nat.mod_eq_of_lt (show k.val < 1280 by omega), if_true, nth_fin]
  rfl
theorem signW_at (A : Mat) (x : Vals) (μ : Pair) (h : ∀ k < 2816, (x k).2 = (flat μ k : ℤ)) (k : Fin (6 * 256)) :
    (cut (0, 1536 * 1) (signW A [0] (Pi.single (.nonce 0) x)) k).2 = Common.image A μ k := by
  have := k.2
  have e : both (fun k => (x k).2) = (modq μ.1, modq μ.2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
    · show (x i).2 = _; rw [h i (by omega), flat, if_pos (by omega), nth_fin]; rfl
    · show (x (1280 + i)).2 = _; rw [h _ (by omega), flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]; rfl
  simp only [cut, signW, ofQ, byTry_one, Nat.div_eq_of_lt (show k.val < 1536 by omega), Nat.mod_eq_of_lt (show k.val < 1536 by omega),
    if_true, nth_fin, Pi.single_eq_same, imageOf, e, show k.val < 1536 * 1 by omega]
  rfl
theorem image_sum (A : Mat) (x y : Pair) : Common.image A (x + y) = Common.image A x + Common.image A y := by
  have a : modq (x + y).1 = modq x.1 + modq y.1 := funext fun _ => Int.cast_add _ _
  have b : modq (x + y).2 = modq x.2 + modq y.2 := funext fun _ => Int.cast_add _ _
  simp only [Common.image, a, b, Correct.app_add]; abel
theorem curve_less (f : ℕ) (a b : ℕ → Vals) (e : ℕ) : curve f a e - curve f b e = curve f (fun m => a m - b m) e := by
  simp only [curve, smul_sub, sum_sub_distrib]

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem signs_of (made : KeyMade) (batch : BatchMade) (facts : KeyFacts) (ver : Verifies) : Correct.NonzeroKey := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := ver
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, Kr, hK0, tags, hKy⟩ := made g s₁ rng hbits
  let Ky (m : ℕ) : Vals := cut (2944, 1280) (Kr m)
  change Ky 0 = _ at hK0
  obtain ⟨T', δ', N', κ', hbe, hN', ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, hfields, hshare⟩ := batch.1 key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, hd, hkey, hown⟩ := ready_keyed he hl hbe
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := batch.2 key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => (hown j).1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have ht : D₀.task = tb key := hat.task
  have hold : D₀.task.parties = univ := by rw [ht]; rfl
  have hf : D₀.task.f = 1 := by rw [ht]; exact tb_f key
  have inj : Set.InjOn (trio 1).point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [ht]; exact trio_many key
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) ((trio 1).point j) :=
    ((hown j).2.1 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x hx)
  have onY (j) : (own j).2 .key = curve 1 Ky ((trio 1).point j) := (hkey j).1.trans ((congrArg _ (hKy j)).trans (cut_line ..))
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), onY j]
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hat.reached
  let a := runAt (tb key) T' δ' batchReplies N' j₀
  have adg : a.transcript = D (tb key) T' δ' batchReplies N' := runAt_dg ..
  have akept : a.result = some κ' := by
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [a, runAt, hbe.done j₀]
  obtain ⟨n, hn⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ (tb key) T' δ' batchReplies) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀)
  have four : 4 ≤ N' := by
    have := (Later.kept_long (trio_ok 1) (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript (trio 1)) (h : (D (tb key) T' δ' batchReplies N').past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tb key) T' δ' batchReplies N').reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tb key) u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₁) := by
    rw [(hown j).2.2]
    simp only [hu, word _ (List.suffix_refl _), hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hdv := hd (fun m => Ky m - K m .keyMask) fun j => by rw [onY, onK j .keyMask (by simp), curve_less]
  have hgo : ∀ j, GoesAt g own p D₀ msg₁ P j := fun j => by
    refine wave_fits_at D₀.task univ (fun j => (own j).2) p (fun j => muAt g (p j) msg₁) msg₁ (subset_univ _) inj (fun a _ => trio_point_le a)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) hdv (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ g p D₀ [0] msg₁) (fun _ => rfl) j
    · rw [pickW_eq, hc, img, hA, ht, ← pick, ← hwt, image_sum]
      refine congrArg₂ (Up.Table.pick g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, hat.pool j, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  obtain ⟨xs, s₁', hp₁, -, -, hrec, htag, -, -, hruns⟩ := waves_only g D₀ d hat.inj own p [0] msg₁ (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; rw [img]; nofun) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  have hreach : Reached g (w, (s₁', b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, lb, cb, hlb, hcb, hsent⟩ := wave_sent_at g own p D₀ msg₁ hold hgo w s₁' b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached g (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  have wl (j) (_ : j ∈ D₀.task.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j).2) =
      curve D₀.task.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) ((trio 1).point j) := by
    rw [hA, hf, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique inj (fun a _ => trio_point_le a) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ D₀.task.parties) : zAt P.c (own j).2 = curve D₀.task.f (fun m => zAt P.c (K' m)) ((trio 1).point j) := by
    rw [hf]; exact lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = zAt P.c (K' 0) := fit_unique inj (fun a _ => trio_point_le a) many hcz zl 0 (Nat.zero_le _)
  let v : Phase (trio 1) := ⟨no, key, waveDg D₀ [0] msg₁, 0, κ'.revealed, fun j => cut (0, 1536 * 1) (signW (p j).A [0] (own j).2), lb,
    fun j => zAt P.c (own j).2, cw, cb, cz, (modq ρ₁.1, modq ρ₁.2)⟩
  have hdt : v.d.task = tb key := ht
  have vimg : v.image A₁ 0 = Common.image A₁ ρ₁ := funext fun k => by
    simp only [Phase.image, word v.d (hsuf.trans (List.suffix_cons _ _)), show v.told 0 = some u from hu, Option.getD_some, hdt, rho]
    exact zero_add _
  have H (pick) : v.Completed (w, s₂) A₁ pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩,
    hat.report.imp fun j h => hkeep.2.2.2 _ (reports_path hp₁ _ h), ⟨hruns₀ j₀, by rw [arid]; rfl, by rw [arid]; exact hpass, κ', akept, rfl⟩,
    vimg⟩,
    fun j _ => by
      obtain ⟨b, h1, h2, h3, h4⟩ := hsent j
      exact ⟨b, h1, h2, h3.trans (Prod.ext (hno j) rfl), h4⟩,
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
  have tot : secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) = K 0 (.nonce 0) :=
    (curve_total (trio_ok 1) (hdt ▸ tb_ok key hl.home) (by rw [hdt]; rfl) (Lin.name (.nonce 0)) (c := (K · (.nonce 0)))
      fun j _ => by rw [show v.d.task.f = 1 from hf]; exact onK j _ (by simp)).symm
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have y1 : (v.y fun j => (own j).2).1 = modq μ₁.1 + modq ρ₁.1 := funext fun k => by
    show (secretOf v.d.task.parties v.d.task.f (fun j => (own j).2) (.nonce 0) k).2 + _ = _
    rw [tot, low]; rfl
  have sum1 : modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 := funext fun _ => Int.cast_add _ _
  have vz : v.z (Correct.picksAt g v) P = modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [Phase.z, tk, sum1]
    funext k
    show (cz 0 (1280 * 0 + k)).2 + Correct.offset P.k k + modq ρ₁.1 k = _
    rw [mul_zero, zero_add, cz0, zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]
    simp only [Pi.add_apply]; ring
  refine ⟨trio 1, g, (w, (s₂, b)), v, trio_ok 1, hend, fails_of (a := a) (o := fun j => (own j).2) pk (gA ▸ dig) (by rw [tk]; simp [v])
    (gA ▸ H _) (by rw [gA, vz]; exact acc) ?_⟩
  rw [gA, vz]
  refine not_not.2 ⟨trivial, by rw [show v.key = key from rfl, hpk, ← Pc]; exact t1, Pc ▸ Live.fine_weight, disjoint_empty_right _, ?_, others, s₁, ⟨rng, pass, hT, Kr, hK0, tags, fun j _ => ?_⟩, s2,
    by rw [y1, ← sum1]; rfl, fun l ne hl => less l ne ?_⟩
  · have at' : a.transcript.task = tb key := by rw [adg]; rfl
    have mate (i) := mate_runAt hsane hN' (hruns₀ i) at' (by rw [adg])
    have f0 : roundedSum w a.transcript 0 = 0 := funext fun k => by
      refine Eq.trans (sum_congr (by rw [at']) fun i _ => ?_) (hfields (2816 * roundingPair a.transcript 0 + k))
      have long := log_long hsane hN' (hruns₀ i)
      rw [mate, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
        told_runAt rfl rfl hsane hN' (hruns₀ i) htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
    have m0 (k) : Correct.mask w a.transcript 0 k = 0 := sum_eq_zero fun i _ => by
      have ho : w.own (runAt (tb key) T' δ' batchReplies N' i) = own' (tb key) T' δ' i := by
        rw [← own_ge_two (tb key) T' δ' batchReplies rfl (n := N') (by omega) i, hn]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      rw [mate, Option.elim_some, ho, at', hshare]
    obtain ⟨e1, e2⟩ := batch.2 key (fun k => v.x (fun j => (own j).2) k - Correct.mask w a.transcript 0 k) fun k hk => by
      rw [m0, sub_zero, Phase.x, show v.τ = 0 from rfl, tot, hn0 k hk]
    show _ = both (roundedSum w a.transcript 0) + _
    rw [f0, at', show v.τ = 0 from rfl, e1, e2]
    exact (zero_add _).symm
  · have := hkeep.2.2.1 _ (hrec ▸ (hkey j).2)
    rw [hKy] at this
    rw [show (trio 1).f v.key.committee = 1 from tb_f key]
    exact this
  · rwa [y1, show v.pub.1 = modq ρ₁.1 from rfl, add_sub_cancel_right] at hl
end MoulinHelped.Witness.Keyed
