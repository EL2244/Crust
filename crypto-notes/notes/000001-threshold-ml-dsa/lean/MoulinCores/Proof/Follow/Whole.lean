import MoulinCores.Proof.Follow.Rate
import MoulinCores.Proof.Rate
import MoulinCores.Proof.Sampled.Chains

/-! # The two claims on runs beside corrupt signers -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest Rate
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {v : Choices p} {N : Counts} {key : Key} {C : Finset p.Party} {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞}

/-! ## The values at the message -/
theorem before_rounded (ok : p.Ok) (ne : (hon v C).Nonempty) (help : List (Pair × Vec 6 Fq)) (hl : help.length + #(hon v C) ≤ p.T) :
    ∀ r ∈ (lawWith (Vault.answer key) (before v key C help) {}).support, ∃ d, Rounded key d (withNoise r.2 (noiseOf help)) := by
  intro r hr
  obtain ⟨x₀, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₂, h₂, h₃⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at h₁ h₃
  obtain ⟨U, -, h₁⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₁
  have := all_mapM (h := Vault.answer key) (f := fun j => call (Ask.enter (2, 0) j (offsetOf key.1.2 help) 0))
    (Inv := fun d o V' => let t := V'.tries (2, 0); t.plan = plan v (hon v C) ∧ t.entered = d.toFinset ∧ t.terms = o.sum ∧ o.length = d.length ∧
      (d.toFinset = hon v C → t.terms = image key.1.2 t.noise + (fun i => (t.dither.modq i - residues V' (fun _ => (2, 0)) i) * 16⁻¹) + offsetOf key.1.2 help))
    (hon v C).toList [] []
    (fun d j rest o V e i r hr => by
      rw [lawWith_call] at hr
      simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff] at hr
      obtain ⟨y, -, hr⟩ := hr
      have last : insert j (V.tries (2, 0)).entered = (V.tries (2, 0)).plan.honest ↔ (d ++ [j]).toFinset = hon v C := by
        rw [i.1, i.2.1, show (d ++ [j]).toFinset = insert j d.toFinset by ext; simp [or_comm]]; rfl
      split_ifs at hr with c
      · simp only [PMF.pure_bind, PMF.mem_support_pure_iff] at hr
        subst hr
        simp only [update_self]
        refine ⟨i.1, by simp [i.2.1], by simp [i.2.2.1], by simp [i.2.2.2.1], fun _ => ?_⟩
        simp only [i.1, plan_block, residues]; abel
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨a, -, rfl⟩ := hr
        simp only [update_self]
        exact ⟨i.1, by simp [i.2.1], by simp [i.2.2.1], by simp [i.2.2.2.1], fun h => absurd (last.2 h) c⟩)
    (s := x₁.2) (by
      rw [(PMF.mem_support_pure_iff _ _).1 h₁]
      exact ⟨by simp, by simp, by simp, rfl, fun h => absurd h.symm (by simpa using ne.ne_empty)⟩) x₂ h₂
  simp only [List.nil_append, toList_toFinset, length_toList, forall_const] at this
  obtain ⟨a1, -, a3, a4, a5⟩ := this
  have := rounded_of (key := key) (v := v) (S := hon v C) ok (n := 2) (d := termsOf help ++ x₂.1) (V := withNoise x₂.2 (noiseOf help))
    (by simpa [withNoise] using a1) (by simpa [termsOf, a4] using hl) (by
      simp only [withNoise, update_self, List.sum_append, ← a3, a5, image_add, offsetOf, residues]; abel) _ ((PMF.mem_support_pure_iff _ _).2 rfl)
  refine ⟨termsOf help ++ x₂.1, ?_⟩
  rw [(PMF.mem_support_pure_iff _ _).1 h₃]
  simpa only [Rounded, withNoise, update_self] using this

theorem keeper_eq (key : Key) : keeper (p := p) key = Hash.besideHost (Vault.answer key) := funext₂ (by rintro (x | x) s <;> rfl)

theorem _root_.MoulinCores.signsBeside : SignsBeside := by
  intro p C H key N v help msg ok hC hN hN' hl hu h1 h2 hk r5 r13 r hr t y ct c σ
  obtain ⟨tail, e, ht⟩ := drive_law (ans := Vault.answer key) ok (fun _ _ => rfl) hC hN hN' hu hk H help msg
  rw [keeper_eq, e, PMF.mem_support_bind_iff] at hr
  obtain ⟨x, hx, hr⟩ := hr
  obtain ⟨e₁, e₂, e₃⟩ := ht _ r hr
  obtain ⟨d, hR⟩ := before_rounded ok (hon_nonempty ok hC) help
    (by rw [hl, add_comm, card_sdiff_add_card_inter]; exact (crew_card ok).le) x hx
  rw [← e₁] at hR e₃
  refine ⟨e₂, fun hc hw hb hz he hh => ?_⟩
  have same : (withNoise r.2 (noiseOf help)).low key (2, 0) c = r.2.low key (2, 0) c := by simp only [Vault.low, withNoise, update_self]
  have valid : Valid H key.pub.pk msg σ := by
    have a := low_eq hR c
    have b (i) : t.arc i = t.dither i - (r.2.low key (2, 0) c i).val := by
      have := hR.arc (c := c) (fit_sampleInBall _ hc) h2 (i := i) (same ▸ hw i)
      rw [same] at this
      simpa only [withNoise, update_self] using this
    rw [same] at a
    simp only [withNoise, update_self] at a
    refine completes H key msg t.arc y t.dither _ _ a b hz ?_ hh
    have := (cells_le p d).2 r5 r13 hR.1
    have := size_add_le (centred (d.sum - p.moved (p.total d) + 261888)) (scale c (low key.pub.2) - y.2)
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact this.trans_lt (by omega)
  exact ⟨e₃ ⟨hc, hw, hb, valid⟩, valid⟩

/-! ## The rate -/
theorem mean_sample_seq {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (q : PMF α) (f : α → Prog Q R β) (s : σ)
    (ψ : β × σ → ℝ≥0∞) : mean (lawWith h (sample q >>= f) s) ψ = mean q fun a => mean (lawWith h (f a) s) ψ := mean_bind _ _ _
theorem law_help {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (l : List p.Party) (s : σ) :
    lawWith h (l.mapM fun j => (do pure (← sample (ν (v.points.base j)), ← sample (unif (Vec 6 Fq))) : Prog Q R _)) s =
      (helpLaw v ν l).map (·, s) := by
  refine ext_mean fun φ => ?_
  rw [mean_map]
  induction l generalizing φ with
  | nil => simp only [helpLaw, List.mapM_nil, mean_lawWith_pure, mean_pure']
  | cons j l ih =>
    simp only [helpLaw, List.mapM_cons, LawfulMonad.bind_assoc, pure_bind, mean_bind', mean_pure']
    rw [mean_sample_seq]
    refine mean_congr _ fun y _ => ?_
    rw [mean_sample_seq]
    refine mean_congr _ fun d _ => ?_
    rw [mean_lawWith_seq, ih]
    simp only [mean_lawWith_pure, helpLaw]
/-- The run under one key. -/
def runWith (ν : Vec 5 Short → PMF Pair) (C : Finset p.Party) (N : Counts) (v : Choices p) (key : Key) (msg : Bytes) :=
  (around C N (follow ν C v msg)).serve (Hash.besideHost (Vault.sampled ν key)) {}
theorem fixed_follow (H : Bytes → Out) (msg : Bytes) (φ : (Option Sig × Book p) × Vault p → ℝ≥0∞) :
    mean (fixed H (runWith ν C N v key msg)) φ = mean (helpLaw v ν (crew v ∩ C).toList) fun help =>
      mean (fixed H ((around C N (drive C v help msg)).serve (Hash.besideHost (Vault.sampled ν key)) {})) φ := by
  simp only [runWith, fixed_serve, Honest.around_eq, lawWith_serve, mean_map]
  rw [follow, mean_lawWith_seq, law_help, mean_map]

theorem atKeyWith (ok : p.Ok) (rows : Rate.Rows p) (hC : #C ≤ p.f) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (h0 : ∀ j ∈ C, v.points.unit j = 0)
    (hu : ∑ j ∈ crew v, v.points.unit j = 1) (hb : ∑ j ∈ crew v, v.points.base j = 0)
    (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) (hF : F ^ p.T ≤ 1 + 1 / 2 ^ 60)
    (good : GoodKey key) (fine : Fine key.1.2) (H : Bytes → Out) (msg : Bytes) :
    mean (unif High) (fun w => Rate.ahead p * (ind (Admitted (challengeAt H key.pub.pk msg w)) * margin p key.pub.2 (challengeAt H key.pub.pk msg w))) ≤
      mean (fixed H (runWith ν C N v key msg)) (fun r => ind (r.1.1 ≠ none)) + (1 / 2 ^ 60 + 1 / 2 ^ 60) := by
  have ne := hon_nonempty (v := v) ok hC
  have hu' : ∑ j ∈ hon v C, v.points.unit j = 1 :=
    (sum_subset sdiff_subset fun j hj hn => h0 j (by simpa [hj] using hn)).trans hu
  have a := moved_fails v μ (l := (crew v ∩ C).toList ++ (hon v C).toList) (shows_of tableBounds stepLate) formatFails windowShare_ge ok rows hu hb
    (List.nodup_append.2 ⟨nodup_toList _, nodup_toList _, fun a ha b hb e =>
      (mem_sdiff.1 (mem_toList.1 hb)).2 (e ▸ (mem_inter.1 (mem_toList.1 ha)).2)⟩) (fun j => by by_cases j ∈ C <;> simp [*]) good fine H msg
  have b := fail_le (key := key) h ne h0 H msg
  rw [crew_card ok] at b
  have c : 1 ≤ mean (fixed H (runWith ν C N v key msg)) (fun r => ind (r.1.1 ≠ none)) + mean (helpLaw v ν (crew v ∩ C).toList) fun help =>
      mean (lawWith (Vault.sampled ν key) (before v key C help) {}) fun r => ind ¬ Wins H key msg (withNoise r.2 (noiseOf help)) := by
    rw [fixed_follow, ← mean_add]
    refine le_mean _ fun help _ => ?_
    obtain ⟨tail, e, ht⟩ := drive_law ok (fun x hx => Sampled.sampled_eq ν key hx) hC hN hN' hu' good.2.2.2 H help msg
    rw [e, mean_bind, ← mean_add]
    refine le_mean _ fun r _ => ?_
    by_cases w : Wins H key msg (withNoise r.2 (noiseOf help))
    swap; · rw [ind_pos w]; exact le_add_self
    refine le_add_right (le_mean _ fun x hx => ?_)
    simp only [Wins, Vault.low, Vault.masked, withNoise, update_self] at w
    rw [(ht _ x hx).2.2 ⟨w.1, w.2.1, w.2.2.1, valid_of_formed w.2.2.2⟩, ind_pos (by simp)]
  have f1 := mean_ind_le_one (lawWith (Vault.answer key) (beforeMoved v μ ((crew v ∩ C).toList ++ (hon v C).toList)) {})
    fun r => ¬ Wins H key msg r.2
  generalize mean (lawWith (Vault.answer key) (beforeMoved v μ _) {}) (fun r => ind ¬ Wins H key msg r.2) = f at a b f1
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top f1) (a.trans ?_)
  have g : F ^ p.T * f ≤ f + 1 / 2 ^ 60 := (mul_le_mul_left hF f).trans (by
    rw [add_mul, one_mul]; exact add_le_add_right (mul_le_of_le_one_right' f1) _)
  calc _ ≤ _ + (f + 1 / 2 ^ 60) + 1 / 2 ^ 60 := add_le_add_left (c.trans (add_le_add_right (b.trans g) _)) _
    _ = _ := by ring

/-- From each good key to the mean over the keys. -/
theorem over_keys (ok : p.Ok) (rows : Rate.Rows p) (W : Key → ℝ≥0∞) (hW : ∀ key, GoodKey key → Fine key.1.2 →
      mean ballLaw (fun c => Rate.ahead p * (ind (Admitted c) * margin p key.pub.2 c)) ≤ W key + 1 / 2 ^ 58) :
    Rate.ahead p * .ofReal (1 - failCap p) * mean Stock.key (fun s => ind (KeyTest s.1)) * mean ballLaw (fun c => ind (Admitted c)) ≤
      mean (ideal Stock.key) W + 1 / 2 ^ 20 := by
  let G (t : Vec 6 Fq) := mean ballLaw fun c => Rate.ahead p * (ind (Admitted c) * margin p t c)
  let L := Rate.ahead p * .ofReal (1 - failCap p) * mean ballLaw fun c => ind (Admitted c)
  have G1 (t) : G t ≤ 1 := mean_le_one _ fun _ => mul_le_one' ahead_le (mul_le_one' (ind_le_one _) (margin_le ..))
  have LG : L ≤ mean (unif (Vec 6 Fq)) G := by
    simp only [L, G]
    rw [mean_comm, ← mean_mul]
    refine mean_mono _ fun c hc => ?_
    rw [mean_mul, mean_mul, mul_assoc, mul_comm (ENNReal.ofReal _)]
    by_cases adm : Admitted c
    swap; · simp [ind_neg adm]
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact mul_le_mul_right (mul_le_mul_right (margin_mean (meanFailing finner onePlace) ok rows (fit_sampleInBall o adm)) _) _
  have key (s : Pair) (hs : s ∈ Stock.key.support) (test : KeyTest s.1) (sp : Spans s.1) :
      L ≤ mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 21 := by
    have short := Stock.key_short hs
    have e : mean (unif (Vec 6 Fq)) G = mean (unif (Rho × Mat)) fun a => G (image a.2 s) := by
      rw [← keysSpan.2 s sp, mean_map, mean_unif_prod]; simp only [mean_const]
    have bad : mean (unif (Rho × Mat)) (fun a => ind (¬ Good a.2 ∨ ¬ Fine a.2)) ≤ 1 / 2 ^ 217 + 1 / 2 ^ 100 := by
      rw [mean_unif_prod]; simp only [mean_const]
      exact (mean_ind_or_le ..).trans (add_le_add goodMatrices fineMatrices)
    refine LG.trans (e.le.trans ((mean_le_add_bad (B := fun a => ¬ Good a.2 ∨ ¬ Fine a.2)
      (g' := fun a => W (a, s) + 1 / 2 ^ 58) _ (fun _ => G1 _) fun a _ ha => ?_).trans ?_))
    · exact hW (a, s) ⟨not_not.1 (not_or.1 ha).1, short.1, short.2, test⟩ (not_not.1 (not_or.1 ha).2)
    · rw [mean_add_const, add_assoc]
      refine add_le_add_right ((add_le_add_right bad _).trans ?_) _
      simp only [← Smoothing.ofReal_half_pow]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : mean (ideal Stock.key) W = mean Stock.key fun s => mean (unif (Rho × Mat)) fun a => W (a, s) := by
    rw [mean_comm]; simp only [ideal, mean_bind', mean_pure']
  have L1 : L ≤ 1 := LG.trans (mean_le_one _ G1)
  rw [e, mul_right_comm, ← mean_mul]
  refine (mean_le_add_bad (B := fun s => ¬ Spans s.1) (g' := fun s => mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 21) _
    (fun _ => mul_le_one' L1 (ind_le_one _)) fun s hs sp => ?_).trans ?_
  · by_cases test : KeyTest s.1
    · rw [ind_pos test, mul_one]; exact key s hs test (not_not.1 sp)
    · simp [ind_neg test]
  · rw [mean_add_const, add_assoc]
    refine add_le_add_right ((add_le_add_right keysSpan.1 _).trans ?_) _
    simp only [← Smoothing.ofReal_half_pow]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Both samplers lie under a small move and the exact draw. -/
theorem sampler (ok : p.Ok) (hT : p.T ≤ 17) (h : ν = (p.noise · 0) ∨ ∃ d : Chains, d.Fit ∧ p.dev = d.dev ∧ ν = d.draw) :
    ∃ (μ : PMF (Vec 5 ℝ)) (F : ℝ≥0∞), (∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) ∧ F ^ p.T ≤ 1 + 1 / 2 ^ 60 := by
  rcases h with rfl | ⟨d, fit, dev, rfl⟩
  · exact ⟨.pure 0, 1, fun a => .of_eq (by rw [PMF.pure_bind, clip_eq fun i => by norm_num]) le_rfl, by simp⟩
  refine ⟨roundings, .ofReal (Real.exp (bits 89)), fun a => ?_, ?_⟩
  · have e : (roundings.bind fun δ => p.noise a (clip δ)) = roundings.bind (p.noise a) := ext_mean fun φ => by
      rw [mean_bind, mean_bind]
      refine mean_congr _ fun δ hδ => ?_
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hδ
      rw [clip_eq fun i => ?_]
      have := boxInt_range hu i
      have a : (-2 ^ 16 : ℝ) ≤ u i := by exact_mod_cast this.1
      have b : (u i : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (show u i ≤ 2 ^ 16 by omega)
      rw [abs_le]; constructor <;> linarith
    exact e ▸ noise p d ok fit dev a
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Smoothing.ofReal_half_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), Join.bits_ofNat]
    have t : (p.T : ℝ) ≤ 17 := by exact_mod_cast hT
    have up : Real.exp (1 / 2 ^ 64) ≤ 1 + 1 / 2 ^ 60 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 ?_).trans up)
    norm_num; linarith

theorem signsWith_eq (msg : Public → Bytes) : signsWith ν C N v msg =
    sample (ideal Stock.key) >>= fun key => runWith ν C N v key (msg key.pub) >>= fun r => pure (r.1.1 ≠ none) := by
  unfold signsWith runWith
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (Prog.serve · _ _) (funext₂ ?_)) rfl)
  rintro (x | x) s <;> rfl
theorem at_random (ok : p.Ok) (rows : Rate.Rows p) (hC : #C ≤ p.f) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (h0 : ∀ j ∈ C, v.points.unit j = 0)
    (hu : ∑ j ∈ crew v, v.points.unit j = 1) (hb : ∑ j ∈ crew v, v.points.base j = 0)
    (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) (hF : F ^ p.T ≤ 1 + 1 / 2 ^ 60)
    (good : GoodKey key) (fine : Fine key.1.2) (msg : Bytes) :
    mean ballLaw (fun c => Rate.ahead p * (ind (Admitted c) * margin p key.pub.2 c)) ≤
      mean (law (runWith ν C N v key msg) fun _ => none) (fun r => ind (r.1.1 ≠ none)) + 1 / 2 ^ 58 := by
  have a := law_le_of_fixed (chosenFor key.pub.pk msg) (runWith ν C N v key msg)
    (fun c => Rate.ahead p * (ind (Admitted c) * margin p key.pub.2 c)) (fun r => ind (r.1.1 ≠ none)) (1 / 2 ^ 60 + 1 / 2 ^ 60) fun g => by
      rw [fixed_chosenFor]; exact atKeyWith ok rows hC hN hN' h0 hu hb h hF good fine g msg
  refine (digest_chosen key.pub.pk msg fun _ => mul_le_one' ahead_le (mul_le_one' (ind_le_one _) (margin_le ..))).trans
    ((add_le_add_left a _).trans ?_)
  rw [add_assoc]
  refine add_le_add_right ?_ _
  simp only [← Smoothing.ofReal_half_pow]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem _root_.MoulinCores.rateBeside : RateBeside := by
  intro p C N v msg ν ok priced hC h1 h2 h0 hu hb hν
  have main (rows : Rate.Rows p) {x : ℝ} (hx : x ≤ 1023 / 1024 * (leastPass p * 0.2882) * (1 - failCap p)) (l : 0 ≤ leastPass p)
      (f : failCap p ≤ 1) : x * keyShare * challengeShare - bits 20 ≤ Pr (signsWith ν C N v msg) := by
    obtain ⟨μ, F, hr, hF⟩ := sampler ok (by rcases rows.2 with h | h <;> omega) hν
    have a := over_keys ok rows (fun key => mean (law (runWith ν C N v key (msg key.pub)) fun _ => none) fun r => ind (r.1.1 ≠ none))
      fun key good fine => at_random ok rows hC h1 h2 h0 hu hb hr hF good fine _
    have e1 (c : P ((Option Sig × Book p) × Vault p)) : mean (law (c >>= fun r => pure (r.1.1 ≠ none)) fun _ => none) ind =
        mean (law c fun _ => none) fun r => ind (r.1.1 ≠ none) := by
      simp only [law_eq_lazy, lazy_eq_lawWith, mean_map]
      exact (mean_lawWith_seq ..).trans (mean_congr _ fun _ _ => mean_pure _ _)
    have e : mean (ideal Stock.key) (fun key => mean (law (runWith ν C N v key (msg key.pub)) fun _ => none) fun r => ind (r.1.1 ≠ none)) =
        law (signsWith ν C N v msg) (fun _ => none) True := by
      rw [← mean_ind_true, signsWith_eq]
      exact ((mean_bind ..).trans (mean_congr _ fun key _ => e1 _)).symm
    rw [e] at a
    have h := toReal_le_add (PMF.apply_ne_top _ _) (by simp) a
    simp only [Rate.ahead, ENNReal.toReal_mul, mean_ind] at h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal l, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith), ← Smoothing.ofReal_half_pow, ENNReal.toReal_ofReal (by positivity)] at h
    rw [Join.bits_ofNat, sub_le_iff_le_add]
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  exact ⟨fun r => main ⟨priced, .inl r⟩ (by norm_num [leastPass, failCap, r.1]) (by norm_num [leastPass, r.1]) (by norm_num [failCap, r.1]),
    fun r => main ⟨priced, .inr r⟩ (by norm_num [leastPass, failCap, r.1]) (by norm_num [leastPass, r.1]) (by norm_num [failCap, r.1])⟩

end MoulinCores.Follow
