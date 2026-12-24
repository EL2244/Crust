import Aggregate.Flat3.Statement.Opening
import Aggregate.Inner.Proof.Opening.Bound
import Aggregate.Outer.Proof.Opening.Local
open Aggregate.Iop.Inner.Open Compressed

/-! # The flat form's opening at category 3 is sound -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]

attribute [local irreducible] chance

variable {S : Type} {R : S → Prop} {κ : ℚ}

/-- Rounds with one draw each keep the doom of rounds that draw one more element beside it. -/
theorem doomed_bind (hκ : 0 ≤ κ) (low : ℕ) {k : E × (ℕ → E) → Prot S} :
    ∀ (m : ℕ) (h : E) (pt : ℕ → E) (x : E),
      Doomed (ENNReal.ofReal κ) R (Open.rounds low m h pt x fun h pt _ => k (h, pt)) →
      Doomed (ENNReal.ofReal κ) R ((bind low m h pt).bind k)
  | 0, _, _, _, hd => hd
  | m + 1, h, pt, _, hd => by
    intro c
    have hc : Pr (PMF.uniformOfFintype (E × E)) _ ≤ _ := hd c
    show Pr (PMF.uniformOfFintype E) {y | ¬ Doomed _ R ((bind low m _ _).bind k)} ≤ _
    rw [Pr_uniform_eq_chance] at hc ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have hc' := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)).1 hc
    refine le_trans ?_ hc'
    have e := chance_fst (B := E) {y : E | ∀ x, ¬ Doomed (ENNReal.ofReal κ) R (Open.rounds low m
      (c.1 + y * (h + c.2 + y * c.2)) (Function.update pt (low + m) y) x fun h pt _ => k (h, pt))}
    have h1 : chance {y : E | ¬ Doomed (ENNReal.ofReal κ) R ((bind low m (c.1 + y * (h + c.2 + y * c.2))
        (Function.update pt (low + m) y)).bind k)} ≤ chance {y : E | ∀ x, ¬ Doomed (ENNReal.ofReal κ) R
          (Open.rounds low m (c.1 + y * (h + c.2 + y * c.2)) (Function.update pt (low + m) y) x
            fun h pt _ => k (h, pt))} := chance_mono fun y hy x hx => hy (doomed_bind hκ low m _ _ x hx)
    have h2 : chance {d : E × E | d.1 ∈ {y : E | ∀ x, ¬ Doomed (ENNReal.ofReal κ) R
          (Open.rounds low m (c.1 + y * (h + c.2 + y * c.2)) (Function.update pt (low + m) y) x
            fun h pt _ => k (h, pt))}} ≤ chance {d : E × E | ¬ Doomed (ENNReal.ofReal κ) R
          (Open.rounds low m (c.1 + d.1 * (h + c.2 + d.1 * c.2)) (Function.update pt (low + m) d.1) d.2
            fun h pt _ => k (h, pt))} := chance_mono fun d hd => hd d.2
    rw [e] at h2
    exact_mod_cast h1.trans h2

/-- The table that a list of `2^n` values sends. -/
theorem sized_pt0 {n : ℕ} (fin : Fin (2 ^ n) → E) : ∀ u, 2 ^ n ≤ u → pt0 fin u = 0 := fun u hu => by
  simp [pt0, not_lt.2 hu]

/-- The gap of a table after the queries, as a polynomial in `gq`. -/
theorem gap_form {cm : ℕ → K} (hcm : Cantor cm) (c : Code) (t : ℕ) (hd : c.n + c.rate ≤ 32)
    (w : (ℕ → E) → E) (fold : (ℕ → E) → E) (word : ℕ → ℕ → E) (h : E) (T : ℕ → E)
    (xs : Fin t → Fin (2 ^ (c.n + c.rate))) (gq : E) :
    Open.val c.n (fun r => w r + rowsTerm cm c.n t (fun q => xs q) gq r) T +
             (h + rowsClaim t fold (fun q => word (xs q)) gq) =
      (Open.val c.n w T + h) + ∑ i : Fin t, gq ^ (t + 1 - i) * (enc c.n T (pts E cm (xs i)) + fold (word (xs i))) := by
  have hx : ∀ i : Fin t, ((xs i : ℕ)) < 2 ^ 32 :=
    fun i => (xs i).2.trans_le (Nat.pow_le_pow_right (by norm_num) hd)
  have e : Open.val c.n (rowsTerm cm c.n t (fun q => xs q) gq) T =
      ∑ i : Fin t, gq ^ (t + 1 - i) * enc c.n T (pts E cm (xs i)) := by
    simp only [Open.val, rowsTerm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← val_row hcm (hx i), Open.val, mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  rw [val_add, e, rowsClaim]
  simp only [mul_add, sum_add_distrib]
  ring

/-- The positions miss the rows on which a table agrees with a word, unless it agrees on `c.agree` rows. -/
theorem chance_miss (c : Code) {t : ℕ} (hq : t = c.queries) (Srows : Set (Fin (2 ^ (c.n + c.rate))))
    (hS : Srows.ncard < c.agree) :
    chance {xs : Fin t → Fin (2 ^ (c.n + c.rate)) | ∀ i, xs i ∈ Srows} ≤ c.miss := by
  subst hq
  rw [chance_pi, prod_const, card_univ, Fintype.card_fin, Code.miss]
  refine pow_le_pow_left₀ (chance_nonneg _) ?_ _
  rw [chance, Fintype.card_fin, Code.N]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_sub_one_of_lt hS)) (by positivity)

/-- The round of the positions and `gq`, for a family of tables of which one at most has `e = 0`. -/
theorem chance_queries {cm : ℕ → K} (hcm : Cantor cm) (c : Code) (hd : c.n + c.rate ≤ 32) (w : (ℕ → E) → E)
    (fold : (ℕ → E) → E) (word : ℕ → ℕ → E) (h : E) (hD : Dead (pts E cm) c 0 (fun x _ => fold (word x)) h w)
    (I : Set (ℕ → E)) {L : ℕ} (hI : I.encard ≤ L) (hI0 : ∀ T ∈ I, ∀ u, 2 ^ c.n ≤ u → T u = 0)
    (e : (ℕ → E) → E) (he : ∀ T ∈ I, ∀ T' ∈ I, e T = 0 → e T' = 0 → T = T') :
    chance {d : (Fin c.queries → Fin (2 ^ (c.n + c.rate))) × E | ∃ T ∈ I,
      Open.val c.n (fun r => w r + rowsTerm cm c.n c.queries (fun q => d.1 q) d.2 r) T +
        (h + rowsClaim c.queries fold (fun q => word (d.1 q)) d.2) + d.2 * e T = 0} ≤
      c.miss + (L * (c.queries + 1) : ℕ) / (Fintype.card E : ℚ) := by
  set t := c.queries
  let g₀ (T : ℕ → E) : E := Open.val c.n w T + h
  let δ (T : ℕ → E) (xs : Fin t → Fin (2 ^ (c.n + c.rate))) (i : Fin t) : E :=
    enc c.n T (pts E cm (xs i)) + fold (word (xs i))
  have hU : chance {xs : Fin t → Fin (2 ^ (c.n + c.rate)) | ∃ T ∈ I, e T = 0 ∧ g₀ T = 0 ∧ ∀ i, δ T xs i = 0} ≤
      c.miss := by
    by_cases hex : ∃ T ∈ I, e T = 0 ∧ g₀ T = 0
    · obtain ⟨T, hT, h1, h2⟩ := hex
      have hnot : ¬ InL (pts E cm) c 0 (fun x _ => fold (word x)) T := fun hin =>
        hD T hin (by simpa [g₀] using CharTwo.add_eq_zero.mp h2)
      let Srows : Set (Fin (2 ^ (c.n + c.rate))) := {x | enc c.n T (pts E cm x) = fold (word x)}
      have hS : Srows.ncard < c.agree := by
        by_contra hn
        refine hnot ⟨fun u hu => by simpa using hI0 T hT u hu, (not_lt.1 hn).trans (le_of_eq ?_)⟩
        congr 1
        ext x
        simp only [Srows, Set.mem_setOf_eq, pow_zero, Nat.lt_one_iff, forall_eq, Nat.mul_zero, Nat.add_zero]
        exact Iff.rfl
      refine le_trans (chance_mono ?_) (chance_miss c rfl Srows hS)
      rintro xs ⟨T', hT', h1', -, h3⟩ i
      obtain rfl := he T hT T' hT' h1 h1'
      exact CharTwo.add_eq_zero.mp (h3 i)
    · refine le_trans (chance_mono (B := ∅) ?_) (by rw [chance_empty]; unfold Code.miss; positivity)
      rintro xs ⟨T', hT', h1', h2', _⟩
      exact absurd ⟨T', hT', h1', h2'⟩ hex
  refine le_trans (chance_mono ?_) (chance_fst_or_snd_le _ (fun xs => {gq : E | ∃ T ∈ I,
      g₀ T + ∑ q ∈ range t, gq ^ (2 + t - 1 - q) * (if hq : q < t then δ T xs ⟨q, hq⟩ else 0) + gq * e T = 0})
    hU (by positivity) fun xs hxs => ?_)
  · rintro ⟨xs, gq⟩ ⟨T, hT, hz⟩
    refine Or.inr ⟨T, hT, ?_⟩
    rw [gap_form hcm c t hd w fold word h T xs gq] at hz
    have : ∑ i : Fin t, gq ^ (t + 1 - i) * δ T xs i =
        ∑ q ∈ range t, gq ^ (2 + t - 1 - q) * (if hq : q < t then δ T xs ⟨q, hq⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [dif_pos i.2, show 2 + t - 1 - (i : ℕ) = t + 1 - i by omega]
    show g₀ T + _ + _ = 0
    rw [← this]
    exact hz
  · have := chance_family I hI (fun T => {gq : E | g₀ T + ∑ q ∈ range t, gq ^ (2 + t - 1 - q) *
        (if hq : q < t then δ T xs ⟨q, hq⟩ else 0) + gq * e T = 0})
      (p := (t + 1 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun T hT => by
        refine chance_gq _ _ _ _ ?_
        by_contra hn
        push Not at hn
        exact hxs ⟨T, hT, hn.2.1, hn.1, fun i => by simpa [i.2] using hn.2.2 i i.2⟩
    refine le_trans (chance_mono fun gq hg => ?_) (this.trans (le_of_eq ?_))
    · exact hg
    · push_cast; ring

omit [CharP E 2] [Fintype E] in
theorem aff_rowsTerm' (cm : ℕ → K) (n t : ℕ) (xs : Fin t → ℕ) (gq : E) :
    AffOn (Set.Iio n) (rowsTerm cm n t xs gq) :=
  AffOn.sum _ fun _ _ => (AffOn.prod_range n fun b =>
    ((AffOn.const {b} 1).add (AffOn.coord b)).add ((AffOn.coord b).mul_const _)).const_mul _

theorem check_bind {T : Type} (b : Prop) [Decidable b] (p : Prot S) (f : S → Prot T) :
    (check b p).bind f = check b (p.bind f) := by
  unfold check
  split <;> rfl

theorem ground_bind {T : Type} {g : ℕ} {C : Type} [Fintype C] [Nonempty C] (f : C → Prot T) :
    (ground g C ret).bind f = ground g C f := by
  unfold ground draw
  exact congrArg (Prot.chal _ _) (funext fun c => check_bind _ _ _)

theorem pass_le {g : ℕ} (hg : g ≤ 56) : Iop.pass g = 1 / 2 ^ g := Open.pass_small hg

/-- **The boundaries keep doom.** If no table of the queried word's list meets the claim, each round leaves doom with
`κ` at most, and a doomed end refuses. -/
theorem boundaries_sound {cm : ℕ → K} (hcm : Cantor cm) (hκ : 0 ≤ κ) :
    ∀ (pows : List ℕ) (lvs : List Level) (i : ℕ) (R : Word' E) (ws : ℕ → ℕ → ℕ → E),
      Code.Ok { R.code with queries := 0 } → AffOn (Set.Iio R.code.n) R.w →
      BoundariesOk (Fintype.card E) κ pows lvs R.code →
      Dead (pts E cm) R.code 0 (fun x _ => R.fold (ws i x)) R.h R.w →
      Doomed (ENNReal.ofReal κ) (fun _ => True) ((boundaries cm i pows lvs R).tree ws)
  | [g], [], i, R, ws, hc, hw, hok, hD => by
    obtain ⟨hg, hl, h2, hd⟩ := hok
    intro fin
    show Doomed _ _ ((Iop.after (ground g _ ret) _).tree ws)
    rw [Local.tree_after, ground_bind]
    set T := pt0 fin
    have hq := chance_queries hcm R.code hd R.w R.fold (ws i) R.h hD {T} (L := 1) (by simp)
      (fun T' hT' => by rw [Set.mem_singleton_iff.1 hT']; exact sized_pt0 fin) (fun _ => 0)
      (fun a ha b hb _ _ => (Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm)
    refine doomed_ground_of (by omega) _ hq (by rw [pass_le hg, mul_one_div]; simpa using hl) fun d hdB => ?_
    show Doomed _ _ ((Iop.after (bind 0 _ _ 0) _).tree ws)
    rw [Local.tree_after]
    have haff := hw.add (aff_rowsTerm' cm R.code.n R.code.queries (fun q => d.1 q) d.2)
    refine doomed_bind hκ 0 _ _ 0 0 (rounds_plain (Set.univ : Set Unit) (L := 1) (by simp) haff (by simpa using h2)
      R.code.n (fun _ => T) _ 0 0 (fun _ _ e => hdB ⟨T, rfl, ?_⟩) fun h' pt' _ _ hne => ?_)
    · rw [val_mix haff] at e
      rw [e, mul_zero, add_zero, CharTwo.add_self_eq_zero]
    · show Doomed _ _ ((Iop.after (check _ (ret ())) _).tree ws)
      rw [Local.tree_after, check_bind]
      exact doomed_check.2 fun hc' => absurd hc'.2.2 (hne () trivial)
  | g :: gs, lv :: rest, i, R, ws, hc, hw, hok, hD => by
    rw [BoundariesOk] at hok
    obtain ⟨hg, hf1, hf2, hd, hc', hzd, hql, hfold, hnext⟩ := hok
    set c' := lv.code R.code.n
    intro m
    set ws' := Function.update ws (i + 1) m.1
    have hws : ws' i = ws i := Function.update_of_ne (by omega) _ _
    have hn : c'.n + lv.fold = R.code.n := by show R.code.n - lv.fold + lv.fold = _; omega
    have hL := inL_encard (E := E) hcm hc' lv.fold m.1
    have h0 : ∀ T ∈ {T | InL (pts E cm) c' lv.fold m.1 T}, ∀ u, 2 ^ R.code.n ≤ u → T u = 0 :=
      fun T hT u hu => hT.1 u (by rwa [hn])
    refine doomed_draw_of _ ((ood_parts R.code.n _ (by omega) _ hL h0).trans hzd) fun zd hzd' => ?_
    intro vd
    show Doomed _ _ ((Iop.after (ground g _ ret) _).tree ws')
    rw [Local.tree_after, ground_bind]
    have hD' : Dead (pts E cm) R.code 0 (fun x _ => R.fold (ws' i x)) R.h R.w := by rw [hws]; exact hD
    have hq := chance_queries hcm R.code hd R.w R.fold (ws' i) R.h hD' _ hL h0
      (fun T => Open.val R.code.n (oodTerm R.code.n zd 1) T + vd) fun T hT T' hT' e e' => by
        by_contra hne
        exact hzd' ⟨T, hT, T', hT', hne, (CharTwo.add_eq_zero.mp e).trans (CharTwo.add_eq_zero.mp e').symm⟩
    refine doomed_ground_of (by omega) _ hq (by rw [pass_le hg, mul_one_div]; exact hql) fun d hdB => ?_
    show Doomed _ _ ((Iop.after (bind _ _ _ 0) _).tree ws')
    rw [Local.tree_after]
    have haff : AffOn (Set.Iio R.code.n) (fun r => R.w r + rowsTerm cm R.code.n R.code.queries (fun q => d.1 q) d.2 r +
        oodTerm R.code.n zd d.2 r) :=
      (hw.add (aff_rowsTerm' cm _ _ _ _)).add (aff_oodTerm _ _ _)
    refine doomed_bind hκ _ _ _ 0 0 ((rounds_fold hcm hc' haff le_rfl ((add_zero _).trans_le hfold) lv.fold m.1 _ 0 ?_
      fun h' pt' _ hD'' => chance_le_of_none le_rfl fun x => ?_).2 hf1 0)
    · intro T hT e
      dsimp only at e
      rw [hn, val_mix haff, val_add, val_ood] at e
      refine hdB ⟨T, hT, ?_⟩
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination e + (R.h + d.2 * vd +
        rowsClaim R.code.queries R.fold (fun q => ws' i (d.1 q)) d.2) * h2
    · show Doomed _ _ ((Iop.after (check _ (ret ())) _).tree ws')
      rw [Local.tree_after, check_bind]
      refine doomed_check.2 fun _ => boundaries_sound hcm hκ gs rest (i + 1) _ ws' hc' (aff_mix haff _ pt') hnext ?_
      rw [show ws' (i + 1) = m.1 from Function.update_self ..]
      exact hD''
  | [], [], _, _, _, _, _, hok, _ | [], _ :: _, _, _, _, _, _, hok, _ | _ :: _ :: _, [], _, _, _, _, _, hok, _ =>
    hok.elim

/-- **The opening is sound.** -/
theorem open_sound : OpenSound := by
  intro K E _ _ _ _ _ _ β cm g q mp ids levels pows κ f c ws hcm ⟨hids, hk1, hc, h1, h2, hb⟩ hws hdead sl
  have hκ : 0 ≤ κ := (fold_nonneg _ _).trans h2
  show Doomed _ _ ((Iop.after (check _ (draw _ ret)) _).tree ws)
  rw [Local.tree_after, check_bind]
  refine doomed_check.2 fun hsl => ?_
  have hB := chance_family (listAt cm g ids f) (listAt_encard hcm g 0 mp hc ids f)
    (fun a => {ch : E × E | ringClaim β ch sl = ringClaim β ch (slices β g.logMsg g.kappa c.prow c.pcol a)})
    (p := (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E : ℚ)) (by positivity)
    fun a ha => ring_parts β fun e => hdead a ha ((point_holds β g c a).mpr (e ▸ hsl))
  refine doomed_draw_of _ (hB.trans (le_trans (le_of_eq ?_) h1)) fun ch hch => ?_
  · show ((⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).L : ℚ) * _ = _
    push_cast; ring
  show Doomed _ _ ((Iop.after (bind _ _ _ 0) _).tree ws)
  rw [Local.tree_after]
  have hw := aff_ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg c.prow fun b => c.pcol (b - g.logMsg))
  refine doomed_bind hκ _ _ _ 0 0 ((rounds_fold hcm hc hw le_rfl ((add_zero _).trans_le h2) g.kappa (wordE E ids f) _ 0 ?_
    fun h' pt' _ hD => chance_le_of_none le_rfl fun _ => ?_).2 hk1 0)
  · intro T hT e
    obtain ⟨a, ha, rfl⟩ := inL_group hcm g 0 mp hc hids f T hT
    refine hch ⟨a, ha, ?_⟩
    have e' : Open.val (g.logMsg + g.kappa) (fun r => ringWeight (g.logMsg + g.kappa) ch
        (Open.mix g.logMsg c.prow fun b => c.pcol (b - g.logMsg)) (Open.mix (g.logMsg + g.kappa) r 0))
        (flat E g.logMsg g.kappa a) = ringClaim β ch sl := e
    rw [val_mix hw, ← ringClaim_slices] at e'
    exact e'.symm
  · refine boundaries_sound hcm hκ pows levels 0 _ ws hc (aff_mix hw _ pt') hb fun T hT =>
      hD T (inL_congr (F := fun x _ => ∑ col ∈ ids, eqv g.kappa (drop g.logMsg pt') col * ws 0 x col)
        (fun x j _ => ?_) hT)
    exact (sum_congr rfl fun col hcol => by rw [hws x col hcol]).trans (ext_wordE hids f x _).symm

end Aggregate.Flat3
