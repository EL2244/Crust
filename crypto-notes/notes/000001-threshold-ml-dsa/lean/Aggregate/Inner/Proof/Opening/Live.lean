import Aggregate.Inner.Proof.Opening.CodeB
import Aggregate.Inner.Proof.Opening.LiveRounds

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open.Live

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

structure Hon (cm : ℕ → K) (R : Run E) (T : ℕ → E) : Prop where
  ok : R.code.Ok
  aff : AffOn (Set.Iio R.code.n) R.w
  sized : Sized R.code.n T
  claim : R.h = val R.code.n R.w T
  word : ∀ x < R.code.N, R.y x = enc R.code.n T (pts E cm x)

theorem val_add (n : ℕ) (w w' : (ℕ → E) → E) (T : ℕ → E) :
    val n (fun r => w r + w' r) T = val n w T + val n w' T := by
  simp only [val, add_mul, sum_add_distrib]

theorem val_const_mul (n : ℕ) (c : E) (w : (ℕ → E) → E) (T : ℕ → E) :
    val n (fun r => c * w r) T = c * val n w T := by
  simp only [val, mul_sum, mul_assoc]

theorem val_congr {n : ℕ} (w : (ℕ → E) → E) {T T' : ℕ → E} (h : ∀ u < 2 ^ n, T u = T' u) :
    val n w T = val n w T' :=
  sum_congr rfl fun u hu => by rw [h u (mem_range.1 hu)]

theorem enc_foldAll (low m : ℕ) (pt T : ℕ → E) (z : E) :
    enc low (foldAll low m pt T) z =
      ext m (fun j => enc low (fun k => T (k + 2 ^ low * j)) z) (drop low pt) := by
  simp only [enc, ext, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [foldAll, if_pos (mem_range.1 hu), sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem ext_foldAll (m : ℕ) (pt T : ℕ → E) : ext 0 (foldAll 0 m pt T) pt = ext m T pt := by
  have : drop 0 pt = pt := funext fun b => by simp [drop]
  simp [ext, foldAll, eqv, this]

theorem ext_zero_ne {T : ℕ → E} (hT : Sized 0 T) (h0 : T ≠ 0) (pt : ℕ → E) : ext 0 T pt ≠ 0 := by
  intro h
  apply h0
  funext u
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simpa [ext, eqv] using h
  · exact hT u hu

theorem val_rowsTerm {cm : ℕ → K} (hcm : Cantor cm) {R : Run E} {T : ℕ → E} (h : Hon cm R T)
    (t q₀ : ℕ) (fld : ℕ → ℕ) (gq : E) :
    val R.code.n (rowsTerm cm R.code t q₀ fld gq) T = rowsClaim R t q₀ fld gq := by
  have e : val R.code.n (rowsTerm cm R.code t q₀ fld gq) T = ∑ i ∈ range R.code.queries,
      gq ^ (2 + t - 1 - (q₀ + i)) * val R.code.n (fun r => ∏ b ∈ range R.code.n,
        (1 + r b + r b * algebraMap K E (cm (R.code.pos i (fld (q₀ + i)) >>> b)))) T := by
    simp only [val, rowsTerm, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring
  rw [e, rowsClaim]
  refine sum_congr rfl fun i hi => ?_
  have hp := pos_lt h.ok (mem_range.1 hi) (fld (q₀ + i))
  have h32 : R.code.N ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h.ok.2.2.2.2.2.1
  rw [val_row hcm (lt_of_lt_of_le hp h32), h.word _ hp]

theorem boundary_table {cm : ℕ → K} (hcm : Cantor cm) {R : Run E} {T : ℕ → E} (h : Hon cm R T)
    (h0 : T ≠ 0) {G : Option (Run E)} (hG : ∀ g ∈ G, ∃ T', Hon cm g T') (zj : E) :
    ∃ U, Sized (total R G) U ∧ U ≠ 0 ∧ ∀ fld gq, (afterQueries cm R (joining R G) zj fld gq).1 =
      val (total R G) (afterQueries cm R (joining R G) zj fld gq).2 U := by
  rcases hJ : joining R G with _ | g
  · have e : total R G = R.code.n := by simp [total, hJ]
    rw [e]
    refine ⟨T, h.sized, h0, fun fld gq => ?_⟩
    simp only [afterQueries]
    rw [val_add, val_rowsTerm hcm h, h.claim]
  · have hg : g ∈ G ∧ g.code.n = R.code.n := by
      cases G with
      | none => simp [joining] at hJ
      | some g' =>
        simp only [joining, Option.filter] at hJ
        split_ifs at hJ with h
        · cases hJ; exact ⟨rfl, by simpa using h⟩
    obtain ⟨T', hT'⟩ := hG g hg.1
    have e : total R G = R.code.n + 1 := by simp [total, hJ]
    rw [e]
    refine ⟨fun u => if u < 2 ^ R.code.n then T u else T' (u - 2 ^ R.code.n), fun u hu => ?_,
      fun hz => h0 ?_, fun fld gq => ?_⟩
    · have h2 : 2 ^ (R.code.n + 1) = 2 ^ R.code.n + 2 ^ R.code.n := by rw [pow_succ]; omega
      show (if u < 2 ^ R.code.n then T u else T' (u - 2 ^ R.code.n)) = 0
      rw [if_neg (by omega)]
      exact hT'.sized _ (by rw [hg.2]; omega)
    · funext u
      by_cases hu : u < 2 ^ R.code.n
      · simpa [hu] using congrFun hz u
      · exact h.sized u (not_lt.1 hu)
    · have a0 := h.aff.add (aff_rowsTerm cm R.code (R.code.queries + g.code.queries) 0 fld gq)
      have a1 := (hT'.aff.const_mul zj).add
        (aff_rowsTerm cm g.code (R.code.queries + g.code.queries) R.code.queries fld gq)
      have r1 := val_rowsTerm hcm hT' (R.code.queries + g.code.queries) R.code.queries fld gq
      have c1 := hT'.claim
      rw [hg.2] at a1 r1 c1
      simp only [afterQueries]
      rw [val_join a0 a1, val_congr _ (T' := T) (fun u hu => if_pos hu),
        val_congr (T := fun u => if u + 2 ^ R.code.n < 2 ^ R.code.n then T (u + 2 ^ R.code.n)
          else T' (u + 2 ^ R.code.n - 2 ^ R.code.n)) _ (T' := T') (fun u _ => by simp),
        val_add, val_add, val_const_mul, val_rowsTerm hcm h, r1, ← c1, ← h.claim]
      ring

theorem ok_pow {Q : ℕ} {κ : ℚ} {pow : ℕ → ℕ} {l : ℕ} {lvs : List Level} {c : Code}
    {G : Option Code} {before : ℚ} (h : BoundariesOk Q κ pow l lvs c G before) : pow l ≤ 56 := by
  unfold BoundariesOk at h
  exact h.1

theorem ok_cons {Q : ℕ} {κ : ℚ} {pow : ℕ → ℕ} {l : ℕ} {lv : Level} {rest : List Level} {R : Run E}
    {G : Option (Run E)} {before : ℚ}
    (h : BoundariesOk Q κ pow l (lv :: rest) R.code (G.map Run.code) before) :
    lv.fold ≤ total R G ∧ (lv.code (total R G)).Ok ∧ ∃ b, BoundariesOk Q κ pow (l + 1) rest
      (lv.code (total R G)) ((if (joining R G).isSome then none else G).map Run.code) b := by
  have hJ : ((G.map Run.code).filter fun g => g.n = R.code.n).isSome = (joining R G).isSome := by
    cases G with
    | none => rfl
    | some g => by_cases hn : g.code.n = R.code.n <;> simp [joining, Option.filter, hn]
  unfold BoundariesOk at h
  obtain ⟨-, -, -, h1, h2, -, -, -, h3⟩ := h
  rw [hJ] at h1 h2 h3
  have e : (if (joining R G).isSome then none else G).map Run.code =
      if (joining R G).isSome then none else G.map Run.code := by split_ifs <;> rfl
  rw [e]
  exact ⟨h1, h2, _, h3⟩

theorem allowed_of {R : Run E} {G : Option (Run E)} {low m : ℕ} {pt : ℕ → E}
    (hm : low + m = total R G) (h1 : 1 ≤ m)
    (h : ∀ b, low ≤ b → b < low + m → pt b ≠ 0 ∧ pt b ≠ 1) : Allowed R G low pt :=
  ⟨fun _ => (h _ (by omega) (by omega)).2, fun b a c => (h b a (by omega)).1⟩

variable [Fintype E]

theorem queries_live {S : Type} {R : S → Prop} {δ : ℚ} (hδ : 0 ≤ δ) {g : ℕ} (hg : g ≤ 56)
    (h : δ < 1 / 2 ^ g) (t : ℕ) (k : (ℕ → ℕ) → E → Prot S)
    (hk : ∀ fld gq, ¬ Doomed (ENNReal.ofReal δ) R (k fld gq)) :
    ¬ Doomed (ENNReal.ofReal δ) R (queries g t k) := by
  refine Complete.nd_ground (by omega) Set.univ hδ ?_ fun d _ => hk _ _
  rw [Complete.chance_univ, mul_one, pass, Nat.div_eq_of_lt (by omega : g < 64),
    Nat.mod_eq_of_lt (by omega : g < 64)]
  convert h using 1
  simp only [eighths, List.getD_cons_zero, pow_add]
  field_simp
  norm_num

theorem draw_live {S C : Type} [Fintype C] [Nonempty C] {R : S → Prop} {δ : ℚ} (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (k : C → Prot S)
    (hk : ∀ c, ¬ Doomed (ENNReal.ofReal δ) R (k c)) : ¬ Doomed (ENNReal.ofReal δ) R (draw C k) := by
  refine Complete.nd_draw Set.univ hδ ?_ fun c _ => hk c
  rw [Complete.chance_univ]
  have : (0 : ℚ) ≤ 3 / (Fintype.card E : ℚ) := by positivity
  linarith

theorem boundaries_live {cm : ℕ → K} (hcm : Cantor cm) {κ δ : ℚ} (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (pow : ℕ → ℕ) :
    ∀ (lvs : List Level) (l : ℕ) (R : Run E) (G : Option (Run E)) (zj : E) (before : ℚ)
      (T : ℕ → E), BoundariesOk (Fintype.card E) κ pow l lvs R.code (G.map Run.code) before →
      (∀ l' ≤ l + lvs.length, δ < 1 / 2 ^ pow l') → Hon cm R T → T ≠ 0 →
      (∀ g ∈ G, ∃ T', Hon cm g T') →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (boundaries cm pow l lvs R G zj)
  | [], l, R, G, zj, before, T, hok, hp, h, h0, hG => by
    obtain ⟨U, hU, hU0, hval⟩ := boundary_table hcm h h0 hG zj
    rw [boundaries]
    refine Complete.nd_send U (queries_live hδ (ok_pow hok) (hp l (by omega)) _ _ fun fld gq => ?_)
    have hw := aff_afterQueries cm R G zj fld gq h.aff fun g hg => (hG g hg).elim fun _ a => a.aff
    have hn : 3 ≤ R.code.n := h.ok.1
    have ht : 1 ≤ total R G := by unfold total; omega
    have := rounds_live (R := fun _ : Unit => True) hδ hQ 0 hw (fun h' pt _ =>
      check (Allowed R G 0 pt ∧ ext (total R G) U pt ≠ 0 ∧
        (afterQueries cm R (joining R G) zj fld gq).2 pt * ext (total R G) U pt = h') (ret ()))
      (total R G) 0 0 U (by rwa [zero_add]) fun pt' _ _ hb hz => by
        refine Complete.nd_check ⟨allowed_of (zero_add _) ht hb, ?_, ?_⟩ Complete.nd_ret_true
        · rw [← ext_foldAll]
          exact ext_zero_ne (sized_foldAll _ _ _ _) (hz hU0) _
        · rw [val_zero, ext_foldAll]
    rw [zero_add, val_mix hw, ← hval] at this
    exact this
  | lv :: rest, l, R, G, zj, before, T, hok, hp, h, h0, hG => by
    obtain ⟨U, hU, hU0, hval⟩ := boundary_table hcm h h0 hG zj
    obtain ⟨hf, hc, b', hok'⟩ := ok_cons hok
    have hf1 : 1 ≤ lv.fold := by
      unfold BoundariesOk at hok
      exact hok.2.2.1
    have hs : total R G - lv.fold + lv.fold = total R G := Nat.sub_add_cancel hf
    rw [boundaries]
    refine Complete.nd_send (fun x j => enc (total R G - lv.fold)
      (fun k => U (k + 2 ^ (total R G - lv.fold) * j)) (pts E cm x)) ?_
    refine draw_live hδ hQ _ fun zd => ?_
    refine Complete.nd_send (val (total R G) (oodTerm (total R G) zd 1) U) ?_
    refine queries_live hδ (ok_pow hok) (hp l (by omega)) _ _ fun fld gq => ?_
    have hw := (aff_afterQueries cm R G zj fld gq h.aff
      fun g hg => (hG g hg).elim fun _ a => a.aff).add (aff_oodTerm (total R G) zd gq)
    have hood : val (total R G) (oodTerm (total R G) zd gq) U =
        gq * val (total R G) (oodTerm (total R G) zd 1) U := by
      rw [← val_const_mul]
      simp only [val, oodTerm, one_mul]
    have hstart : (afterQueries cm R (joining R G) zj fld gq).1 +
        gq * val (total R G) (oodTerm (total R G) zd 1) U =
        val (total R G - lv.fold + lv.fold) (fun r =>
          (fun r => (afterQueries cm R (joining R G) zj fld gq).2 r + oodTerm (total R G) zd gq r)
            (mix (total R G - lv.fold + lv.fold) r 0)) U := by
      rw [hs, val_mix hw, val_add, hood, ← hval]
    dsimp only
    rw [hstart]
    refine rounds_live hδ hQ _ hw _ lv.fold 0 0 U (by rwa [hs]) fun pt' zj' _ hb hz => ?_
    refine Complete.nd_check (allowed_of hs hf1 hb) ?_
    refine boundaries_live hcm hδ hQ pow rest (l + 1) _ _ zj' b'
      (foldAll (total R G - lv.fold) lv.fold pt' U) hok'
      (fun l' hl' => hp l' (by simp only [List.length_cons]; omega))
      ⟨hc, aff_mix hw _ pt', sized_foldAll _ _ _ _, rfl, fun x _ => (enc_foldAll _ _ _ _ _).symm⟩
      (hz hU0) fun g hg => hG g ?_
    split_ifs at hg
    · simp at hg
    · exact hg

theorem flat_ne_zero {g : Group} {ids : Finset ℕ} (hids : ids ⊆ range (2 ^ g.kappa)) {a : Tab K}
    (ha : On g ids a) (h0 : a ≠ 0) : flat E g.logMsg g.kappa a ≠ 0 := by
  intro hz
  apply h0
  funext col k
  by_cases h : col ∉ ids ∨ 2 ^ g.logMsg ≤ k
  · exact ha col k h
  · push Not at h
    have hc : col < 2 ^ g.kappa := mem_range.1 (hids h.1)
    have hlt : 2 ^ g.logMsg * col + k < 2 ^ (g.logMsg + g.kappa) := by
      calc 2 ^ g.logMsg * col + k < 2 ^ g.logMsg * col + 2 ^ g.logMsg := by omega
        _ = 2 ^ g.logMsg * (col + 1) := by ring
        _ ≤ 2 ^ g.logMsg * 2 ^ g.kappa := Nat.mul_le_mul_left _ hc
        _ = _ := (pow_add _ _ _).symm
    have := congrFun hz (2 ^ g.logMsg * col + k)
    simp only [flat, if_pos hlt, split_div h.2, split_mod h.2, Pi.zero_apply] at this
    exact (algebraMap K E).injective (by simpa using this)

theorem switch_live {S : Type} {R : S → Prop} {δ : ℚ} (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K)
    (g : Group) (q mp : ℕ) (hc : (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).Ok) {ids : Finset ℕ}
    (hids : ids ⊆ range (2 ^ g.kappa)) {a f : Tab K} (ha : On g ids a) (hf : Commits cm g ids a f)
    (pr pc : ℕ → E) (k : Run E → E → Prot S)
    (hk : ∀ (Rn : Run E) x T, Rn.code = ⟨g.logMsg, g.rate, q, g.agree, mp⟩ → Hon cm Rn T →
      (a ≠ 0 → T ≠ 0) → ¬ Doomed (ENNReal.ofReal δ) R (k Rn x)) :
    ¬ Doomed (ENNReal.ofReal δ) R (switch β ⟨g.logMsg, g.rate, q, g.agree, mp⟩ g.kappa ids f pr pc
      (slices β g.logMsg g.kappa pr pc a) k) := by
  unfold switch
  refine draw_live hδ hQ _ fun ch => ?_
  have hw := aff_ringWeight (g.logMsg + g.kappa) ch (mix g.logMsg pr fun b => pc (b - g.logMsg))
  dsimp only
  rw [ringClaim_slices, ← val_mix hw 0]
  refine rounds_live hδ hQ _ hw _ g.kappa 0 0 _ (fun u hu => by simp [flat, not_lt.2 hu])
    fun pt' x _ _ hz => ?_
  refine hk _ x (foldAll g.logMsg g.kappa pt' (flat E g.logMsg g.kappa a)) rfl
    ⟨hc, aff_mix hw _ pt', sized_foldAll _ _ _ _, rfl, fun x hx => ?_⟩
    fun h0 => hz (flat_ne_zero hids ha h0)
  show ∑ col ∈ ids, eqv g.kappa (drop g.logMsg pt') col * algebraMap K E (f x col) =
    enc g.logMsg _ (pts E cm x)
  rw [enc_foldAll, ← ext_wordE hids, ext, ext]
  refine sum_congr rfl fun col hcol => ?_
  congr 1
  have e : enc g.logMsg (fun k => flat E g.logMsg g.kappa a (k + 2 ^ g.logMsg * col)) (pts E cm x) =
      algebraMap K E (enc g.logMsg (a col) (cm x)) := by
    rw [← enc_map (algebraMap K E), enc, enc]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    have hlt : 2 ^ g.logMsg * col + u < 2 ^ (g.logMsg + g.kappa) := by
      calc 2 ^ g.logMsg * col + u < 2 ^ g.logMsg * col + 2 ^ g.logMsg := by omega
        _ = 2 ^ g.logMsg * (col + 1) := by ring
        _ ≤ 2 ^ g.logMsg * 2 ^ g.kappa := Nat.mul_le_mul_left _ (mem_range.1 hcol)
        _ = _ := (pow_add _ _ _).symm
    rw [add_comm u]
    simp only [flat, if_pos hlt, split_div hu', split_mod hu', pts]
  rw [e, wordE]
  split_ifs with hm
  · rw [hf x hx col hm]
  · have : enc g.logMsg (a col) (cm x) = 0 :=
      sum_eq_zero fun u _ => by rw [ha col u (Or.inl hm), zero_mul]
    rw [this, map_zero]

end Aggregate.Iop.Inner.Open.Live

namespace Aggregate.Iop.Inner.Open

open Aggregate.Iop.Inner.Open.Live

theorem open_live : OpenLiveStmt := by
  intro K E _ _ _ _ _ _ β cm P κ δ a hcm hP hδ hQ hp ha h0 b f₀ f₁ c cs hb hf₀ hf₁ hc hcs
  obtain ⟨i₀, i₁, -, -, c₀, c₁, -, -, -, -, hok⟩ := hP
  unfold opening
  refine Complete.nd_send (slices β P.g₀.logMsg P.g₀.kappa c.prow c.pcol a) ?_
  refine Complete.nd_check ((point_holds β P.g₀ c a).1 hc) ?_
  refine switch_live hδ hQ β cm P.g₀ P.q₀ P.mp₀ c₀ i₀ ha hf₀ _ _ _ fun R u T hR hT hT0 => ?_
  have hw := aff_alignW P.g₁ cs u
  have hstart : ∑ t : Fin 9, u ^ (t : ℕ) * (cs t).val =
      val (0 + (6 + P.g₁.kappa + P.g₁.logMsg))
        (fun r => alignW P.g₁ cs u (mix (0 + (6 + P.g₁.kappa + P.g₁.logMsg)) r 0))
        (fun v => if v < 2 ^ (6 + P.g₁.kappa + P.g₁.logMsg) then bitsTab E β P.g₁.kappa b v
          else 0) := by
    rw [zero_add, val_mix hw, Live.val_congr _ (T' := bitsTab E β P.g₁.kappa b) fun v hv => if_pos hv,
      val_align]
    exact Finset.sum_congr rfl fun t _ => by rw [← show claimVal β P.g₁ (cs t) b = _ from hcs t]
  rw [hstart]
  refine rounds_live hδ hQ 0 hw _ _ 0 0 _ (fun v hv => if_neg (by rw [zero_add] at hv; omega))
    fun pt _ _ _ _ => ?_
  refine Complete.nd_send (slices β P.g₁.logMsg P.g₁.kappa (drop (6 + P.g₁.kappa) pt)
    (drop 6 pt) b) (Complete.nd_check ?_ ?_)
  · rw [val_zero, ext_foldAll, ← ext_bitsTab]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by simp only [if_pos (Finset.mem_range.1 hv)]
  · refine switch_live hδ hQ β cm P.g₁ P.q₁ P.mp₁ c₁ i₁ hb hf₁ _ _ _ fun G zj T' hG hT' _ => ?_
    refine boundaries_live (κ := κ) hcm hδ hQ P.pow P.levels 0 R (some G) zj
      (P.c₁.fold (Fintype.card E)) T ?_
      (fun l hl => hp l (by omega)) hT (hT0 h0) fun g hg => ⟨T', by cases hg; exact hT'⟩
    rw [Option.map_some, hR, hG]
    exact hok

end Aggregate.Iop.Inner.Open
