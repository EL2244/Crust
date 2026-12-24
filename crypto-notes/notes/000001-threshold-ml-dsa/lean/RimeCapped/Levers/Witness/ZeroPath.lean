import RimeCapped.Levers.Witness.Honest
import RimeCapped.Levers.Proof.Plan
import RimeCapped.Levers.Proof.Pick
/-! # The path of zeros at any row that fits -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Real Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {κ : Choice}

theorem zero_coarse (F : Fit ρ κ) (A : Mat) : some 0 ∈ (ρ.coarse 0 ρ.Ns A 0 0).support := by
  obtain ⟨⟨v0, v1⟩, vB, vA, vW⟩ := F.variances
  change some 0 ∈ (PMF.bind _ fun z => PMF.bind _ fun x => PMF.pure ((every x).map (z, ·))).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨0, mem_each fun i => Gauss.mem_support_gauss (sqrt_pos.2 (by unfold var1; split_ifs <;> linarith)).ne' _ _, fun _ => some 0,
    mem_each fun p => ?_, by rw [every_some (fun _ => (0 : ℤ))]; rfl⟩
  rw [modq_zero, app_zero, sub_zero]
  exact zero_roundTo (by unfold byRow; split_ifs <;> linarith) ((F.coarse (0, ρ.Ns) (by simp)).1 p) _
theorem zero_nonce (F : Fit ρ κ) (A : Mat) : 0 ∈ (sure (ρ.coarse 0 ρ.Ns A 0 0)).support :=
  (mem_sure fun z => zero_coarse F A (le_zero_iff.1 (((ENNReal.le_tsum _).trans_eq (isSome_true _).symm).trans_eq z))).2 (zero_coarse F A)
theorem zero_finer (F : Fit ρ κ) (A : Mat) (I : ρ.Places) : some 0 ∈ (Row.finer 0 A 0 0 0 I).support := by
  obtain ⟨-, vB, vA, -⟩ := F.variances
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => some 0, mem_each fun p => ?_, every_some (fun _ => (0 : ℤ))⟩
  split_ifs with hp
  · refine (PMF.mem_support_map_iff _ _ _).2 ⟨some 0, ?_, rfl⟩
    rw [Prod.fst_zero, modq_zero, app_zero, sub_zero]
    have : 0 < ρ.VA - ρ.VB := by linarith
    refine zero_roundTo (by simp only [fineVar, sub_zero, zero_mul, one_mul]; exact div_pos (mul_pos vB this) (vB.trans vA)) (fun a => ?_) _
    refine le_of_pow_le_pow_left₀ ((card_places I).symm.trans_ne (card_ne_zero.2 ⟨p, hp⟩)) F.fine.1.le (le_trans ?_ (F.fine.2 0 (by simp) a))
    exact le_mul_of_one_le_left (pow_nonneg (normaliser_nonneg ..) _) (by norm_num)
  · exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem real_zero : real (0 : Pair) = 0 := by ext <;> simp [real]
theorem zero_theta (I : ρ.Places) (c : Challenge) : theta I c (real 0) 0 = -log ρ.M := by
  have z : ρ.shift c (real 0) = 0 := by
    rw [real_zero, shift, turn, Prod.fst_zero, Prod.snd_zero, scale_zero, scale_zero, smul_zero, smul_zero]; rfl
  simp only [theta, nu, z, Row.inner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_div, sum_const_zero, add_zero, sqrt_zero]
  norm_num
theorem check_of_rate {D : Draws ρ} (h : 0 < D.passRate) : ∃ s ∈ D.samples.support, ∃ x, ρ.check x s := by
  by_contra n
  refine h.ne' ((ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun r m k => ?_))))
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_ | x, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  · cases (PMF.mem_support_pure_iff _ _).1 m; cases k
  rw [Option.elim, if_neg fun c => n ⟨s, hs, x, c⟩] at m
  obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  cases (PMF.mem_support_pure_iff _ _).1 m'; cases k
theorem index_zero : (index 0 : ρ.Index) = 0 := funext fun p => by simp [index]
theorem beta_zero : beta (0 : ρ.Low) = 0 := funext fun i => by simp [beta]
theorem steps_zero (I : ρ.Places) : steps I 0 = 0 := funext fun i => sum_eq_zero fun p _ => by
  rcases Nat.eq_zero_or_pos ρ.dB with h | h
  · simp [h]
  · rw [Pi.zero_apply, zero_add, Int.ediv_eq_zero_of_lt (by positivity) (by omega), Int.cast_zero]
theorem position_zero (I : ρ.Places) : position 0 I 0 0 = 0 := funext fun p => by
  have : ((ρ.L'' / 2 : ℕ) : ZMod ρ.L'').val = ρ.L'' / 2 := ZMod.val_cast_of_lt (Nat.div_lt_self ρ.L''.pos one_lt_two)
  simp [position, this]
theorem high_zero : scaleUp (high 0) = 0 := funext fun i => by simp [scaleUp, high_form, modpm]
/-- If all candidates are fit, there is a pick. -/
theorem pick_all {cs : Fin ρ.G → Challenge} (h : ∀ n, ρ.Fits (cs n)) (hg : (ρ.g : ℕ) ≤ ρ.G) (hk : ρ.k ≤ ρ.g) (s u) : ∃ n, pick cs s u = some n := by
  refine numbers_rank.exists_among ?_ (u.2.trans_le hk)
  have e (n : Fin ρ.G) : earlier cs n = n := by simp only [earlier, h, and_true, filter_gt_eq_Iio, Fin.card_Iio]
  simp only [firsts, h, e, true_and, Fin.card_filter_val_lt, min_eq_right hg]

/-- On the matrix 0, with keys, nonces, refinements and pads 0 and a constant hash, the honest run signs. -/
theorem zero_signs (F : Fit ρ κ) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0) (k₅ : κ.d0 ≤ ρ.M⁻¹)
    (piece : 0 ∈ ρ.piece.support) {s} (hs : ∀ i, ∃ y ∈ s i, y.2 + ρ.fixed ∈ fits ρ) (check : ρ.check 0 s) (down : ∀ x s, ρ.check x s → ρ.check 0 s)
    {keys I o} (J : 0 < ρ.J) (sets : places (ρ := ρ) 0 0 keys = some I) (fit : ρ.Fits (sampleInBall o)) (admits : ρ.admits I (sampleInBall o - ρ.fixed))
    (hg : (ρ.g : ℕ) ≤ ρ.G) (moves : ∀ n, (∀ p, ρ.moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | ρ.moves I 0 n p ≠ 0} ≤ 55)
    {f} (short : ∀ e, size (ρ.off ((0, 0), 0) f e 0) < 524288 - 196) (room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns ∧ 0 < ρ.Q) :
    ∃ D : Draws ρ, D.Near κ ∧ ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid f msg) (Signed D 55 msg) := by
  obtain ⟨D, near, pc, s, s', rate, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong ρ κ k₁ k₂ k₃ k₄ {0}
  refine ⟨D, near, fun i gid msg => ?_⟩
  let a : Rho × Mat := (0, 0)
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (zero_nonce F a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (zero_finer F a.2)
  obtain ⟨u₀, m₃⟩ := (residue ρ.k).support_nonempty
  let C : (c : Cell ρ) → c.Ans D := fun
    | .token .. | .view .. | .file .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0) | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u
    | .rank .. => u₀
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have hC c : C c ∈ (c.law D).support := by
    rcases c with _ | _ | _ | _ | _ | _ | ⟨_, u, _⟩ | _ | _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · rw [Cell.law, s]; exact pd _
    · rw [Cell.law, s']; exact pd _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · fin_cases u; exacts [m₀, m₁, m₂]
    exacts [PMF.mem_support_uniformOfFintype _, m₃]
  let O := Ora.of (fun _ => o) C 0
  obtain ⟨l, hl, x, hx⟩ := check_of_rate (rate 0 piece _ hs check)
  have ms : some (0, [l]) ∈ (D.search 64).support := search_mem (pc ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨0, piece, rfl⟩) hl (down x l hx)
  have X : update (fun _ => (0 : Pair)) i 0 = fun _ => 0 := update_eq_self i _
  have im : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  have w : whole 0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  have key : ∑ l, image a.2 (whole (update (fun _ => (0 : Pair)) i 0 l)) = 0 := by simp only [X, w, im, sum_const_zero]
  have Y (B : Begun O.free a.2 gid (a, 0) f) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have R {B : Begun O.free a.2 gid (a, 0) f} {j e v r} (L : B.Lives j e v r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ v.2))
  have st (B : Begun O.free a.2 gid (a, 0) f) j e : B.sets j e = some (0, I) := by
    have z β : ρ.offsets (a, 0) f e β = 0 := by simp only [offsets, a, app_zero_mat, high_zero, scale_zero, sub_zero]
    rw [Begun.sets, B.low_sum]; simp only [offer, z, Y, im, index_zero, low_zero, sum_const_zero]
    exact congrArg (Option.map _) sets
  have pos {B : Begun O.free a.2 gid (a, 0) f} {j e r} (L : B.Lives j e (0, I) r) : B.pos j (0, I) r = 0 := by
    simp only [Begun.pos, Y, R L, im, index_zero, steps_zero, sum_const_zero, position_zero]
  have L : Lucky O.free 55 a (update (fun _ => 0) i 0) gid f msg 0 := by
    rw [X]
    refine ⟨fun l tk h => ?_, ⟨room.1, room.2.1, room.2.2, F.sizes.1⟩, fun B => ?_, fun B j e v r n L => ?_⟩
    · have : (every fun j => D.nonce a.2 (O.free.C (.draw tk 0 j))) = some 0 := every_eq_some.2 (funext fun j => h₀)
      rw [Ora.commit, this] at h; cases h
    · obtain ⟨e, v, r, L⟩ := B.lives (j := ⟨0, F.sizes.1.trans F.sizes.2.1⟩) ⟨⟨0, J⟩, by rw [st]; rfl⟩
        fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
      cases (st B _ e).symm.trans L.2.1
      refine ⟨⟨0, F.sizes.1.trans F.sizes.2.1⟩, fun l => ?_⟩
      obtain ⟨n, hn⟩ : ∃ n, B.choice (O.free.mu (.of a 0) msg) ⟨0, F.sizes.1.trans F.sizes.2.1⟩ (0, I) r = some n := pick_all (fun _ => fit) hg F.pick.1 _ _
      rw [L.ready, hn, Option.bind_some]
      refine congrArg Option.isSome (if_pos ⟨admits, ?_⟩)
      have M := F.orders.1
      rw [Y, R L, add_zero]
      refine h₂ _ (le_min (k₅.trans (inv_le_one_of_one_le₀ M.le)) (k₅.trans_eq ?_))
      exact ((congrArg exp (zero_theta I _)).trans (by rw [exp_neg, exp_log (by linarith)])).symm
    cases (st B _ e).symm.trans L.2.1
    have hw : candidate I 0 n = ρ.moves I 0 n := by
      funext p; rw [candidate, Pi.add_apply]; simp
    have z c u : reached (.of a 0) c u = 0 := by simp only [reached, PK.of, high_zero, a, app_zero_mat, scale_zero, sub_zero]
    have hb : highBits 0 = 0 := funext fun p => show useHint false 0 = 0 by decide +kernel
    have lo : beta (B.lo j) = 0 := by rw [B.low_sum]; simp only [Y, im, index_zero, low_zero, sum_const_zero, beta_zero]
    simp only [pos L, hw, lo, Y, w, Prod.fst_zero, scale_zero, add_zero, sum_const_zero]
    refine Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨short _, fun p => ?_, ?_⟩, rfl⟩⟩
    · simp only [combine, z, hb, Pi.zero_apply]
      rcases mem_insert.1 ((moves n).1 p) with h | h
      · rw [h]; decide +kernel
      · rw [mem_singleton.1 h]; decide +kernel
    · simpa only [combine, z, hb, weight, Pi.zero_apply, decide_eq_true_eq, ne_comm] using (moves n).2
  rw [← key] at L
  obtain ⟨u, c⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (((session D i 55 a (fun _ => 0) _ gid f msg).run fun _ => keyed _ gid).serve
    (answer D i a 0) (keyed _ gid))
  have c' := (can_crew (inp := (a, [l]))).2 ⟨fun _ => 0, fun _ => ⟨_, ms, rfl⟩, u, c, rfl⟩
  obtain ⟨log, k⟩ := relog [] (p := honest D i 55 gid f msg (a, [l])) (r := (u.1.1.getD nothing, u.2)) (by
    rw [honest, serve_map]; exact can_map.2 ⟨_, c', rfl⟩)
  have e : Ends O (answer D i) (honest D i 55 gid f msg) ⟨a, 0, _, _, log⟩ := ⟨[l], ms, k⟩
  obtain ⟨_, p, s⟩ := (signed_or e).resolve_left (L.gives rfl (crewed_of c).free)
  obtain ⟨b, hb⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (Signed D 55 msg ⟨a, 0, _, _, log⟩)
  exact odds_pos hC e (eq_true ((s _).eq _ hb ▸ p) ▸ hb)
/-- If all values b at scored places have one gain and scores within the bound, keys that count the places of a row give the first m places of each scored row. -/
theorem places_first (hm : ρ.m ≤ 256) {o : Vec 6 Fq} {x : ρ.Low} {keys : ρ.Keys} (k : ∀ p, (keys p).val = p.modNat.val) (s : ρ.score 0 = 0)
    (h : ∀ p, x p + (((o p).val + ρ.dA p / 2) / ρ.dA p : ℕ) = 0) :
    ∃ I, places o x keys = some I ∧ ∀ p, p ∈ I.1 ↔ Scored ρ.centred p.divNat ∧ p.modNat.val < ρ.m := by
  have one (p : Place) : #{p' : Place | p'.divNat = p.divNat ∧
      (ρ.nK : ℤ) * ρ.gain 0 - (keys p).val < (ρ.nK : ℤ) * ρ.gain 0 - (keys p').val} = p.modNat := by
    refine Eq.trans (congrArg card (filter_congr fun p' _ => and_congr_right fun _ => ?_)) ((card_row p.divNat (· < p.modNat)).trans ?_)
    · rw [sub_lt_sub_iff_left, Nat.cast_lt, k, k]; rfl
    · rw [filter_gt_eq_Iio, Fin.card_Iio]
  unfold places
  simp only [h, ZMod.val_zero, one, s, sum_const_zero]
  refine ⟨_, dif_pos ⟨Nat.zero_le _, fun r => ?_⟩, fun p => by simp only [mem_filter, mem_univ, true_and]⟩
  simp only [filter_filter]
  split_ifs with c
  · refine Eq.trans (congrArg card (filter_congr fun p _ => ?_)) ((card_row r fun k => k.val < ρ.m).trans ?_)
    · exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1 ▸ c, e.2⟩, e.1⟩⟩
    rw [Fin.card_filter_val_lt]; exact min_eq_right hm
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ e => c (e.2 ▸ e.1.1))
end RimeCapped.Levers.Wit
