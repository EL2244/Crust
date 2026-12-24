import RimeCapped.Witness.Honest
/-! # The path of zeros at any row that fits -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Real Common Row
variable {ρ : Row} {κ : Choice}

theorem zero_coarse (F : Fit ρ κ) (A : Mat) : some 0 ∈ (ρ.coarse 0 ρ.NA A 0 0).support := by
  obtain ⟨v1, vB, vA⟩ := F.variances
  change some 0 ∈ (PMF.bind _ fun z => PMF.bind _ fun x => PMF.pure ((every x).map (z, ·))).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨0, mem_each fun _ => Gauss.mem_support_gauss (sqrt_pos.2 (by linarith)).ne' _ _, fun _ => some 0, mem_each fun p => ?_,
    by rw [every_some (fun _ => (0 : ℤ))]; rfl⟩
  rw [modq_zero, app_zero, sub_zero]
  exact zero_roundTo (by linarith) (F.coarse (0, ρ.NA) (by simp)).1 _
theorem zero_nonce (F : Fit ρ κ) (A : Mat) : 0 ∈ (sure (ρ.coarse 0 ρ.NA A 0 0)).support :=
  (mem_sure fun z => zero_coarse F A (le_zero_iff.1 (((ENNReal.le_tsum _).trans_eq (isSome_true _).symm).trans_eq z))).2 (zero_coarse F A)
theorem zero_finer (F : Fit ρ κ) (A : Mat) (I : Places ρ.m) : some 0 ∈ (Row.finer 0 A 0 0 0 I).support := by
  obtain ⟨v1, vB, vA⟩ := F.variances
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => some 0, mem_each fun p => ?_, every_some (fun _ => (0 : ℤ))⟩
  split_ifs with hp
  · refine (PMF.mem_support_map_iff _ _ _).2 ⟨some 0, ?_, rfl⟩
    rw [Prod.fst_zero, modq_zero, app_zero, sub_zero]
    have : 0 < ρ.VA - ρ.VB := by linarith
    refine zero_roundTo (by simp only [fineVar, sub_zero, zero_mul, one_mul]; exact div_pos (mul_pos vB this) (vB.trans vA)) (fun a => ?_) _
    refine le_of_pow_le_pow_left₀ ((card_places I).symm.trans_ne (card_ne_zero.2 ⟨p, hp⟩)) F.fine.1.le (le_trans ?_ (F.fine.2 0 (by simp) a))
    exact le_mul_of_one_le_left (pow_nonneg (normaliser_nonneg ..) _) (by norm_num)
  · exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem zero_theta (I : Places ρ.m) (c : Challenge) : theta I c (real 0) 0 = -log ρ.M := by
  have z : ρ.shift c (real 0) = 0 := by
    have : real 0 = 0 := Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
    rw [this, shift, turn, Prod.fst_zero, Prod.snd_zero, scale_zero, scale_zero, smul_zero, smul_zero]; rfl
  simp only [theta, nu, z, Row.inner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_div, sum_const_zero, add_zero, sqrt_zero]
  norm_num
theorem app_zero_mat (v : Vec 5 Fq) : Mat.app 0 v = 0 := by funext p; simp [Mat.app, ringMul]
theorem check_of_rate {D : Draws ρ} (h : 0 < D.passRate) : ∃ s ∈ D.samples.support, ∃ x, ρ.check x s := by
  by_contra n
  refine h.ne' ((ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun r m k => ?_))))
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_ | x, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  · cases (PMF.mem_support_pure_iff _ _).1 m; cases k
  rw [Option.elim, if_neg fun c => n ⟨s, hs, x, c⟩] at m
  obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  cases (PMF.mem_support_pure_iff _ _).1 m'; cases k
/-- On the matrix 0, with keys, nonces, refinements and pads 0, the honest run signs. -/
theorem zero_signs (F : Fit ρ κ) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0) (k₅ : κ.d0 ≤ ρ.M⁻¹)
    (piece : 0 ∈ ρ.piece.support) {s} (hs : ∀ i, ∃ y ∈ s i, y.2 ∈ Ball) (check : ρ.check 0 s) (down : ∀ x s, ρ.check x s → ρ.check 0 s)
    {keys I o} (J : 0 < ρ.J) (sets : ∀ e, places (ρ := ρ) 0 0 keys e = some I) (admits : ρ.admits I (sampleInBall o))
    (short : ∀ e, size (ρ.offset e) < 524288 - 196) (room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns ∧ 0 < ρ.Q) :
    ∃ D : Draws ρ, D.Near κ ∧ ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid msg) (Signed D 55 msg) := by
  obtain ⟨D, near, pc, s, s', rate, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong ρ κ k₁ k₂ k₃ k₄ {0}
  refine ⟨D, near, fun i gid msg => ?_⟩
  let a : Rho × Mat := (0, 0)
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (zero_nonce F a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (zero_finer F a.2)
  let C : (c : Cell ρ) → c.Ans D := fun
    | .token .. | .view .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0) | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have hC c : C c ∈ (c.law D).support := by
    rcases c with _ | _ | _ | _ | _ | _ | ⟨_, u, _⟩
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · rw [Cell.law, s]; exact pd _
    · rw [Cell.law, s']; exact pd _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    fin_cases u; exacts [m₀, m₁, m₂]
  let O := Ora.of (fun _ => o) C 0
  obtain ⟨l, hl, x, hx⟩ := check_of_rate (rate 0 piece _ hs check)
  have ms : some (0, [l]) ∈ (D.search 64).support := search_mem (pc ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨0, piece, rfl⟩) hl (down x l hx)
  have X : update (fun _ => (0 : Pair)) i 0 = fun _ => 0 := update_eq_self i _
  have Y (B : Begun O.free a.2 gid) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have R {B : Begun O.free a.2 gid} {j e I r} (L : B.Lives j e I r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ I))
  have im : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  have st (B : Begun O.free a.2 gid) j e : B.sets j e = some I := by
    rw [Begun.sets, B.low_sum]; simp only [Y, im, index_zero, low_zero, sum_const_zero]; exact sets e
  have L : Lucky O.free 55 a (update (fun _ => 0) i 0) gid msg := by
    rw [X]
    refine ⟨fun l tk h => ?_, ⟨room.1, room.2.1, room.2.2, F.sizes.1⟩, fun B => ?_, fun B j e I r L => ?_⟩
    · have : (every fun j => D.nonce a.2 (O.free.C (.draw tk 0 j))) = some 0 := every_eq_some.2 (funext fun j => h₀)
      rw [Ora.commit, this] at h; cases h
    · obtain ⟨e, I', r, L⟩ := B.lives (j := ⟨0, F.sizes.1.trans F.sizes.2.1⟩) ⟨⟨0, J⟩, by rw [st]; rfl⟩
        fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
      cases (st B _ e).symm.trans L.2.1
      refine ⟨_, e, I, r, L, fun l _ => ⟨admits, ?_⟩⟩
      have M := F.orders.1
      rw [Y, R L, add_zero]
      refine h₂ _ (le_min (k₅.trans (inv_le_one_of_one_le₀ M.le)) (k₅.trans_eq ?_))
      exact ((congrArg exp (zero_theta I _)).trans (by rw [exp_neg, exp_log (by linarith)])).symm
    have w : whole 0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    have hw : B.w j e I r = highBits 0 := by
      simp only [Begun.w, Y, R L, im, index_zero, steps_zero, sum_const_zero]
      funext p
      have : ((ρ.L'' / 2 : ℕ) : ZMod ρ.L'').val = ρ.L'' / 2 := ZMod.val_cast_of_lt (Nat.div_lt_self ρ.L''.pos one_lt_two)
      simp only [highs, moved, a, app_zero_mat, Pi.zero_apply, zero_add, this, sub_self, sum_const_zero, ZMod.val_zero]
      show _ = useHint false 0
      rw [show useHint false 0 = 0 by decide +kernel]; norm_num
    have z c u : reached (.of a 0) c u = 0 := by
      have : scaleUp (high 0) = 0 := by simpa [show Common.low 0 = 0 from funext fun _ => rfl, modq_zero] using scaleUp_high_add_low 0
      simp only [reached, PK.of, this, a, app_zero_mat, scale_zero, sub_zero]
    simp only [hw, Y, w, im, Prod.fst_zero, Prod.snd_zero, scale_zero, add_zero, sum_const_zero]
    refine Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨short e, hint_of_near (by rw [z]; simp [size, centred]), ?_⟩, rfl⟩⟩
    simp [combine, z, weight]
  obtain ⟨u, c⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (((session D i 55 a (fun _ => 0) _ gid msg).run fun _ => keyed _ gid).serve
    (answer D i a 0) (keyed _ gid))
  have c' := (can_crew (inp := (a, [l]))).2 ⟨fun _ => 0, fun _ => ⟨_, ms, rfl⟩, u, c, rfl⟩
  obtain ⟨log, k⟩ := relog [] (p := honest D i 55 gid msg (a, [l])) (r := (u.1.1.getD nothing, u.2)) (by
    rw [honest, serve_map]; exact can_map.2 ⟨_, c', rfl⟩)
  have e : Ends O (answer D i) (honest D i 55 gid msg) ⟨a, 0, _, _, log⟩ := ⟨[l], ms, k⟩
  obtain ⟨_, p, s⟩ := (signed_or e).resolve_left (L.gives rfl (crewed_of c).free)
  obtain ⟨b, hb⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (Signed D 55 msg ⟨a, 0, _, _, log⟩)
  exact odds_pos hC e (eq_true ((s _).eq _ hb ▸ p) ▸ hb)
/-- If all values b are one value within the bound on scores, keys that count the places of a row give the first m places. -/
theorem places_first (hm : ρ.m ≤ 256) {A x e b} {keys : ρ.Keys} (k : ∀ p, (keys p).val = p.modNat.val) (s : 1536 * ρ.score b ≤ ρ.S0)
    (h : ∀ p, x p + ((moved A e p + ρ.dA / 2) / ρ.dA : ℕ) = b) : ∃ I, places A x keys e = some I ∧ ∀ p, p ∈ I.1 ↔ p.modNat.val < ρ.m := by
  have one (p : Place) : #{p' : Place | p'.divNat = p.divNat ∧
      (ρ.nK : ℤ) * ρ.gain b - (keys p).val < (ρ.nK : ℤ) * ρ.gain b - (keys p').val} = p.modNat := by
    refine Eq.trans (congrArg card (filter_congr fun p' _ => and_congr_right fun _ => ?_)) ((card_row p.divNat (· < p.modNat)).trans ?_)
    · rw [sub_lt_sub_iff_left, Nat.cast_lt, k, k]; rfl
    · rw [filter_gt_eq_Iio, Fin.card_Iio]
  unfold places
  simp only [h, one]
  refine ⟨_, dif_pos ⟨by simpa using s, fun r => ?_⟩, fun p => by simp only [mem_filter, mem_univ, true_and]⟩
  simp only [filter_filter]
  refine Eq.trans (congrArg card (filter_congr fun p _ => and_comm)) ((card_row r fun k => k.val < ρ.m).trans ?_)
  rw [Fin.card_filter_val_lt]; exact min_eq_right hm
end RimeCapped.Wit
