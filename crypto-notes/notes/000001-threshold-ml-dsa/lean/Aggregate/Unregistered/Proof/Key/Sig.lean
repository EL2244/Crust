import Aggregate.Circuit.Proof.Slot.Final
import Aggregate.Unregistered.Proof.Key.Ren
import Aggregate.Unregistered.Statement.Key.Sig

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Unregistered.Sig

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem pair_rows : pairCirc.genRows = pairUp (ands []) := by simp only [pairCirc]
theorem pair_units : pairCirc.units = pair0 ++ [u1 []] ++ pair2 ++ u3 := by simp only [pairCirc]
theorem pair_tl : pairCirc.tl = tl := by simp only [pairCirc]

theorem pair_ands (z : ℕ → W) (h : pairCirc.check z) : ∀ x ∈ ands [], x.Ok z := by
  have h2 := h.2
  rw [pair_rows] at h2
  exact (pairUp_ok z (ands [])).1 h2

theorem pair_parts (z : ℕ → W) (h : pairCirc.check z) :
    (u1 []).Ok tl z ∧ (∀ u ∈ pair2, u.Ok tl z) ∧ (∀ u ∈ u3, u.Ok tl z) := by
  have hu := h.1
  rw [pair_units, pair_tl] at hu
  exact ⟨hu _ (by simp), fun u hu' => hu u (by simp [hu']), fun u hu' => hu u (by simp [hu'])⟩

theorem pair2_length : pair2.length = 7 := by
  unfold pair2; exact length_sponge _ _ _ _ (by simp)

theorem pair_ct (z : ℕ → W) (hu2 : ∀ u ∈ pair2, u.Ok tl z) :
    Shake.shake256 (bytesToBits (trB z ++ w1B z)) 48 = ctB z := by
  have lmu : (trB z).length = 8 * 8 := wbytes_length _ _ _
  have lw1 : (w1B z).length = 8 * 96 := by rw [w1B, lanesBytes_length]
  have hlen : (trB z ++ w1B z).length = 832 := by rw [List.length_append, lmu, lw1]
  unfold pair2 at hu2
  have := sponge_shake tl 2 ((List.range 8).map (fun l => wd (trW l)) ++ (List.range 96).map w1x) (trB z ++ w1B z) z
    (by rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range, hlen])
    (fun k hk i hi _ => by
      refine congrArg (fun v => BitVec.getLsbD v i) ?_
      by_cases hk8 : k < 8
      · rw [getD_words z _ 8 _ k hk8, Shake.laneOf_append _ _ lmu k, if_pos hk8]; rfl
      · rw [getD_rest z _ 8 _ k (by omega), Shake.laneOf_append _ _ lmu k, if_neg hk8]
        have hk' : k - 8 < 96 := by
          rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range] at hk
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some,
          Option.getD_some, eval_w1x, w1B, Shake.laneOf_lanesBytes _ hk'])
    (by rw [hlen]; exact hu2) (show 48 ≤ 136 by norm_num)
  rw [this, show (48 : ℕ) = 8 * 6 from rfl, Shake.lanesBytes_take _ (by norm_num), ctB, wbytes]
  refine Shake.lanesBytes_congr fun l _ => ?_
  rw [Shake.nBlocks, hlen]
  rfl

theorem pair_sib (z : ℕ → W) (h : pairCirc.check z) :
    ∃ c, sibCap Shake.shake256 264 (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c := by
  obtain ⟨hu1, -, hu3⟩ := pair_parts z h
  obtain ⟨h0, hcol, hspc, hsign, -⟩ := ands_split [] z (pair_ands z h)
  have hs := row0_sel [] z (fun x hx => h0 x (by simp [hx]))
  rw [sw26, if_neg (by simp)] at hs
  obtain ⟨hsel, -, -⟩ := sel_rows z (fun x hx => h0 x (by simp [hx]))
  obtain ⟨c, hc, hp⟩ := sib_sound8 sL sL_nodup z (fun x hx => h0 x (List.mem_append_right _ hx)) hcol hspc hsign
  refine ⟨c, ?_, hp⟩
  have hA := slot_absorb z hu3
  have h47 := unit_out (u1 []) tl z (u1_rc []) hu1
  rw [u1_t0] at h47
  have hinp : (u1 []).inp z = state tl z tXof := by
    rw [u1_inp]
    funext x y s
    have hl25 : (Circ.lane x y).val < 25 := (Circ.lane x y).isLt
    rw [hsel _ hl25, hs, pick0, state_apply]
    split_ifs with h17
    · rw [sw_hi [] (by simp) _ (by omega) (by omega)]; simp
    · simp
  rw [hinp] at h47
  rw [sibCap, shake256_264, ← hA, ← h47, ← hc]
  refine congrArg Ball.sampleInBall ?_
  rw [show (33 : ℕ) = 17 + 16 from rfl, lanesBytes_add]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z l (by omega), if_pos hl]
    rfl
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z (17 + l) (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
    rfl

theorem pair_sound (z : ℕ → W) (h : pairCirc.check z) :
    (∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0) ∧
    (∀ w, Agrees z w →
      ctB z = Shake.shake256 (bytesToBits (trB z ++ w1Encode fun k n => useHint (hB z k n) (w k n))) 48) ∧
    (∃ c, sibCap Shake.shake256 264 (ctB z) = some c ∧
      ∀ n : Fin 256, posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1)) ∧
    weight (hB z) ≤ ω := by
  obtain ⟨h0, -, -, -, hb3⟩ := ands_split [] z (pair_ands z h)
  obtain ⟨hdec, hcnt⟩ := b3_split z hb3
  obtain ⟨-, hu2, -⟩ := pair_parts z h
  have hglue := glueAnds_ok z (fun x hx => h0 x (by simp [hx]))
  obtain ⟨c, hc1, hc2⟩ := pair_sib z h
  refine ⟨glue_xk z hglue, fun w hw => ?_, ⟨c, hc1, decodeOk z c hdec hc2⟩, ?_⟩
  · rw [← w1B_eq z hglue w hw]; exact (pair_ct z hu2).symm
  · rw [← hintCount_eq]; exact countOk z hcnt

theorem sigAt_high (j : ℕ) (h : 6416 ≤ j) : sigAt j = j := by
  unfold sigAt
  simp only
  rw [if_neg (by omega), if_neg (by omega)]

theorem sigAt_state (l t : ℕ) (hl : l < 25) (ht : t < 240) : sigAt (l * 256 + t) = l * 256 + sigStep t := by
  unfold sigAt
  simp only
  rw [if_pos (by omega), if_pos (by omega), show (l * 256 + t) / 256 = l by omega, show (l * 256 + t) % 256 = t by omega]

theorem sponge_t0 (u0 : ℕ) (lanes : List WordExpr) (u : Call) (hu : u ∈ spongeUnits tl u0 lanes) :
    u.rc.length = 24 ∧ ∃ b < (spongeUnits tl u0 lanes).length, u.t0 = 24 * (u0 + b) := by
  rw [spongeUnits_length]
  simp only [spongeUnits, List.mem_map, List.mem_range] at hu
  obtain ⟨b, hb, rfl⟩ := hu
  exact ⟨rfl, b, hb, rfl⟩

theorem unit_starts (u : Call) (hu : u ∈ pairCirc.units) : u.rc.length = 24 ∧ ∃ k < 10, u.t0 = 24 * k := by
  rw [pair_units] at hu
  simp only [List.mem_append, List.mem_singleton] at hu
  rcases hu with ((hu | rfl) | hu) | hu
  · obtain ⟨h1, b, hb, h2⟩ := sponge_t0 _ _ u hu
    rw [spongeUnits_length] at hb
    simp only [List.length_append, List.length_map, List.length_range] at hb
    exact ⟨h1, 0 + b, by omega, h2⟩
  · exact ⟨rfl, 1, by omega, rfl⟩
  · obtain ⟨h1, b, hb, h2⟩ := sponge_t0 _ _ u hu
    have h7 := pair2_length
    unfold pair2 at h7
    exact ⟨h1, 2 + b, by omega, h2⟩
  · obtain ⟨h1, b, hb, h2⟩ := sponge_t0 _ _ u hu
    have h1' := u3_length
    unfold u3 at h1'
    exact ⟨h1, 9 + b, by omega, h2⟩

theorem sig_check (z : ℕ → W) : sigCirc.check z ↔ pairCirc.check (z ∘ sigAt) := by
  unfold sigCirc
  refine Ren.check_ren pairCirc 8 sigStep sigAt z fun u hu r hr l hl => ?_
  obtain ⟨h24, k, hk, ht⟩ := unit_starts u hu
  rw [pair_tl, show (2 : ℕ) ^ tl = 256 from rfl, show (2 : ℕ) ^ 8 = 256 from rfl, ht,
    sigAt_state l _ hl (by omega)]
  unfold sigStep
  split_ifs <;> omega

theorem lb_eq : lb = 7168 := rfl

section Same
variable (z : ℕ → W)

theorem at_high (j : ℕ) (h : 6416 ≤ j) : (z ∘ sigAt) j = z j := by rw [Function.comp_apply, sigAt_high j h]

theorem jN_eq (k n : ℕ) : jN (z ∘ sigAt) k n = jN z k n := by
  unfold jN; rw [at_high z _ (by unfold jw; rw [lb_eq]; omega)]
theorem mN_eq (k n : ℕ) : mN (z ∘ sigAt) k n = mN z k n := by
  unfold mN; rw [at_high z _ (by unfold mw; rw [lb_eq]; omega)]
theorem xB_eq : xB (z ∘ sigAt) = xB z := by funext k n; unfold xB; rw [mN_eq]
theorem kP_eq : kP (z ∘ sigAt) = kP z := by funext k n; unfold kP; rw [mN_eq, jN_eq]
theorem hB_eq : hB (z ∘ sigAt) = hB z := by funext k n; unfold hB; rw [mN_eq]
theorem pos_eq : posBit (z ∘ sigAt) = posBit z := by
  funext n; unfold posBit; rw [at_high z _ (by unfold cBase; rw [lb_eq]; omega)]
theorem neg_eq : negBit (z ∘ sigAt) = negBit z := by
  funext n; unfold negBit; rw [at_high z _ (by unfold cBase; rw [lb_eq]; omega)]
theorem agrees_eq : Agrees (z ∘ sigAt) = Agrees z := by funext w; unfold Agrees; rw [kP_eq, xB_eq]

theorem mu_eq : trB (z ∘ sigAt) = muIn z := by
  unfold trB muIn wbytes
  refine Shake.lanesBytes_congr fun l _ => ?_
  rw [at_high z _ (by unfold trW; rw [lb_eq]; omega)]
  rw [show trW l = 28 * 256 + 16 * 63 + l by unfold trW; rw [lb_eq]; omega]

theorem ct_eq : ctB (z ∘ sigAt) = ctOut z := by
  unfold ctB ctOut wbytes
  refine Shake.lanesBytes_congr fun l hl => ?_
  have e : sigAt (st l tCt) = l * 256 + 223 := sigAt_state l 215 (by omega) (by omega)
  rw [Function.comp_apply, e]

end Same

end Aggregate.Circuit.Unregistered.Sig

namespace Aggregate.Circuit.Unregistered

theorem sig_sound : SigSound := by
  intro z h
  obtain ⟨h1, h2, h3, h4⟩ := Sig.pair_sound _ ((Sig.sig_check z).1 h)
  rw [Sig.xB_eq, Sig.kP_eq] at h1
  rw [Sig.agrees_eq, Sig.ct_eq, Sig.mu_eq, Sig.hB_eq] at h2
  rw [Sig.ct_eq, Sig.pos_eq, Sig.neg_eq] at h3
  rw [Sig.hB_eq] at h4
  exact ⟨h1, h2, h3, h4⟩

end Aggregate.Circuit.Unregistered
