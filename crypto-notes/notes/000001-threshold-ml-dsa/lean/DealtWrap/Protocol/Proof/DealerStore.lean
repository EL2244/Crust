import DealtWrap.Protocol.Proof.DealerState
/-! # The dealer writes the entry of an attempt -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096

section Draws
variable {ι A X R : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype X] [Fintype R] [AddCommGroup A] [AddCommGroup X]
  [AddCommGroup R]
/-- The shares of an attempt, from the correction, the sum `ξ` and the shares that are left free. -/
theorem mean_tryShares {star : ι} {s : Finset ι} (hs : star ∈ s) (known : (A × X) × R) (c : X → R) (ψ : (ι → (A × X) × R) → ℝ≥0∞) :
    mean (unif (ι → (A × X) × R)) ψ = mean (unif R) fun cor => mean (unif (ι → X)) fun xi => mean (unif X) fun ξ =>
      mean (unif (ι → A × R)) fun W => ψ (update (fun i => (((W i).1, xi i), (W i).2)) star
        (((known.1.1 + ∑ i ∈ s, (W i).1, ξ), c ξ) - (known + (0, cor) + ∑ i ∈ s.erase star, (((W i).1, xi i), (W i).2)))) := by
  let raw (xi : ι → X) (W : ι → A × R) (i : ι) : (A × X) × R := (((W i).1, xi i), (W i).2)
  let φ (V : ι → (A × X) × R) (y : A × X) (cor : R) : ℝ≥0∞ := ψ (update V star ((y, c y.2) - (known + (0, cor) + ∑ i ∈ s.erase star, V i)))
  rw [mean_star star (fun V (y : (A × X) × R) => (y.1, c y.1.2) - (known + (0, y.2) + ∑ i ∈ s.erase star, V i))
    (fun V => triangle (fun y : A × X => c y.2) ..),
    mean_bijective (A := (ι → X) × (ι → A × R)) (f := fun u => raw u.1 u.2) (bijective_iff_has_inverse.2
      ⟨fun V => (fun i => (V i).1.2, fun i => ((V i).1.1, (V i).2)), fun _ => rfl, fun _ => rfl⟩), mean_unif_prod]
  have swap (xi ξ cor) := mean_swap (fun W : ι → A × R => (W star).1) (fun W b => update W star (b, (W star).2)) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun k : A => k) (fun _ b => b) (fun _ _ => rfl) (fun _ _ => rfl) (fun W k => φ (raw xi W) (k, ξ) cor)
    (fun W b => funext fun k => congrArg ψ (by
      have e (l) (hl : l ≠ star) : raw xi (update W star (b, (W star).2)) l = raw xi W l := by simp only [raw, update_of_ne hl]
      rw [sum_congr rfl fun l hl => e l (ne_of_mem_erase hl)]
      funext l
      by_cases c : l = star
      · subst c; rw [update_self, update_self]
      · rw [update_of_ne c, update_of_ne c, e l c]))
    (fun W => known.1.1 + ∑ i ∈ s, (W i).1) (fun W => known.1.1 + ∑ i ∈ s.erase star, (W i).1) fun W b => by
      rw [← add_sum_erase _ _ hs, update_self, sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]]
      abel
  simp only [mean_const] at swap
  rw [mean_comm (unif R)]
  refine congrArg (mean _) (funext fun xi => ?_)
  simp only [mean_unif_prod]
  calc _ = mean (unif R) fun cor => mean (unif X) fun ξ => mean (unif _) fun W => mean (unif A) fun k => φ (raw xi W) (k, ξ) cor := by
        refine (congrArg (mean _) (funext fun W => (congrArg (mean _) (funext fun k => mean_comm ..)).trans
          ((mean_comm ..).trans (congrArg (mean _) (funext fun cor => mean_comm ..))))).trans ?_
        exact (mean_comm ..).trans (congrArg (mean _) (funext fun cor => mean_comm ..))
    _ = _ := congrArg (mean _) (funext fun cor => congrArg (mean _) (funext fun ξ => swap xi ξ cor))
end Draws

variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {a : Slot S}
attribute [local irreducible] check lock onVec onDig setValues Drawn.of
theorem five_reads {β : Type} {T U : Table S} {kw κ} (h : ¬ U.Met a kw κ) (hV : ∀ ct, U (.digV a ct) = T (.digV a ct))
    (w : Vec 5 ℤ → Text 1536 4) (v : Vec 5 ℤ → Text 1536 19)
    (f : Vec 5 ℤ → Text 1536 4 → Text 1536 19 → Dig → β) (φ : β × Table S → ℝ≥0∞) :
    mean (lawWith tab (call (Oracle.stream a κ) >>= fun m => call (Oracle.padW a kw) >>= fun pW => call (Oracle.padV a kw) >>= fun pV =>
      call (Oracle.digV a (v m + pV)) >>= fun dV => call (Oracle.dig a kw (w m + pW) dV) >>= fun dg => pure (f m pW pV dg)) U) φ =
    mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ctW => mean (unif _) fun ctV => mean (readLaw (.digV a ctV) T) fun dV =>
      mean (unif Dig) fun dg => φ (f m (ctW - w m) (ctV - v m) dg, U.five a kw κ m (ctW - w m) ctW (ctV - v m) ctV dV dg) := by
  simp only [Table.Met, not_or, not_not, not_exists] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  rw [mean_lawWith_call_seq, tab_none h4, mean_map]
  refine congrArg (mean _) (funext fun m => ?_)
  rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans h1), mean_map,
    ← mean_unif_equiv (Equiv.addLeft (w m))]
  refine congrArg (mean _) (funext fun pW => ?_)
  rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans h2)), mean_map,
    ← mean_unif_equiv (Equiv.addLeft (v m))]
  refine congrArg (mean _) (funext fun pV => ?_)
  rw [mean_lawWith_call_seq, tab_eq (T := T) ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
    ((update_of_ne (by nofun) ..).trans (hV _)))), mean_map]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  refine congrArg (mean _) (funext fun dV => ?_)
  rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
    ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans (h3 _ _))))), mean_map]
  exact congrArg (mean _) (funext fun dg => mean_pure ..)
theorem Inv.taken_le (i : Inv g N k j) : mean (unif Dig) (fun d => ind (d ∈ j.1.Taken)) ≤ N * 2⁻¹ ^ 512 := by
  refine (mean_in_set _).trans (mul_le_mul' ?_ ?_)
  · exact (ENat.toENNReal_le.2 (le_self_add.trans i.room)).trans_eq (ENat.toENNReal_coe N)
  · rw [card_Dig, ENNReal.inv_pow]
/-- The dealer's own draws and the hidden values of an attempt. -/
theorem mean_tryHid (φ : K → Vec 6 ℤ → Vec 6 (ZMod 16) → Vec 5 ℤ → Vec 5 (ZMod M) → (Party S → Bits × K) → ℝ≥0∞) :
    (mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u => mean (boxInt 5 (-288) 575) fun m =>
      mean (unif _) fun ξ => mean (unif _) fun W => φ κ m' u m ξ W) =
    mean (unif (TryHid S)) fun ht => φ ht.1.1 ht.1.2.masks.2 ht.1.2.2.2 ht.1.2.masks.1 ht.1.2.2.1 ht.2 := by
  have := mean_bijective (A := K × Vec 6 (Fin 18) × Vec 6 (ZMod 16) × Vec 5 (Fin 576) × Vec 5 (ZMod M) × (Party S → Bits × K))
    (B := TryHid S) (f := fun u => ((u.1, (u.2.2.2.1, u.2.1), u.2.2.2.2.1, u.2.2.1), u.2.2.2.2.2))
    (bijective_iff_has_inverse.2 ⟨fun ht => (ht.1.1, ht.1.2.1.2, ht.1.2.2.2, ht.1.2.1.1, ht.1.2.2.1, ht.2), fun _ => rfl, fun _ => rfl⟩)
    fun ht => φ ht.1.1 ht.1.2.masks.2 ht.1.2.2.2 ht.1.2.masks.1 ht.1.2.2.1 ht.2
  rw [this]
  simp only [mean_unif_prod, boxInt, PMF.monad_map_eq_map, mean_map]
  rfl

/-- The simulator's draws for an entry. -/
def outer (a : Slot S) (T : Table S) (φ : Text 1536 4 → Text 1536 19 → Dig → Dig → K → (Party S → Vec 5 (ZMod M)) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif _) fun ctW => mean (unif _) fun ctV => mean (readLaw (.digV a ctV) T) fun dV => mean (unif Dig) fun dg =>
    mean (unif K) fun cor => mean (unif _) fun xi => φ ctW ctV dV dg cor xi
theorem pull {α : Type} (T : Table S) (p : PMF α)
    (φ : α → Text 1536 4 → Text 1536 19 → Dig → Dig → K → (Party S → Vec 5 (ZMod M)) → ℝ≥0∞) :
    mean p (fun y => outer a T (φ y)) = outer a T fun ctW ctV dV dg cor xi => mean p fun y => φ y ctW ctV dV dg cor xi :=
  (mean_comm ..).trans (congrArg (mean _) (funext fun _ => (mean_comm ..).trans (congrArg (mean _) (funext fun _ =>
    (mean_comm ..).trans (congrArg (mean _) (funext fun _ => (mean_comm ..).trans (congrArg (mean _) (funext fun _ =>
      (mean_comm ..).trans (congrArg (mean _) (funext fun _ => mean_comm ..))))))))))

theorem answers_store (a : Slot S) (known) : Answers (.store a known) := by
  intro g N good k j i F F' one H
  have entries (h) : (j.real g h).1.entries a = (j.spot h a).map (·.real g) := rfl
  rcases set : j.1.sets a.1 with _ | G
  · refine both_idle i H none (fun h => ?_) (by simp only [simulate, set])
    simp only [answer, sets_real, set, Option.map_none]
  rcases new : j.1.stores a with _ | x₀
  swap
  · refine both_idle i H none (fun h => ?_) (by simp only [simulate, set, new])
    simp only [answer, sets_real, entries, Ideal.spot, Ideal.ring, set, new, Option.map_some, Option.bind_some]
  let T := j.1.table
  let x (ctW ctV dV dg cor xi) : Stored S := ⟨known + (0, cor), ctW, ctV, dV, dg, 0, 0, xi, none, 0⟩
  let next (ctW ctV dV dg cor xi) : Ideal S := j.withStore a (x ctW ctV dV dg cor xi)
  let bad : ℝ≥0∞ := mean (unif Bits) fun kw => mean (unif K) fun κ => ind (T.Met a kw κ)
  have star := (i.sets _ G set).star
  have right : mean (idealHost g (.store a known) j) F' =
      outer a T fun ctW ctV dV dg cor xi => F' (some (ctW, ctV, dg, cor), next ctW ctV dV dg cor xi) := by
    rw [mean_idealHost, outer]
    simp only [simulate, set, new]
    refine (mean_lawWith_sample_seq ..).trans ?_
    rw [mean_unif_prod]
    refine congrArg (mean _) (funext fun ctW => ?_)
    rw [mean_unif_prod]
    refine congrArg (mean _) (funext fun ctV => ?_)
    rw [mean_unif_prod]
    refine Eq.trans (congrArg (mean _) (funext fun dg => (congrArg (mean _) (funext fun cor => ?_)).trans (mean_comm ..))) (mean_comm ..)
    refine (mean_lawWith_sample_seq ..).trans (Eq.trans (congrArg (mean _) (funext fun xi => ?_)) (mean_comm ..))
    rw [mean_lawWith_seq, low_look, tab_eq (T := T) rfl, mean_map, mean_map]
    exact congrArg (mean _) (funext fun dV => mean_pure ..)
  have left (h) : mean (realHost g (.store a known) (j.real g h)) F ≤ (outer a T fun ctW ctV dV dg cor xi => mean (unif (TryHid S)) fun ht =>
      F (some (ctW, ctV, dg, cor), (next ctW ctV dV dg cor xi).real g (h.putTry a ht))) + bad := by
    let p : Ring S := ⟨G, j.1.log.vector a.1, h.1 a.1⟩
    have e2 : (j.real g h).1.sets a.1 = some (p.real g) := by rw [sets_real, set]; rfl
    have e3 : (j.real g h).1.entries a = none := by rw [entries, unspotted new]; rfl
    have met (kw κ) : (j.real g h).2.Met a kw κ ↔ T.Met a kw κ := by
      simp only [Table.Met, Ideal.real, Ideal.dealt, unspotted new, Option.bind_none, Option.none_or, T]
    let sum (sh : Party S → TryShare) := known + ∑ l ∈ honest G.members, sh l
    let d (m' u m ξ) : Drawn := .of g.A (Gyre.Online.maskSample g.A (m, m')) ξ u
    let tW (e : Drawn) : Text 1536 4 := .of 4 fun l => (e.w1 l).val
    let tV (e : Drawn) : Text 1536 19 := .of 19 fun l => (e.V l).val / 16
    let c (κ : K) (dg : Dig) (ξ : Vec 5 (ZMod M)) : K := κ + onVec (h.1 a.1).1.1 ξ + onDig (h.1 a.1).1.2.1 dg
    let φ (κ m' u m ctW ctV dV dg) (sh : Party S → TryShare) : ℝ≥0∞ := let e := d m' u m (sum sh).1.2
      F (some (ctW, ctV, dg, c κ dg (sum sh).1.2 - (sum sh).2),
        { (j.real g h).1 with entries := update (j.real g h).1.entries a (some ⟨sh, dg, m, e⟩) },
        (j.real g h).2.five a (sum sh).1.1 κ m (ctW - tW e) ctW (ctV - tV e) ctV dV dg)
    have split : mean (realHost g (.store a known) (j.real g h)) F ≤
        (mean (unif _) fun sh => mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u =>
          mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ctW => mean (unif _) fun ctV => mean (readLaw (.digV a ctV) T) fun dV =>
            mean (unif Dig) fun dg => φ κ m' u m ctW ctV dV dg sh) +
        mean (unif _) fun sh => mean (unif K) fun κ => ind (T.Met a (sum sh).1.1 κ) := by
      rw [mean_realHost]
      simp only [answer, e2, e3]
      rw [← mean_add]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun sh _ => ?_)
      rw [← mean_add]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun κ _ => ?_)
      by_cases b : T.Met a (sum sh).1.1 κ
      · exact (mean_le_one _ fun _ => one _).trans ((ind_pos b).ge.trans le_add_self)
      refine le_add_right (le_of_eq ((mean_lawWith_sample_seq ..).trans (congrArg (mean _) (funext fun m' =>
        (mean_lawWith_sample_seq ..).trans (congrArg (mean _) (funext fun u => ?_))))))
      refine (five_reads (T := T) (mt (met _ κ).1 b) (fun _ => rfl) (fun m => tW (d m' u m (sum sh).1.2))
        (fun m => tV (d m' u m (sum sh).1.2)) (fun m pW pV dg => let e := d m' u m (sum sh).1.2
          ((some (tW e + pW, tV e + pV, dg, c κ dg (sum sh).1.2 - (sum sh).2) : (Call.store a known).Reply),
            ({ (j.real g h).1 with entries := update (j.real g h).1.entries a (some ⟨sh, dg, m, e⟩) } : State S)))
          fun r => F (r.1.1, r.1.2, r.2)).trans ?_
      refine congrArg (mean _) (funext fun m => congrArg (mean _) (funext fun ctW => congrArg (mean _) (funext fun ctV =>
        congrArg (mean _) (funext fun dV => congrArg (mean _) (funext fun dg => ?_)))))
      show F (some (tW (d m' u m (sum sh).1.2) + (ctW - tW (d m' u m (sum sh).1.2)),
        tV (d m' u m (sum sh).1.2) + (ctV - tV (d m' u m (sum sh).1.2)), dg, _), _) = _
      rw [add_sub_cancel, add_sub_cancel]
    refine split.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · let raw (xi : Party S → Vec 5 (ZMod M)) (W : Party S → Bits × K) (l : Party S) : TryShare := (((W l).1, xi l), (W l).2)
      let sh (κ dg cor xi ξ) (W : Party S → Bits × K) : Party S → TryShare := update (raw xi W) G.star
        (((known.1.1 + ∑ l ∈ honest G.members, (W l).1, ξ), c κ dg ξ) - (known + (0, cor) + ∑ l ∈ (honest G.members).erase G.star, raw xi W l))
      calc _ = mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u => mean (boxInt 5 (-288) 575) fun m =>
            outer a T fun ctW ctV dV dg cor xi => mean (unif _) fun ξ => mean (unif _) fun W =>
              φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) := by
            refine (mean_comm ..).trans (congrArg (mean _) (funext fun κ => (mean_comm ..).trans (congrArg (mean _) (funext fun m' =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun u => (mean_comm ..).trans (congrArg (mean _) (funext fun m =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun ctW => (mean_comm ..).trans (congrArg (mean _) (funext fun ctV =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun dV => (mean_comm ..).trans (congrArg (mean _) (funext fun dg =>
              ?_))))))))))))))))
            exact mean_tryShares star known (c κ dg) _
        _ = outer a T fun ctW ctV dV dg cor xi => mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u =>
            mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ξ => mean (unif _) fun W =>
              φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) := by simp only [pull]
        _ = _ := by
          refine congrArg (outer a T) (funext fun ctW => funext fun ctV => funext fun dV => funext fun dg => funext fun cor =>
            funext fun xi => (mean_tryHid _).trans (congrArg (mean _) (funext fun ht => ?_)))
          let s : Spot S := ⟨p, x ctW ctV dV dg cor xi, fun _ => none, ht.1.2, ht⟩
          have kw : s.kw = known.1.1 + ∑ l ∈ honest G.members, (ht.2 l).1 :=
            congrArg (· + ∑ l ∈ honest G.members, (ht.2 l).1) (add_zero known.1.1)
          have share : sh ht.1.1 dg cor xi ht.1.2.2.1 ht.2 = s.share g := funext fun l => by
            simp only [sh]
            rw [update_apply, ← kw]
            rfl
          have total : sum (sh ht.1.1 dg cor xi ht.1.2.2.1 ht.2) = ((s.kw, ht.1.2.2.1), c ht.1.1 dg ht.1.2.2.1 - cor) := by
            rw [kw]; exact sum_star star ..
          rw [i.store_real set new]
          simp only [φ]
          rw [total, share]
          dsimp only
          rw [sub_sub_cancel]
          rfl
    · rw [mean_free star known fun y : Bits × Vec 5 (ZMod M) => mean (unif K) fun κ => ind (T.Met a y.1 κ), mean_unif_prod]
      simp only [mean_const, bad]
  have i' : Inv g N (k + 2) j := i.mono _ _ _ (by show k + 2 ≤ k + 5; omega)
  have main : (mean (unif (Hid S)) fun h => outer a T fun ctW ctV dV dg cor xi => mean (unif (TryHid S)) fun ht =>
      F (some (ctW, ctV, dg, cor), (next ctW ctV dV dg cor xi).real g (h.putTry a ht))) ≤
      mean (idealHost g (.store a known) j) F' + after j a + (N * 2⁻¹ ^ 512 + N * 2⁻¹ ^ 512) := by
    rw [right, pull, add_assoc, outer, outer]
    refine le_trans (mean_mono _ fun ctW _ => ?_) (mean_add_const ..).le
    refine le_trans (mean_mono _ fun ctV _ => ?_) (mean_add_const ..).le
    have clash : mean (readLaw (.digV a ctV) T) (fun dV => ind (T (.digV a ctV) = none ∧ dV ∈ j.1.Taken)) ≤ N * 2⁻¹ ^ 512 := by
      rcases r : T (.digV a ctV) with _ | v
      · rw [readLaw, tab_none r, mean_map, mean_map]
        exact (mean_mono (unif Dig) fun _ _ => ind_mono And.right).trans i.taken_le
      · exact (mean_le _ fun _ _ => (ind_neg fun c => nomatch c.1).le).trans zero_le
    refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl clash)))
    rw [← add_assoc, ← add_assoc, add_assoc _ (after j a), ← mean_add_const, ← mean_add]
    refine mean_mono _ fun dV hV => ?_
    by_cases c : T (.digV a ctV) = none ∧ dV ∈ j.1.Taken
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
        one _).trans ((ind_pos c).ge.trans le_add_self)
    have read : T (.digV a ctV) = some dV ∨ T (.digV a ctV) = none ∧ dV ∉ j.1.Taken := by
      rcases r : T (.digV a ctV) with _ | v
      · exact .inr ⟨rfl, fun m => c ⟨r, m⟩⟩
      · rw [readLaw, tab_some r, PMF.pure_map, PMF.mem_support_pure_iff] at hV
        exact .inl (congrArg some hV.symm)
    refine le_add_right (le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl i.taken_le)))
    rw [← add_assoc, ← mean_add_const, ← mean_add]
    refine mean_mono _ fun dg _ => ?_
    by_cases c' : dg ∈ j.1.Taken
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one _).trans
        ((ind_pos c').ge.trans le_add_self)
    refine le_add_right (le_trans (mean_mono _ fun cor _ => ?_) (mean_add_const ..).le)
    refine le_trans (mean_mono _ fun xi _ => ?_) (mean_add_const ..).le
    rw [mean_comm, ← mean_putTry a fun h => F (some (ctW, ctV, dg, cor), (next ctW ctV dV dg cor xi).real g h)]
    have := H (some (ctW, ctV, dg, cor)) _ (i'.withStore (x := x ctW ctV dV dg cor xi) set new rfl c' read)
    rw [mean_reals] at this
    exact this.trans (add_le_add le_rfl potential_store)
  rw [mean_reals]
  refine (mean_mono _ fun h _ => left h).trans ?_
  rw [mean_add_const]
  refine (add_le_add main le_rfl).trans ?_
  rw [add_right_comm, add_assoc _ (after j a)]
  refine add_le_add (add_le_add le_rfl (met_le new)) ?_
  rw [← two_mul]
  exact mul_le_mul' (by show (2 : ℝ≥0∞) ≤ (5 : ℕ); norm_num) le_add_self
end DealtWrap.Protocol
