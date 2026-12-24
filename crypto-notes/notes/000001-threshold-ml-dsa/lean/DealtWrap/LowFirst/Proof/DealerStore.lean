import DealtWrap.LowFirst.Proof.DealerState
/-! # The dealer writes the entry of an attempt -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {a : Slot S}
attribute [local irreducible] check lock onVec onDig setValues Drawn.of
/-- The law of the digest of `V`. -/
def digLaw (a : Slot S) (ct : Text 1536 19) (T : Table S) : Bool → PMF Dig | true => unif Dig | false => readLaw (.digV a ct) T
theorem five_reads {β : Type} {T U : Table S} {kw κ} (κ' : K) (lf : Bool) (h : ¬ U.Met a kw κ) (hV : ∀ ct, U (.digV a ct) = T (.digV a ct))
    (w : Vec 5 ℤ → Text 1536 4) (v : Vec 5 ℤ → Text 1536 19)
    (f : Vec 5 ℤ → Text 1536 4 → Text 1536 19 → Dig → Dig → β) (φ : β × Table S → ℝ≥0∞) :
    mean (lawWith tab (readMask a κ κ' lf >>= fun m => call (Oracle.padW a kw) >>= fun pW => readPad a kw κ lf >>= fun pV =>
      readDigest a κ (v m + pV) lf >>= fun dV => call (Oracle.dig a kw (w m + pW) dV) >>= fun dg => pure (f m pW pV dV dg)) U) φ =
    mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ctW => mean (unif _) fun ctV => mean (digLaw a ctV T lf) fun dV =>
      mean (unif Dig) fun dg => φ (f m (ctW - w m) (ctV - v m) dV dg, U.five a kw κ κ' m (ctW - w m) ctW (ctV - v m) ctV dV dg lf) := by
  simp only [Table.Met, not_or, not_not, not_exists] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  cases lf
  all_goals
    simp only [readMask, readPad, readDigest, digLaw]
    rw [mean_lawWith_call_seq, tab_none (by first | exact h4 | exact h7 _), mean_map]
    refine congrArg (mean _) (funext fun m => ?_)
    rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans h1), mean_map,
      ← mean_unif_equiv (Equiv.addLeft (w m))]
    refine congrArg (mean _) (funext fun pW => ?_)
    rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
      (by first | exact h2 | exact h5))), mean_map, ← mean_unif_equiv (Equiv.addLeft (v m))]
    refine congrArg (mean _) (funext fun pV => ?_)
    first
      | rw [mean_lawWith_call_seq, tab_eq (T := T) ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
          ((update_of_ne (by nofun) ..).trans (hV _)))), mean_map]
      | rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
          ((update_of_ne (by nofun) ..).trans (h6 _)))), mean_map]
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    refine congrArg (mean _) (funext fun dV => ?_)
    rw [mean_lawWith_call_seq, tab_none ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans
      ((update_of_ne (by nofun) ..).trans ((update_of_ne (by nofun) ..).trans (h3 _ _))))), mean_map]
    exact congrArg (mean _) (funext fun dg => mean_pure ..)
/-- The further shares, from the correction of `x`, the shares of all but the star, and the star's share of the free key. -/
theorem mean_more {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [AddCommGroup X] [Fintype Y] [Nonempty Y] (s : Finset ι) (star : ι)
    (t more : X) (φ : (ι → X × Y) → ℝ≥0∞) : mean (unif (ι → X × Y)) φ = mean (unif X) fun cor => mean (unif (ι → X × Y)) fun V =>
      mean (unif Y) fun y => φ (update V star (t - (more + cor + ∑ l ∈ s.erase star, (V l).1), y)) := by
  rw [mean_star star (fun V (y : X × Y) => (t - (more + y.1 + ∑ l ∈ s.erase star, (V l).1), y.2)) fun V =>
    Finite.injective_iff_bijective.1 fun y y' h => Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h),
    mean_comm (unif X)]
  simp only [mean_unif_prod]
/-- A uniform value may be read from a part that nothing else reads. -/
theorem mean_spare {ι A Y : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y] (star : ι)
    (φ : (ι → A × Y) → Y → ℝ≥0∞) (h : ∀ W b, φ (update W star ((W star).1, b)) = φ W) :
    (mean (unif (ι → A × Y)) fun W => mean (unif Y) (φ W)) = mean (unif (ι → A × Y)) fun W => φ W (W star).2 := by
  rw [mean_redraw (fun W : ι → A × Y => (W star).2) (fun W b => update W star ((W star).1, b)) (fun _ _ => by simp) (fun _ _ => by simp)
    fun W => φ W (W star).2, mean_comm]
  simp only [h, update_self]
theorem Inv.taken_le (i : Inv g N k j) : mean (unif Dig) (fun d => ind (d ∈ j.1.Taken)) ≤ N * 2⁻¹ ^ 512 := by
  refine (mean_in_set _).trans (mul_le_mul' ?_ ?_)
  · exact (ENat.toENNReal_le.2 (le_self_add.trans i.room)).trans_eq (ENat.toENNReal_coe N)
  · rw [card_Dig, ENNReal.inv_pow]
/-- The simulator's draws for an entry. -/
def outer (a : Slot S) (T : Table S) (lf : Bool)
    (φ : Text 1536 4 → Text 1536 19 → Dig → Dig → K → (Party S → Vec 5 (ZMod M)) → Vec 6 Fq → (Party S → More) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif _) fun ctW => mean (unif _) fun ctV => mean (digLaw a ctV T lf) fun dV => mean (unif Dig) fun dg =>
    mean (unif K) fun cor => mean (unif _) fun xi => mean (unif _) fun cor' => mean (unif _) fun mores => φ ctW ctV dV dg cor xi cor' mores
theorem pull {α : Type} (T : Table S) (lf) (p : PMF α)
    (φ : α → Text 1536 4 → Text 1536 19 → Dig → Dig → K → (Party S → Vec 5 (ZMod M)) → Vec 6 Fq → (Party S → More) → ℝ≥0∞) :
    mean p (fun y => outer a T lf (φ y)) =
      outer a T lf fun ctW ctV dV dg cor xi cor' mores => mean p fun y => φ y ctW ctV dV dg cor xi cor' mores :=
  (mean_comm ..).trans (congrArg (mean _) (funext fun _ => (mean_comm ..).trans (congrArg (mean _) (funext fun _ =>
    (mean_comm ..).trans (congrArg (mean _) (funext fun _ => (mean_comm ..).trans (congrArg (mean _) (funext fun _ =>
      (mean_comm ..).trans (congrArg (mean _) (funext fun _ => (mean_comm ..).trans (congrArg (mean _) (funext fun _ =>
        (mean_comm ..).trans (congrArg (mean _) (funext fun _ => mean_comm ..))))))))))))))
theorem low_digest (s) (ct) (T : Table S) (lf) (h) :
    lawWith (low g s) (drawDigest a ct T lf : Code Empty (fun _ => Unit) _) h = (digLaw a ct T lf).map fun d => ((d, T.noted a ct d lf), h) := by
  cases lf
  · rw [drawDigest, low_look, tab_eq (T := T) rfl, PMF.map_comp]; rfl
  · simp only [drawDigest, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

theorem answers_store (a : Slot S) (known more) : Answers (.store a known more) := by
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
  let lf := G.lowFirst
  let x (ctW ctV dV dg cor xi cor' mores) : Stored S :=
    ⟨known + (0, cor), ctW, ctV, dV, dg, 0, 0, xi, none, 0, more + (cor', 0), mores, false⟩
  let next (ctW ctV dV dg cor xi cor' mores) : Ideal S := j.withStore a (x ctW ctV dV dg cor xi cor' mores) lf
  let rep (ctW ctV dV dg cor cor') : (Call.store a known more).Reply := some ((ctW, ctV, dg, cor), if lf then some (dV, cor') else none)
  let bad : ℝ≥0∞ := mean (unif Bits) fun kw => mean (unif K) fun κ => ind (T.Met a kw κ)
  have star := (i.sets _ G set).star
  have right : mean (idealHost g (.store a known more) j) F' =
      outer a T lf fun ctW ctV dV dg cor xi cor' mores => F' (rep ctW ctV dV dg cor cor', next ctW ctV dV dg cor xi cor' mores) := by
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
    rw [mean_lawWith_seq, low_digest, mean_map]
    refine congrArg (mean _) (funext fun dV => ?_)
    simp only [mean_lawWith_sample_seq, mean_lawWith_pure]; rfl
  have left (h) : mean (realHost g (.store a known more) (j.real g h)) F ≤ (outer a T lf fun ctW ctV dV dg cor xi cor' mores =>
      mean (unif (TryHid S)) fun ht => F (rep ctW ctV dV dg cor cor', (next ctW ctV dV dg cor xi cor' mores).real g (h.putTry a ht))) + bad := by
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
    let sum' (sh : Party S → More) := more + ∑ l ∈ honest G.members, sh l
    let φ (κ m' u m ctW ctV dV dg) (sh : Party S → TryShare) (sh' : Party S → More) : ℝ≥0∞ := let e := d m' u m (sum sh).1.2
      F (some ((ctW, ctV, dg, c κ dg (sum sh).1.2 - (sum sh).2), if lf then some (dV, e.x - (sum' sh').1) else none),
        { (j.real g h).1 with entries := update (j.real g h).1.entries a (some ⟨sh, sh', dg, m, e⟩) },
        (j.real g h).2.five a (sum sh).1.1 κ (sum' sh').2 m (ctW - tW e) ctW (ctV - tV e) ctV dV dg lf)
    have split : mean (realHost g (.store a known more) (j.real g h)) F ≤
        (mean (unif _) fun sh => mean (unif _) fun sh' => mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u =>
          mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ctW => mean (unif _) fun ctV => mean (digLaw a ctV T lf) fun dV =>
            mean (unif Dig) fun dg => φ κ m' u m ctW ctV dV dg sh sh') +
        mean (unif _) fun sh => mean (unif K) fun κ => ind (T.Met a (sum sh).1.1 κ) := by
      rw [mean_realHost]
      simp only [answer, e2, e3]
      rw [← mean_add]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun sh _ => ?_)
      rw [← mean_add_const]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun sh' _ => ?_)
      rw [← mean_add]
      refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun κ _ => ?_)
      by_cases b : T.Met a (sum sh).1.1 κ
      · exact (mean_le_one _ fun _ => one _).trans ((ind_pos b).ge.trans le_add_self)
      refine le_add_right (le_of_eq ((mean_lawWith_sample_seq ..).trans (congrArg (mean _) (funext fun m' =>
        (mean_lawWith_sample_seq ..).trans (congrArg (mean _) (funext fun u => ?_))))))
      refine (five_reads (T := T) (sum' sh').2 lf (mt (met _ κ).1 b) (fun _ => rfl) (fun m => tW (d m' u m (sum sh).1.2))
        (fun m => tV (d m' u m (sum sh).1.2)) (fun m pW pV dV dg => let e := d m' u m (sum sh).1.2
          ((some ((tW e + pW, tV e + pV, dg, c κ dg (sum sh).1.2 - (sum sh).2), if lf then some (dV, e.x - (sum' sh').1) else none) :
            (Call.store a known more).Reply),
            ({ (j.real g h).1 with entries := update (j.real g h).1.entries a (some ⟨sh, sh', dg, m, e⟩) } : State S)))
          fun r => F (r.1.1, r.1.2, r.2)).trans ?_
      refine congrArg (mean _) (funext fun m => congrArg (mean _) (funext fun ctW => congrArg (mean _) (funext fun ctV =>
        congrArg (mean _) (funext fun dV => congrArg (mean _) (funext fun dg => ?_)))))
      show F (some ((tW (d m' u m (sum sh).1.2) + (ctW - tW (d m' u m (sum sh).1.2)),
        tV (d m' u m (sum sh).1.2) + (ctV - tV (d m' u m (sum sh).1.2)), dg, _), _), _) = _
      rw [add_sub_cancel, add_sub_cancel]
    refine split.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · let raw (xi : Party S → Vec 5 (ZMod M)) (W : Party S → Bits × K) (l : Party S) : TryShare := (((W l).1, xi l), (W l).2)
      let sh (κ dg cor xi ξ) (W : Party S → Bits × K) : Party S → TryShare := update (raw xi W) G.star
        (((known.1.1 + ∑ l ∈ honest G.members, (W l).1, ξ), c κ dg ξ) - (known + (0, cor) + ∑ l ∈ (honest G.members).erase G.star, raw xi W l))
      let sh' (e : Drawn) (cor') (V : Party S → More) (y : K) : Party S → More :=
        update V G.star (e.x - (more.1 + cor' + ∑ l ∈ (honest G.members).erase G.star, (V l).1), y)
      calc _ = mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' => mean (unif _) fun u => mean (boxInt 5 (-288) 575) fun m =>
            outer a T lf fun ctW ctV dV dg cor xi cor' mores => mean (unif _) fun ξ => mean (unif _) fun W =>
              φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) (sh' (d m' u m ξ) cor' mores (W G.star).2) := by
            simp only [mean_comm (unif (Party S → More))]
            refine (mean_comm ..).trans (congrArg (mean _) (funext fun κ => (mean_comm ..).trans (congrArg (mean _) (funext fun m' =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun u => (mean_comm ..).trans (congrArg (mean _) (funext fun m =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun ctW => (mean_comm ..).trans (congrArg (mean _) (funext fun ctV =>
              (mean_comm ..).trans (congrArg (mean _) (funext fun dV => (mean_comm ..).trans (congrArg (mean _) (funext fun dg =>
              ?_))))))))))))))))
            refine (mean_tryShares star known (c κ dg) _).trans (congrArg (mean _) (funext fun cor => congrArg (mean _) (funext fun xi => ?_)))
            calc _ = mean (unif _) fun ξ => mean (unif _) fun W => mean (unif _) fun cor' => mean (unif _) fun V => mean (unif K) fun y =>
                  φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) (sh' (d m' u m ξ) cor' V y) :=
                  congrArg (mean _) (funext fun ξ => congrArg (mean _) (funext fun W => mean_more _ G.star (d m' u m ξ).x more.1 _))
              _ = mean (unif _) fun cor' => mean (unif _) fun V => mean (unif _) fun ξ => mean (unif _) fun W => mean (unif K) fun y =>
                  φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) (sh' (d m' u m ξ) cor' V y) :=
                  (congrArg (mean _) (funext fun ξ => (mean_comm ..).trans (congrArg (mean _) (funext fun cor' => mean_comm ..)))).trans
                    ((mean_comm ..).trans (congrArg (mean _) (funext fun cor' => mean_comm ..)))
              _ = _ := congrArg (mean _) (funext fun cor' => congrArg (mean _) (funext fun V => congrArg (mean _) (funext fun ξ =>
                  mean_spare G.star (fun W y => φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) (sh' (d m' u m ξ) cor' V y)) fun W b => by
                    have e (l) : (update W G.star ((W G.star).1, b) l).1 = (W l).1 := by
                      by_cases q : l = G.star
                      · subst q; rw [update_self]
                      · rw [update_of_ne q]
                    have : sh κ dg cor xi ξ (update W G.star ((W G.star).1, b)) = sh κ dg cor xi ξ W := by
                      have r (l) (q : l ≠ G.star) : raw xi (update W G.star ((W G.star).1, b)) l = raw xi W l := by
                        simp only [raw, update_of_ne q]
                      simp only [sh, e]
                      rw [sum_congr rfl fun l hl => r l (ne_of_mem_erase hl)]
                      funext l
                      by_cases q : l = G.star
                      · subst q; rw [update_self, update_self]
                      · rw [update_of_ne q, update_of_ne q, r l q]
                    rw [this])))
        _ = outer a T lf fun ctW ctV dV dg cor xi cor' mores => mean (unif K) fun κ => mean (boxInt 6 (-9) 17) fun m' =>
            mean (unif _) fun u => mean (boxInt 5 (-288) 575) fun m => mean (unif _) fun ξ => mean (unif _) fun W =>
              φ κ m' u m ctW ctV dV dg (sh κ dg cor xi ξ W) (sh' (d m' u m ξ) cor' mores (W G.star).2) := by simp only [pull]
        _ = _ := by
          refine congrArg (outer a T lf) (funext fun ctW => funext fun ctV => funext fun dV => funext fun dg => funext fun cor =>
            funext fun xi => funext fun cor' => funext fun mores => (mean_tryHid _).trans (congrArg (mean _) (funext fun ht => ?_)))
          let s : Spot S := ⟨p, x ctW ctV dV dg cor xi cor' mores, fun _ => none, ht.1.2, ht⟩
          have kw : s.kw = known.1.1 + ∑ l ∈ honest G.members, (ht.2 l).1 :=
            congrArg (· + ∑ l ∈ honest G.members, (ht.2 l).1) (add_zero known.1.1)
          have share : sh ht.1.1 dg cor xi ht.1.2.2.1 ht.2 = s.share g := funext fun l => by
            simp only [sh]
            rw [update_apply, ← kw]
            rfl
          have total : sum (sh ht.1.1 dg cor xi ht.1.2.2.1 ht.2) = ((s.kw, ht.1.2.2.1), c ht.1.1 dg ht.1.2.2.1 - cor) := by
            rw [kw]; exact sum_star star ..
          have share' : sh' (ht.1.2.drawn g.A) cor' mores (ht.2 G.star).2 = s.more g := funext fun l => by
            simp only [sh']
            by_cases q : l = G.star
            · subst q; rw [update_self, Spot.more, Spot.free, if_pos rfl, if_pos ⟨rfl, Bool.false_ne_true⟩]; rfl
            · rw [update_of_ne q, Spot.more, Spot.free, if_neg q, if_neg fun c => q c.1]
          have one : (ht.1.2.drawn g.A).x - (sum' (sh' (ht.1.2.drawn g.A) cor' mores (ht.2 G.star).2)).1 = cor' := by
            simp only [sum', sh', sum_update_of_mem star, sdiff_singleton_eq_erase, Prod.fst_add, Prod.fst_sum]; abel
          have two : (sum' (s.more g)).2 = s.kappa := by
            simp only [sum', Prod.snd_add, Prod.snd_sum]
            exact congrArg (· + _) (add_zero more.2).symm
          rw [i.store_real set new]
          change φ _ _ _ _ _ _ _ _ _ (sh' (ht.1.2.drawn g.A) cor' mores (ht.2 G.star).2) = _
          simp only [φ]
          rw [total, share]
          dsimp only
          rw [sub_sub_cancel, show d ht.1.2.masks.2 ht.1.2.2.2 ht.1.2.masks.1 ht.1.2.2.1 = ht.1.2.drawn g.A from rfl, one, share', two]
          rfl
    · rw [mean_free star known fun y : Bits × Vec 5 (ZMod M) => mean (unif K) fun κ => ind (T.Met a y.1 κ), mean_unif_prod]
      simp only [mean_const, bad]
  have i' : Inv g N (k + 2) j := i.mono _ _ _ (by show k + 2 ≤ k + 5; omega)
  have main : (mean (unif (Hid S)) fun h => outer a T lf fun ctW ctV dV dg cor xi cor' mores =>
      mean (unif (TryHid S)) fun ht => F (rep ctW ctV dV dg cor cor', (next ctW ctV dV dg cor xi cor' mores).real g (h.putTry a ht))) ≤
      mean (idealHost g (.store a known more) j) F' + after j a + (N * 2⁻¹ ^ 512 + N * 2⁻¹ ^ 512) := by
    rw [right, pull, add_assoc, outer, outer]
    refine le_trans (mean_mono _ fun ctW _ => ?_) (mean_add_const ..).le
    refine le_trans (mean_mono _ fun ctV _ => ?_) (mean_add_const ..).le
    have clash : mean (digLaw a ctV T lf) (fun dV => ind ((lf ∨ T (.digV a ctV) = none) ∧ dV ∈ j.1.Taken)) ≤ N * 2⁻¹ ^ 512 := by
      cases lf
      swap; · exact (mean_mono (unif Dig) fun _ _ => ind_mono And.right).trans i.taken_le
      rcases r : T (.digV a ctV) with _ | v
      · rw [digLaw, readLaw, tab_none r, mean_map, mean_map]
        exact (mean_mono (unif Dig) fun _ _ => ind_mono And.right).trans i.taken_le
      · exact (mean_le _ fun _ _ => (ind_neg fun c => nomatch c.1).le).trans zero_le
    refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl clash)))
    rw [← add_assoc, ← add_assoc, add_assoc _ (after j a), ← mean_add_const, ← mean_add]
    refine mean_mono _ fun dV hV => ?_
    by_cases c : (lf ∨ T (.digV a ctV) = none) ∧ dV ∈ j.1.Taken
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
        mean_le_one _ fun _ => mean_le_one _ fun _ => one _).trans ((ind_pos c).ge.trans le_add_self)
    have read : (¬ lf ∧ T (.digV a ctV) = some dV) ∨ (lf ∨ T (.digV a ctV) = none) ∧ dV ∉ j.1.Taken := by
      by_cases u : lf ∨ T (.digV a ctV) = none
      · exact .inr ⟨u, fun m => c ⟨u, m⟩⟩
      obtain ⟨u, r⟩ := not_or.1 u
      obtain ⟨v, r⟩ := Option.ne_none_iff_exists'.1 r
      rw [show lf = false by simpa using u, digLaw, readLaw, tab_some r, PMF.pure_map, PMF.mem_support_pure_iff] at hV
      exact .inl ⟨u, r.trans (congrArg some hV.symm)⟩
    refine le_add_right (le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl i.taken_le)))
    rw [← add_assoc, ← mean_add_const, ← mean_add]
    refine mean_mono _ fun dg _ => ?_
    by_cases c' : dg ∈ j.1.Taken
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
        mean_le_one _ fun _ => one _).trans ((ind_pos c').ge.trans le_add_self)
    refine le_add_right (le_trans (mean_mono _ fun cor _ => ?_) (mean_add_const ..).le)
    refine le_trans (mean_mono _ fun xi _ => ?_) (mean_add_const ..).le
    refine le_trans (mean_mono _ fun cor' _ => ?_) (mean_add_const ..).le
    refine le_trans (mean_mono _ fun mores _ => ?_) (mean_add_const ..).le
    rw [mean_comm, ← mean_putTry a fun h => F (rep ctW ctV dV dg cor cor', (next ctW ctV dV dg cor xi cor' mores).real g h)]
    have := H (rep ctW ctV dV dg cor cor') _ (i'.withStore (x := x ctW ctV dV dg cor xi cor' mores) set new rfl rfl c' rfl read)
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
end DealtWrap.LowFirst
