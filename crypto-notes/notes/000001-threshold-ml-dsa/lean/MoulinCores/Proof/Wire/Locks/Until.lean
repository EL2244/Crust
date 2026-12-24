import MoulinCores.Proof.Wire.Locks.UntilTail

/-! # Equal until a call holds the true keys -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Board R} {T : Tbl R} {S : St R} {K : Cells R} {ε : ℝ}
  {j : p.Party} {a : Name} {v : View} {J : Job R} {k β : Four R}

variable (C C') in
def tailP (B : Board R) (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (T : Tbl R) :
    PMF (Last R × Board R × Tbl R) := (unif (Last R)).bind fun u =>
  let m : Last R := if (crowd C J).erase j ⊆ B.who (.release a v) then
    J.total C C' sχ (.release a v) - theirs C C' J sχ a v - ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i else u
  (lawWith tab (cover C' J.setting sχ.1 j (.release a v) m) T).map fun o => (o.1, noted B j (.release a v) J m, o.2)
variable (C C') in
def tailC (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (T : Tbl R) : Code R (Last R × St R) :=
  (if j = lone C' J ∧ ¬ (crowd C J).erase j ⊆ S.B.who (.release a v) then (fun _ => ()) <$> cell (.inner (a, v)) else pure ()) >>= fun _ =>
    sample (unif (Last R)) >>= fun u => afterDraw C C' S j a v J sχ T u
variable (C C') in
def tailM (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (T : Tbl R) (K : Cells R) :
    PMF (Last R × St R × Cells R) := (lawWith (ro (Cell.law R)) (tailC C C' S j a v J sχ T) K).map fun o => (o.1.1, o.1.2, o.2)
variable (C C') in
abbrev Ends {α : Type} (r : α × Board R × Tbl R) (r' : α × St R × Cells R) : Prop := Bad C' r'.2 ∨ r.1 = r'.1 ∧ Rel C C' r.2 r'.2

theorem host_release (h : S.B.Allows C (.send j (.release a v) J)) :
    host C C' [.secrets, .inner] .early (.send j (.release a v) J) (S, K) =
      ((ro (Cell.law R) (.keys (a, v)) K).bind fun k => (ro (Cell.law R) (.blinds (a, v)) k.2).bind fun β =>
        (secP (.release a v) S.T).map (·, β.2)).bind fun x => tailM C C' S j a v J x.1.1 x.1.2 x.2 := by
  simp only [host, under, mid, List.foldr, touch, if_pos h, core_release h, release_early, bind_assoc, pure_bind, PMF.bind_bind, PMF.bind_map]
  rw [lawWith_seq, run_cell, PMF.map_bind]
  refine congrArg _ (funext fun k => ?_)
  rw [lawWith_seq, run_cell, PMF.map_bind]
  refine congrArg _ (funext fun β => ?_)
  rw [← Prog.Same.sample_comm (secP (.release a v) S.T) _ (fun r _ => sample (unif (Last R)) >>= fun u => afterDraw C C' S j a v J r.1 r.2 u),
    lawWith_sample_seq, PMF.map_bind]
  rfl
theorem tailM_job (sχ U) : tailM C C' S j a v J sχ U K = tailM C C' { S with B := withJob S.B (a, v) J, T := U } j a v J sχ U K := by
  have e (m) : noted (withJob S.B (a, v) J) j (.release a v) J m = noted S.B j (.release a v) J m := noted_withJob ..
  simp only [tailM, tailC, afterDraw, secretsAt, e, withJob_who, withJob_sent]; rfl
theorem tailP_job (sχ U) : tailP C C' B j a v J sχ U = tailP C C' (withJob B (a, v) J) j a v J sχ U := by
  have e (m) : noted (withJob B (a, v) J) j (.release a v) J m = noted B j (.release a v) J m := noted_withJob ..
  simp only [tailP, e, withJob_who, withJob_sent]; rfl

theorem tail (F : Fine (R := R) C C' ε) (r : Rel C C' (B, T) (S, K)) (hJ : S.B.jobs (.release a v) = some J) (hj : j ∈ crowd C J)
    (hw : j ∉ S.B.who (.release a v)) (hk : K (.keys (a, v)) = some k) (hb : K (.blinds (a, v)) = some β) (s : R.Secrets) (χ : R.Weights) :
    Coupled (Ends C C') 1 0 (tailP C C' B j a v J (merge (apart (R := R) C' J.setting.crew) s k β, χ) T)
      (tailM C C' S j a v J (s, χ) S.T K) := by
  by_cases nb : Bad C' (S, K)
  · refine Coupled.of_forall _ fun x hx _ => .inl ?_
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact bad_of_keeps (leaves_bind _ fun _ => leaves_bind _ fun _ => keeps_afterDraw (.inr hJ) ..) nb y hy
  have wh : B.who = S.B.who := r.who
  have others {i} (hi : i ≠ lone C' J) : B.sent (.release a v) i = S.B.sent (.release a v) i :=
    r.other (a, v) i fun J' e => by obtain rfl : J = J' := Option.some.inj (hJ.symm.trans e); exact hi
  obtain ⟨s₀, k₀, β₀, -, -, -, -, h5, h6⟩ := r.begun (a, v) J hJ
  have th := theirs_congr F J s (merge (apart (R := R) C' J.setting.crew) s k β) χ a v
  unfold tailP tailM tailC
  rw [wh]
  by_cases hl : j = lone C' J
  · subst hl
    have f1 := r.unqueried nb hJ hk hw (.inl rfl); have f2 := r.unqueried nb hJ hk hw (.inr rfl)
    simp only [cover_fresh F s _ f1 f2, PMF.map_comp]
    by_cases hc : (crowd C J).erase (lone C' J) ⊆ S.B.who (.release a v)
    · rw [if_neg (fun d => d.2 hc), pure_bind, lawWith_sample_seq]
      simp only [if_pos hc, fun u => after_full (C' := C') (j := lone C' J) hk hb hc (s, χ) S.T u (h := hid u) (by simp), covP, if_true, PMF.map_bind,
        PMF.pure_map, PMF.bind_const]
      generalize hm : J.total C C' (merge (apart (R := R) C' J.setting.crew) s k β, χ) (.release a v) -
        theirs C C' J (merge (apart (R := R) C' J.setting.crew) s k β, χ) a v - ∑ i ∈ (crowd C J).erase (lone C' J), B.sent (.release a v) i = m
      have em : ours C C' J (merge (apart (R := R) C' J.setting.crew) s k β) (s, χ) a v -
          ∑ i ∈ (crowd C J).erase (lone C' J), S.B.sent (.release a v) i = m := by
        rw [← hm, ours, th, sum_congr rfl fun i hi => others (ne_of_mem_erase hi)]
      rw [em]
      have c : Coupled (fun d u => hid m + d = hid u) 1 0 (unif (Hid R)) (unif (Last R)) := by
        have := coupled_unif (Equiv.addLeft (hid m))
        conv at this => enter [5]; rw [← unif_hid]
        have e := Coupled.of_map (f := id) (g := hid) (p := unif (Hid R)) (by rwa [PMF.map_id])
        exact e
      intro φ φ' h1 h2
      simp only [mean_bind, mean_map, mean_pure, mean_pure', comp_def]
      refine c _ _ (fun _ => h1 _) fun d u e => h2 _ _ (Or.inr ⟨by rw [← e], ?_⟩)
      have := r.note_lone (l := (a, v)) (m := m) (m' := put m (hid u)) hJ hw hk (fun w h => (put_ne _ _ h).symm) (K' := K) (fun _ _ => rfl)
        (fun d => absurd (subset_insert_iff.2 hc) d) f1 f2
      rw [hid_put, ← e, add_sub_cancel_left, e] at this
      exact this.closing F hk hj hc s χ hm.symm
    · rw [if_pos ⟨trivial, hc⟩, lawWith_seq, lawWith_map, run_cell, ro_none _ (h5 hw), PMF.map_comp, PMF.bind_map]
      simp only [if_neg hc, comp_def, lawWith_sample_seq, after_open hc, covP, if_true, PMF.map_bind, PMF.pure_map]
      let e : Last R × Hid R ≃ Hid R × Last R := ⟨fun x => (hid x.1, put x.1 (hid x.1 + x.2)), fun y => (put y.2 y.1, hid y.2 - y.1),
        fun x => by simp, fun y => by simp⟩
      have c := coupled_unif e
      intro φ φ' h1 h2
      simp only [mean_bind, mean_map, mean_pure, mean_pure']
      refine Eq.trans_le (mean_unif_prod fun x : Last R × Hid R => φ (put x.1 (hid x.1 + x.2), noted B (lone C' J) (.release a v) J x.1,
        update (update T (.hash (wrapAt a v (lone C' J) k)) (some x.2.1)) (.hash (.lock a v (lone C' J) k)) (some x.2.2))).symm (LE.le.trans_eq ?_ (congrArg (1 * · + 0) (mean_unif_prod fun y : Hid R × Last R => φ'
        (y.2, { S with B := noted S.B (lone C' J) (.release a v) J y.2 }, update K (.inner (a, v)) (some y.1)))))
      exact c _ _ (fun x => h1 _) fun x y exy => h2
        (put x.1 (hid x.1 + x.2), noted B (lone C' J) (.release a v) J x.1, update (update T (.hash (wrapAt a v (lone C' J) k)) (some x.2.1))
          (.hash (.lock a v (lone C' J) k)) (some x.2.2))
        (y.2, { S with B := noted S.B (lone C' J) (.release a v) J y.2 }, update K (.inner (a, v)) (some y.1)) (by
          subst exy
          refine .inr ⟨rfl, ?_⟩
          have := r.note_lone (l := (a, v)) (m := x.1) (m' := put x.1 (hid x.1 + x.2)) hJ hw hk (fun w h => (put_ne _ _ h).symm)
            (K' := update K (.inner (a, v)) (some (hid x.1))) (fun _ h => update_of_ne h ..)
            (fun _ => update_self (β := fun z : Cell => Option (z.Val R)) ..) f1 f2
          rwa [hid_put, add_sub_cancel_left] at this)
  · rw [if_neg (fun d => hl d.1), pure_bind, lawWith_sample_seq, PMF.map_bind]
    refine coupled_binds _ fun u _ => ?_
    have after (m : Last R) : Coupled (fun x x' => x.1 = x'.1 ∧
        Rel C C' (noted B j (.release a v) J m, x.2) ({ S with B := noted S.B j (.release a v) J m, T := x'.2 }, K)) 1 0
        (lawWith tab (cover C' J.setting (merge (apart (R := R) C' J.setting.crew) s k β) j (.release a v) m) T) (covP C' J s j a v m S.T) := by
      rw [cover_merge J s k β hl, covP, if_neg hl]
      exact (r.cover hJ hl s m).mono (fun x x' ⟨e, r⟩ => ⟨e, r.note_other (l := (a, v)) hJ hl m⟩) le_rfl le_rfl
    by_cases hc : (crowd C J).erase j ⊆ S.B.who (.release a v)
    · have ml : lone C' J ∈ (crowd C J).erase j := mem_erase.2 ⟨Ne.symm hl, lone_mem F J⟩
      have hi := (h6 (hc ml)).2.2 fun d => hw (d hj)
      rw [after_full hk hb hc (s, χ) S.T u (by rw [if_neg hl]; exact ⟨_, hi, rfl⟩)]
      simp only [if_pos hc, PMF.map_comp]
      generalize hm : J.total C C' (merge (apart (R := R) C' J.setting.crew) s k β, χ) (.release a v) -
        theirs C C' J (merge (apart (R := R) C' J.setting.crew) s k β, χ) a v - ∑ i ∈ (crowd C J).erase j, B.sent (.release a v) i = m
      have em : put (ours C C' J (merge (apart (R := R) C' J.setting.crew) s k β) (s, χ) a v - ∑ i ∈ (crowd C J).erase j, S.B.sent (.release a v) i)
          (hid (ours C C' J (merge (apart (R := R) C' J.setting.crew) s k β) (s, χ) a v -
            ∑ i ∈ ((crowd C J).erase j).erase (lone C' J), S.B.sent (.release a v) i) - hid (B.sent (.release a v) (lone C' J))) = m := by
        rw [← put_hid m, ← hm, ours, th, ← hid_sub, sub_sub _ (∑ i ∈ _, _), ← sum_congr rfl fun i hi => others (ne_of_mem_erase hi),
          sum_erase_add _ _ ml]
        refine put_congr (fun w hw => ?_) _
        simp only [Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply]
        exact congrArg _ (sum_congr rfl fun i _ => (r.three (a, v) i w hw).symm)
      erw [em]
      exact Coupled.map ((after m).mono (fun x x' ⟨e, r⟩ => .inr ⟨e, r.closing F hk hj hc s χ hm.symm⟩) le_rfl le_rfl)
    · rw [after_open hc]
      simp only [if_neg hc, PMF.map_comp]
      exact Coupled.map ((after u).mono (fun x x' ⟨e, r⟩ => .inr ⟨e, r⟩) le_rfl le_rfl)

theorem until_step (F : Fine (R := R) C C' ε) (x : Post R) (r : Rel C C' (B, T) (S, K)) :
    Coupled (Ends C C') 1 0 (onTable (padBoard C C') x (B, T)) (host C C' [.secrets, .inner] .early x (S, K)) := by
  by_cases h : S.B.Allows C x
  swap
  · rw [mid_refuse h, padBoard, board_refuse (mt (r.allows x).1 h)]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  have h' := (r.allows x).2 h
  cases x with
  | fix a y => rw [mid_fix h, padBoard, board_fix h']; exact Coupled.pure (.inr ⟨rfl, r.fix a y⟩)
  | hash z =>
    rw [padBoard, board_hash h' (r.unset z)]
    rcases e : S.B.set z with _ | y
    · rw [mid_hash h e]
      by_cases hs : Sealed C' S K z
      · refine Coupled.of_forall _ fun x hx _ => .inl ?_
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
        obtain ⟨J, b, -⟩ := hs
        exact ⟨r.shown, z, List.mem_cons_self, J, b⟩
      · exact Coupled.map ((r.look hs (List.subset_cons_self z _) fun _ _ => .inl List.mem_cons_self).mono
          (fun x x' ⟨e, r⟩ => .inr ⟨congrArg some e, r⟩) le_rfl le_rfl)
    · rw [mid_set h e, ro_some _ (r.set z y e), PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, r⟩)
  | send j l J =>
    by_cases hl : ∀ a v, l ≠ .release a v
    · have e : plainSend C C' B j l J = plainSend C C' S.B j l J := by
        have a : B.who = S.B.who := r.who
        have b : B.sent l = S.B.sent l := r.plain l hl
        simp only [plainSend, a, b]
      rw [pad_plain hl h', mid_plain hl h, e]
      exact coupled_maps _ fun m _ => .inr ⟨rfl, r.note_plain hl j J m⟩
    · push Not at hl
      obtain ⟨a, v, rfl⟩ := hl
      rw [pad_release h', host_release h]
      refine coupled_seq (r.secrets (l := (a, v)) h.2.2.2.2) fun x x' ⟨k, β, hk, hb, e, r'⟩ => ?_
      have := tail F r' (by simp [withJob]) h.1 h.2.1 hk hb x'.1.1.1 x'.1.1.2
      rw [← e, ← tailP_job] at this
      rw [tailM_job]; exact this

theorem risk_bad {t : St R × Cells R} (b : Bad C' t) : risk C' t = 1 := by
  obtain ⟨b1, z, hz, J, b2, k, b3, b4⟩ := b
  have one {α : Type} (c : Code R α) (f : α → Code R Prop) (K : Cells R)
      (h : ∀ r ∈ (lawWith (ro (Cell.law R)) c K).support, lazy (Cell.law R) (f r.1) r.2 True = 1) : lazy (Cell.law R) (c >>= f) K True = 1 := by
    rw [Blur.lazy_seq, ← mean_ind_true, mean_bind, mean_congr _ fun r hr => (mean_ind_true _).trans (h r hr), mean_const]
  have key (l : List (Hash R)) (hz : z ∈ l) (K : Cells R) (hk : K (.keys (labOf z)) = some k) : lazy (Cell.law R) (anyOf C' t.1 l) K True = 1 := by
    induction l generalizing K with
    | nil => cases hz
    | cons y l ih =>
      rcases List.mem_cons.1 hz with rfl | hz
      · have : lawWith (ro (Cell.law R)) (check C' t.1 z) K = .pure (True, K) := by
          simp only [check, keysAt, b1, b2, lawWith_map]
          erw [run_cell, ro_some _ hk, PMF.pure_map, PMF.pure_map]
          have : (∃ y ∈ some (lone C' J, k), Holds z (labOf z) y) = True := eq_true ⟨_, rfl, b4⟩
          exact congrArg (fun P => PMF.pure (P, K)) this
        refine one _ _ _ fun r hr => ?_
        rw [this, PMF.mem_support_pure_iff] at hr; subst hr
        exact one _ _ _ fun r _ => by simp [lazy_pure]
      · refine one _ _ _ fun r hr => ?_
        have hk' : r.2 (.keys (labOf z)) = some k := lawWith_inv (h := ro (Cell.law R)) (Inv := fun K => K (.keys (labOf z)) = some k)
          (fun x K e y hy => by
            obtain ⟨e1, e2⟩ := mem_ro _ hy
            rw [e1]
            by_cases c : Cell.keys (labOf z) = x
            · subst c; rw [update_self, e2 k e]
            · rw [update_of_ne c]; exact e) _ hk r hr
        have := ih hz r.2 hk'
        refine le_antisymm (PMF.coe_le_one _ _) (this.ge.trans ?_)
        rw [Blur.lazy_seq, ← mean_ind_true, ← mean_ind_true, mean_bind, Blur.lazy_ro, mean_map]
        exact mean_mono _ fun o _ => by rw [lazy_pure, mean_pure]; exact ind_mono .inr
  exact key _ hz _ b3

theorem untilBad (F : Fine (R := R) C C' ε) : Until (R := R) C C' := fun D => by
  refine (until_bad (h := onTable (padBoard C C')) (h' := host C C' [.secrets, .inner] .early) (Rel := Rel C C') (Bad := Bad C')
    (fun x s t r _ => until_step F x r) bad_stays D (t := ({}, fun _ => none)) (.inr ?_)).trans ?_
  · exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun, fun _ _ => rfl, nofun, fun _ _ _ h => absurd rfl h⟩
  · rw [mean_add]
    refine add_le_add le_rfl (mean_mono _ fun r _ => ?_)
    by_cases b : Bad C' r.2
    · rw [ind_pos b, risk_bad b]
    · simp [ind_neg b]

end MoulinCores.Wire.Locks
