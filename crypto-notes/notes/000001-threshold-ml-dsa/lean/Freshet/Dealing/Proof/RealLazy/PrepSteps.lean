import Freshet.Dealing.Proof.RealLazy.PrepRun
/-! # The draws at first use keep a bad state bad (`StepsPrep`) -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type} {t : ET G}
theorem written_own_ne {st : LState G} {z y : Point G} (v : z.Ans) (h : st.own y ≠ none) : (written st z v).own y ≠ none := by
  show update st.own z (some v) y ≠ none
  by_cases e : y = z
  · subst e; simp
  · rwa [update_of_ne e]
theorem written_clash {st : LState G} {z : Point G} (v : z.Ans) (h : st.own z ≠ none) : (written st z v).clash = true := by
  show (st.clash || (st.own z).isSome) = true
  simp [Option.isSome_iff_ne_none, h]
theorem bad_written {st : LState G} {T : Tb G} (z : Point G) (v : z.Ans) (h : Bad (st, T)) : Bad (written st z v, T) := by
  refine ⟨h.1, h.2.imp (fun c => ?_) fun ⟨y, hy, hn⟩ =>
    ⟨y, hy.mono (t' := (written st z v, T)) (Grows.refl _) rfl rfl rfl rfl, written_own_ne v hn⟩⟩
  show (st.clash || _) = true
  rw [show st.clash = true from c]; rfl
theorem ext_written {st : LState G} {T : Tb G} {z : Point G} (hz : z.isLink = false) (v : z.Ans) :
    Ext (st, T) (written st z v, T) :=
  ⟨Grows.refl _, rfl, rfl, rfl, fun y hy => update_of_ne (show y ≠ z by rintro rfl; simp [hz] at hy) _ _,
    bad_written z v⟩
theorem ext_hid {i : HidIdx G} {x : i.Val × ET G} (hx : x ∈ (run (hid i) t).support) : Ext t (t.1, x.2.2) :=
  ⟨(mem_run_hid hx).2.1, rfl, rfl, rfl, fun _ _ => rfl,
    Bad.mono (t' := (t.1, x.2.2)) (Same.refl _) (mem_run_hid hx).2.1 (Grows.refl _)⟩

/-- A note and a write after a draw, where the note leaves pending points pending except the one written. -/
theorem ext_note {st' : LState G} {T' : Tb G} (hg : Grows t.2 T') (hpre : st'.pre = t.1.pre) (hsent : st'.sent = t.1.sent)
    (hs : st'.s = t.1.s) (hown : st'.own = t.1.own) (hc : st'.clash = t.1.clash) {z : Point G} (hz : z.isLink = false)
    (v : z.Ans) (hp : (t.1.pre = fun _ => none) → ∀ y, Pending t y → y = z ∨ Pending (st', T') y) :
    Ext t (written st' z v, T') := by
  refine ⟨hg, hpre, hsent, congrArg State.dealt hs, fun y hy => ?_, fun hb => ?_⟩
  · exact (update_of_ne (show y ≠ z by rintro rfl; simp [hz] at hy) _ _).trans (congrFun hown y)
  · rcases hb.2 with c | ⟨y, hy, hn⟩
    · exact bad_written z v ⟨hpre.trans hb.1, Or.inl (hc.trans c)⟩
    · rcases hp hb.1 y hy with rfl | h
      · exact ⟨hpre.trans hb.1, Or.inl (written_clash v (by rwa [hown]))⟩
      · exact bad_written z v ⟨hpre.trans hb.1, Or.inr ⟨y, h, by rwa [show (st', T').1.own = _ from hown]⟩⟩

/-! ## Pending points after a note -/
theorem pending_setLot {κ i a} {y : G.Bits × Op} (hy : ∀ v, t.2 (.draw (κ, i, a) 0) = some v → y = v) {T' : Tb G}
    (hg : Grows t.2 T') {z : Point G} (h : Pending t z) : z = .commit (κ, i, a) y.2 ∨ Pending (setLot t.1 κ i a y, T') z := by
  cases z with
  | commit e op =>
    obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, v, h4, rfl⟩ := h
    by_cases e : κ' = κ ∧ i' = i ∧ b = a
    · obtain ⟨rfl, rfl, rfl⟩ := e; left; rw [hy v h4]
    · refine Or.inr ⟨h1, h2, ?_, v, hg _ _ h4, rfl⟩
      exact (setLot_lots ..).trans ((if_neg e).trans h3)
  | draw e σ => obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, h4⟩ := h; exact Or.inr ⟨h1, h2, h3, hg _ _ h4⟩
  | list κ' i' m b => obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h; exact Or.inr ⟨h1, h2, h3, h4, h0, hg _ _ h5⟩
  | root κ' i' l s x m => obtain ⟨h1, h2, h3, h4⟩ := h; exact Or.inr ⟨h1, h2, h3, hg _ _ h4⟩
  | _ => exact h.elim
theorem pending_setSeed {κ i a} {σ : Op} (hy : ∀ v, t.2 (.list κ i 0 a) = some v → σ = v) {T' : Tb G}
    (hg : Grows t.2 T') {z : Point G} (h : Pending t z) : z = .draw (κ, i, a) σ ∨ Pending (setSeed t.1 κ i a σ, T') z := by
  cases z with
  | draw e v =>
    obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases e : κ' = κ ∧ i' = i ∧ b = a
    · obtain ⟨rfl, rfl, rfl⟩ := e; left; rw [hy v h4]
    · refine Or.inr ⟨h1, h2, ?_, hg _ _ h4⟩
      exact (setSeed_seeds ..).trans ((if_neg e).trans h3)
  | commit e op => obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, v, h4, h5⟩ := h; exact Or.inr ⟨h1, h2, h3, v, hg _ _ h4, h5⟩
  | list κ' i' m b => obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h; exact Or.inr ⟨h1, h2, h3, h4, h0, hg _ _ h5⟩
  | root κ' i' l s x m => obtain ⟨h1, h2, h3, h4⟩ := h; exact Or.inr ⟨h1, h2, h3, hg _ _ h4⟩
  | _ => exact h.elim
theorem pending_setMaster {κ i} {m : Op} (hy : ∀ (h : 0 < G.Λ) v, t.2 (.list κ i 1 ⟨0, h⟩) = some v → m = v) {T' : Tb G}
    (hg : Grows t.2 T') {z : Point G} (h : Pending t z) :
    (∃ b : Lot G, ¬ b.val < G.ks ∧ z = .list κ i m b) ∨ Pending (setMaster t.1 κ i m, T') z := by
  cases z with
  | list κ' i' v b =>
    obtain ⟨h1, h2, h3, h4, h0, h5⟩ := h
    by_cases e : κ' = κ ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e; exact Or.inl ⟨b, h3, by rw [hy h0 v h5]⟩
    · refine Or.inr ⟨h1, h2, h3, ?_, h0, hg _ _ h5⟩
      exact (setMaster_masters ..).trans ((if_neg e).trans h4)
  | commit e op => obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, v, h4, h5⟩ := h; exact Or.inr ⟨h1, h2, h3, v, hg _ _ h4, h5⟩
  | draw e σ => obtain ⟨κ', i', b⟩ := e; obtain ⟨h1, h2, h3, h4⟩ := h; exact Or.inr ⟨h1, h2, h3, hg _ _ h4⟩
  | root κ' i' l s x m => obtain ⟨h1, h2, h3, h4⟩ := h; exact Or.inr ⟨h1, h2, h3, hg _ _ h4⟩
  | _ => exact h.elim

/-! ## Each draw -/
theorem steps_ensureRows (κ : Fin G.U) (i : Party G) : Steps (ensureRows κ i) := fun t r hr => by
  rcases mem_ensureRows hr with ⟨e, -⟩ | ⟨snt, -, x, hx, e⟩
  · rw [e]; exact Ext.refl t
  · rw [e]
    exact ⟨(mem_run_hid hx).2.1, rfl, rfl, rfl, fun _ _ => rfl, fun hb => ⟨hb.1, hb.2.imp_right fun ⟨z, hz, hn⟩ =>
      ⟨z, hz.mono (t' := (setRows t.1 κ i _, x.2.2)) (mem_run_hid hx).2.1 rfl rfl rfl rfl, hn⟩⟩⟩
theorem steps_ensureLot (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Steps (ensureLot κ A i a) := fun t r hr => by
  rcases mem_ensureLot hr with ⟨e, -⟩ | ⟨snt, -, x, hx, e⟩
  · rw [e]; exact Ext.refl t
  · rw [e]
    exact ext_note (st' := setLot t.1 κ i a x.1) (mem_run_hid hx).2.1 rfl rfl rfl rfl rfl rfl _ fun hp y hy =>
      pending_setLot (fun v hv => congrArg Prod.fst ((mem_run_hid hx).2.2 hp v hv)) (mem_run_hid hx).2.1 hy
theorem ensureLot_own {κ A i a} {r : Unit × ET G} (hr : r ∈ (run (ensureLot κ A i a) t).support) {z : Point G}
    (h : t.1.own z ≠ none) : r.2.1.own z ≠ none := by
  rcases mem_ensureLot hr with ⟨e, -⟩ | ⟨snt, -, x, hx, e⟩
  · rwa [e]
  · rw [e]; exact written_own_ne _ h
theorem ensureLot_in {κ A i a} {r : Unit × ET G} (hr : r ∈ (run (ensureLot κ A i a) t).support)
    (h : t.1.sent κ i ≠ none) : r.2.1.lots κ i a ≠ none := by
  rcases mem_ensureLot hr with ⟨e, h'⟩ | ⟨snt, -, x, hx, e⟩
  · rw [e]; exact h'.resolve_left h
  · rw [e]; simp [written, setLot]
theorem steps_masterPass (κ : Fin G.U) (A : Mat) (i : Party G) (snt : Sent G) (m : Op) (a : Lot G) :
    Steps (masterPass κ A i snt m a) := fun t r hr => by
  rcases mem_masterPass hr with ⟨-, e⟩ | ⟨-, x, hx, ⟨-, e⟩ | ⟨y, -, e⟩⟩
  · rw [e]; exact Ext.refl t
  · rw [e]; exact steps_ensureLot κ A i a t x hx
  · rw [e]; exact (steps_ensureLot κ A i a t x hx).trans (ext_written rfl _)
/-- In the loop after a master is drawn, a point `G(master, a)` that was read makes its write clash. -/
theorem masterLoop_bad {κ A i snt m} (L : List (Lot G)) {t : ET G} (hp : t.1.pre = fun _ => none)
    (hs : t.1.sent κ i ≠ none) {a : Lot G} (ha : a ∈ L) (hk : ¬ a.val < G.ks) (hn : t.1.own (.list κ i m a) ≠ none) :
    ∀ r ∈ (run (L.forM (masterPass κ A i snt m)) t).support, Bad r.2 := by
  induction L generalizing t with
  | nil => cases ha
  | cons b L ih =>
    intro r hr
    rw [forM_cons'] at hr
    obtain ⟨u, hu, hr'⟩ := mem_run_bind.1 hr
    have e := steps_masterPass κ A i snt m b t u hu
    rcases List.mem_cons.1 ha with rfl | ha
    · refine (Steps.forM (steps_masterPass κ A i snt m) L u.2 r hr').bad ⟨e.pre.trans hp, Or.inl ?_⟩
      rcases mem_masterPass hu with ⟨h, -⟩ | ⟨-, x, hx, ⟨h, -⟩ | ⟨y, -, e'⟩⟩
      · exact (hk h).elim
      · exact (ensureLot_in hx hs h).elim
      · rw [e']; exact written_clash _ (ensureLot_own hx hn)
    · refine ih (t := u.2) (e.pre.trans hp) (e.sent ▸ hs) ha ?_ r hr'
      rcases mem_masterPass hu with ⟨-, e'⟩ | ⟨-, x, hx, ⟨-, e'⟩ | ⟨y, -, e'⟩⟩
      · rwa [e']
      · rw [e']; exact ensureLot_own hx hn
      · rw [e']; exact written_own_ne _ (ensureLot_own hx hn)
theorem steps_ensureMaster (κ : Fin G.U) (A : Mat) (i : Party G) : Steps (ensureMaster κ A i) := fun t r hr => by
  rcases mem_ensureMaster hr with ⟨e, -⟩ | ⟨snt, hs, x, hx, hr⟩
  · rw [e]; exact Ext.refl t
  · have e := Steps.forM (steps_masterPass κ A i snt x.1) _ _ r hr
    refine ⟨(mem_run_hid hx).2.1.trans e.grows, e.pre, e.sent, e.dealt, e.links, fun hb => ?_⟩
    rcases hb.2 with c | ⟨z, hz, hn⟩
    · exact e.bad ⟨hb.1, Or.inl c⟩
    · rcases pending_setMaster (κ := κ) (i := i) (m := x.1)
        (fun h0 v hv => congrArg Prod.fst ((mem_run_hid hx).2.2 hb.1 v ⟨h0, hv⟩)) (mem_run_hid hx).2.1 hz with
        ⟨b, hk, rfl⟩ | h
      · exact masterLoop_bad (t := (setMaster t.1 κ i x.1, x.2.2)) _ hb.1 (by show t.1.sent κ i ≠ none; simp [hs])
          (List.mem_finRange b) hk hn r hr
      · exact e.bad ⟨hb.1, Or.inr ⟨z, h, hn⟩⟩
theorem steps_showSpare (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G) (acc) :
    Steps (showSpare κ a i b acc) := fun t r hr => by
  obtain ⟨x, hx, h⟩ := mem_showSpare hr
  have e := steps_ensureLot κ a.2 i b t x hx
  rcases h with ⟨-, rfl⟩ | ⟨y, -, ⟨σ, -, rfl⟩ | ⟨w, hw, rfl⟩⟩
  · exact e
  · exact e
  · exact e.trans (ext_note (st' := setSeed x.2.1 κ i b w.1) (mem_run_hid hw).2.1 rfl rfl rfl rfl rfl rfl _ fun hp z hz =>
      pending_setSeed (fun v hv => congrArg Prod.fst ((mem_run_hid hw).2.2 hp v hv)) (mem_run_hid hw).2.1 hz)

/-! ## The loops -/
theorem steps_ensureSession (κ : Fin G.U) : Steps (ensureSession κ) :=
  Steps.get_bind fun _ => Steps.ite (Steps.forM (fun i => Steps.ite (Steps.pure _) (steps_ensureRows κ i)) _) (Steps.pure _)
theorem steps_ensurePlaces (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w) : Steps (ensurePlaces κ a π w) :=
  Steps.forM (fun _ => Steps.ite (Steps.pure _) (steps_ensureLot _ _ _ _)) _
theorem steps_ensureWhole (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w) : Steps (ensureWhole κ a π w) := by
  unfold ensureWhole
  cases firstHonest π w with
  | none => exact steps_ensurePlaces κ a π w
  | some i0 => exact (steps_ensureLot _ _ _ _).bind fun _ => steps_ensurePlaces κ a π w
theorem steps_ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) : Steps (ensureKeysAll κ a) :=
  Steps.get_bind fun st => by
    cases heldPlan st.s κ with
    | none => exact Steps.pure _
    | some π => exact Steps.forM (fun k => steps_ensureWhole κ a π _) _
theorem steps_ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) : Steps (ensureNoncesAll κ a) :=
  Steps.get_bind fun st => by
    cases heldPlan st.s κ with
    | none => exact Steps.pure _
    | some π =>
      refine (Steps.forM (fun v => Steps.ite ?_ (Steps.pure _)) _).bind fun _ =>
        Steps.forM (fun v => Steps.ite (steps_ensurePlaces κ a π _) (Steps.pure _)) _
      cases firstHonest π (.inr v) with
      | none => exact Steps.pure _
      | some i0 => exact steps_ensureLot _ _ _ _

/-- **The draws before a step, and the spares step, keep what `Ext` names.** -/
theorem stepsPrep : StepsPrep G := by
  intro a κ l
  refine ⟨fun x => ?_, ?_⟩
  · have s1 := steps_ensureSession κ
    have s2 := steps_ensureKeysAll κ a
    have s3 := steps_ensureNoncesAll κ a
    cases x with
    | openKeys => exact s1.bind fun _ => s2
    | key => exact s1.bind fun _ => s2
    | openMasters =>
      refine s1.bind fun _ => s2.bind fun _ => s3.bind fun _ => Steps.get_bind fun st => ?_
      cases (st.s.proc κ l).plan with
      | none => exact Steps.pure _
      | some π =>
        exact Steps.ite (Steps.forM (fun i => Steps.ite (steps_ensureMaster κ a.2 i) (Steps.pure _)) _) (Steps.pure _)
    | table => exact s1.bind fun _ => s2.bind fun _ => s3
    | finalize => exact s1.bind fun _ => s2.bind fun _ => s3
    | columns => exact s1
    | decode => exact s1
    | notarize => exact s1
    | _ => exact Steps.pure _
  · refine (steps_ensureSession κ).bind fun _ => Steps.get_bind fun st => ?_
    cases (st.s.proc κ l).deal with
    | none => exact Steps.pure _
    | some d =>
      exact Steps.ite ((Steps.foldlM (fun _ i => Steps.foldlM (fun acc b =>
        Steps.ite (steps_showSpare κ a i b acc) (Steps.pure _)) _ _) _ _).bind fun _ => Steps.pure _) (Steps.pure _)
end Freshet.Dealing.RealLazy
