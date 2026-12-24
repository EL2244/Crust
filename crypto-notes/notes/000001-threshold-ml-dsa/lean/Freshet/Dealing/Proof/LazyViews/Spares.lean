import Freshet.Dealing.Proof.LazyViews.Lots
import Freshet.Dealing.Proof.LazyViews.Steps
/-! # The requests for spares and for masters

A spare lot is no target, so both sides draw equal bits, openings and seeds, and show the same. A master is drawn alike on
both sides once the nonces went to the views game, and the listed openings read only the openings of lots, which are
equal at targets too. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ σ' : Joint G} {κ : Fin G.U} {i l : Party G} {b : Lot G}

/-- The relation from its form with the marks of a state that has the same flags. -/
theorem Rel.of_link (h : Rel κ σ) (k : Link κ (marksOf κ σ.R) σ') (e1 : σ'.R.keyed = σ.R.keyed)
    (e2 : σ'.R.tabled = σ.R.tabled) (e3 : σ'.R.dealtV = σ.R.dealtV) : Rel κ σ' := by
  have e : marksOf κ σ'.R = marksOf κ σ.R := by unfold marksOf; rw [e1, e2, e3]
  exact ⟨e ▸ k, by rw [e1, e2]; exact h.flags.keyed, by rw [e3]; exact h.flags.dealt⟩
/-- The draw of a lot between related states. -/
theorem rel_ensureLot (hG : G.Valid) (h : Rel κ σ) (hi : i ∉ G.C)
    (hkf : σ.R.keyed κ = false → ∀ k, ∃ d, heldDeal σ.L.s κ = some d ∧ b ≠ d.key i k)
    (hlf : σ.R.tabled κ = false → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, b ≠ d.kept i n) :
    Both a σ (ensureLot κ a.2 i b) (ensureLotV κ a.2 i b) fun _ _ σ' => Rel κ σ' ∧ Kept σ σ' :=
  (both_ensureLot hG h.link hi (fun k e => hkf e k) hlf).mono fun _ _ _ r =>
    ⟨h.of_link r.1 (by rw [r.2.R]) (by rw [r.2.R]) (by rw [r.2.R]), r.2.kept⟩
theorem op_one_ne_zero : (1 : Op) ≠ 0 := fun e => by simpa using congrFun e 0

/-! ## Seeds -/
/-- The state with a seed recorded. -/
def setSeed (κ : Fin G.U) (i : Party G) (b : Lot G) (x : Op) (st : LState G) : LState G :=
  { st with seeds := update st.seeds κ (update (st.seeds κ) i (update (st.seeds κ i) b (some x))) }
theorem setSeed_none {κ' : Fin G.U} {i' : Party G} {b' : Lot G} {x : Op} {st : LState G}
    (h : (setSeed κ i b x st).seeds κ' i' b' = none) : (κ', i', b') ≠ (κ, i, b) ∧ st.seeds κ' i' b' = none := by
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : i' = i
    · subst h2
      by_cases h3 : b' = b
      · subst h3; simp [setSeed] at h
      · exact ⟨by simp [h3], by simpa [setSeed, update_of_ne h3] using h⟩
    · exact ⟨by simp [h2], by simpa [setSeed, update_of_ne h2] using h⟩
  · exact ⟨by simp [h1], by simpa [setSeed, update_of_ne h1] using h⟩
theorem Link.drawSeed (h : Link κ m σ) (x : Op) :
    Link κ m { σ with L := setSeed κ i b x σ.L, TL := update σ.TL (.list κ i 0 b) (some x),
                      R := { σ.R with l := setSeed κ i b x σ.R.l } } := by
  refine h.frame (ex := m.ex) ⟨fun x => ?_, fun z => ?_, h.tabs.own, fun z hz => ?_⟩
    ⟨h.fresh.pre, fun κ' i' b' e => ?_, fun κ' i' b' e => ?_, fun κ' i' hΛ e => ?_, fun κ' i' e => ?_⟩
    ⟨h.draws.sent, ?_, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => e) (fun _ _ _ _ => rfl)
    (fun k e => (h.kf k e).2) h.lf
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.h x)
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.g z)
  · exact (update_of_ne (fun e => by subst e; exact hz) _ _).trans (h.tabs.rest z hz)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.lot _ _ _ e)
  · obtain ⟨e1, e2⟩ := setSeed_none e
    exact (update_of_ne (by simpa using e1) _ _).trans (h.fresh.seed _ _ _ e2)
  · exact (update_of_ne (by simp [op_one_ne_zero]) _ _).trans (h.fresh.master _ _ hΛ e)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.rows _ _ e)
  · show (setSeed κ i b x σ.L).seeds = (setSeed κ i b x σ.R.l).seeds
    simp only [setSeed, h.draws.seeds]
/-- A seed, drawn on both sides. -/
theorem both_hid_seed (h : Link κ m σ) (hs : σ.L.seeds κ i b = none) :
    Both a σ (hid (.seed κ i b)) (hidV (.seed κ i b)) fun x y σ' =>
      x = y ∧ σ' = { σ with TL := update σ.TL (.list κ i 0 b) (some x) } := by
  unfold Both
  rw [runL_hid _ _ (h.fresh.pre _)]
  show Cpl _ ((lawWith roL (read (.list κ i 0 b)) σ.TL).map _) (runR a (draw (unif Op)) σ.R (σ.VS, σ.TV))
  rw [lawWith_read_new (h.fresh.seed κ i b hs), PMF.map_comp, runR_draw]
  exact Cpl.map (Cpl.mono (Coupled.refl _) fun x y e => by subst e; exact ⟨rfl, rfl⟩)
/-- **A spare, shown on both sides.** -/
theorem both_showSpare (hG : G.Valid) (h : Rel κ σ) {d : Deal G} (hd : heldDeal σ.L.s κ = some d) (hi : i ∉ G.C)
    (hs : d.Spare i b) (acc : Party G → Lot G → Option (Pair × Op × Op)) :
    Both a σ (showSpare κ a i b acc) (showSpareV κ a i b acc) fun x y σ' => x = y ∧ Rel κ σ' ∧ Kept σ σ' := by
  unfold showSpare showSpareV
  refine (rel_ensureLot hG h hi (fun _ k => ⟨d, hd, hs.2.1 k⟩) fun _ => ⟨d, hd, hs.2.2⟩).bind fun _ _ σ1 ⟨r1, k1⟩ => ?_
  refine Both.get_left (Both.getL_right ?_)
  have e1 : σ1.R.l.lots κ i b = σ1.L.lots κ i b :=
    (r1.link.draws.lotEq κ i b (not_target_spare hG r1.link.inv (k1.s ▸ hd) hs)).symm
  rw [e1, ← r1.link.draws.seeds]
  rcases σ1.L.lots κ i b with _ | y
  · exact Both.pure ⟨rfl, r1, k1⟩
  · rcases e2 : σ1.L.seeds κ i b with _ | x
    · refine (both_hid_seed r1.link e2).bind fun x _ σ2 ⟨e3, e4⟩ => ?_
      subst e3 e4
      exact Cpl.pure ⟨rfl, r1.of_link ((r1.link.drawSeed x).writeBoth (z := .draw (κ, i, b) x) trivial (by simp) y) rfl rfl rfl,
        k1.trans ⟨rfl, fun _ _ e => e, fun _ e => e, fun _ e => e⟩⟩
    · exact Cpl.pure ⟨rfl, r1, k1⟩
/-- **The request for spares.** -/
theorem sparesStep (hG : G.Fit) (hs : SessionStep G) : AskStep (G := G) .spares := by
  intro a κ l σ hl h hb
  refine ready_session hs h hb fun σ1 r1 _ => ?_
  refine Both.get_left (Both.getL_right ?_)
  rw [← (r1.link.same.proc κ l).deal]
  rcases (σ1.L.s.proc κ l).deal with _ | d
  · exact Both.pure (.inr ⟨rfl, r1⟩)
  · by_cases hd : σ1.L.s.HoldsDeal κ l d
    · have hd' : σ1.R.l.s.HoldsDeal κ l d := r1.link.same.holdsDeal.1 hd
      have held : heldDeal σ1.L.s κ = some d := (heldDeal_iff hG.1).2 ⟨l, hl, hd⟩
      simp only [if_pos hd, if_pos hd']
      refine (Both.foldlM (fun _ x y σ' => x = y ∧ Rel κ σ' ∧ Kept σ1 σ') (fun i _ x y σ2 ⟨e, r2, k2⟩ => ?_) _ _ _ σ1
        ⟨rfl, r1, Kept.refl _⟩).bind fun x y σ' ⟨e, r, _⟩ => Both.pure (.inr ⟨by rw [e], r⟩)
      refine Both.foldlM (fun _ x y σ' => x = y ∧ Rel κ σ' ∧ Kept σ1 σ') (fun b _ x y σ3 ⟨e, r3, k3⟩ => ?_) _ _ _ σ2
        ⟨e, r2, k2⟩
      subst e
      by_cases hc : i ∉ G.C ∧ d.Spare i b
      · simp only [if_pos hc]
        exact (both_showSpare hG.1 r3 (k3.s ▸ held) hc.1 hc.2 x).mono fun _ _ _ r => ⟨r.1, r.2.1, k3.trans r.2.2⟩
      · simp only [if_neg hc]
        exact Both.pure ⟨rfl, r3, k3⟩
    · have hd' : ¬ σ1.R.l.s.HoldsDeal κ l d := fun e => hd (r1.link.same.holdsDeal.2 e)
      simp only [if_neg hd, if_neg hd']
      exact Both.pure (.inr ⟨rfl, r1⟩)

/-! ## Masters -/
/-- The state with a master recorded. -/
def setMaster (κ : Fin G.U) (i : Party G) (x : Op) (st : LState G) : LState G :=
  { st with masters := update st.masters κ (update (st.masters κ) i (some x)) }
theorem setMaster_none {κ' : Fin G.U} {i' : Party G} {x : Op} {st : LState G}
    (h : (setMaster κ i x st).masters κ' i' = none) : (κ', i') ≠ (κ, i) ∧ st.masters κ' i' = none := by
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : i' = i
    · subst h2; simp [setMaster] at h
    · exact ⟨by simp [h2], by simpa [setMaster, update_of_ne h2] using h⟩
  · exact ⟨by simp [h1], by simpa [setMaster, update_of_ne h1] using h⟩
theorem Link.drawMaster (h : Link κ m σ) (hΛ : 0 < G.Λ) (x : Op) :
    Link κ m { σ with L := setMaster κ i x σ.L, TL := update σ.TL (.list κ i 1 ⟨0, hΛ⟩) (some x),
                      R := { σ.R with l := setMaster κ i x σ.R.l } } := by
  refine h.frame (ex := m.ex) ⟨fun x => ?_, fun z => ?_, h.tabs.own, fun z hz => ?_⟩
    ⟨h.fresh.pre, fun κ' i' b' e => ?_, fun κ' i' b' e => ?_, fun κ' i' hΛ e => ?_, fun κ' i' e => ?_⟩
    ⟨h.draws.sent, h.draws.seeds, ?_, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => e) (fun _ _ _ _ => rfl)
    (fun k e => (h.kf k e).2) h.lf
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.h x)
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.g z)
  · exact (update_of_ne (fun e => by subst e; exact hz) _ _).trans (h.tabs.rest z hz)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.lot _ _ _ e)
  · exact (update_of_ne (by simp [op_one_ne_zero.symm]) _ _).trans (h.fresh.seed _ _ _ e)
  · obtain ⟨e1, e2⟩ := setMaster_none e
    exact (update_of_ne (by simpa using e1) _ _).trans (h.fresh.master _ _ hΛ e2)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.rows _ _ e)
  · show (setMaster κ i x σ.L).masters = (setMaster κ i x σ.R.l).masters
    simp only [setMaster, h.draws.masters]
/-- A master, drawn on both sides. -/
theorem both_hid_master (h : Link κ m σ) (hΛ : 0 < G.Λ) (hs : σ.L.masters κ i = none) :
    Both a σ (hid (.master κ i)) (hidV (.master κ i)) fun x y σ' =>
      x = y ∧ σ' = { σ with TL := update σ.TL (.list κ i 1 ⟨0, hΛ⟩) (some x) } := by
  unfold Both
  rw [runL_hid _ _ (h.fresh.pre _)]
  have e : hidRead (.master κ i) = read (.list κ i 1 ⟨0, hΛ⟩) := dif_pos hΛ
  rw [e]
  show Cpl _ ((lawWith roL (read (.list κ i 1 ⟨0, hΛ⟩)) σ.TL).map _) (runR a (draw (unif Op)) σ.R (σ.VS, σ.TV))
  rw [lawWith_read_new (h.fresh.master κ i hΛ hs), PMF.map_comp, runR_draw]
  exact Cpl.map (Cpl.mono (Coupled.refl _) fun x y e => by subst e; exact ⟨rfl, rfl⟩)
/-- **A master with its nonce lots, on both sides**, once the nonces went to the views game. -/
theorem both_ensureMaster (hG : G.Valid) (h : Rel κ σ) (hΛ : 0 < G.Λ) (hi : i ∉ G.C) (ht : σ.R.tabled κ = true) :
    Both a σ (ensureMaster κ a.2 i) (ensureMasterV κ a.2 i) fun _ _ σ' => Rel κ σ' ∧ Kept σ σ' := by
  unfold ensureMaster ensureMasterV
  refine Both.get_left (Both.getL_right ?_)
  rw [← h.link.draws.sent, ← h.link.draws.masters]
  rcases σ.L.sent κ i with _ | snt
  · exact Both.pure ⟨h, Kept.refl _⟩
  rcases e1 : σ.L.masters κ i with _ | x
  swap
  · exact Both.pure ⟨h, Kept.refl _⟩
  refine (both_hid_master h.link hΛ e1).bind fun x _ σ1 ⟨e2, e3⟩ => ?_
  subst e2 e3
  refine Both.modify_left (Both.modifyL_right ?_)
  refine Both.forM (fun _ σ' => Rel κ σ' ∧ Kept σ σ') (fun b _ σ2 ⟨r2, k2⟩ => ?_) _ _
    ⟨h.of_link (h.link.drawMaster hΛ x) rfl rfl rfl, rfl, fun _ _ e => e, fun _ e => e, fun _ e => e⟩
  by_cases hb : b.val < G.ks
  · simp only [if_pos hb]; exact Both.pure ⟨r2, k2⟩
  simp only [if_neg hb]
  have t2 := k2.tabled κ ht
  refine (rel_ensureLot hG r2 hi (fun e => by rw [r2.flags.keyed t2] at e; cases e)
    fun e => by rw [t2] at e; cases e).bind fun _ _ σ3 ⟨r3, k3⟩ => ?_
  refine Both.get_left (Both.getL_right ?_)
  have e4 := r3.link.draws.lotOp κ i b
  rcases e5 : σ3.L.lots κ i b with _ | y <;> rcases e6 : σ3.R.l.lots κ i b with _ | y' <;> rw [e5, e6] at e4
  · exact Both.pure ⟨r3, k2.trans k3⟩
  · cases e4
  · cases e4
  · have e7 : y'.2 = y.2 := (Option.some.inj e4).symm
    simp only [e7]
    exact Cpl.pure ⟨r3.of_link (r3.link.writeBoth (z := .list κ i x b) trivial (by simp) (snt.listed b - y.2)) rfl rfl rfl,
      (k2.trans k3).trans ⟨rfl, fun _ _ e => e, fun _ e => e, fun _ e => e⟩⟩
/-- A holder's shares of the masters are equal on both sides, once the records are up to date. -/
theorem master_eq (h : Link κ m σ) (s1 : Synced κ σ.L) (s2 : Synced κ σ.R.l) (hi : i ∉ G.C) :
    ((σ.L.s.proc κ l).got i).map (fun t => t.2.2.1.master) = ((σ.R.l.s.proc κ l).got i).map fun t => t.2.2.1.master := by
  have e := (h.same.proc κ l).gotH i
  rcases e1 : (σ.L.s.proc κ l).got i with _ | t <;> rcases e2 : (σ.R.l.s.proc κ l).got i with _ | t'
  · rfl
  · simp [e1, e2] at e
  · simp [e1, e2] at e
  · simp only [Option.map_some, s1 l i t hi e1, s2 l i t' hi e2, holdingAt, h.draws.sent, h.draws.masters]
    rcases σ.R.l.sent κ i with _ | snt <;> rfl
/-- The reply to the request for masters. -/
theorem both_openMasters (hG : G.Valid) (h : Rel κ σ) :
    Both a σ (lAct κ a l .openMasters) (runAct a κ l .openMasters) (Good κ) := by
  refine both_act ?_
  have r := h.sync hG
  have s1 : Synced κ (σ.sync κ).L := synced_syncL κ σ.L
  have s2 : Synced κ (σ.sync κ).R.l := synced_syncL κ σ.R.l
  generalize σ.sync κ = σ1 at r s1 s2
  simp only [act]
  rw [← (r.link.same.proc κ l).plan]
  rcases (σ1.L.s.proc κ l).plan with _ | π
  · exact Both.pure (.inr ⟨rfl, r⟩)
  · by_cases hp : σ1.L.s.HoldsPlan κ l π
    · have hp' : σ1.R.l.s.HoldsPlan κ l π := r.link.same.holdsPlan.1 hp
      simp only [if_pos hp, if_pos hp']
      refine Both.pure (.inr ⟨congrArg some (funext fun i => ?_), r⟩)
      by_cases hc : i ∈ π.deal.counted ∧ i ∉ G.C
      · simp only [if_pos hc, master_eq r.link s1 s2 hc.2]
      · simp only [if_neg hc]
    · have hp' : ¬ σ1.R.l.s.HoldsPlan κ l π := fun e => hp (r.link.same.holdsPlan.2 e)
      simp only [if_neg hp, if_neg hp']
      exact Both.pure (.inr ⟨rfl, r⟩)
/-- **The request for masters.** -/
theorem openMastersStep (hG : G.Fit) (hs : SessionStep G) (hn : NoncesStep G) : AskStep (G := G) .openMasters := by
  intro a κ l σ hl h hb
  refine ready_nonces hs hn h hb fun σ1 r1 _ n1 => ?_
  refine Both.get_left (Both.getL_right ?_)
  rw [← (r1.link.same.proc κ l).plan]
  rcases (σ1.L.s.proc κ l).plan with _ | π
  · exact both_openMasters hG.1 r1
  · by_cases hp : σ1.L.s.HoldsPlan κ l π
    · have hp' : σ1.R.l.s.HoldsPlan κ l π := r1.link.same.holdsPlan.1 hp
      have ht : σ1.R.tabled κ = true := n1 (by rw [(heldPlan_iff hG.1).2 ⟨l, hl, hp⟩]; rfl)
      simp only [if_pos hp, if_pos hp']
      refine (Both.forM (fun _ σ' => Rel κ σ' ∧ Kept σ1 σ') (fun i _ σ2 ⟨r2, k2⟩ => ?_) _ σ1 ⟨r1, Kept.refl _⟩).bind
        fun _ _ σ' r => both_openMasters hG.1 r.1
      by_cases hc : i ∈ π.deal.counted ∧ i ∉ G.C
      · simp only [if_pos hc]
        exact (both_ensureMaster hG.1 r2 (lots_pos hG.1 π.deal) hc.2 (k2.tabled κ ht)).mono
          fun _ _ _ r => ⟨r.1, k2.trans r.2⟩
      · simp only [if_neg hc]
        exact Both.pure ⟨r2, k2⟩
    · have hp' : ¬ σ1.R.l.s.HoldsPlan κ l π := fun e => hp (r1.link.same.holdsPlan.2 e)
      simp only [if_neg hp, if_neg hp']
      exact both_openMasters hG.1 r1
end Freshet.Dealing.LazyViews
