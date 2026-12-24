import Nunatak.Engine.Proof.Bound.PartApart
/-! # Parts under private tables: one part

Under the host with private tables, while no slip has come, the MAC entry of the dealer's part at a place is the dealer's own
answer for the request of that name, or its run has taken its part already. So a signer that takes a part finds either the
dealer's MAC, which gives its part, or a fresh uniform MAC, which the forger's matches with chance `2^-256`. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Slips
open scoped ENNReal

section Inv
variable {F : Field₂} {M : EtaMac} (c : Corruption)
/-- Each answer of the dealer is under the name of its request. -/
def DealtNamed (z : RState F M) : Prop := ∀ d ∈ z.dealt, (d.1, d.2.1) ∈ z.names
/-- Each MAC entry of a part for `E₁` in a hidden place is the dealer's answer for that name, or the run of that name and
role has taken its part or failed. -/
def PrivOne (z : RState F M) (t : PSt F M) : Prop :=
  ∀ (p : Party) (sd : Sid) (x : PartOne F M) (w : B32), hiddenKey c p →
    t.priv ((p, sd), false) (Call.mac 0 (.one x)) = some w →
    (∃ d ∈ z.dealt, d.2.1 = sd ∧ d.1.plan.roles (lacking (pieceOf 0)) = p ∧ d.2.2.1 = (x, w)) ∨
    (∃ (i : ℕ) (r : Run F M), z.runs[i]? = some r ∧ r.sid = some sd ∧ r.me = 0 ∧ settledPart r)
/-- The same for `E₂`. -/
def PrivTwo (z : RState F M) (t : PSt F M) : Prop :=
  ∀ (p : Party) (sd : Sid) (x : PartTwo F M) (w : B32), hiddenKey c p →
    t.priv ((p, sd), false) (Call.mac 0 (.two x)) = some w →
    (∃ d ∈ z.dealt, d.2.1 = sd ∧ d.1.plan.roles (lacking (pieceOf 1)) = p ∧ d.2.2.2 = (x, w)) ∨
    (∃ (i : ℕ) (r : Run F M), z.runs[i]? = some r ∧ r.sid = some sd ∧ r.me = 1 ∧ settledPart r)

theorem named_names' (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem keyCheck_nil_slips (z : RState F M) : (z.keyCheck []).slips = z.slips := by
  unfold RState.keyCheck; rw [slip_slips, if_neg (by simp)]
theorem lacking_pieceOf_role (i : Signer) : lacking (pieceOf i) = roleOf (1 - i) := by fin_cases i <;> rfl

/-- A hidden key at the place of the seed that a signer shares with the dealer: unless the dealer is corrupt. -/
theorem hidden_or_dealer {roles : Roles} {i : Signer} (hme : ¬ c.At roles (roleOf i)) :
    hiddenKey c (roles (lacking (pieceOf i))) ∨ c.At roles 0 := by
  by_cases hH : hiddenKey c (roles (lacking (pieceOf i)))
  · exact Or.inl hH
  · right
    unfold hiddenKey at hH
    push_neg at hH
    obtain ⟨ha, hne⟩ := hH
    refine ⟨ha, ?_⟩
    unfold Corruption.role
    rw [lacking_pieceOf_role] at hne
    have h1 : roles.symm c.party ≠ roleOf (1 - i) := fun e => hne (by rw [← e]; simp)
    have h2 : roles.symm c.party ≠ roleOf i := fun e => hme ⟨ha, e⟩
    generalize roles.symm c.party = ρ at h1 h2
    fin_cases i <;> fin_cases ρ <;> simp_all (config := { decide := true })
end Inv

section Step
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 1000000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)

theorem part_one_mean (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M) (hl : z.slips = []) (hG : z.Good c)
    (hD : DealtNamed z) (hP : PrivOne c z t) (i : ℕ) (p : PartOne F M) (mac : B32) :
    mean (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (labelledEngine H E c a sk piece (.inr (.part i (.inl p) mac)) (z, s)) t)
      (fun res => ind (res.1.2.1.slips.head? = some .part)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold labelledEngine
  simp only [engine, Sum.isLeft_inr]
  split
  · rename_i r hi
    split
    · rename_i _ _ rq sd hrq hsd
      split
      · rename_i hg
        rw [mean_lawWith_seq]
        refine mean_le _ fun res1 hres1 => ?_
        obtain ⟨esd, ez, hseed, hpriv⟩ := seedsZ_apart H E c a sk piece (hiddenKey c) (knownSeed Fpr keys) rq sd z s t
          res1 hres1
        rcases res1 with ⟨⟨seed, z₁, s₁⟩, t₁⟩
        dsimp only at esd ez hseed hpriv ⊢
        have hz₁ : z₁.slips = [] := by rw [ez, keyCheck_nil_slips]; exact hl
        rw [mean_lawWith_seq, run_ask_mac, mean_map]
        refine (mean_mono _ (g' := fun u => ind (mac = u.1 ∧ ¬ (¬ c.At rq.plan.roles 0 →
          ∃ d ∈ z₁.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.1 = (PartOne.restrict rq p, mac)))) fun u _ =>
            mean_le _ fun res hres => ?_).trans ?_
        · have hL := lawWith_leaves (P := fun res => res.2.1.slips = (z₁.slip .part (mac = u.1 ∧ ¬ (¬ c.At rq.plan.roles 0 →
            ∃ d ∈ z₁.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.1 = (PartOne.restrict rq p, mac)))).slips) (by
              repeat' (first
                | exact leaves_pure_of rfl
                | refine leaves_bind_of fun _ => ?_
                | split)) u.2 res hres
          rw [hL, slip_slips, hz₁]
          split_ifs with hc
          · rw [ind_pos hc]; exact ind_le_one _
          · simp [ind]
        · have hme : r.me = 0 := hg.2.2
          have hplan : rq.plan = r.plan := (Run.request_some hrq).1
          have hrmem : r ∈ z.runs := List.mem_of_getElem? hi
          have hhon : ¬ c.At rq.plan.roles (roleOf 0) := by
            rw [hplan, ← hme]; exact (hG.honest r hrmem).2.1
          have hv := (hseed (pieceOf 0)).1
          obtain ⟨v, hv⟩ := hv
          have hdec : dec ((Run.inputs F M a.2 r rq sd seed).seedD sd).linkMac = rq.plan.roles (lacking (pieceOf 0)) := by
            show dec ((seed (pieceOf r.me)) sd).linkMac = _
            rw [hme, hv]; exact dec_enc _
          rw [hdec, esd]
          have hdealt : z₁.dealt = z.dealt := by rw [ez]; simp [RState.keyCheck, RState.known]
          rcases hidden_or_dealer c hhon with hH | hdeal
          · have hL : ((rq.plan.roles (lacking (pieceOf 0)), sd), grp (macSlot (MacIn.one (F := F) (M := M)
                (PartOne.restrict rq p)))) ∈ t₁.names := by
              have := (hseed (pieceOf 0)).2 _ rfl hH
              rw [grpOf_roles] at this
              exact this
            simp only [apart, if_pos hH, if_pos hL]
            rw [mean_map]
            rcases hT : t₁.priv ((rq.plan.roles (lacking (pieceOf 0)), sd), false)
                (Call.mac 0 (.one (PartOne.restrict rq p))) with _ | w
            · rw [show grp (macSlot (MacIn.one (F := F) (M := M) (PartOne.restrict rq p))) = false from rfl,
                ro_none _ hT, mean_map]
              calc _ ≤ mean (unif B32) (fun v => ind (v ∈ ({mac} : Set B32))) :=
                    mean_mono _ fun v _ => ind_mono fun h => by simp [h.1]
                _ ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card B32 := mean_unif_set _ 1 (by simp)
                _ = (2 ^ 256 : ℝ≥0∞)⁻¹ := by rw [Slips.card_B32]; simp
            · rw [show grp (macSlot (MacIn.one (F := F) (M := M) (PartOne.restrict rq p))) = false from rfl,
                ro_some _ hT, mean_pure]
              refine le_trans (le_of_eq (ind_neg ?_)) (by simp)
              rintro ⟨hmw, hnG⟩
              have hw : t.priv ((rq.plan.roles (lacking (pieceOf 0)), sd), false)
                  (Call.mac 0 (.one (PartOne.restrict rq p))) = some w := by
                rw [← hpriv _ (Call.mac 0 (.one (PartOne.restrict rq p))) trivial]; exact hT
              rcases hP _ sd _ w hH hw with ⟨d, hd, hd1, -, hd3⟩ | ⟨i0, r0, hi0, hs0, hm0, hset⟩
              · apply hnG
                intro _
                obtain ⟨rq', hrq', hn'⟩ := hG.names.runs r hrmem sd hsd
                rw [hrq] at hrq'; cases hrq'
                have hdn := hD d hd
                rw [hd1] at hdn
                have e1 := hG.names.one _ hdn _ hn' rfl
                refine ⟨d, hdealt ▸ hd, e1, hd1, ?_⟩
                rw [hd3, hmw]
              · obtain ⟨_, hR⟩ := hG.namesRuns
                have hlt0 := (List.getElem?_eq_some_iff.1 hi0).1
                have hlt := (List.getElem?_eq_some_iff.1 hi).1
                have e0 := (List.getElem?_eq_some_iff.1 hi0).2
                have e := (List.getElem?_eq_some_iff.1 hi).2
                have hij := hR.one i0 i hlt0 hlt sd (by rw [e0]; exact hs0) (by rw [e]; exact hsd)
                  (by rw [e0, e, hm0, hme])
                subst hij
                rw [hi] at hi0; cases hi0
                rcases hset with h | h
                · rw [hg.1] at h; cases h
                · exact hg.2.1 h
          · refine mean_le _ fun u _ => le_of_eq_of_le (ind_neg fun h => h.2 fun hn => absurd hdeal hn) (by simp)
      · simp [hl]
    · simp [hl]
  · simp [hl]
theorem part_two_mean (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M) (hl : z.slips = []) (hG : z.Good c)
    (hD : DealtNamed z) (hP : PrivTwo c z t) (i : ℕ) (p : PartTwo F M) (mac : B32) :
    mean (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (labelledEngine H E c a sk piece (.inr (.part i (.inr p) mac)) (z, s)) t)
      (fun res => ind (res.1.2.1.slips.head? = some .part)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold labelledEngine
  simp only [engine, Sum.isLeft_inr]
  split
  · rename_i r hi
    split
    · rename_i _ _ rq sd hrq hsd
      split
      · rename_i hg
        rw [mean_lawWith_seq]
        refine mean_le _ fun res1 hres1 => ?_
        obtain ⟨esd, ez, hseed, hpriv⟩ := seedsZ_apart H E c a sk piece (hiddenKey c) (knownSeed Fpr keys) rq sd z s t
          res1 hres1
        rcases res1 with ⟨⟨seed, z₁, s₁⟩, t₁⟩
        dsimp only at esd ez hseed hpriv ⊢
        have hz₁ : z₁.slips = [] := by rw [ez, keyCheck_nil_slips]; exact hl
        rw [mean_lawWith_seq, run_ask_mac, mean_map]
        refine (mean_mono _ (g' := fun u => ind (mac = u.1 ∧ ¬ (¬ c.At rq.plan.roles 0 →
          ∃ d ∈ z₁.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.2 = (PartTwo.restrict rq p, mac)))) fun u _ =>
            mean_le _ fun res hres => ?_).trans ?_
        · have hL := lawWith_leaves (P := fun res => res.2.1.slips = (z₁.slip .part (mac = u.1 ∧ ¬ (¬ c.At rq.plan.roles 0 →
            ∃ d ∈ z₁.dealt, d.1 = rq ∧ d.2.1 = sd ∧ d.2.2.2 = (PartTwo.restrict rq p, mac)))).slips) (by
              repeat' (first
                | exact leaves_pure_of rfl
                | refine leaves_bind_of fun _ => ?_
                | split)) u.2 res hres
          rw [hL, slip_slips, hz₁]
          split_ifs with hc
          · rw [ind_pos hc]; exact ind_le_one _
          · simp [ind]
        · have hme : r.me = 1 := hg.2.2
          have hplan : rq.plan = r.plan := (Run.request_some hrq).1
          have hrmem : r ∈ z.runs := List.mem_of_getElem? hi
          have hhon : ¬ c.At rq.plan.roles (roleOf 1) := by
            rw [hplan, ← hme]; exact (hG.honest r hrmem).2.1
          have hv := (hseed (pieceOf 1)).1
          obtain ⟨v, hv⟩ := hv
          have hdec : dec ((Run.inputs F M a.2 r rq sd seed).seedD sd).linkMac = rq.plan.roles (lacking (pieceOf 1)) := by
            show dec ((seed (pieceOf r.me)) sd).linkMac = _
            rw [hme, hv]; exact dec_enc _
          rw [hdec, esd]
          have hdealt : z₁.dealt = z.dealt := by rw [ez]; simp [RState.keyCheck, RState.known]
          rcases hidden_or_dealer c hhon with hH | hdeal
          · have hL : ((rq.plan.roles (lacking (pieceOf 1)), sd), grp (macSlot (MacIn.two (F := F) (M := M)
                (PartTwo.restrict rq p)))) ∈ t₁.names := by
              have := (hseed (pieceOf 1)).2 _ rfl hH
              rw [grpOf_roles] at this
              exact this
            simp only [apart, if_pos hH, if_pos hL]
            rw [mean_map]
            rcases hT : t₁.priv ((rq.plan.roles (lacking (pieceOf 1)), sd), false)
                (Call.mac 0 (.two (PartTwo.restrict rq p))) with _ | w
            · rw [show grp (macSlot (MacIn.two (F := F) (M := M) (PartTwo.restrict rq p))) = false from rfl,
                ro_none _ hT, mean_map]
              calc _ ≤ mean (unif B32) (fun v => ind (v ∈ ({mac} : Set B32))) :=
                    mean_mono _ fun v _ => ind_mono fun h => by simp [h.1]
                _ ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card B32 := mean_unif_set _ 1 (by simp)
                _ = (2 ^ 256 : ℝ≥0∞)⁻¹ := by rw [Slips.card_B32]; simp
            · rw [show grp (macSlot (MacIn.two (F := F) (M := M) (PartTwo.restrict rq p))) = false from rfl,
                ro_some _ hT, mean_pure]
              refine le_trans (le_of_eq (ind_neg ?_)) (by simp)
              rintro ⟨hmw, hnG⟩
              have hw : t.priv ((rq.plan.roles (lacking (pieceOf 1)), sd), false)
                  (Call.mac 0 (.two (PartTwo.restrict rq p))) = some w := by
                rw [← hpriv _ (Call.mac 0 (.two (PartTwo.restrict rq p))) trivial]; exact hT
              rcases hP _ sd _ w hH hw with ⟨d, hd, hd1, -, hd3⟩ | ⟨i0, r0, hi0, hs0, hm0, hset⟩
              · apply hnG
                intro _
                obtain ⟨rq', hrq', hn'⟩ := hG.names.runs r hrmem sd hsd
                rw [hrq] at hrq'; cases hrq'
                have hdn := hD d hd
                rw [hd1] at hdn
                have e1 := hG.names.one _ hdn _ hn' rfl
                refine ⟨d, hdealt ▸ hd, e1, hd1, ?_⟩
                rw [hd3, hmw]
              · obtain ⟨_, hR⟩ := hG.namesRuns
                have hlt0 := (List.getElem?_eq_some_iff.1 hi0).1
                have hlt := (List.getElem?_eq_some_iff.1 hi).1
                have e0 := (List.getElem?_eq_some_iff.1 hi0).2
                have e := (List.getElem?_eq_some_iff.1 hi).2
                have hij := hR.one i0 i hlt0 hlt sd (by rw [e0]; exact hs0) (by rw [e]; exact hsd)
                  (by rw [e0, e, hm0, hme])
                subst hij
                rw [hi] at hi0; cases hi0
                rcases hset with h | h
                · rw [hg.1] at h; cases h
                · exact hg.2.1 h
          · refine mean_le _ fun u _ => le_of_eq_of_le (ind_neg fun h => h.2 fun hn => absurd hdeal hn) (by simp)
      · simp [hl]
    · simp [hl]
  · simp [hl]
end Step

/-! ## What the steps keep -/
section Keep
variable {F : Field₂} {M : EtaMac}
/-- The slips of kind part are as they were. -/
def NoPartRel (z z' : RState F M) : Prop := SlipKind.part ∈ z'.slips → SlipKind.part ∈ z.slips
/-- The state before naming: the plan's names read if the plan is well formed. -/
def preNamed' (z : RState F M) (rq : Request) : RState F M := if rq.plan.Ok then z.reads rq.plan else z
theorem noPartRel_slip (z : RState F M) {k : SlipKind} (hk : k ≠ .part) (b : Prop) : NoPartRel z (z.slip k b) := fun e => by
  rcases (mem_slip_slips z k b).1 e with e | e
  · exact e
  · exact absurd e.2.symm hk
theorem noPartOps : KeepAllOps (NoPartRel (F := F) (M := M)) where
  refl z := id
  trans h h' := fun e => h (h' e)
  keyCheck z hid := noPartRel_slip z (by decide) _
  known z c rq sd seed := id
  coin z b := noPartRel_slip z (by decide) b
  dealerRel z b := noPartRel_slip z (by decide) b
  signerRel z b := noPartRel_slip z (by decide) b
  setRun z i r := id
  drop z p plan := id
  keep z r I := id
  join z rq sd idx := id
  forgerKeys z k := id
  named z rq sd := fun e => by
    have e' : SlipKind.part ∈ ((preNamed' z rq).slip .clash ((preNamed' z rq).clash rq sd)).slips := by
      unfold RState.named at e; unfold preNamed'; split_ifs at e ⊢ <;> exact e
    rcases (mem_slip_slips _ _ _).1 e' with e' | e'
    · unfold preNamed' at e'; split_ifs at e' <;> exact e'
    · exact absurd e'.2 (by decide)
  fresh z b := noPartRel_slip z (by decide) b
  reads z p := id
  addRun z r := id

/-- The answers of the dealer are as they were and the names only grow. -/
def DealtRel (z z' : RState F M) : Prop := z'.dealt = z.dealt ∧ ∀ y ∈ z.names, y ∈ z'.names
theorem dealtOps : KeepAllOps (DealtRel (F := F) (M := M)) where
  refl z := ⟨rfl, fun _ h => h⟩
  trans h h' := ⟨h'.1.trans h.1, fun y hy => h'.2 y (h.2 y hy)⟩
  keyCheck z hid := ⟨by simp [RState.keyCheck], fun y h => by simpa [RState.keyCheck] using h⟩
  known z c rq sd seed := ⟨rfl, fun _ h => h⟩
  coin z b := ⟨by simp, fun y h => by simpa using h⟩
  dealerRel z b := ⟨by simp, fun y h => by simpa using h⟩
  signerRel z b := ⟨by simp, fun y h => by simpa using h⟩
  setRun z i r := ⟨rfl, fun _ h => h⟩
  drop z p plan := ⟨rfl, fun _ h => h⟩
  keep z r I := ⟨rfl, fun _ h => h⟩
  join z rq sd idx := ⟨rfl, fun _ h => h⟩
  forgerKeys z k := ⟨rfl, fun _ h => h⟩
  named z rq sd := by
    refine ⟨?_, fun y h => ?_⟩
    · unfold RState.named; split_ifs <;> simp [RState.reads]
    · rw [named_names']; exact List.mem_append_left _ h
  fresh z b := ⟨by simp, fun y h => by simpa using h⟩
  reads z p := ⟨rfl, fun _ h => h⟩
  addRun z r := ⟨rfl, fun _ h => h⟩
end Keep

/-! ## The invariant through a step -/
section InvStep
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)

/-- What a live state of the run under private tables holds. -/
structure Held (z : RState F M) (t : PSt F M) : Prop where
  good : z.Good c
  dealt : DealtNamed z
  one : PrivOne c z t
  two : PrivTwo c z t

theorem settles_labelled (forger : Bool) :
    Settles (W := Wp H E) c (labelled (F := F) (M := M) H E c a sk piece forger).settle :=
  fun seed rq sd z st hN hR hm _ hrd => records_length c a piece seed rq sd z st.1 hN hR hm hrd

theorem runs_setRun_at {z₀ : RState F M} {i : ℕ} (hlt : i < z₀.runs.length) (r₀ : Run F M) :
    (z₀.setRun i r₀).runs[i]? = some r₀ := by
  simp [RState.setRun, hlt]

/-- The entries of the MACs of parts are kept, the answers of the dealer only grow and the runs keep their role and name: then
the invariant on the MACs of parts holds on. -/
theorem priv_keep {z z' : RState F M} {t t' : PSt F M} (h1 : PrivOne c z t) (h2 : PrivTwo c z t)
    (hp : ∀ g y, PartPt y → t'.priv g y = t.priv g y) (hd : ∀ d ∈ z.dealt, d ∈ z'.dealt) (hr : RunKeep z z') :
    PrivOne c z' t' ∧ PrivTwo c z' t' := by
  refine ⟨fun p sd x w hH hw => ?_, fun p sd x w hH hw => ?_⟩
  · rw [hp _ (Call.mac 0 (.one x)) trivial] at hw
    rcases h1 p sd x w hH hw with ⟨d, hdm, h⟩ | ⟨i, r, hi, hs, hm, hset⟩
    · exact Or.inl ⟨d, hd d hdm, h⟩
    · obtain ⟨r', hi', hsr⟩ := hr.2 i r hi
      exact Or.inr ⟨i, r', hi', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
  · rw [hp _ (Call.mac 0 (.two x)) trivial] at hw
    rcases h2 p sd x w hH hw with ⟨d, hdm, h⟩ | ⟨i, r, hi, hs, hm, hset⟩
    · exact Or.inl ⟨d, hd d hdm, h⟩
    · obtain ⟨r', hi', hsr⟩ := hr.2 i r hi
      exact Or.inr ⟨i, r', hi', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩

/-- **Asks other than the dealer's answer and a part** keep what live states hold. -/
theorem held_other (x : FAsk F M (Wp H E)) (hd : ∀ rq t₁ t₂, x ≠ Sum.inr (RAsk.deal rq t₁ t₂))
    (hp : ∀ i y mac, x ≠ Sum.inr (RAsk.part i y mac)) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M)
    (hz : Held c z t) :
    ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys)) (labelledEngine H E c a sk piece x (z, s)) t).support,
      res.1.2.1.slips = [] → Held c res.1.2.1 res.2 := by
  intro res hres hl
  have hG := lawWith_leaves (engine_good _ a.2 c piece (settles_labelled H E c a sk piece _) x z s hz.good) t res hres hl
  have hD := lawWith_leaves (engine_keeps_all dealtOps _ a.2 c piece x
    (fun i y mac e => absurd e (hp i y mac)) (fun rq t₁ t₂ e => absurd e (hd rq t₁ t₂)) z s) t res hres
  have hR := lawWith_leaves (engine_runKeep _ a.2 c piece x z s fun r hr => hz.good.otherName r hr) t res hres
  have hP := apart_keeps_partPt (hiddenKey c) (knownSeed Fpr keys) (step_noPartMac H E c a sk piece x hd hp (z, s)) t res hres
  obtain ⟨h1, h2⟩ := priv_keep c hz.one hz.two hP (fun d hdm => by rw [hD.1]; exact hdm) hR
  refine ⟨hG, fun d hdm => hD.2 _ (hz.dealt d (hD.1 ▸ hdm)), h1, h2⟩

set_option maxHeartbeats 1000000 in
/-- **The dealer's answer** keeps what live states hold: the MAC entries that it writes are its own answers, which it lists. -/
theorem held_deal (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M)
    (hz : Held c z t) :
    ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (labelledEngine H E c a sk piece (.inr (.deal rq t₁ t₂)) (z, s)) t).support,
      res.1.2.1.slips = [] → Held c res.1.2.1 res.2 := by
  intro res hres hl
  have hG := lawWith_leaves (engine_good _ a.2 c piece (settles_labelled H E c a sk piece _) _ z s hz.good) t res hres hl
  have hR := lawWith_leaves (engine_runKeep _ a.2 c piece _ z s fun r hr => hz.good.otherName r hr) t res hres
  suffices h : DealtNamed res.1.2.1 ∧ PrivOne c res.1.2.1 res.2 ∧ PrivTwo c res.1.2.1 res.2 from
    ⟨hG, h.1, h.2.1, h.2.2⟩
  clear hG hl
  unfold labelledEngine at hres
  simp only [engine, Sum.isLeft_inr] at hres
  split_ifs at hres with hg
  · rw [mem_lawWith_seq] at hres
    obtain ⟨u1, hu1, hres⟩ := hres
    have hp1 := apart_keeps_partPt (hiddenKey c) (knownSeed Fpr keys) (by exact allCalls_map (allCalls_call rfl)) t u1 hu1
    rcases u1 with ⟨⟨sd, s₁⟩, t₁'⟩
    dsimp only at hres hp1
    rw [mem_lawWith_seq] at hres
    obtain ⟨u2, hu2, hres⟩ := hres
    obtain ⟨esd, ez, hseed, hp2⟩ := seedsZ_apart H E c a sk piece (hiddenKey c) (knownSeed Fpr keys) rq sd
      (z.named rq sd) s₁ t₁' u2 hu2
    rcases u2 with ⟨⟨seed, z₂, s₂⟩, t₂'⟩
    dsimp only at hres esd ez hseed hp2
    have hz₂d : z₂.dealt = z.dealt := by
      rw [ez]; unfold RState.keyCheck; rw [slip_dealt]; exact (dealtOps.named z rq sd).1
    have hz₂n : z₂.names = z.names ++ [(rq, sd)] := by
      rw [ez]; unfold RState.keyCheck; rw [slip_names]; exact named_names' z rq sd
    split_ifs at hres with htag
    · rw [mem_lawWith_seq] at hres
      obtain ⟨u3, hu3, hres⟩ := hres
      rcases u3 with ⟨⟨out, s₃⟩, t₃⟩
      rw [mem_lawWith_pure] at hres
      subst hres
      dsimp only at hR ⊢
      have hcov := (apart_covered (hiddenKey c) (knownSeed Fpr keys)
        (run_covered_lift H E c a sk piece (dealer_covered a.2 rq sd (seed 0) (seed 1) _ _) s₂) t₂' _ hu3).2
      have hans := apart_answers (hiddenKey c) (knownSeed Fpr keys)
        (run_answers_lift H E c a sk piece (dealer_answers a.2 rq sd (seed 0) (seed 1) _ _ []) s₂) t₂' t₂'
        (fun _ h => h) (fun e he => by cases he) _ hu3
      simp only [List.map_nil] at hcov hans
      obtain ⟨vA, hvA⟩ := (hseed 0).1
      obtain ⟨vB, hvB⟩ := (hseed 1).1
      have hA : dec (seed 0 sd).linkMac = rq.plan.roles (lacking 0) := by rw [hvA]; exact dec_enc _
      have hB : dec (seed 1 sd).linkMac = rq.plan.roles (lacking 1) := by rw [hvB]; exact dec_enc _
      have hdm : (rq, sd, out) ∈ (z₂.dealt ++ [(rq, sd, out)]) := List.mem_append_right _ (List.mem_singleton_self _)
      refine ⟨fun d hd => ?_, fun p sd' x w hH hw => ?_, fun p sd' x w hH hw => ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · rw [hz₂d] at hd
          have := hz.dealt d hd
          show (d.1, d.2.1) ∈ z₂.names
          rw [hz₂n]; exact List.mem_append_left _ this
        · rw [List.mem_singleton.1 hd]
          show (rq, sd) ∈ z₂.names
          rw [hz₂n]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · by_cases hch : t₃.priv ((p, sd'), false) (Call.mac 0 (.one x)) =
            t₂'.priv ((p, sd'), false) (Call.mac 0 (.one x))
        · rw [hch, hp2 _ (Call.mac 0 (.one x)) trivial, hp1 _ (Call.mac 0 (.one x)) trivial] at hw
          rcases hz.one p sd' x w hH hw with ⟨d, hd, h⟩ | ⟨i, r, hi, hs, hm, hset⟩
          · exact Or.inl ⟨d, List.mem_append_left _ (hz₂d ▸ hd), h⟩
          · obtain ⟨r', hi', hsr⟩ := hR.2 i r hi
            exact Or.inr ⟨i, r', hi', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
        · obtain ⟨n, mm, v, hmem, hg₀, hy⟩ := hcov _ (Call.mac 0 (.one x)) trivial hch
          simp only [dealerMacs, liftK, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hmem
          rcases hmem with hmem | hmem
          · simp only [Sigma.mk.inj_iff] at hmem
            obtain ⟨hx1, hx2⟩ := hmem
            cases hx1
            simp only [Call.mac.injEq, MacIn.one.injEq, true_and] at hy
            subst hy
            simp only [Prod.mk.injEq] at hg₀
            obtain ⟨⟨hp, hsd⟩, -⟩ := hg₀
            rw [hA] at hp; rw [esd] at hsd
            subst hp
            rw [hsd] at hw ⊢
            have hval := hans ⟨KCall.mac (dec (seed 0 sd).linkMac, s₂.2) (.one out.1.1), out.1.2⟩
              (by simp [dealerMacs, liftK]) (by rw [hA]; exact hH) (by
                rw [hA, esd]
                have := (hseed 0).2 _ rfl (by exact hH)
                rw [grpOf_roles] at this
                exact this)
            rw [hA, esd, show grp (macSlot (MacIn.one (F := F) (M := M) out.1.1)) = false from rfl] at hval
            rw [hval] at hw
            cases hw
            exact Or.inl ⟨(rq, sd, out), hdm, rfl, rfl, rfl⟩
          · simp only [Sigma.mk.inj_iff] at hmem
            obtain ⟨hx1, -⟩ := hmem
            cases hx1
            simp at hy
      · by_cases hch : t₃.priv ((p, sd'), false) (Call.mac 0 (.two x)) =
            t₂'.priv ((p, sd'), false) (Call.mac 0 (.two x))
        · rw [hch, hp2 _ (Call.mac 0 (.two x)) trivial, hp1 _ (Call.mac 0 (.two x)) trivial] at hw
          rcases hz.two p sd' x w hH hw with ⟨d, hd, h⟩ | ⟨i, r, hi, hs, hm, hset⟩
          · exact Or.inl ⟨d, List.mem_append_left _ (hz₂d ▸ hd), h⟩
          · obtain ⟨r', hi', hsr⟩ := hR.2 i r hi
            exact Or.inr ⟨i, r', hi', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
        · obtain ⟨n, mm, v, hmem, hg₀, hy⟩ := hcov _ (Call.mac 0 (.two x)) trivial hch
          simp only [dealerMacs, liftK, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hmem
          rcases hmem with hmem | hmem
          · simp only [Sigma.mk.inj_iff] at hmem
            obtain ⟨hx1, -⟩ := hmem
            cases hx1
            simp at hy
          · simp only [Sigma.mk.inj_iff] at hmem
            obtain ⟨hx1, hx2⟩ := hmem
            cases hx1
            simp only [Call.mac.injEq, MacIn.two.injEq, true_and] at hy
            subst hy
            simp only [Prod.mk.injEq] at hg₀
            obtain ⟨⟨hp, hsd⟩, -⟩ := hg₀
            rw [hB] at hp; rw [esd] at hsd
            subst hp
            rw [hsd] at hw ⊢
            have hval := hans ⟨KCall.mac (dec (seed 1 sd).linkMac, s₂.2) (.two out.2.1), out.2.2⟩
              (by simp [dealerMacs, liftK]) (by rw [hB]; exact hH) (by
                rw [hB, esd]
                have := (hseed 1).2 _ rfl (by exact hH)
                rw [grpOf_roles] at this
                exact this)
            rw [hB, esd, show grp (macSlot (MacIn.two (F := F) (M := M) out.2.1)) = false from rfl] at hval
            rw [hval] at hw
            cases hw
            exact Or.inl ⟨(rq, sd, out), hdm, rfl, rfl, rfl⟩
    · rw [mem_lawWith_pure] at hres
      subst hres
      dsimp only at hR ⊢
      obtain ⟨h1, h2⟩ := priv_keep c hz.one hz.two (fun g y hy => (hp2 g y hy).trans (hp1 g y hy))
        (fun d hd => hz₂d ▸ hd) hR
      exact ⟨fun d hd => by rw [hz₂n]; exact List.mem_append_left _ (hz.dealt d (hz₂d ▸ hd)), h1, h2⟩
  · rw [mem_lawWith_pure] at hres
    subst hres
    exact ⟨hz.dealt, hz.one, hz.two⟩

set_option maxHeartbeats 1000000 in
/-- **A part for `E₁`** keeps what live states hold: its MAC entry is at its own run's place, which has taken its part or failed
after the step. -/
theorem held_part_one (i : ℕ) (p : PartOne F M) (mac : B32) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M)
    (hz : Held c z t) :
    ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (labelledEngine H E c a sk piece (.inr (.part i (.inl p) mac)) (z, s)) t).support,
      res.1.2.1.slips = [] → Held c res.1.2.1 res.2 := by
  intro res hres hl
  have hG := lawWith_leaves (engine_good _ a.2 c piece (settles_labelled H E c a sk piece _) _ z s hz.good) t res hres hl
  have hR := lawWith_leaves (engine_runKeep _ a.2 c piece _ z s fun r hr => hz.good.otherName r hr) t res hres
  have hD := lawWith_leaves (engine_keeps_all dealtOps _ a.2 c piece _
    (fun _ _ _ _ z b => ⟨by simp, fun y h => by simpa using h⟩) (fun rq t₁ t₂ e => by cases e) z s) t res hres
  suffices h : PrivOne c res.1.2.1 res.2 ∧ PrivTwo c res.1.2.1 res.2 from
    ⟨hG, fun d hd => hD.2 _ (hz.dealt d (hD.1 ▸ hd)), h.1, h.2⟩
  clear hG hl
  have keep : (∀ g y, PartPt y → res.2.priv g y = t.priv g y) → PrivOne c res.1.2.1 res.2 ∧ PrivTwo c res.1.2.1 res.2 :=
    fun hp => priv_keep c hz.one hz.two hp (fun d hd => by rw [hD.1]; exact hd) hR
  unfold labelledEngine at hres
  simp only [engine, Sum.isLeft_inr] at hres
  split at hres
  · rename_i r hi
    split at hres
    · rename_i _ _ rq sd hrq hsd
      split at hres
      · rename_i hg
        rw [mem_lawWith_seq] at hres
        obtain ⟨u1, hu1, hres⟩ := hres
        obtain ⟨esd, ez, hseed, hp1⟩ := seedsZ_apart H E c a sk piece (hiddenKey c) (knownSeed Fpr keys) rq sd z s t
          u1 hu1
        rcases u1 with ⟨⟨seed, z₁, s₁⟩, t₁⟩
        dsimp only at hres esd ez hseed hp1
        rw [mem_lawWith_seq, run_ask_mac] at hres
        obtain ⟨u2, hu2, hres⟩ := hres
        obtain ⟨u2', hu2', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu2
        have hmac := apart_mac_only (hiddenKey c) (knownSeed Fpr keys) _ _ _ u2' hu2'
        have hrest := apart_keeps_partPt (hiddenKey c) (knownSeed Fpr keys) (by
          repeat' (first
            | exact allCalls_pure _
            | exact run_callsD _ (labelled_calls H E c a sk piece) (digests_callsD inputsD_noPartMac _ _) _
            | exact run_callsD _ (labelled_calls H E c a sk piece) (send_callsD inputsD_noPartMac _ _ _) _
            | refine allCalls_bind ?_ fun _ => ?_
            | split)) u2'.2 res hres
        have hrun := lawWith_leaves (P := fun res => ∃ r', res.2.1.runs[i]? = some r' ∧ r'.sid = r.sid ∧ r'.me = r.me ∧
            settledPart r') (by
          have hz₁ : z₁.runs = z.runs := by rw [ez]; unfold RState.keyCheck; rw [slip_runs]; rfl
          have hlt : i < z₁.runs.length := by rw [hz₁]; exact (List.getElem?_eq_some_iff.1 hi).1
          have hlt' : ∀ b : Prop, i < (z₁.slip .part b).runs.length := fun b => by rw [slip_runs]; exact hlt
          repeat' (first
            | exact leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inr rfl⟩
            | exact leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inl rfl⟩
            | exact leaves_bind_with (leaves_serve_fst (send_part _ _ _) _ _) fun f hf =>
                leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inl (by rw [hf.1]; rfl)⟩
            | refine leaves_bind_of fun _ => ?_
            | split)) u2'.2 res hres
        obtain ⟨r', hi', hs', hm', hset'⟩ := hrun
        refine ⟨fun p' sd' x w hH hw => ?_, fun p' sd' x w hH hw => ?_⟩
        · by_cases hch : res.2.priv ((p', sd'), false) (Call.mac 0 (.one x)) =
              t.priv ((p', sd'), false) (Call.mac 0 (.one x))
          · rw [hch] at hw
            rcases hz.one p' sd' x w hH hw with ⟨d, hd, h⟩ | ⟨j, r₀, hj, hs, hm, hset⟩
            · exact Or.inl ⟨d, by rw [hD.1]; exact hd, h⟩
            · obtain ⟨r₁, hj', hsr⟩ := hR.2 j r₀ hj
              exact Or.inr ⟨j, r₁, hj', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
          · rw [hrest _ (Call.mac 0 (.one x)) trivial, ← hp1 _ (Call.mac 0 (.one x)) trivial] at hch
            obtain ⟨hg₀, -⟩ := hmac _ _ hch
            simp only [Prod.mk.injEq] at hg₀
            obtain ⟨⟨-, hsd'⟩, -⟩ := hg₀
            rw [esd] at hsd'
            rw [hsd']
            exact Or.inr ⟨i, r', hi', hs'.trans hsd, hm'.trans hg.2.2, hset'⟩
        · by_cases hch : res.2.priv ((p', sd'), false) (Call.mac 0 (.two x)) =
              t.priv ((p', sd'), false) (Call.mac 0 (.two x))
          · rw [hch] at hw
            rcases hz.two p' sd' x w hH hw with ⟨d, hd, h⟩ | ⟨j, r₀, hj, hs, hm, hset⟩
            · exact Or.inl ⟨d, by rw [hD.1]; exact hd, h⟩
            · obtain ⟨r₁, hj', hsr⟩ := hR.2 j r₀ hj
              exact Or.inr ⟨j, r₁, hj', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
          · rw [hrest _ (Call.mac 0 (.two x)) trivial, ← hp1 _ (Call.mac 0 (.two x)) trivial] at hch
            obtain ⟨-, hy⟩ := hmac _ _ hch
            simp at hy
      · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
    · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
  · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
set_option maxHeartbeats 1000000 in
/-- **A part for `E₂`** keeps what live states hold: its MAC entry is at its own run's place, which has taken its part or failed
after the step. -/
theorem held_part_two (i : ℕ) (p : PartTwo F M) (mac : B32) (z : RState F M) (s : Protocol.State M × Sid) (t : PSt F M)
    (hz : Held c z t) :
    ∀ res ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (labelledEngine H E c a sk piece (.inr (.part i (.inr p) mac)) (z, s)) t).support,
      res.1.2.1.slips = [] → Held c res.1.2.1 res.2 := by
  intro res hres hl
  have hG := lawWith_leaves (engine_good _ a.2 c piece (settles_labelled H E c a sk piece _) _ z s hz.good) t res hres hl
  have hR := lawWith_leaves (engine_runKeep _ a.2 c piece _ z s fun r hr => hz.good.otherName r hr) t res hres
  have hD := lawWith_leaves (engine_keeps_all dealtOps _ a.2 c piece _
    (fun _ _ _ _ z b => ⟨by simp, fun y h => by simpa using h⟩) (fun rq t₁ t₂ e => by cases e) z s) t res hres
  suffices h : PrivOne c res.1.2.1 res.2 ∧ PrivTwo c res.1.2.1 res.2 from
    ⟨hG, fun d hd => hD.2 _ (hz.dealt d (hD.1 ▸ hd)), h.1, h.2⟩
  clear hG hl
  have keep : (∀ g y, PartPt y → res.2.priv g y = t.priv g y) → PrivOne c res.1.2.1 res.2 ∧ PrivTwo c res.1.2.1 res.2 :=
    fun hp => priv_keep c hz.one hz.two hp (fun d hd => by rw [hD.1]; exact hd) hR
  unfold labelledEngine at hres
  simp only [engine, Sum.isLeft_inr] at hres
  split at hres
  · rename_i r hi
    split at hres
    · rename_i _ _ rq sd hrq hsd
      split at hres
      · rename_i hg
        rw [mem_lawWith_seq] at hres
        obtain ⟨u1, hu1, hres⟩ := hres
        obtain ⟨esd, ez, hseed, hp1⟩ := seedsZ_apart H E c a sk piece (hiddenKey c) (knownSeed Fpr keys) rq sd z s t
          u1 hu1
        rcases u1 with ⟨⟨seed, z₁, s₁⟩, t₁⟩
        dsimp only at hres esd ez hseed hp1
        rw [mem_lawWith_seq, run_ask_mac] at hres
        obtain ⟨u2, hu2, hres⟩ := hres
        obtain ⟨u2', hu2', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu2
        have hmac := apart_mac_only (hiddenKey c) (knownSeed Fpr keys) _ _ _ u2' hu2'
        have hrest := apart_keeps_partPt (hiddenKey c) (knownSeed Fpr keys) (by
          repeat' (first
            | exact allCalls_pure _
            | exact run_callsD _ (labelled_calls H E c a sk piece) (digests_callsD inputsD_noPartMac _ _) _
            | exact run_callsD _ (labelled_calls H E c a sk piece) (send_callsD inputsD_noPartMac _ _ _) _
            | refine allCalls_bind ?_ fun _ => ?_
            | split)) u2'.2 res hres
        have hrun := lawWith_leaves (P := fun res => ∃ r', res.2.1.runs[i]? = some r' ∧ r'.sid = r.sid ∧ r'.me = r.me ∧
            settledPart r') (by
          have hz₁ : z₁.runs = z.runs := by rw [ez]; unfold RState.keyCheck; rw [slip_runs]; rfl
          have hlt : i < z₁.runs.length := by rw [hz₁]; exact (List.getElem?_eq_some_iff.1 hi).1
          have hlt' : ∀ b : Prop, i < (z₁.slip .part b).runs.length := fun b => by rw [slip_runs]; exact hlt
          repeat' (first
            | exact leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inr rfl⟩
            | exact leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inl rfl⟩
            | exact leaves_bind_with (leaves_serve_fst (send_part _ _ _) _ _) fun f hf =>
                leaves_pure_of ⟨_, runs_setRun_at (hlt' _) _, rfl, rfl, Or.inl (by rw [hf.1]; rfl)⟩
            | refine leaves_bind_of fun _ => ?_
            | split)) u2'.2 res hres
        obtain ⟨r', hi', hs', hm', hset'⟩ := hrun
        refine ⟨fun p' sd' x w hH hw => ?_, fun p' sd' x w hH hw => ?_⟩
        · by_cases hch : res.2.priv ((p', sd'), false) (Call.mac 0 (.one x)) =
              t.priv ((p', sd'), false) (Call.mac 0 (.one x))
          · rw [hch] at hw
            rcases hz.one p' sd' x w hH hw with ⟨d, hd, h⟩ | ⟨j, r₀, hj, hs, hm, hset⟩
            · exact Or.inl ⟨d, by rw [hD.1]; exact hd, h⟩
            · obtain ⟨r₁, hj', hsr⟩ := hR.2 j r₀ hj
              exact Or.inr ⟨j, r₁, hj', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
          · rw [hrest _ (Call.mac 0 (.one x)) trivial, ← hp1 _ (Call.mac 0 (.one x)) trivial] at hch
            obtain ⟨-, hy⟩ := hmac _ _ hch
            simp at hy
        · by_cases hch : res.2.priv ((p', sd'), false) (Call.mac 0 (.two x)) =
              t.priv ((p', sd'), false) (Call.mac 0 (.two x))
          · rw [hch] at hw
            rcases hz.two p' sd' x w hH hw with ⟨d, hd, h⟩ | ⟨j, r₀, hj, hs, hm, hset⟩
            · exact Or.inl ⟨d, by rw [hD.1]; exact hd, h⟩
            · obtain ⟨r₁, hj', hsr⟩ := hR.2 j r₀ hj
              exact Or.inr ⟨j, r₁, hj', ((hsr.2.2.2.1 (by rw [hs]; rfl)).1.trans hs), hsr.1.trans hm, hsr.2.2.2.2 hset⟩
          · rw [hrest _ (Call.mac 0 (.two x)) trivial, ← hp1 _ (Call.mac 0 (.two x)) trivial] at hch
            obtain ⟨hg₀, -⟩ := hmac _ _ hch
            simp only [Prod.mk.injEq] at hg₀
            obtain ⟨⟨-, hsd'⟩, -⟩ := hg₀
            rw [esd] at hsd'
            rw [hsd']
            exact Or.inr ⟨i, r', hi', hs'.trans hsd, hm'.trans hg.2.2, hset'⟩
      · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
    · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
  · rw [mem_lawWith_pure] at hres; subst hres; exact keep fun _ _ _ => rfl
end InvStep
end Nunatak.Engine.Bound
