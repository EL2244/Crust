import Nunatak.Engine.Proof.Slips.DealerRan
import Nunatak.Engine.Proof.Facts.Claims
/-! # What the runs hold of a corrupt dealer's proof

Fix a table that holds all answers so far. Each run with a name has it from the table; under a corrupt dealer its first body
holds the first part that the table gives on its part, and once it took a body, the other signer's run holds a part with
the same digests whose first part passes the test. If these two parts have a false relation, the table is bad. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac}

/-! ## What the first part reads -/
theorem dealerTables_congr {I I' : Inputs F M} {P P' : Part F M} (st st' : RunState F M) (hA : I.A = I'.A)
    (hrq : I.rq = I'.rq) (hs : I.sid = I'.sid) (hme : I.me = I'.me) (hD : I.seedD = I'.seedD)
    (hP : Inputs.dealtIn P = Inputs.dealtIn P') : I.dealerTables P st = I'.dealerTables P' st' := by
  obtain ⟨A, rq, sid, me, sD, sC, g⟩ := I
  obtain ⟨A', rq', sid', me', sD', sC', g'⟩ := I'
  dsimp only at hA hrq hs hme hD
  subst hA hrq hs hme hD
  have : Inputs.loc ⟨A, rq, sid, me, sD, sC, g⟩ P st = Inputs.loc ⟨A, rq, sid, me, sD, sC', g'⟩ P' st' := by
    funext s k c
    have i : (Inputs.indices ⟨A, rq, sid, me, sD, sC, g⟩ st s k c).1 = (Inputs.indices ⟨A, rq, sid, me, sD, sC', g'⟩ st' s k c).1 := by
      cases s <;> simp only [Inputs.indices]
    unfold Inputs.loc; rw [hP, i]
  unfold Inputs.dealerTables
  rw [this]
theorem firstPart_congr {I I' : Inputs F M} (P : Part F M) (st st' : RunState F M) (hA : I.A = I'.A)
    (hrq : I.rq = I'.rq) (hs : I.sid = I'.sid) (hme : I.me = I'.me) (hD : I.seedD = I'.seedD) :
    I.firstPart P st = I'.firstPart P st' := by
  have e := dealerTables_congr (P := P) (P' := P) st st' hA hrq hs hme hD rfl
  obtain ⟨A, rq, sid, me, sD, sC, g⟩ := I
  obtain ⟨A', rq', sid', me', sD', sC', g'⟩ := I'
  dsimp only at hA hrq hs hme hD
  subst hA hrq hs hme hD
  unfold Inputs.firstPart
  rw [e]
  rfl
theorem digests_congr {I I' : Inputs F M} (P : Part F M) (hs : I.sid = I'.sid) (hD : I.seedD = I'.seedD) :
    I.digests P = I'.digests P := by
  unfold Inputs.digests
  rw [hs, hD]
/-- The tables of the dealer's proof have the shape of the plan's counts, at either signer. -/
theorem dealerTables_shape (hS : Facts.Sizes) (hL : Facts.Lanes) (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    (I.dealerTables P st).1 = Facts.laneShape I.rq.plan.fresh I.rq.plan.attempts.length Facts.dealerShape := by
  refine hL.1 I.rq _ _ fun s k c => ?_
  have h := hS.1 (I.loc P st) 0 (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
  split_ifs
  exacts [h.1 s k c, h.2.1 s k c]
theorem inputsOf_shape (hS : Facts.Sizes) (hL : Facts.Lanes) (A : Mat) (seedAt : Party → Sid → Seed F M) (rq : Request)
    (sd : Sid) (i : Signer) (P : Part F M) : ((inputsOf A seedAt rq sd i).dealerTables P blank).1 =
      Facts.laneShape rq.plan.fresh rq.plan.attempts.length Facts.dealerShape :=
  dealerTables_shape hS hL (inputsOf A seedAt rq sd i) P blank

variable {c : Corruption} {A : Mat} {seedAt : Party → Sid → Seed F M} {T T' : Tab (Call.Reply F M)}

/-- The table gives signer `me` the first part `fp` on its part `P`. -/
def First (A : Mat) (seedAt : Party → Sid → Seed F M) (T : Tab (Call.Reply F M)) (rq : Request) (sd : Sid) (me : Signer)
    (P : Part F M) (fp : F.E × FinalPair F) : Prop := Ran (Holds T) ((inputsOf A seedAt rq sd me).firstPart P blank) fp

/-- The table gives signer `me` the digests `gs` on its part `P`. -/
def Digests (A : Mat) (seedAt : Party → Sid → Seed F M) (T : Tab (Call.Reply F M)) (rq : Request) (sd : Sid) (me : Signer)
    (P : Part F M) (gs : Fin 6 → B64) : Prop := Ran (Holds T) ((inputsOf A seedAt rq sd me).digests P) gs

theorem ran_firstOne {I : Inputs F M} {p : PartOne F M} {st : RunState F M} {fp : F.E × FinalPair F}
    (h : Ran (Holds T) (I.firstPart (.inl p) st) fp) : ∃ gs r, Ran (Holds T) (I.digests (.inl p)) gs ∧
      Ran (Holds T) (I.dealerCoins gs) r ∧
      fp.2 = Check.Field.pair₁ F (I.dealerTables (.inl p) st).1 (I.dealerTables (.inl p) st).2.1
        (I.dealerTables (.inl p) st).2.2 r.1 (I.seedD I.sid).proofDealer r.2 := by
  unfold Inputs.firstPart at h
  obtain ⟨gs, d, h⟩ := ran_bind.1 h
  obtain ⟨⟨w, pts⟩, c, h⟩ := ran_bind.1 h
  obtain rfl := ran_pure.1 h
  exact ⟨gs, _, d, c, rfl⟩
theorem ran_firstTwo {I : Inputs F M} {p : PartTwo F M} {st : RunState F M} {fp : F.E × FinalPair F}
    (h : Ran (Holds T) (I.firstPart (.inr p) st) fp) : ∃ gs r, Ran (Holds T) (I.digests (.inr p)) gs ∧
      Ran (Holds T) (I.dealerCoins gs) r ∧
      fp.2 = Check.Field.pair₂ F (I.dealerTables (.inr p) st).1 (I.dealerTables (.inr p) st).2.1
        (I.dealerTables (.inr p) st).2.2 r.1 p.2.1 ((I.seedD I.sid).proofDealer 0) r.2 := by
  unfold Inputs.firstPart at h
  obtain ⟨gs, d, h⟩ := ran_bind.1 h
  obtain ⟨⟨w, pts⟩, c, h⟩ := ran_bind.1 h
  obtain rfl := ran_pure.1 h
  exact ⟨gs, _, d, c, rfl⟩
theorem not_doomed {S : Setting F} {t : Trace F} {I : Inst F} (hI : S.inst t.rq t.s t.h = I)
    (h : Check.Field.test F (Check.Field.pair₁ F I.pr I.u I.l₁ (Check.weights t.w) I.st₁ t.pts)
      (Check.Field.pair₂ F I.pr I.v I.l₂ (Check.weights t.w) t.lv I.pv t.pts)) : ¬ t.Doomed S 5 := by
  subst hI
  exact fun d => d h
theorem wrong {S : Setting F} {t : Trace F} {I : Inst F} (hI : S.inst t.rq t.s t.h = I)
    (h : ¬ Check.Holds I.pr I.u I.v I.l₁ I.l₂) : t.Wrong S := by
  subst hI
  exact h

/-- **Two first parts on the same digests that pass with a false relation leave the table bad.** -/
theorem bad_of_pass (hS : Facts.Sizes) (hL : Facts.Lanes) {rq : Request} {sd : Sid} {p₁ : PartOne F M} {p₂ : PartTwo F M}
    {fp₁ fp₂ : F.E × FinalPair F} (ok : rq.plan.Ok) (hc : c.At rq.plan.roles 0) (hn : T (.sid rq) = some sd)
    (h₁ : First A seedAt T rq sd 0 (.inl p₁) fp₁) (h₂ : First A seedAt T rq sd 1 (.inr p₂) fp₂) {gs : Fin 6 → B64}
    (g₁ : Digests A seedAt T rq sd 0 (.inl p₁) gs) (g₂ : Digests A seedAt T rq sd 1 (.inr p₂) gs)
    (ht : Check.Field.test F fp₁.2 fp₂.2)
    (hf : FalseRel ((inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank)
      ((inputsOf A seedAt rq sd 1).dealerTables (.inr p₂) blank)) : BadTable (setting c A seedAt) T := by
  obtain ⟨gs₁, r₁, d₁, c₁, b₁⟩ := ran_firstOne h₁
  obtain ⟨gs₂, r₂, d₂, c₂, b₂⟩ := ran_firstTwo h₂
  obtain rfl : gs₁ = gs₂ := (ran_unique (noDraw_digests _ _) d₁ g₁).trans (ran_unique (noDraw_digests _ _) g₂ d₂)
  obtain rfl : r₁ = r₂ := ran_unique (noDraw_dealerCoins _ _) c₁ c₂
  obtain ⟨W, ew, C⟩ := ran_dealerCoins _ c₂ rq p₂.1 p₂.2.1
  have d := ran_digests _ d₂
  have e₁ : (inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank =
      (inputsOf A seedAt rq sd 0).dealerTables (.inl 0) blank := dealerTables_congr _ _ rfl rfl rfl rfl rfl rfl
  have e₂ : (inputsOf A seedAt rq sd 1).dealerTables (.inr p₂) blank =
      (inputsOf A seedAt rq sd 1).dealerTables (.inr (p₂.1, 0)) blank :=
    dealerTables_congr _ _ rfl rfl rfl rfl rfl (by funext s; cases s <;> rfl)
  have e₃ : ((inputsOf A seedAt rq sd 1).dealerTables (.inr p₂) blank).1 =
      ((inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank).1 :=
    (inputsOf_shape hS hL A seedAt rq sd 1 _).trans (inputsOf_shape hS hL A seedAt rq sd 0 _).symm
  have hI : (setting c A seedAt).inst rq sd p₂.1 = ⟨((inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank).1,
      ((inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank).2.1,
      ((inputsOf A seedAt rq sd 1).dealerTables (.inr p₂) blank).2.1,
      ((inputsOf A seedAt rq sd 0).dealerTables (.inl p₁) blank).2.2,
      ((inputsOf A seedAt rq sd 1).dealerTables (.inr p₂) blank).2.2,
      ((inputsOf A seedAt rq sd 0).seedD sd).proofDealer, ((inputsOf A seedAt rq sd 1).seedD sd).proofDealer 0⟩ := by
    rw [e₁, e₂]; rfl
  rw [b₁, b₂, e₃, ew] at ht
  exact .inr ⟨⟨rq, sd, p₂.1, p₂.2.1, gs₁, W, r₁.2⟩, 5, le_rfl,
    ⟨⟨⟨ok, hc⟩, hn, d.1, fun i _ => d.2 i, fun i hi => C i hi.le⟩, C 5 le_rfl⟩,
    wrong hI ((hL.2.2.1 _ _).1 hf), not_doomed hI ht⟩

/-! ## The runs -/
/-- Some run in the role `me` has the request `rq`, the name `sd` and the part `P`. -/
def Held (rs : List (Run F M)) (me : Signer) (rq : Request) (sd : Sid) (P : Part F M) : Prop :=
  ∃ r ∈ rs, r.me = me ∧ r.request = some rq ∧ r.sid = some sd ∧ r.st.part = some P
/-- What holds of one run, beside the runs `rs` and the table `T`. -/
structure RunOk (c : Corruption) (A : Mat) (seedAt : Party → Sid → Seed F M) (T : Tab (Call.Reply F M))
    (rs : List (Run F M)) (r : Run F M) : Prop where
  plan : r.plan.Ok
  named : ∀ rq sd, r.request = some rq → r.sid = some sd → T (.sid rq) = some sd
  early : r.other = none → r.sid = none ∧ r.st.part = none
  quiet : r.st.part = none → r.st.mine = [] ∧ r.st.theirs = []
  form : ∀ P, r.st.part = some P → (P.isLeft = true ↔ r.me = 0)
  digests : ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P → c.At rq.plan.roles 0 →
    ∃ gs, r.gs = some gs ∧ Digests A seedAt T rq sd r.me P gs
  sent : ∀ rq sd P b, r.request = some rq → r.sid = some sd → r.st.part = some P → c.At rq.plan.roles 0 →
    r.st.mine.head? = some b → ∃ fp, b.first = some fp ∧ First A seedAt T rq sd r.me P fp
  took : ∀ rq sd P, r.request = some rq → r.sid = some sd → r.st.part = some P → c.At rq.plan.roles 0 →
    r.st.theirs ≠ [] → ∃ rq' P', Held rs (1 - r.me) rq' sd P' ∧ (rq' = rq → ∃ fp fp' gs, First A seedAt T rq sd r.me P fp ∧
      First A seedAt T rq sd (1 - r.me) P' fp' ∧ Digests A seedAt T rq sd r.me P gs ∧
      Digests A seedAt T rq sd (1 - r.me) P' gs ∧
      if r.me = 0 then Check.Field.test F fp.2 fp'.2 else Check.Field.test F fp'.2 fp.2)
/-- What holds of the runs and the slips, beside the table. -/
def Inv (c : Corruption) (A : Mat) (seedAt : Party → Sid → Seed F M) (T : Tab (Call.Reply F M)) (rs : List (Run F M))
    (sl : List SlipKind) : Prop :=
  (∀ r ∈ rs, RunOk c A seedAt T rs r) ∧ (sl = [] → (rs.map (·.own)).Nodup) ∧
  (sl.head? = some .dealerRel → BadTable (setting c A seedAt) T)

variable {rs rs' : List (Run F M)} {r r' : Run F M} {sl l : List SlipKind}
theorem RunOk.mono (h : RunOk c A seedAt T rs r) (e : ∀ z v, T z = some v → T' z = some v)
    (hh : ∀ me rq sd P, Held rs me rq sd P → Held rs' me rq sd P) : RunOk c A seedAt T' rs' r where
  plan := h.plan
  named rq sd a b := e _ _ (h.named rq sd a b)
  early := h.early
  quiet := h.quiet
  form := h.form
  digests rq sd P h₁ h₂ h₃ h₄ := (h.digests rq sd P h₁ h₂ h₃ h₄).imp fun _ x => ⟨x.1, Ran.mono e x.2⟩
  sent rq sd P b h₁ h₂ h₃ h₄ h₅ := (h.sent rq sd P b h₁ h₂ h₃ h₄ h₅).imp fun _ x => ⟨x.1, Ran.mono e x.2⟩
  took rq sd P h₁ h₂ h₃ h₄ h₅ := by
    obtain ⟨rq', P', a, b⟩ := h.took rq sd P h₁ h₂ h₃ h₄ h₅
    refine ⟨rq', P', hh _ _ _ _ a, fun x => ?_⟩
    obtain ⟨fp, fp', gs, f₁, f₂, f₃, f₄, f₅⟩ := b x
    exact ⟨fp, fp', gs, Ran.mono e f₁, Ran.mono e f₂, Ran.mono e f₃, Ran.mono e f₄, f₅⟩
theorem Inv.mono (h : Inv c A seedAt T rs sl) (e : ∀ z v, T z = some v → T' z = some v) : Inv c A seedAt T' rs sl :=
  ⟨fun r hr => (h.1 r hr).mono e fun _ _ _ _ => id, h.2.1, fun x => (h.2.2 x).mono e⟩
/-- More slips keep the invariant, if a slip of the dealer's kind that comes first finds a bad table. -/
theorem Inv.slips (h : Inv c A seedAt T rs sl) (hl : sl = [] → .dealerRel ∈ l → BadTable (setting c A seedAt) T) :
    Inv c A seedAt T rs (sl ++ l) := by
  refine ⟨h.1, fun e => h.2.1 (List.append_eq_nil_iff.1 e).1, fun e => ?_⟩
  cases sl with
  | nil => exact hl rfl (List.mem_of_mem_head? e)
  | cons k sl => exact h.2.2 e
/-- A new run keeps the invariant. -/
theorem Inv.append (h : Inv c A seedAt T rs sl) (hr : RunOk c A seedAt T rs r) (hn : sl = [] → ∀ x ∈ rs, x.own ≠ r.own) :
    Inv c A seedAt T (rs ++ [r]) sl := by
  have hh : ∀ me rq sd P, Held rs me rq sd P → Held (rs ++ [r]) me rq sd P :=
    fun _ _ _ _ ⟨x, hx, e⟩ => ⟨x, List.mem_append_left _ hx, e⟩
  refine ⟨fun x hx => ?_, fun e => ?_, h.2.2⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (h.1 x hx).mono (fun _ _ => id) hh
    · rw [List.mem_singleton.1 hx]; exact hr.mono (fun _ _ => id) hh
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.2.1 e, List.nodup_singleton _, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    exact hn e x hx
/-- A run replaced by one with the same bytes, and the same role, request, name and part if it had a part, keeps the invariant. -/
theorem Inv.set (h : Inv c A seedAt T rs sl) {i : ℕ} (hi : rs[i]? = some r) (ho : r'.own = r.own)
    (hk : ∀ P, r.st.part = some P → r'.me = r.me ∧ r'.request = r.request ∧ r'.sid = r.sid ∧ r'.st.part = some P)
    (hr : RunOk c A seedAt T rs r') : Inv c A seedAt T (rs.set i r') sl := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hi
  have hh : ∀ me rq sd P, Held rs me rq sd P → Held (rs.set i r') me rq sd P := by
    rintro me rq sd P ⟨x, hx, e₁, e₂, e₃, e₄⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    by_cases hji : i = j
    · subst hji
      obtain rfl : r = x := Option.some.inj (hi.symm.trans hj)
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hk P e₄
      exact ⟨r', List.mem_set hlt r', a₁.trans e₁, a₂.trans e₂, a₃.trans e₃, a₄⟩
    · exact ⟨x, List.mem_of_getElem? ((List.getElem?_set_ne hji).trans hj), e₁, e₂, e₃, e₄⟩
  refine ⟨fun x hx => ?_, fun e => ?_, h.2.2⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact (h.1 x hx).mono (fun _ _ => id) hh
    · exact hr.mono (fun _ _ => id) hh
  · have : (rs.set i r').map (·.own) = rs.map (·.own) := by
      rw [List.map_set, ho, ← hget]
      have := List.set_getElem_self (as := rs.map (·.own)) (i := i) (by simpa using hlt)
      rwa [List.getElem_map] at this
    rw [this]; exact h.2.1 e

theorem request_plan {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split_ifs <;> rfl
theorem request_own {rq : Request} (h : r.request = some rq) : r.own = if r.me = 0 then rq.n₁ else rq.n₂ := by
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split_ifs <;> rfl
theorem RunOk.request (h : RunOk c A seedAt T rs r) {sd : Sid} (hs : r.sid = some sd) : ∃ rq, r.request = some rq := by
  rcases ho : r.other with _ | o
  · rw [(h.early ho).1] at hs; cases hs
  · exact ⟨_, by rw [Run.request, ho]; rfl⟩

/-- **A delivery with a false relation of a corrupt dealer leaves the table bad**, while the runs' bytes are distinct. -/
theorem bad_of_false (hS : Facts.Sizes) (hL : Facts.Lanes) {z : RState F M} (h : ∀ x ∈ z.runs, RunOk c A seedAt T z.runs x)
    (hn : (z.runs.map (·.own)).Nodup) (hr : RunOk c A seedAt T z.runs r) {rq : Request} {sd : Sid} {P : Part F M}
    (h₁ : r.request = some rq) (h₂ : r.sid = some sd) (h₃ : r.st.part = some P) (ht : r.st.theirs ≠ [])
    {seed : Piece → Sid → Seed F M}
    (hs : c.At rq.plan.roles 0 → ∀ i : Signer, seed (pieceOf i) = (inputsOf A seedAt rq sd i).seedD)
    (hf : falseDealerAt c A z seed rq sd r P) : BadTable (setting c A seedAt) T := by
  by_cases hm : Meet T
  · exact .inl hm
  obtain ⟨hc, x, hx, xme, xsid, Px, xP, hf⟩ := hf
  have same : ∀ rq', T (.sid rq') = some sd → rq' = rq := fun rq' e => by
    by_contra ne
    exact hm ⟨.sid rq', .sid rq, sd, sd, fun e => ne (Call.sid.inj e), rfl, rfl, e, hr.named rq sd h₁ h₂, rfl⟩
  obtain ⟨rq', P', ⟨y, hy, yme, yrq, ysid, yP⟩, pass⟩ := hr.took rq sd P h₁ h₂ h₃ hc ht
  obtain rfl : rq' = rq := same _ ((h y hy).named _ _ yrq ysid)
  obtain ⟨rqx, xrq⟩ := (h x hx).request xsid
  obtain rfl : rqx = rq' := same _ ((h x hx).named _ _ xrq xsid)
  have xme' : x.me = 1 - r.me := by revert xme; generalize x.me = a; generalize r.me = b; revert a b; decide
  obtain rfl : x = y := List.inj_on_of_nodup_map hn hx hy (by
    show x.own = y.own
    rw [request_own xrq, request_own yrq, xme', yme])
  obtain rfl : Px = P' := Option.some.inj ((Option.mem_def.1 xP).symm.trans yP)
  obtain ⟨fp, fp', gs, f₁, f₂, g₁, g₂, test⟩ := pass rfl
  have ok : rqx.plan.Ok := request_plan h₁ ▸ hr.plan
  have tr : (Run.inputs F M A r rqx sd seed).dealerTables P r.st = (inputsOf A seedAt rqx sd r.me).dealerTables P blank :=
    dealerTables_congr _ _ rfl rfl rfl rfl (hs hc r.me) rfl
  have tx : (Run.inputs F M A x rqx sd seed).dealerTables Px x.st = (inputsOf A seedAt rqx sd x.me).dealerTables Px blank :=
    dealerTables_congr _ _ rfl rfl rfl rfl (hs hc x.me) rfl
  dsimp only at hf
  rw [tr, tx, xme'] at hf
  have fr := hr.form P h₃
  have fx := (h x hx).form Px yP
  rw [xme'] at fx
  have hname := hr.named rqx sd h₁ h₂
  generalize r.me = me at hf f₁ f₂ g₁ g₂ test fr fx
  fin_cases me
  · rcases P with p₁ | p₁
    swap
    · exact absurd (fr.2 rfl) (by simp)
    rcases Px with p₂ | p₂
    · exact absurd (fx.1 rfl) (by decide)
    exact bad_of_pass hS hL ok hc hname f₁ f₂ g₁ g₂ test hf
  · rcases P with p₂ | p₂
    · exact absurd (fr.1 rfl) (by decide)
    rcases Px with p₁ | p₁
    swap
    · exact absurd (fx.2 (by decide)) (by simp)
    exact bad_of_pass hS hL ok hc hname f₂ f₁ g₂ g₁ test hf
end Nunatak.Engine.Slips.Dealer
