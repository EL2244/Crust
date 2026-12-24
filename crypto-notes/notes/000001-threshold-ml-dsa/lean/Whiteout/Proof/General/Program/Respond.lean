import Whiteout.Proof.General.Program.Defs
/-! # Programming the challenge hash: responses -/

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ)

lemma s3_grow {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p)
    (E : Set τ.Pt) (γ : τ.Pt → τ.CT) (hE : ndef (fillF g.th E γ) ≤ ndef g.th + (τ.K2 + 1)) :
    Rel P s (k + 1) { g with th := fillF g.th E γ }
      ((p.1.1, fillF p.1.2 {x | x ∈ E ∧ p.1.1.tp x = none} γ), p.2) := by
  refine { h with th := ?_, cnt := ?_, opened := ?_ }
  · show fillF g.th E γ = _; rw [h.th, fillF_merge]
  · have := h.cnt; show ndef (fillF g.th E γ) ≤ _; nlinarith
  · intro ct hct
    obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct hct
    refine ⟨h1, ops, h2, fun j => ?_, ?_⟩
    · show (fillF g.th E γ _).isSome; rw [fillF_isSome (h3 j)]; exact h3 j
    · rw [← h4]; congr 1; funext j; show Tab.get (fillF g.th E γ) _ = _
      unfold Tab.get; rw [fillF_isSome (h3 j)]

lemma s3_succ {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) : Rel P s (k + 1) g p :=
  { h with cnt := by have := h.cnt; nlinarith }

lemma s3_spent {b : Base τ} {a : Ans τ} (h : BInv P b a) {ct whs} (hc : b.chk3 P ct whs) : Spent b ct :=
  fun m hm => ⟨h.tc_seen _ _ (hc m hm).2, fun p hp => h.fr_tc p _ hp _ (hc m hm).2⟩

lemma s3_close {s k} {g : S3 τ} {y : Y4 τ} {tO : Tab τ} {zs : τ.Ct → τ.Z}
    (h : Rel P s k g ((y, tO), zs)) {i ct whs} (ho : (g.b.opn i ct).isSome) (hc : g.b.chk3 P ct whs)
    (co : Option τ.Ch) (rsp : Rsp τ) (a3 a4 : Ans τ) (lv : τ.Ct → Prop) (zs' : τ.Ct → τ.Z)
    (h3 : ∀ ct' j, ¬ (ct' = ct ∧ j = i) → a3.ans ct' j = g.a.ans ct' j ∧ a3.con ct' j = g.a.con ct' j)
    (h4 : ∀ ct' j, ¬ (ct' = ct ∧ j = i) → a4.con ct' j = y.a.con ct' j)
    (hans : a3.ans = a4.ans)
    (hl : ∀ ct', lv ct' → y.live ct') (hl' : ∀ ct', ct' ≠ ct → y.live ct' → lv ct')
    (hz : ∀ ct', lv ct' → zs' ct' = zs ct')
    (hg : y.live ct → ¬ lv ct → ∀ j ∈ P.HS ct, j ≠ i → g.b.opn j ct = none)
    (ht : ∀ c, lv ct → (y.rcd ct).1 = some c →
      (a3.ans ct i).isSome ∧ a3.con ct i = A3 P g ct c i ∧ a4.con ct i = A4 P y ct i) :
    Rel P s k { g with b := g.b.close P i ct whs co rsp, a := a3 }
      (({ y with b := y.b.close P i ct whs co rsp, a := a4, live := lv }, tO), zs') := by
  have hsp := s3_spent P h.inv hc
  have keep : ∀ j ct', g.b.opn j ct' = none ∧ g.a.ans ct' j = none →
      upd2 g.b.opn i ct none j ct' = none ∧ a3.ans ct' j = none := by
    intro j ct' ⟨h1, h2⟩
    have hne : ¬ (ct' = ct ∧ j = i) := by
      rintro ⟨rfl, rfl⟩; rw [h1] at ho; simp at ho
    refine ⟨?_, by rw [(h3 _ _ hne).1, h2]⟩
    rw [upd2_apply]; split_ifs; exacts [rfl, h1]
  refine { h with view := ?_, led := ?_, opnS := ?_, opnE := ?_, ans := hans, inv := ?_, dead := ?_,
                  live_opened := ?_, gone := ?_, tot := ?_ }
  · have := h.view; simp only [Base.close, Base.say] at this ⊢; rw [this]
  · have := h.led; simp only [Base.close, Base.say] at this ⊢; rw [this]
  · intro j ct'
    show (upd2 g.b.opn i ct none j ct').isSome = (upd2 y.b.opn i ct none j ct').isSome
    rw [upd2_apply, upd2_apply]; split_ifs; exacts [rfl, h.opnS j ct']
  · intro j ct' hn
    show upd2 g.b.opn i ct none j ct' = upd2 y.b.opn i ct none j ct'
    rw [upd2_apply, upd2_apply]; split_ifs; exacts [rfl, h.opnE j ct' hn]
  · refine { h.inv with ans_spent := ?_, opn := ?_, opn_bnd := ?_ }
    · intro ct' j hj
      by_cases hne : ct' = ct ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hne; exact hsp
      · exact h.inv.ans_spent ct' j (by rw [← (h3 _ _ hne).1]; exact hj)
    · intro j ct' hj
      have hj' : (upd2 g.b.opn i ct none j ct').isSome := hj
      rw [upd2_apply] at hj'
      split_ifs at hj' with hh
      · simp at hj'
      · obtain ⟨q1, q2, q3, q4, q5⟩ := h.inv.opn j ct' hj'
        exact ⟨q1, q2, q3, q4, by rw [(h3 ct' j fun x => hh ⟨x.2, x.1⟩).1, q5]⟩
    · intro j ct' hj
      have hj' : (upd2 g.b.opn i ct none j ct').isSome := hj
      rw [upd2_apply] at hj'
      split_ifs at hj' with hh
      · simp at hj'
      · exact h.inv.opn_bnd j ct' hj'
  · intro ct' hn hT
    rcases h.dead ct' hn hT with ⟨j, hj, hx⟩ | hx
    · exact Or.inl ⟨j, hj, keep j ct' hx⟩
    · exact Or.inr hx
  · intro ct' hx; exact h.live_opened ct' (hl ct' hx)
  · intro ct' hop hn
    have hn : ¬ lv ct' := hn
    by_cases hlv : y.live ct'
    · have e : ct' = ct := by by_contra hne; exact hn (hl' ct' hne hlv)
      subst e
      refine Or.inr fun j hj => ?_
      show upd2 g.b.opn i ct' none j ct' = none
      rw [upd2_apply]; split_ifs with hh
      · rfl
      · exact hg hlv hn j hj fun e => hh ⟨e, rfl⟩
    · rcases h.gone ct' hop hlv with ⟨j, hj, hx⟩ | hx
      · exact Or.inl ⟨j, hj, keep j ct' hx⟩
      · refine Or.inr fun j hj => ?_
        show upd2 g.b.opn i ct none j ct' = none
        rw [upd2_apply]; split_ifs; exacts [rfl, hx j hj]
  · intro ct' c hlv hr hd
    have hlv : lv ct' := hlv
    have hr : (y.rcd ct').1 = some c := hr
    have old := h.tot ct' c (hl _ hlv) hr fun ⟨j, hj, hx⟩ => hd ⟨j, hj, keep j ct' hx⟩
    have hya : g.a.ans = y.a.ans := h.ans
    have e3 : ∀ j, A3 P { g with b := g.b.close P i ct whs co rsp, a := a3 } ct' c j = A3 P g ct' c j := by
      intro j
      by_cases hne : ct' = ct ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hne
        obtain ⟨q1, q2, _⟩ := ht c hlv hr
        rw [← q2]; unfold A3; simp only [q1, if_true]
      · unfold A3
        have : upd2 g.b.opn i ct none j ct' = g.b.opn j ct' := by
          rw [upd2_apply, if_neg fun x => hne ⟨x.2, x.1⟩]
        simp only [Base.close, (h3 _ _ hne).1, (h3 _ _ hne).2, this]
    have e4 : ∀ j, A4 P { y with b := y.b.close P i ct whs co rsp, a := a4, live := lv } ct' j
        = A4 P y ct' j := by
      intro j
      by_cases hne : ct' = ct ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hne
        obtain ⟨q1, _, q3⟩ := ht c hlv hr
        rw [← q3]; unfold A4; rw [hans] at q1; simp only [q1, if_true]
      · unfold A4
        have : upd2 y.b.opn i ct none j ct' = y.b.opn j ct' := by
          rw [upd2_apply, if_neg fun x => hne ⟨x.2, x.1⟩]
        have ea : a4.ans ct' j = y.a.ans ct' j := by rw [← hans, (h3 _ _ hne).1, hya]
        simp only [Base.close, ea, h4 _ _ hne, this]
    simp only [e3, e4, hz ct' hlv]
    exact old

lemma s3_none {s k} {g : S3 τ} {y : Y4 τ} {tO : Tab τ} {zs : τ.Ct → τ.Z}
    (h : Rel P s k g ((y, tO), zs)) {i ct whs} (ho : (g.b.opn i ct).isSome) (hc : g.b.chk3 P ct whs)
    (hn : y.opened ct → (y.rcd ct).1 = none) :
    Rel P s k { g with b := g.b.close P i ct whs none .bot }
      (({ y with b := y.b.close P i ct whs none .bot }, tO), zs) :=
  s3_close P h ho hc none .bot g.a y.a y.live zs (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl) h.ans
    (fun _ x => x) (fun _ _ x => x) (fun _ _ => rfl) (fun a b => absurd a b)
    (fun c hl hr => by rw [hn (h.live_opened ct hl)] at hr; cases hr)

lemma s3_put_other (a : Ans τ) (ct i x v ct' j) (hne : ¬ (ct' = ct ∧ j = i)) :
    (a.put ct i x v).ans ct' j = a.ans ct' j ∧ (a.put ct i x v).con ct' j = a.con ct' j := by
  simp only [Ans.put, upd2_apply, if_neg hne, and_self]

lemma s3_put {s k} {g : S3 τ} {y : Y4 τ} {tO : Tab τ} {zs : τ.Ct → τ.Z}
    (h : Rel P s k g ((y, tO), zs)) {i ct whs r r'} (ho : g.b.opn i ct = some r)
    (ho' : y.b.opn i ct = some r') (hc : g.b.chk3 P ct whs) (c : τ.Ch) (v : τ.V)
    (hn : y.opened ct → (y.rcd ct).1 = some c) (lv : τ.Ct → Prop) (zs' : τ.Ct → τ.Z)
    (hl : ∀ ct', lv ct' → y.live ct') (hl' : ∀ ct', ct' ≠ ct → y.live ct' → lv ct')
    (hz : ∀ ct', lv ct' → zs' ct' = zs ct')
    (hg : y.live ct → ¬ lv ct → ∀ j ∈ P.HS ct, j ≠ i → g.b.opn j ct = none) :
    Rel P s k { g with b := g.b.close P i ct whs (some c) (.z v), a := g.a.put ct i (P.con g.sh ct i r c) v }
      (({ y with b := y.b.close P i ct whs (some c) (.z v), a := y.a.put ct i (P.con' ct i r') v,
                 live := lv }, tO), zs') := by
  have hya : g.a.ans = y.a.ans := h.ans
  have hs : (g.b.opn i ct).isSome := by simp [ho]
  have hna : g.a.ans ct i = none := (h.inv.opn i ct hs).2.2.2.2
  refine s3_close P h hs hc _ _ _ _ lv zs' (fun _ _ hne => s3_put_other _ _ _ _ _ _ _ hne)
    (fun _ _ hne => (s3_put_other _ _ _ _ _ _ _ hne).2) (by simp only [Ans.put, hya]) hl hl' hz hg ?_
  intro c' hlv hr
  have e : c' = c := by
    have := hn (h.live_opened ct (hl _ hlv)); rw [hr] at this; exact Option.some.inj this
  subst e
  refine ⟨by simp [Ans.put, upd2_same], ?_, ?_⟩
  · simp [Ans.put, upd2_same, A3, hna, ho]
  · have : y.a.ans ct i = none := by rw [← hya]; exact hna
    simp [Ans.put, upd2_same, A4, this, ho']

lemma s3_total {s k} {g : S3 τ} {y : Y4 τ} {tO : Tab τ} {zs : τ.Ct → τ.Z}
    (h : Rel P s k g ((y, tO), zs)) {i ct r r' c} (ho : g.b.opn i ct = some r)
    (ho' : y.b.opn i ct = some r') (hlv : y.live ct) (hr : (y.rcd ct).1 = some c)
    (hlast : g.a.last P ct i) :
    g.a.total P ct i (P.con g.sh ct i r c) = y.a.total P ct i (P.con' ct i r' + P.pr (zs ct) +
      P.cV c (P.pr (P.δ y.b.view.1.1) - ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • y.b.view.1.2 j)) := by
  have hya : g.a.ans = y.a.ans := h.ans
  have hv : g.b.view = y.b.view := h.view
  have hs : (g.b.opn i ct).isSome := by simp [ho]
  obtain ⟨-, hi, -, -, hna⟩ := h.inv.opn i ct hs
  have hna' : y.a.ans ct i = none := by rw [← hya]; exact hna
  have old := h.tot ct c hlv hr (by
    rintro ⟨j, hj, b1, b2⟩
    by_cases e : j = i
    · subst e; rw [b1] at ho; cases ho
    · have := hlast j hj e; rw [b2] at this; simp at this)
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ (A4 P y ct) hi] at old
  have e3 : ∑ j ∈ (P.HS ct).erase i, A3 P g ct c j = ∑ j ∈ (P.HS ct).erase i, g.a.con ct j :=
    Finset.sum_congr rfl fun j hj => by
      have := hlast j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      simp [A3, this]
  have e4 : ∑ j ∈ (P.HS ct).erase i, A4 P y ct j = ∑ j ∈ (P.HS ct).erase i, y.a.con ct j :=
    Finset.sum_congr rfl fun j hj => by
      have := hlast j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [hya] at this
      simp [A4, this]
  have f3 : A3 P g ct c i = P.con g.sh ct i r c := by simp [A3, hna, ho]
  have f4 : A4 P y ct i = P.con' ct i r' := by simp [A4, hna', ho']
  have esc : ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • y.b.view.1.2 j
      = ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • g.sh j :=
    Finset.sum_congr rfl fun j hj => by rw [← hv, h.sc j (Finset.mem_inter.1 hj).2]
  rw [e3, f3] at old
  simp only [] at old
  rw [e4, f4] at old
  unfold Ans.total
  rw [esc, ← hv, h.key, ← hya, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← add_sub_assoc, old]
  abel

end Whiteout.General.Program
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

lemma s3_step4_plain (s : τ.Z) (y : Y4 τ) (tO : Tab τ) (zs : τ.Ct → τ.Z) {i ct whs}
    (hq : 𝒜.next y.b.view = .s3 i ct whs) (hop : y.op P 𝒜 = 0) :
    step4 P 𝒜 TT s ((y, tO), zs) = (plainX P 𝒜 (y, tO)).map fun x => (x, zs) := by
  have ha : y.addr 𝒜 = some (i, ct) := by simp only [Y4.addr, hq]
  simp only [step4, ha, hop]
  rfl

lemma s3_step4_reveal (s : τ.Z) (y : Y4 τ) (tO : Tab τ) (zs : τ.Ct → τ.Z) {i ct whs}
    (hq : 𝒜.next y.b.view = .s3 i ct whs) (hop : y.op P 𝒜 = 2) :
    step4 P 𝒜 TT s ((y, tO), zs) =
      PMF.pure ((y.afterReveal P 𝒜 (zs ct), tO), Function.update zs ct 0) := by
  have ha : y.addr 𝒜 = some (i, ct) := by simp only [Y4.addr, hq]
  simp only [step4, ha, hop]
  rfl

lemma s3_op (y : Y4 τ) {i ct whs} (hq : 𝒜.next y.b.view = .s3 i ct whs) :
    y.op P 𝒜 = if (y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs ∧ y.live ct ∧ (y.rcd ct).1.isSome ∧
      y.a.last P ct i then 2 else 0 := by simp only [Y4.op, hq]

lemma s3_ask (y : Y4 τ) {i ct whs} (hq : 𝒜.next y.b.view = .s3 i ct whs) :
    y.ask P 𝒜 = if (y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs ∧ ¬ y.opened ct then
      {x | x ∈ Set.range (P.pts y.b.view.1.1 ct (P.W ct whs)) ∧ y.tp x = none} else ∅ := by
  simp only [Y4.ask, hq]

noncomputable def s3_tail4 (y : Y4 τ) (i : τ.Pa) (ct : τ.Ct) (whs : τ.Pa → τ.Wh) (r : τ.Z) (co : Option τ.Ch) : PMF (Y4 τ) :=
  match co with
  | none => PMF.pure { y with b := y.b.close P i ct whs none .bot }
  | some c => (unif τ.V).map fun v =>
      { y with b := y.b.close P i ct whs (some c) (.z v), a := y.a.put ct i (P.con' ct i r) v }

noncomputable def s3_tail3 (g : S3 τ) (i : τ.Pa) (ct : τ.Ct) (whs : τ.Pa → τ.Wh) (r : τ.Z) (co : Option τ.Ch) : PMF (S3 τ) :=
  match co with
  | none => PMF.pure { g with b := g.b.close P i ct whs none .bot }
  | some c => (g.a.answer P ct i (P.con g.sh ct i r c)).map fun v =>
      { g with b := g.b.close P i ct whs (some c) (.z v), a := g.a.put ct i (P.con g.sh ct i r c) v }

lemma s3_plain (y : Y4 τ) {i ct whs r} (hq : 𝒜.next y.b.view = .s3 i ct whs)
    (ho : y.b.opn i ct = some r) (hc : y.b.chk3 P ct whs) (γ : τ.Pt → τ.CT) :
    y.plain P 𝒜 γ = s3_tail4 P y i ct whs r (if y.opened ct then (y.rcd ct).1
      else P.chosen ct y.b.view.1.1 (P.W ct whs) fun j =>
        (y.tp (P.pts y.b.view.1.1 ct (P.W ct whs) j)).getD (γ (P.pts y.b.view.1.1 ct (P.W ct whs) j))) := by
  simp only [Y4.plain, hq, ho, hc, if_true]
  rfl

lemma s3_step3 (g : S3 τ) {i ct whs r} (hq : 𝒜.next g.b.view = .s3 i ct whs)
    (ho : g.b.opn i ct = some r) (hc : g.b.chk3 P ct whs) :
    step3 P 𝒜 g = (fill g.th (Set.range (P.pts g.b.view.1.1 ct (P.W ct whs)))).bind fun th =>
      s3_tail3 P { g with th := th } i ct whs r
        (P.chosen ct g.b.view.1.1 (P.W ct whs) fun j => th.get (P.pts g.b.view.1.1 ct (P.W ct whs) j)) := by
  simp only [step3, hq, ho, hc, if_true]
  rfl

lemma s3_tail_cpl {s k e} {g : S3 τ} {y : Y4 τ} {tO : Tab τ} {zs : τ.Ct → τ.Z}
    (h : Rel P s k g ((y, tO), zs)) {i ct whs r r'} (ho : g.b.opn i ct = some r)
    (ho' : y.b.opn i ct = some r') (hc : g.b.chk3 P ct whs) (co : Option τ.Ch)
    (hn : y.opened ct → (y.rcd ct).1 = co) (hnl : co.isSome → ¬ g.a.last P ct i) :
    Cpl (Rel P s k) e (s3_tail3 P g i ct whs r co)
      (((s3_tail4 P y i ct whs r' co).map fun y => (y, tO)).map fun x => (x, zs)) := by
  cases co with
  | none =>
    simp only [s3_tail3, s3_tail4, PMF.pure_map]
    exact cpl_pure (s3_none P h (by simp [ho]) hc hn)
  | some c =>
    simp only [s3_tail3, s3_tail4, PMF.map_comp, Ans.answer, if_neg (hnl rfl)]
    exact cpl_map0 _ _ _ fun v => s3_put P h ho ho' hc c v hn y.live zs (fun _ x => x)
      (fun _ _ x => x) (fun _ _ => rfl) (fun a b => absurd a b)

theorem step_s3 (p2 : ℝ≥0∞) : StepOK P 𝒜 p2 (fun q => ∃ i ct whs, q = .s3 i ct whs) := by
  rintro s k g ⟨⟨y, tO⟩, zs⟩ h ⟨i, ct, whs, hq⟩
  have hv : g.b.view = y.b.view := h.view
  have hq' : 𝒜.next y.b.view = .s3 i ct whs := hv ▸ hq
  have hya : g.a.ans = y.a.ans := h.ans
  have hchk : g.b.chk3 P ct whs ↔ y.b.chk3 P ct whs := by
    have : g.b.tc = y.b.tc := h.tc
    unfold Base.chk3; rw [this]
  have hlast : g.a.last P ct i ↔ y.a.last P ct i := by unfold Ans.last; rw [hya]
  have hS : (g.b.opn i ct).isSome = (y.b.opn i ct).isSome := h.opnS i ct
  by_cases hgo : (g.b.opn i ct).isSome ∧ g.b.chk3 P ct whs
  · obtain ⟨hs, hc⟩ := hgo
    obtain ⟨r, ho⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨r', ho'⟩ := Option.isSome_iff_exists.1 (hS ▸ hs)
    have hc' := hchk.1 hc
    rw [s3_step3 P 𝒜 g hq ho hc]
    have wit : (∃ j ∈ P.HS ct, g.b.opn j ct = none ∧ g.a.ans ct j = none) → ¬ g.a.last P ct i := by
      rintro ⟨j, hj, h1, h2⟩ hl
      have := hl j hj (by rintro rfl; rw [h1] at ho; cases ho)
      rw [h2] at this; simp at this
    obtain ⟨-, hi, hT, -, hna⟩ := h.inv.opn i ct hs
    by_cases hop : y.opened ct
    · obtain ⟨-, ops, h2, h3, h4⟩ := h.opened ct hop
      have hW : P.W ct whs = P.W ct ops :=
        Finset.sum_congr rfl fun j hj => by rw [h2 j hj _ (hc j hj).2]
      rw [h.key, hW, fill_of_defined (by rintro _ ⟨j, rfl⟩; exact h3 j), PMF.pure_bind, h4]
      by_cases hrev : y.live ct ∧ (y.rcd ct).1.isSome ∧ y.a.last P ct i
      · obtain ⟨hlv, hr, hl⟩ := hrev
        obtain ⟨c, hr⟩ := Option.isSome_iff_exists.1 hr
        rw [s3_step4_reveal P 𝒜 s y tO zs hq'
          (by rw [s3_op P 𝒜 y hq', if_pos ⟨by simp [ho'], hc', hlv, by simp [hr], hl⟩])]
        have hl3 := hlast.2 hl
        simp only [hr, s3_tail3, Ans.answer, if_pos hl3, PMF.pure_map, Y4.afterReveal, hq', ho']
        refine cpl_pure ?_
        rw [← s3_total P h ho ho' hlv hr hl3]
        refine s3_succ P (s3_put P h ho ho' hc c _ (fun _ => hr) _ _ ?_ ?_ ?_ ?_)
        · intro ct' hx
          by_cases e : ct' = ct
          · subst e; exact hlv
          · simpa [Function.update_of_ne e] using hx
        · intro ct' e hx; simpa [Function.update_of_ne e] using hx
        · intro ct' hx
          by_cases e : ct' = ct
          · subst e; simp at hx
          · rw [Function.update_of_ne e]
        · intro _ _ j hj hne
          by_contra hx
          have := (h.inv.opn j ct (Option.isSome_iff_ne_none.2 hx)).2.2.2.2
          have h5 := hl3 j hj hne
          rw [this] at h5; simp at h5
      · rw [s3_step4_plain P 𝒜 s y tO zs hq'
          (by rw [s3_op P 𝒜 y hq', if_neg fun x => hrev x.2.2]),
          plainX_empty P 𝒜 _ (by rw [s3_ask P 𝒜 y hq', if_neg fun x => x.2.2 hop]),
          s3_plain P 𝒜 y hq' ho' hc', if_pos hop]
        refine s3_tail_cpl P (s3_succ P h) ho ho' hc _ (fun _ => rfl) fun hr hl => ?_
        by_cases hlv : y.live ct
        · exact hrev ⟨hlv, hr, hlast.1 hl⟩
        · rcases h.gone ct hop hlv with hx | hx
          · exact wit hx hl
          · rw [hx i hi] at ho; cases ho
    · have hnl : ¬ g.a.last P ct i := by
        rcases h.dead ct hop hT with hx | ⟨j, hj, -, -, hx⟩
        · exact wit hx
        · exact absurd (hc j hj).2 (hx _ (hc j hj).1)
      have hask : y.ask P 𝒜 =
          {x | x ∈ Set.range (P.pts y.b.view.1.1 ct (P.W ct whs)) ∧ y.tp x = none} := by
        rw [s3_ask P 𝒜 y hq', if_pos ⟨by simp [ho'], hc', hop⟩]
      rw [s3_step4_plain P 𝒜 s y tO zs hq'
          (by rw [s3_op P 𝒜 y hq', if_neg fun x => hop (h.live_opened ct x.2.2.1)]),
        plainX_eq, fill_eq, PMF.bind_map, PMF.map_bind]
      refine cpl_bind0 _ _ _ fun γ => ?_
      simp only [Function.comp_apply, hask]
      rw [s3_plain P 𝒜 y hq' ho' hc', if_neg hop, hv]
      have hth : g.th = merge y.tp tO := h.th
      have e : (fun j => (y.tp (P.pts y.b.view.1.1 ct (P.W ct whs) j)).getD
          (restrict {x | x ∈ Set.range (P.pts y.b.view.1.1 ct (P.W ct whs)) ∧ y.tp x = none}
            (fillF tO {x | x ∈ Set.range (P.pts y.b.view.1.1 ct (P.W ct whs)) ∧ y.tp x = none} γ)
            (P.pts y.b.view.1.1 ct (P.W ct whs) j))) = fun j =>
          (fillF g.th (Set.range (P.pts y.b.view.1.1 ct (P.W ct whs))) γ).get
            (P.pts y.b.view.1.1 ct (P.W ct whs) j) := by
        funext j; rw [hth]; exact look_eq _ _ _ _ ⟨j, rfl⟩
      rw [e]
      exact s3_tail_cpl P (s3_grow P h _ γ (ndef_fillF_range _ _ _)) ho ho' hc _
        (fun x => absurd x hop) fun _ => hnl
  · have hgo' : ¬ ((y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs) := fun x => hgo ⟨hS ▸ x.1, hchk.2 x.2⟩
    have e3 : step3 P 𝒜 g = PMF.pure { g with b := g.b.say (.s3 i ct whs) .bot } := by
      cases ho : g.b.opn i ct with
      | none => simp only [step3, hq, ho]
      | some r =>
        have : ¬ g.b.chk3 P ct whs := fun x => hgo ⟨by simp [ho], x⟩
        simp only [step3, hq, ho, this, if_false]
    have e4 : ∀ γ, y.plain P 𝒜 γ = PMF.pure { y with b := y.b.say (.s3 i ct whs) .bot } := by
      intro γ
      cases ho : y.b.opn i ct with
      | none => simp only [Y4.plain, hq', ho]
      | some r =>
        have : ¬ y.b.chk3 P ct whs := fun x => hgo' ⟨by simp [ho], x⟩
        simp only [Y4.plain, hq', ho, this, if_false]
    rw [e3, s3_step4_plain P 𝒜 s y tO zs hq'
        (by rw [s3_op P 𝒜 y hq', if_neg fun x => hgo' ⟨x.1, x.2.1⟩]),
      plainX_empty P 𝒜 _ (by rw [s3_ask P 𝒜 y hq', if_neg fun x => hgo' ⟨x.1, x.2.1⟩]), e4,
      PMF.pure_map, PMF.pure_map]
    exact cpl_pure (h.say0 P _ _)

end Whiteout.General.Program
end
