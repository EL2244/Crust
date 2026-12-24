import Whiteout.Proof.General.Program.Defs
/-! # Programming the challenge hash: plain steps -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

lemma easy_hcm {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) (key : τ.Pa × τ.Wh)
    (cm : τ.Cm) (hs : cm ∉ g.b.seen) :
    Rel P s k { g with b := { g.b with tc := Function.update g.b.tc key (some cm), seen := insert cm g.b.seen } }
      (({ p.1.1 with b := { p.1.1.b with tc := Function.update p.1.1.b.tc key (some cm),
                                         seen := insert cm p.1.1.b.seen } }, p.1.2), p.2) := by
  have up : ∀ k' c', Function.update g.b.tc key (some cm) k' = some c' →
      (k' = key ∧ c' = cm) ∨ g.b.tc k' = some c' := by
    intro k' c' hc
    by_cases hk : k' = key
    · subst hk; simp at hc; exact Or.inl ⟨rfl, hc.symm⟩
    · right; simpa [hk] using hc
  have sp : ∀ ct, Spent g.b ct → Spent
      { g.b with tc := Function.update g.b.tc key (some cm), seen := insert cm g.b.seen } ct :=
    fun ct hct m hm => ⟨Finset.mem_insert_of_mem (hct m hm).1, (hct m hm).2⟩
  refine { h with tc := ?_, seen := ?_, inv := ?_, dead := ?_, opened := ?_ }
  · show Function.update g.b.tc _ _ = Function.update p.1.1.b.tc _ _; rw [h.tc]
  · show insert cm g.b.seen = insert cm p.1.1.b.seen; rw [h.seen]
  · refine { h.inv with fr_seen := ?_, fr_tc := ?_, tc_seen := ?_, tc_inj := ?_, ans_spent := ?_, opn := ?_ }
    · exact fun i c hc => Finset.mem_insert_of_mem (h.inv.fr_seen i c hc)
    · intro i c hc k' hk
      rcases up _ _ hk with ⟨_, rfl⟩ | h'
      · exact hs (h.inv.fr_seen i _ hc)
      · exact h.inv.fr_tc i c hc k' h'
    · intro k' c hk
      rcases up _ _ hk with ⟨_, rfl⟩ | h'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.inv.tc_seen _ _ h')
    · intro k1 k2 c h1 h2
      rcases up _ _ h1 with ⟨e1, e1'⟩ | h1' <;> rcases up _ _ h2 with ⟨e2, e2'⟩ | h2'
      · rw [e1, e2]
      · exact absurd (e1' ▸ h.inv.tc_seen _ _ h2') hs
      · exact absurd (e2' ▸ h.inv.tc_seen _ _ h1') hs
      · exact h.inv.tc_inj _ _ _ h1' h2'
    · exact fun ct j hj => sp ct (h.inv.ans_spent ct j hj)
    · intro j ct hj
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.inv.opn j ct hj
      exact ⟨a1, a2, a3, fun m hm => Finset.mem_insert_of_mem (a4 m hm), a5⟩
  · intro ct h1 h2
    rcases h.dead ct h1 h2 with h' | ⟨j, hj, b1, b2, b3⟩
    · exact Or.inl h'
    · refine Or.inr ⟨j, hj, Finset.mem_insert_of_mem b1, b2, fun wh hk hw => ?_⟩
      rcases up _ _ hw with ⟨_, e⟩ | h'
      · exact hs (e ▸ b1)
      · exact b3 wh hk h'
  · intro ct hct
    obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct hct
    refine ⟨sp ct h1, ops, fun j hj wh hw => ?_, h3, h4⟩
    rcases up _ _ hw with ⟨_, e⟩ | h'
    · exact absurd (e ▸ (h1 j hj).1) hs
    · exact h2 j hj wh h'

lemma easy_s1 {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) (i : τ.Pa)
    (hi : i ∉ P.C) (kc : τ.Kc) (cm : τ.Cm) (hs : cm ∉ g.b.seen) :
    Rel P s k { g with b := { g.b with fr := upd2 g.b.fr i cm (some kc), seen := insert cm g.b.seen } }
      (({ p.1.1 with b := { p.1.1.b with fr := upd2 p.1.1.b.fr i cm (some kc),
                                         seen := insert cm p.1.1.b.seen } }, p.1.2), p.2) := by
  have up : ∀ j c', upd2 g.b.fr i cm (some kc) j c' ≠ none → (j = i ∧ c' = cm) ∨ Fr g.b j c' := by
    intro j c' hc
    rw [upd2_apply] at hc
    by_cases hk : j = i ∧ c' = cm
    · exact Or.inl hk
    · rw [if_neg hk] at hc; exact Or.inr hc
  have nf : ∀ j c', c' ∈ g.b.seen → ¬ Fr g.b j c' → ¬ (upd2 g.b.fr i cm (some kc) j c' ≠ none) := by
    intro j c' h1 h2 h3
    rcases up _ _ h3 with ⟨_, e⟩ | h'
    · exact hs (e ▸ h1)
    · exact h2 h'
  have sp : ∀ ct, Spent g.b ct → Spent
      { g.b with fr := upd2 g.b.fr i cm (some kc), seen := insert cm g.b.seen } ct :=
    fun ct hct m hm => ⟨Finset.mem_insert_of_mem (hct m hm).1,
      fun q => nf q _ (hct m hm).1 ((hct m hm).2 q)⟩
  refine { h with fr := ?_, seen := ?_, inv := ?_, dead := ?_, opened := ?_ }
  · show upd2 g.b.fr _ _ _ = upd2 p.1.1.b.fr _ _ _; rw [h.fr]
  · show insert cm g.b.seen = insert cm p.1.1.b.seen; rw [h.seen]
  · refine { h.inv with fr_seen := ?_, fr_tc := ?_, fr_uniq := ?_, fr_hon := ?_, tc_seen := ?_,
                        ans_spent := ?_, opn := ?_ }
    · intro j c hc
      rcases up _ _ hc with ⟨_, rfl⟩ | h'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.inv.fr_seen j c h')
    · intro j c hc k' hk
      rcases up _ _ hc with ⟨_, rfl⟩ | h'
      · exact hs (h.inv.tc_seen _ _ hk)
      · exact h.inv.fr_tc j c h' k' hk
    · intro j1 j2 c h1 h2
      rcases up _ _ h1 with ⟨e1, e1'⟩ | h1' <;> rcases up _ _ h2 with ⟨e2, e2'⟩ | h2'
      · rw [e1, e2]
      · exact absurd (e1' ▸ h.inv.fr_seen _ _ h2') hs
      · exact absurd (e2' ▸ h.inv.fr_seen _ _ h1') hs
      · exact h.inv.fr_uniq _ _ _ h1' h2'
    · intro j c hc
      rcases up _ _ hc with ⟨rfl, _⟩ | h'
      · exact hi
      · exact h.inv.fr_hon j c h'
    · exact fun k' c hk => Finset.mem_insert_of_mem (h.inv.tc_seen _ _ hk)
    · exact fun ct j hj => sp ct (h.inv.ans_spent ct j hj)
    · intro j ct hj
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.inv.opn j ct hj
      exact ⟨nf _ _ (a4 j (Finset.mem_sdiff.1 a2).1) a1, a2, a3,
        fun m hm => Finset.mem_insert_of_mem (a4 m hm), a5⟩
  · intro ct h1 h2
    rcases h.dead ct h1 h2 with h' | ⟨j, hj, b1, b2, b3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨j, hj, Finset.mem_insert_of_mem b1, nf _ _ b1 b2, b3⟩
  · intro ct hct
    obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct hct
    exact ⟨sp ct h1, ops, h2, h3, h4⟩

lemma easy_ex {s k} {g : S3 τ} {p : X4 τ × (τ.Ct → τ.Z)} (h : Rel P s k g p) (i : τ.Pa) (ct : τ.Ct)
    (ho : (g.b.opn i ct).isSome) (lv cn : τ.Ct → Prop) (zs : τ.Ct → τ.Z) (en : Entry τ.Ch)
    (hl : lv ct → p.1.1.live ct)
    (hl' : ∀ c, c ≠ ct → (lv c ↔ p.1.1.live c)) (hz : ∀ c, c ≠ ct → zs c = p.2 c) :
    Rel P s k { g with b := { g.b with opn := upd2 g.b.opn i ct none, led := upd2 g.b.led i ct en } }
      (({ p.1.1 with b := { p.1.1.b with opn := upd2 p.1.1.b.opn i ct none,
                                         led := upd2 p.1.1.b.led i ct en },
                     live := lv, cnt := cn }, p.1.2), zs) := by
  have un : ∀ j c, g.b.opn j c = none → upd2 g.b.opn i ct none j c = none := by
    intro j c hc; rw [upd2_apply]; split_ifs <;> simp [hc]
  refine { h with led := ?_, opnS := ?_, opnE := ?_, inv := ?_, dead := ?_, live_opened := ?_,
                  gone := ?_, tot := ?_ }
  · show upd2 g.b.led _ _ _ = upd2 p.1.1.b.led _ _ _; rw [h.led]
  · intro j c
    show (upd2 g.b.opn i ct none j c).isSome = (upd2 p.1.1.b.opn i ct none j c).isSome
    rw [upd2_apply, upd2_apply]; split_ifs
    · rfl
    · exact h.opnS j c
  · intro j c hc
    show upd2 g.b.opn i ct none j c = upd2 p.1.1.b.opn i ct none j c
    rw [upd2_apply, upd2_apply]; split_ifs
    · rfl
    · exact h.opnE j c hc
  · have old : ∀ j c, (upd2 g.b.opn i ct none j c).isSome → (g.b.opn j c).isSome := by
      intro j c hj'
      rw [upd2_apply] at hj'
      split_ifs at hj'
      · simp at hj'
      · exact hj'
    exact { h.inv with opn := fun j c hj => h.inv.opn j c (old j c hj),
                       opn_bnd := fun j c hj => h.inv.opn_bnd j c (old j c hj) }
  · intro c h1 h2
    rcases h.dead c h1 h2 with ⟨j, hj, b1, b2⟩ | h'
    · exact Or.inl ⟨j, hj, un _ _ b1, b2⟩
    · exact Or.inr h'
  · intro c hc
    by_cases e : c = ct
    · subst e; exact h.live_opened c (hl hc)
    · exact h.live_opened c ((hl' c e).1 hc)
  · intro c h1 h2
    by_cases e : c = ct
    · subst e
      obtain ⟨_, a2, _, _, a5⟩ := h.inv.opn i c ho
      exact Or.inl ⟨i, a2, upd2_same _ _ _ _, a5⟩
    · rcases h.gone c h1 (fun hh => h2 ((hl' c e).2 hh)) with ⟨j, hj, b1, b2⟩ | h'
      · exact Or.inl ⟨j, hj, un _ _ b1, b2⟩
      · exact Or.inr fun j hj => un _ _ (h' j hj)
  · intro c ch h1 h2 h3
    have e : c ≠ ct := by
      rintro rfl
      obtain ⟨_, a2, _, _, a5⟩ := h.inv.opn i c ho
      exact h3 ⟨i, a2, upd2_same _ _ _ _, a5⟩
    have := h.tot c ch ((hl' c e).1 h1) h2 fun ⟨j, hj, b1, b2⟩ => h3 ⟨j, hj, un _ _ b1, b2⟩
    simp only [A3, A4, upd2_apply, e, and_false, if_false] at this ⊢
    rw [hz c e]; exact this

theorem step_hcm (p2 : ℝ≥0∞) : StepOK P 𝒜 p2 (fun q => ∃ i wh, q = .hcm i wh) := by
  rintro s k g p h ⟨i, wh, hq⟩
  have hq4 : 𝒜.next p.1.1.b.view = .hcm i wh := h.view ▸ hq
  have e3 : step3 P 𝒜 g = (g.b.hcm i wh).map fun b => { g with b := b } := by
    unfold step3; simp only [hq]
  have e4 : step4 P 𝒜 TT s p = (p.1.1.b.hcm i wh).map fun b => (({ p.1.1 with b := b }, p.1.2), p.2) := by
    have ha : p.1.1.addr 𝒜 = none := by unfold Y4.addr; simp only [hq4]
    have hk : p.1.1.ask P 𝒜 = ∅ := by unfold Y4.ask; simp only [hq4]
    unfold step4; simp only [ha]
    rw [plainX_empty P 𝒜 _ hk]; unfold Y4.plain; simp only [hq4, PMF.map_comp]; rfl
  rw [e3, e4]; unfold Base.hcm; rw [← h.tc, ← h.seen]
  cases ht : g.b.tc (i, wh) with
  | some cm => simp only [PMF.pure_map]; exact cpl_pure (h.say0 P _ _)
  | none =>
    simp only [PMF.map_comp]
    refine cpl_map0 _ _ _ fun cm => ?_
    simp only [Function.comp]
    split_ifs with hs
    · exact h.say0 P _ _
    · have := easy_hcm P (h.say0 P (.hcm i wh) (.cm cm)) (i, wh) cm hs
      rw [h.tc, h.seen]
      simp only [Base.say] at this ⊢
      rw [h.tc, h.seen] at this
      exact this

theorem step_s1 (p2 : ℝ≥0∞) : StepOK P 𝒜 p2 (fun q => ∃ i kc, q = .s1 i kc) := by
  rintro s k g p h ⟨i, kc, hq⟩
  have hq4 : 𝒜.next p.1.1.b.view = .s1 i kc := h.view ▸ hq
  have e3 : step3 P 𝒜 g = (g.b.s1 P i kc).map fun b => { g with b := b } := by
    unfold step3; simp only [hq]
  have e4 : step4 P 𝒜 TT s p = (p.1.1.b.s1 P i kc).map fun b => (({ p.1.1 with b := b }, p.1.2), p.2) := by
    have ha : p.1.1.addr 𝒜 = none := by unfold Y4.addr; simp only [hq4]
    have hk : p.1.1.ask P 𝒜 = ∅ := by unfold Y4.ask; simp only [hq4]
    unfold step4; simp only [ha]
    rw [plainX_empty P 𝒜 _ hk]; unfold Y4.plain; simp only [hq4, PMF.map_comp]; rfl
  rw [e3, e4]; unfold Base.s1
  by_cases hi : i ∈ P.C
  · simp only [hi, if_true, PMF.pure_map]; exact cpl_pure (h.say0 P _ _)
  · simp only [hi, if_false, PMF.map_comp]
    refine cpl_map0 _ _ _ fun cm => ?_
    simp only [Function.comp]
    by_cases hs : cm ∈ g.b.seen
    · have hs' : cm ∈ p.1.1.b.seen := h.seen ▸ hs
      simp only [hs, hs', if_true]; exact h.say0 P _ _
    · have hs' : cm ∉ p.1.1.b.seen := h.seen ▸ hs
      simp only [hs, hs', if_false]
      exact easy_s1 P (h.say0 P (.s1 i kc) (.cm cm)) i hi kc cm hs

theorem step_h (p2 : ℝ≥0∞) : StepOK P 𝒜 p2 (fun q => ∃ x, q = .h x) := by
  rintro s k g p h ⟨x, hq⟩
  have hq4 : 𝒜.next p.1.1.b.view = .h x := h.view ▸ hq
  have e3 : step3 P 𝒜 g = (unif (τ.Pt → τ.CT)).map fun γ =>
      { g with b := g.b.say (.h x) (.ct ((fillF g.th {x} γ).get x)), th := fillF g.th {x} γ } := by
    unfold step3; simp only [hq, fill_eq, PMF.map_comp]; rfl
  have hk : p.1.1.ask P 𝒜 = {y | y ∈ ({x} : Set τ.Pt) ∧ p.1.1.tp y = none} := by
    unfold Y4.ask; simp only [hq4]; rfl
  have e4 : step4 P 𝒜 TT s p = (unif (τ.Pt → τ.CT)).map fun γ =>
      (({ p.1.1 with b := p.1.1.b.say (.h x) (.ct ((fillF g.th {x} γ).get x)) },
        fillF p.1.2 {y | y ∈ ({x} : Set τ.Pt) ∧ p.1.1.tp y = none} γ), p.2) := by
    have ha : p.1.1.addr 𝒜 = none := by unfold Y4.addr; simp only [hq4]
    unfold step4; simp only [ha]
    rw [plainX_eq, hk, PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1; funext γ
    unfold Y4.plain; simp only [hq4, PMF.pure_map, Function.comp]
    rw [look_eq p.1.1.tp p.1.2 {x} γ (Set.mem_singleton x), ← h.th]
  rw [e3, e4]
  exact cpl_map0 _ _ _ fun γ => h.say P _ _ {x} γ (ndef_fillF_single _ _ _)

theorem step_ex (p2 : ℝ≥0∞) : StepOK P 𝒜 p2 (fun q => ∃ i ct, q = .ex i ct) := by
  rintro s k g p h ⟨i, ct, hq⟩
  have hq4 : 𝒜.next p.1.1.b.view = .ex i ct := h.view ▸ hq
  have e3 : step3 P 𝒜 g = PMF.pure { g with b := g.b.ex P i ct } := by
    unfold step3; simp only [hq]
  have ha : p.1.1.addr 𝒜 = some (i, ct) := by unfold Y4.addr; simp only [hq4]
  have hk : p.1.1.ask P 𝒜 = ∅ := by unfold Y4.ask; simp only [hq4]
  have hop : p.1.1.op P 𝒜 = if (p.1.1.b.opn i ct).isSome ∧ p.1.1.live ct ∧ P.isSel ct then 3 else 0 := by
    unfold Y4.op; simp only [hq4]
  rw [e3]
  by_cases hc : (p.1.1.b.opn i ct).isSome ∧ p.1.1.live ct ∧ P.isSel ct
  · rw [if_pos hc] at hop
    have e4 : step4 P 𝒜 TT s p =
        PMF.pure ((p.1.1.afterWithdraw P 𝒜, p.1.2), Function.update p.2 ct 0) := by
      unfold step4; simp only [ha, hop]; rfl
    rw [e4]
    refine cpl_pure ?_
    have ho : (g.b.opn i ct).isSome := by rw [h.opnS]; exact hc.1
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ho
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hc.1
    unfold Y4.afterWithdraw Base.ex; simp only [hq4, hr, hr']
    exact easy_ex P (h.say0 P (.ex i ct) .bot) i ct ho _ _ _ _ (by simp)
      (fun c e => by simp [e]) (fun c e => by simp [e])
  · rw [if_neg hc] at hop
    have e4 : step4 P 𝒜 TT s p = PMF.pure (({ p.1.1 with b := p.1.1.b.ex P i ct }, p.1.2), p.2) := by
      unfold step4; simp only [ha, hop]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), plainX_empty P 𝒜 _ hk]
      unfold Y4.plain; simp only [hq4, PMF.pure_map]
    rw [e4]
    refine cpl_pure ?_
    have hS := h.opnS i ct
    unfold Base.ex
    cases hr : g.b.opn i ct <;> cases hr' : p.1.1.b.opn i ct <;> simp only [hr, hr'] at hS ⊢
    · exact h.say0 P _ _
    · simp at hS
    · simp at hS
    · exact easy_ex P (h.say0 P (.ex i ct) .bot) i ct (by show (g.b.opn i ct).isSome; simp [hr]) _ _ _ _
        (fun hl => hl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)

end Whiteout.General.Program
