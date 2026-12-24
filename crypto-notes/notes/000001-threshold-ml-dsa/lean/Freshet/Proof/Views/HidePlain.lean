import Freshet.Proof.Views.HideMove
/-! # Two locks: the coupling of the moves with one call or none -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

theorem hostNB_pt_keep (z : Point St) (σ : NB St) :
    ∀ b ∈ (hostNB St (.pt z) σ).support, b.2.TN = σ.TN ∧ b.2.marked = σ.marked ∧ b.2.ψs = σ.ψs := by
  intro b hb
  simp only [hostNB] at hb
  split at hb
  · simp at hb; rw [hb]; exact ⟨rfl, rfl, rfl⟩
  · simp only [PMF.mem_support_map_iff] at hb; obtain ⟨a, -, rfl⟩ := hb; exact ⟨rfl, rfl, rfl⟩

theorem ro_other (z : Point St) (T : PTab St) : ∀ y ∈ (ro Point.law z T).support, ∀ z', z' ≠ z → y.2 z' = T z' := by
  intro y hy z' hz
  rcases h : T z with _ | c
  · rw [ro_none _ h, PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    simp only; rw [update_of_ne hz]
  · rw [ro_some _ h, PMF.mem_support_pure_iff] at hy; rw [hy]

theorem ro_rec (z : Point St) (T : PTab St) : ∀ y ∈ (ro Point.law z T).support, y.2 z = some y.1 := by
  intro y hy
  rcases h : T z with _ | c
  · rw [ro_none _ h, PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    simp
  · rw [ro_some _ h, PMF.mem_support_pure_iff] at hy; rw [hy]; exact h

theorem ro_ext (z : Point St) (T : PTab St) : ∀ y ∈ (ro Point.law z T).support, ExtT T y.2 := by
  intro y hy v b hv
  rcases hz : T z with _ | c
  · rw [ro_none _ hz, PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    by_cases e : v = z
    · subst e; rw [hz] at hv; cases hv
    · simp only; rw [update_of_ne e]; exact hv
  · rw [ro_some _ hz, PMF.mem_support_pure_iff] at hy; rw [hy]; exact hv

/-- What a call of the named table at a point keeps. -/
def KeepAt (z : Point St) (τ τ' : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  τ'.1.TN = τ.1.TN ∧ τ'.1.marked = τ.1.marked ∧ (∀ v r, r ∈ τ.2.seen v → r ∈ τ'.2.seen v) ∧
    (∀ v, Lin.spanOf (τ'.2.seen v) = Lin.spanOf (τ.2.seen v)) ∧ (∀ z', z' ≠ z → τ'.1.T z' = τ.1.T z') ∧
    (τ.1.coll → τ'.1.coll) ∧
    (τ'.1.T z ≠ τ.1.T z → τ.1.T z = none ∧ ∃ a, τ'.1.T z = some a ∧ (¬ τ'.1.coll → ¬ newColl τ.1 z a))

theorem keepAt_pt (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ b ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) τ).support, KeepAt z τ b.2 := by
  intro b hb
  rw [both_inl] at hb
  simp only [hostNB, PMF.mem_support_map_iff] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  split at hc
  · simp at hc; subst hc; exact ⟨rfl, rfl, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, id, fun h => absurd rfl h⟩
  · rename_i hz0
    simp only [PMF.mem_support_map_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    exact ⟨rfl, rfl, fun _ _ h => h, fun _ => rfl, fun z' hz => by simp [update_of_ne hz], fun h => Or.inl h,
      fun _ => ⟨hz0, a, by simp, fun h h' => h (Or.inr h')⟩⟩

theorem keepAt_read (z : Point St) (v : ℕ) (k : Module.Dual St.F (Free St)) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hk : k ∈ Lin.spanOf (τ.2.seen v)) :
    ∀ b ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.read v k)) : ON St _) τ).support, KeepAt z τ b.2 := by
  intro b hb
  rw [both_inr] at hb
  simp only [Lin.lockHost, PMF.mem_support_map_iff] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  split at hc
  · simp only [PMF.mem_support_pure_iff] at hc; subst hc
    refine ⟨rfl, rfl, fun w r h => ?_, fun w => ?_, fun _ _ => rfl, id, fun h => absurd rfl h⟩
    · by_cases e : w = v
      · subst e; simp [h]
      · simp [update_of_ne e, h]
    · by_cases e : w = v
      · subst e; simp only [update_self]
        apply le_antisymm
        · rw [Lin.spanOf, Submodule.span_le]
          intro r hr
          simp only [List.mem_cons, Set.mem_ofPred_eq] at hr
          rcases hr with rfl | hr
          · exact hk
          · exact Submodule.subset_span hr
        · exact Submodule.span_mono fun r hr => by simp only [Set.mem_ofPred_eq, List.mem_cons] at hr ⊢; exact Or.inr hr
      · simp [update_of_ne e]
  · simp at hc; subst hc; exact ⟨rfl, rfl, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, id, fun h => absurd rfl h⟩

theorem newColl_congr {σ σ' : NB St} {z : Point St} (hTN : σ'.TN = σ.TN) (hT : ∀ z', z' ≠ z → σ'.T z' = σ.T z')
    (a : z.Ans) : newColl σ' z a ↔ newColl σ z a := by
  rcases z with _ | w
  · simp [newColl]
  · cases w <;> simp only [newColl, hTN]
    · constructor <;> rintro ⟨ex', es', hne, h⟩ <;> refine ⟨ex', es', hne, ?_⟩
      · rwa [hT _ (by simp only [ne_eq, Point.g.injEq, GIn.table.injEq]; exact fun e => hne (by rw [e.1, e.2]))] at h
      · rwa [hT _ (by simp only [ne_eq, Point.g.injEq, GIn.table.injEq]; exact fun e => hne (by rw [e.1, e.2]))]
    · constructor <;> rintro ⟨b', hne, h⟩ <;> refine ⟨b', hne, ?_⟩
      · rwa [hT _ (by simpa using hne)] at h
      · rwa [hT _ (by simpa using hne)]
    · constructor <;> rintro ⟨d', hne, h⟩ <;> refine ⟨d', hne, ?_⟩
      · rwa [hT _ (by simpa using hne)] at h
      · rwa [hT _ (by simpa using hne)]

theorem keepAt_trans {z : Point St} {τ τ' τ'' : NB St × Lin.LState St.F (Free St) ℕ} (h : KeepAt z τ τ')
    (h' : KeepAt z τ' τ'') : KeepAt z τ τ'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'
  refine ⟨b1.trans a1, b2.trans a2, fun v r hr => b3 v r (a3 v r hr), fun v => (b4 v).trans (a4 v),
    fun z' hz => (b5 z' hz).trans (a5 z' hz), fun hc => b6 (a6 hc), fun hne => ?_⟩
  by_cases e : τ'.1.T z = τ.1.T z
  · have hne' : τ''.1.T z ≠ τ'.1.T z := by rw [e]; exact hne
    obtain ⟨h0, a, ha, hn⟩ := b7 hne'
    refine ⟨e ▸ h0, a, ha, fun hc => ?_⟩
    rw [← newColl_congr a1 a5 a]; exact hn hc
  · obtain ⟨h0, a, ha, hn⟩ := a7 e
    refine ⟨h0, a, ?_, fun hc => hn fun hc' => hc (b6 hc')⟩
    by_contra hne''
    have := b7 (by rw [ha]; exact fun h => hne'' (h.symm ▸ ha ▸ rfl))
    rw [ha] at this; cases this.1

theorem keepAt_refl (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) : KeepAt z τ τ :=
  ⟨rfl, rfl, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, id, fun h => absurd rfl h⟩

theorem keepAt_quiet (z : Point St) (c : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (hc : QuietC c = true)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hm : ∀ ms, c ≠ .inl (.mark ms)) :
    ∀ b ∈ (Lin.both (hostNB St) c τ).support, KeepAt z τ b.2 := by
  intro b hb
  rcases c with c | c <;> cases c <;> simp [QuietC] at hc
  all_goals (simp [Lin.both, hostNB, Lin.lockHost] at hb)
  all_goals (try (obtain ⟨rfl⟩ := hb))
  all_goals first
    | exact keepAt_refl z τ
    | exact absurd rfl (hm _)

theorem keepAt_call {β : Type} (z : Point St) (c : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (hc : QuietC c = true)
    (hm : ∀ ms, c ≠ .inl (.mark ms)) (f : _ → ON St β) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hf : ∀ τ' r, KeepAt z τ τ' → ∀ b ∈ (lawWith (Lin.both (hostNB St)) (f r) τ').support, KeepAt z τ b.2) :
    ∀ b ∈ (lawWith (Lin.both (hostNB St)) (call c >>= f) τ).support, KeepAt z τ b.2 := by
  intro b hb
  rw [lawWith_call_seq] at hb
  simp only [PMF.mem_support_bind_iff] at hb
  obtain ⟨y, hy, hb⟩ := hb
  exact hf y.2 y.1 (keepAt_quiet z c hc τ hm y hy) b hb

theorem advNamed_keep (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (z : Point St) (ord : ON St lab.Ans)
    (hord : ∀ τ', ∀ b ∈ (lawWith (Lin.both (hostNB St)) ord τ').support, KeepAt z τ' b.2)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ b ∈ (lawWith (Lin.both (hostNB St)) (advNamed lab dig i e ord) τ).support, KeepAt z τ b.2 := by
  obtain ⟨σ, ls⟩ := τ
  intro b hb
  unfold advNamed at hb
  rw [lawWith_seq, both_inl] at hb
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hb
  split at hb
  · exact hord _ b hb
  · split_ifs at hb with hz he
    · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hb; subst hb; exact keepAt_refl _ _
    · exact hord _ b hb
    · rw [lawWith_seq, lawWith_call] at hb
      simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hb
      split_ifs at hb with hdet
      · rw [lawWith_seq] at hb
        simp only [PMF.mem_support_bind_iff] at hb
        obtain ⟨y, hy, hb⟩ := hb
        have h1 := keepAt_read z _ _ (σ, ls) (by simpa using hdet) y hy
        split_ifs at hb
        · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hb; subst hb; exact h1
        · exact keepAt_trans h1 (hord _ b hb)
      · rw [lawWith_seq, lawWith_call] at hb
        simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hb
        refine keepAt_trans ?_ (hord _ b hb)
        exact ⟨rfl, rfl, fun _ _ h => h, fun _ => rfl, fun _ _ => rfl, id, fun h => absurd rfl h⟩

/-- A call of the named table at a point: what changes. -/
theorem pt_out (z : Point St) (σ : NB St) (ls : Lin.LState St.F (Free St) ℕ) :
    ∀ b ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) (σ, ls)).support,
      b.2.2 = ls ∧ b.2.1.marked = σ.marked ∧ b.2.1.TN = σ.TN ∧ (∀ z', z' ≠ z → b.2.1.T z' = σ.T z') ∧
      (σ.coll → b.2.1.coll) ∧
      (b.2.1.T z ≠ σ.T z → σ.T z = none ∧ b.2.1.T z = some b.1 ∧ (b.2.1.coll ↔ σ.coll ∨ newColl σ z b.1)) := by
  intro b hb
  rw [both_inl] at hb
  simp only [hostNB, PMF.mem_support_map_iff] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  split at hc
  · simp at hc; subst hc; exact ⟨rfl, rfl, rfl, fun _ _ => rfl, id, fun h => absurd rfl h⟩
  · rename_i hz
    simp only [PMF.mem_support_map_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    exact ⟨rfl, rfl, rfl, fun z' hz' => by simp [update_of_ne hz'], fun h => Or.inl h,
      fun _ => ⟨hz, by simp, Iff.rfl⟩⟩

/-- The facts through a call at a check point that makes no name, and that is not the true point of an unnamed check of
a full digest. -/
theorem minv_chk_keep (hV : St.Valid) {s : State St} {T T' : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {τ τ' : NB St × Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) τ)
    (hR : RelC (T, ψs, φs) τ) (e2 : RelC (T', ψs, φs) τ') (hb : ¬ BadT τ') (dig : Dig) (j : Fin St.N) (e : St.F)
    (hk : KeepAt (.g (.check dig j e)) τ τ') (hE : ExtT T T') (hO : ∀ w, w ≠ .g (.check dig j e) → T' w = T w)
    (hnf : ∀ v α, j ∉ St.C → St.D ≤ (notarizers s v dig).card → T (.g (.mult dig)) = some α → τ.1.TN (.check, dig, j) = none →
      e ≠ elemN ψs φs (.check, dig, j) v α) : MInv s (T', ψs, φs) τ' := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hk
  refine minv_gen' hI rfl rfl rfl hI.locks hE (fun n x h => by rw [k1]; exact h) (fun dig i x h => by rw [← k1]; exact h)
    k2 k3 k4 hD1 (fun dig' j' c v α hj0 hN hP e'' he'' => ?_) (fun dig' j' v α hj' hD hm hN => ?_) (fun v h => h)
  · rw [k1] at hN
    rw [k4] at hP
    by_cases hz : (Point.g (.check dig' j' e'') : Point St) = .g (.check dig j e)
    · simp only [Point.g.injEq, GIn.check.injEq] at hz
      obtain ⟨rfl, rfl, rfl⟩ := hz
      by_cases hT : T' (.g (.check dig' j' e'')) = T (.g (.check dig' j' e''))
      · simp only; rw [hT]; exact hI.chkSep dig' j' c v α hj0 hN hP e'' he''
      · intro hc
        have hT0 : T (.g (.check dig' j' e'')) = none := by
          rcases h0 : T (.g (.check dig' j' e'')) with _ | x
          · rfl
          · exact absurd (by rw [hE _ _ h0, h0]) hT
        have hσ0 : τ.1.T (.g (.check dig' j' e'')) = none := by
          rcases h0 : τ.1.T (.g (.check dig' j' e'')) with _ | x
          · rfl
          · have := hR.sub _ x h0; simp only at this; rw [hT0] at this; cases this
        have hσ' : τ'.1.T (.g (.check dig' j' e'')) = some c := by
          rcases e2.rest (.g (.check dig' j' e'')) c hc with h | ⟨n, a, w, β, hn, ez⟩
          · exact h
          · simp only [truePt, Point.g.injEq] at ez
            obtain ⟨l, d, i⟩ := n
            have ez' : LLab.check.point dig' j' e'' = l.point d i (elemAt ψs φs w l.second β (ptOf l.at) i) := ez
            obtain ⟨e3, e4, e5, e6⟩ := point_inj ez'
            subst e3 e4 e5
            rw [k1, hN] at hn
            simp only [Option.some.injEq, Prod.mk.injEq] at hn
            obtain ⟨-, rfl, rfl⟩ := hn
            exact absurd e6 he''
        obtain ⟨-, a, ha, hn⟩ := k7 (by rw [hσ', hσ0]; simp)
        rw [hσ'] at ha; obtain rfl := Option.some.inj ha
        exact hn (fun h => hb (Or.inl h)) ⟨v, α, hN⟩
    · simp only; rw [hO _ hz]; exact hI.chkSep dig' j' c v α hj0 hN hP e'' he''
  · rw [k1] at hN
    have hm' : T (.g (.mult dig')) = some α := by rw [← hO _ (by simp)]; exact hm
    by_cases hz : (Point.g (.check dig' j' (elemN ψs φs (.check, dig', j') v α)) : Point St) = .g (.check dig j e)
    · simp only [Point.g.injEq, GIn.check.injEq] at hz
      obtain ⟨rfl, rfl, he⟩ := hz
      exact absurd he.symm (hnf v α hj' hD hm' hN)
    · rw [hO _ hz]; exact hI.chkFull dig' j' v α hj' hD hm' hN

/-- The facts through the adversary's determined call at the true point of an unnamed check, which makes the name. -/
theorem minv_chk_name (hV : St.Valid) {s : State St} {T T' : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {σ : NB St} {ls ls' : Lin.LState St.F (Free St) ℕ}
    (hI : MInv s (T, ψs, φs) (σ, ls)) (hR : RelC (T, ψs, φs) (σ, ls)) (dig : Dig) (j : Fin St.N) (e : St.F) (v : ℕ)
    (α : Fin 2 → St.F) (x : Free St) (hn : σ.TN (.check, dig, j) = none) (hα : σ.T (.g (.mult dig)) = some α)
    (hvec : ls.vec v = some x) (hψ : σ.ψs v ≠ none) (hdet : fstFun α 0 ∈ Lin.spanOf (ls.seen v))
    (he : e = knownOf σ v .check α j + zcOf .check j * fstFun α 0 x)
    (hgrow : ∀ w r, r ∈ ls.seen w → r ∈ ls'.seen w) (hspan : ∀ w, Lin.spanOf (ls'.seen w) = Lin.spanOf (ls.seen w))
    (b : (LLab.check (St := St)).Ans × (NB St × Lin.LState St.F (Free St) ℕ))
    (hb' : b ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (.check, dig, j) v α
      (nameCopy σ .check dig j e))) : ON St _) (σ, ls')).support)
    (hbad : ¬ BadT b.2) (hE : ExtT T T') (hO : ∀ w, w ≠ .g (.check dig j e) → T' w = T w) :
    MInv s (T', ψs, φs) b.2 := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  have hk : σ.ψs = ψs := hR.known
  have hf : ls.vec = φs := hR.free
  obtain ⟨ψ, hψψ⟩ := Option.ne_none_iff_exists'.1 hψ
  rw [hk] at hψψ
  have hφ : φs v = some x := by rw [← hf]; exact hvec
  have he' : e = elemN ψs φs (.check, dig, j) v α := by
    rw [he]; have := elem_split hψψ hφ σ hR.known .check α j; simp only [elemN] at this ⊢; rw [this]; rfl
  rw [both_inl] at hb'
  simp only [hostNB, hn, PMF.mem_support_map_iff] at hb'
  obtain ⟨c, hc, rfl⟩ := hb'
  -- the named state after the call: a new name, with the copy or a fresh value
  have key : ∃ a cl, c = (a, { σ with TN := update σ.TN (.check, dig, j) (some (a, v, α)), coll := cl }) ∧
      (σ.coll → cl) ∧ (nameCopy σ .check dig j e = none → (cl ↔ σ.coll ∨ nameColl σ (.check, dig, j) a)) := by
    split at hc
    · simp only [PMF.mem_support_pure_iff] at hc; subst hc
      rename_i cp hcp
      exact ⟨cp, σ.coll, rfl, id, fun h => by rw [hcp] at h; cases h⟩
    · simp only [PMF.mem_support_map_iff] at hc
      obtain ⟨a, -, rfl⟩ := hc
      exact ⟨a, _, rfl, fun h => Or.inl h, fun _ => Iff.rfl⟩
  obtain ⟨a, cl, rfl, hcl, hfresh⟩ := key
  simp only at hbad
  have hncl : ¬ cl := fun h => hbad (Or.inl h)
  refine minv_gen' hI rfl rfl rfl hI.locks hE (fun n y h => ?_) (fun dig' i y h => ?_) rfl hgrow hspan hD1
    (fun dig' j' c' v' α' hj0 hN hP e'' he'' => ?_) (fun dig' j' v' α' hj' hD hm hN => ?_) (fun w h => h)
  · simp only
    by_cases en : n = (.check, dig, j)
    · subst en; rw [hn] at h; cases h
    · rw [update_of_ne en]; exact h
  · simp only at h; rw [update_of_ne (by simp)] at h; exact h
  · simp only at hN
    by_cases en : ((LLab.check, dig', j') : NameK St) = (.check, dig, j)
    · simp only [Prod.mk.injEq, true_and] at en
      obtain ⟨rfl, rfl⟩ := en
      rw [update_self] at hN
      simp only [Option.some.injEq, Prod.mk.injEq] at hN
      obtain ⟨rfl, rfl, rfl⟩ := hN
      rw [hspan] at hP
      have hfull : St.D ≤ (notarizers s v dig').card := hP.resolve_left (fun h => h hdet)
      have hT0 := hI.chkFull dig' j' v α hj0 hfull (hR.sub _ _ hα) hn
      rw [← he'] at hT0
      have hT0' : T (.g (.check dig' j' e)) = none := hT0
      have hσ0 : σ.T (.g (.check dig' j' e)) = none := by
        rcases h0 : σ.T (.g (.check dig' j' e)) with _ | y
        · rfl
        · have := hR.sub _ y h0; simp only at this; rw [hT0'] at this; cases this
      have hnc : ¬ nameColl σ (.check, dig', j') a := fun h => hncl ((hfresh (by rw [nameCopy_eq]; exact hσ0)).2 (Or.inr h))
      intro hc'
      rw [← he'] at he''
      rw [hO _ (by simp only [ne_eq, Point.g.injEq, GIn.check.injEq, true_and]; exact he'')] at hc'
      rcases hR.rest (.g (.check dig' j' e'')) a hc' with h | ⟨n, y, w, β, hn', ez⟩
      · exact hnc ⟨e'', h⟩
      · simp only [truePt, Point.g.injEq] at ez
        obtain ⟨l, d, i⟩ := n
        have ez' : LLab.check.point dig' j' e'' = l.point d i (elemAt ψs φs w l.second β (ptOf l.at) i) := ez
        obtain ⟨e3, e4, e5, -⟩ := point_inj ez'
        subst e3 e4 e5
        rw [hn] at hn'; cases hn'
    · rw [update_of_ne en] at hN
      have hz : (Point.g (.check dig' j' e'') : Point St) ≠ .g (.check dig j e) := by
        intro h; simp only [Point.g.injEq, GIn.check.injEq] at h; exact en (by rw [h.1, h.2.1])
      rw [hO _ hz]
      rw [hspan] at hP
      exact hI.chkSep dig' j' c' v' α' hj0 hN hP e'' he''
  · simp only at hN
    have en : ((LLab.check, dig', j') : NameK St) ≠ (.check, dig, j) := by
      intro h; simp only [Prod.mk.injEq, true_and] at h; obtain ⟨rfl, rfl⟩ := h; simp at hN
    rw [update_of_ne en] at hN
    have hz : (Point.g (.check dig' j' (elemN ψs φs (.check, dig', j') v' α')) : Point St) ≠ .g (.check dig j e) := by
      intro h; simp only [Point.g.injEq, GIn.check.injEq] at h; exact en (by rw [h.1, h.2.1])
    have hm' : T (.g (.mult dig')) = some α' := by rw [← hO _ (by simp)]; exact hm
    rw [hO _ hz]; exact hI.chkFull dig' j' v' α' hj' hD hm' hN

/-- A digest with an honest notarize vote in view `v`: its view, multipliers and dealt view are in the named table. -/
theorem full_view {s : State St} {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {σ : NB St}
    {ls : Lin.LState St.F (Free St) ℕ} (hI : MInv s (T, ψs, φs) (σ, ls)) (hR : RelC (T, ψs, φs) (σ, ls))
    (hnc : ¬ σ.coll) {v : ℕ} {dig : Dig} (hD : 0 < (notarizers s v dig).card) :
    digViewOf σ dig = some v ∧ (∃ α, σ.T (.g (.mult dig)) = some α ∧ T (.g (.mult dig)) = some α) ∧ σ.ψs v ≠ none := by
  obtain ⟨i, hi⟩ := card_pos.1 hD
  simp only [notarizers, mem_filter, mem_univ, true_and] at hi
  obtain ⟨-, M, c, hv⟩ := hi
  obtain ⟨hview, hmul, tab, ent, htab, hdig⟩ := hI.v1dig i v M dig c hv
  have hA := hR.apart hnc
  have hσd : σ.T (.g (.digest (List.ofFn tab ++ M))) = some dig := relC_plain hR (w := .digest _) (by simp [LockPt]) hdig
  refine ⟨?_, ?_, ?_⟩
  · unfold digViewOf
    have hex : ∃ b, σ.T (.g (.digest b)) = some dig := ⟨_, hσd⟩
    rw [dif_pos hex]
    have e := hA.1 _ _ dig (Classical.choose_spec hex) hσd
    rw [e, List.drop_left' (by simp)]
    exact congrArg some hview
  · obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hmul
    exact ⟨α, relC_plain hR (w := .mult dig) (by simp [LockPt]) hα, hα⟩
  · have hl := hI.v1locks i v _ hv
    rw [hR.known]
    rcases hI.locks v with ⟨h0, -⟩ | ⟨ψ, φ, -, h2, -⟩
    · exact absurd h0 hl
    · simp only at h2 ⊢; rw [h2]; simp

theorem read_seen (ls : Lin.LState St.F (Free St) ℕ) (v : ℕ) (k : Module.Dual St.F (Free St))
    (hk : k ∈ Lin.spanOf (ls.seen v)) :
    (∀ w r, r ∈ ls.seen w → r ∈ (update ls.seen v (k :: ls.seen v)) w) ∧
      ∀ w, Lin.spanOf ((update ls.seen v (k :: ls.seen v)) w) = Lin.spanOf (ls.seen w) := by
  refine ⟨fun w r h => ?_, fun w => ?_⟩
  · by_cases e : w = v
    · subst e; simp [h]
    · simp [update_of_ne e, h]
  · by_cases e : w = v
    · subst e; simp only [update_self]
      apply le_antisymm
      · rw [Lin.spanOf, Submodule.span_le]
        intro r hr
        simp only [List.mem_cons, Set.mem_ofPred_eq] at hr
        rcases hr with rfl | hr
        · exact hk
        · exact Submodule.subset_span hr
      · exact Submodule.span_mono fun r hr => by simp only [Set.mem_ofPred_eq, List.mem_cons] at hr ⊢; exact Or.inr hr
    · simp [update_of_ne e]

/-- **The facts through one adversary call of `G`**, with the step state fixed, on related outcomes that are not bad. -/
theorem minv_adv (hV : St.Valid) (z : GIn St) (s : State St) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hI : MInv s σA τ) (hR : RelC σA τ) (hB : ¬ BadT τ) (r : z.Ans × SA St) (hr : r ∈ (hostA St (.adv z) σA).support)
    (r' : z.Ans × (NB St × Lin.LState St.F (Free St) ℕ)) (hr' : r' ∈ (runN (.adv z) τ).support) (e1 : r.1 = r'.1)
    (e2 : RelC r.2 r'.2) (hb : ¬ BadT r'.2) : MInv s r.2 r'.2 := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  obtain ⟨T, ψs, φs⟩ := σA
  have hdl : ∀ n b v α, τ.1.TN n = some (b, v, α) → ψs v ≠ none := fun n b v α h => (hR.wf n b v α h).2.2.2
  -- the game's side: the table changes at the call's point alone
  have hA : r.2.2 = (ψs, φs) ∧ ExtT T r.2.1 ∧ ∀ w, w ≠ .g z → r.2.1 w = T w := by
    simp only [hostA, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, ro_ext _ T y hy, fun w hw => ro_other _ T y hy w hw⟩
  obtain ⟨r1, ⟨T', ψs', φs'⟩⟩ := r
  simp only [Prod.mk.injEq] at hA
  obtain ⟨⟨h1, h2⟩, hE, hO⟩ := hA
  subst ψs' φs'
  -- a call away from the check points keeps the facts
  have plain : KeepAt (.g z) τ r'.2 → (∀ dig j e, GIn.check dig j e ≠ z) → MInv s (T', ψs, φs) r'.2 := by
    intro hk hz
    exact minv_gen hI rfl rfl rfl hI.locks hE hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hD1
      (fun dig j e => hO _ (by simp only [ne_eq, Point.g.injEq]; exact hz dig j e)) (fun _ _ => ⟨rfl, rfl⟩) hdl
      (fun _ h => h)
  cases z with
  | table ex es => exact plain (keepAt_pt _ τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | digest b => exact plain (keepAt_pt _ τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | mult d => exact plain (keepAt_pt _ τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | salt d φq => exact plain (keepAt_pt _ τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | tag dig b i j e =>
    exact plain (advNamed_keep (.tag b j) dig i e (.g (.tag dig b i j e)) (call (Sum.inl (ZB.pt (.g (.tag dig b i j e)))))
      (fun τ' x hx => keepAt_pt (.g (.tag dig b i j e)) τ' x hx) τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | key dig i e =>
    exact plain (advNamed_keep .key dig i e (.g (.key dig i e)) (call (Sum.inl (ZB.pt (.g (.key dig i e)))))
      (fun τ' x hx => keepAt_pt (.g (.key dig i e)) τ' x hx) τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | pad dig i e =>
    exact plain (advNamed_keep .pad dig i e (.g (.pad dig i e)) (call (Sum.inl (ZB.pt (.g (.pad dig i e)))))
      (fun τ' x hx => keepAt_pt (.g (.pad dig i e)) τ' x hx) τ r' (by simpa only [runN, tB, advB] using hr')) (by simp)
  | check dig j e =>
    obtain ⟨σ, ls⟩ := τ
    have hnc : ¬ σ.coll := fun h => hB (Or.inl h)
    have hr'' : r' ∈ (lawWith (Lin.both (hostNB St)) (advB (.check dig j e)) (σ, ls)).support := hr'
    have hadvN : r' ∈ (lawWith (Lin.both (hostNB St))
        (advNamed .check dig j e (call (Sum.inl (ZB.pt (.g (.check dig j e)))))) (σ, ls)).support →
        (∀ v α, j ∉ St.C → St.D ≤ (notarizers s v dig).card → T (.g (.mult dig)) = some α →
          σ.TN (.check, dig, j) = none → e ≠ elemN ψs φs (.check, dig, j) v α) → MInv s (T', ψs, φs) r'.2 :=
      fun h hnf => minv_chk_keep hV hI hR e2 hb dig j e
        (advNamed_keep .check dig j e (.g (.check dig j e)) (call (Sum.inl (ZB.pt (.g (.check dig j e)))))
          (fun τ' x hx => keepAt_pt (.g (.check dig j e)) τ' x hx) _ r' h) hE hO hnf
    unfold advB at hr''
    rw [lawWith_seq, both_inl] at hr''
    simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr''
    rcases hn : σ.TN (LLab.check, dig, j) with _ | x
    · rcases hv : digViewOf σ dig with _ | v
      · simp only [hn, hv] at hr''
        refine hadvN hr'' fun v' α' hj hD hm hN => ?_
        have := (full_view hI hR hnc (lt_of_lt_of_le hD1 hD)).1
        rw [hv] at this; cases this
      · rcases hα : σ.T (.g (.mult dig)) with _ | α
        · simp only [hn, hv, hα] at hr''
          refine hadvN hr'' fun v' α' hj hD hm hN => ?_
          obtain ⟨-, ⟨α'', h1, -⟩, -⟩ := full_view hI hR hnc (lt_of_lt_of_le hD1 hD)
          rw [hα] at h1; cases h1
        · simp only [hn, hv, hα] at hr''
          have hview : ∀ v' α', St.D ≤ (notarizers s v' dig).card → T (.g (.mult dig)) = some α' →
              v' = v ∧ α' = α := by
            intro v' α' hD hm
            obtain ⟨h1, ⟨α'', h2, h3⟩, -⟩ := full_view hI hR hnc (lt_of_lt_of_le hD1 hD)
            rw [hv] at h1
            rw [hα] at h2
            refine ⟨(Option.some.inj h1).symm, ?_⟩
            rw [hm] at h3; rw [Option.some.inj h3, Option.some.inj h2]
          split_ifs at hr'' with hψ
          · refine minv_chk_keep hV hI hR e2 hb dig j e (keepAt_pt (.g (.check dig j e)) (σ, ls) r' hr'') hE hO
              fun v' α' hj hD hm hN => ?_
            obtain ⟨rfl, rfl⟩ := hview v' α' hD hm
            exact absurd hψ (full_view hI hR hnc (lt_of_lt_of_le hD1 hD)).2.2
          · rw [lawWith_seq, lawWith_call] at hr''
            simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hr''
            split_ifs at hr'' with hdet
            · have hψ' : ψs v ≠ none := by have hk := hR.known; simp only at hk; rw [← hk]; exact hψ
              have hφ0 : φs v ≠ none := fun e0 => hψ' ((hR.dealt v).2 e0)
              obtain ⟨φ, hφ⟩ := Option.ne_none_iff_exists'.1 hφ0
              have hvec : ls.vec v = some φ := by have hf := hR.free; simp only at hf; rw [hf]; exact hφ
              have hdet' : fstFun α 0 ∈ Lin.spanOf (ls.seen v) := by simpa using hdet
              obtain ⟨hg, hs⟩ := read_seen ls v (fstFun α 0) hdet'
              rw [lawWith_seq, lawWith_call] at hr''
              simp only [Lin.both, Lin.lockHost, hvec, PMF.pure_map, PMF.pure_bind] at hr''
              split_ifs at hr'' with he
              · have := minv_chk_name hV hI hR dig j e v α φ hn hα hvec hψ hdet' he hg hs
                  (ls' := { ls with seen := update ls.seen v (fstFun α 0 :: ls.seen v) }) (b := (r'.1, r'.2)) hr'' hb hE hO
                exact this
              · have hk1 : KeepAt (.g (.check dig j e)) (σ, ls) (σ, { ls with seen := update ls.seen v (fstFun α 0 :: ls.seen v) }) :=
                  ⟨rfl, rfl, hg, hs, fun _ _ => rfl, id, fun h => absurd rfl h⟩
                refine minv_chk_keep hV hI hR e2 hb dig j e (keepAt_trans hk1 (keepAt_pt (.g (.check dig j e))
                  (σ, { ls with seen := update ls.seen v (fstFun α 0 :: ls.seen v) }) r' hr'')) hE hO
                  fun v' α' hj hD hm hN => ?_
                obtain ⟨rfl, rfl⟩ := hview v' α' hD hm
                obtain ⟨ψ, hψψ⟩ := Option.ne_none_iff_exists'.1 hψ'
                have hsplit := elem_split hψψ hφ σ hR.known .check α' j
                intro he'; apply he
                rw [he']; simp only [elemN] at hsplit ⊢; rw [hsplit]; rfl
            · refine minv_chk_keep hV hI hR e2 hb dig j e (keepAt_pt (.g (.check dig j e)) (σ, ls) r' hr'') hE hO
                fun v' α' hj hD hm hN => ?_
              obtain ⟨rfl, rfl⟩ := hview v' α' hD hm
              exact absurd (by simpa using hI.keys v' dig α' hD hm) hdet
    · simp only [hn] at hr''
      exact hadvN hr'' fun v' α' hj hD hm hN => by rw [hn] at hN; cases hN

theorem Zc_honest (hV : St.Valid) {i : Fin St.N} (hi : i ∉ St.C) : Zc (St.x i) ≠ 0 := by
  simp only [Zc, Locks.Z]
  exact prod_ne_zero_iff.2 fun c hc => sub_ne_zero.2 fun e => hi (hV.2.2.1 e ▸ hc)

/-- **A call at a pending pad hits**: its name's second-lock key is undetermined while fewer than `D` honest parties
finalized the view's block. -/
theorem pending_bad (hV : St.Valid) {sL : State St} {T : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {σ : NB St} {ls : Lin.LState St.F (Free St) ℕ} (hI : MInv sL (T, ψs, φs) (σ, ls))
    (hR : RelC (T, ψs, φs) (σ, ls)) (z : GIn St) (hP : Pending (absS ψs φs sL) T z) :
    ∀ b ∈ (runN (.adv z) (σ, ls)).support, BadT b.2 := by
  obtain ⟨i, v, M, hi, hv3, hno, hpad⟩ := hP
  have hv3' : sL.v3 i v = some M := hv3
  have hno' : ¬ Opened sL v M := hno
  obtain ⟨dig, a, hd, hTN⟩ := hI.pads i v M hv3'
  have hd' : digOf (absS ψs φs sL) T i v M = some dig := hd
  unfold padPoint at hpad
  rw [hv3] at hpad
  rcases hl : (absS ψs φs sL).locks v with _ | P
  · rw [hl] at hpad; cases hpad
  rw [hl] at hpad
  simp only at hpad
  rw [hd'] at hpad
  simp only [Option.map_some, Option.some.injEq] at hpad
  subst hpad
  have hl' : fullLocks ψs φs v = some P := hl
  obtain ⟨ψ, φ, hψ, hφ, rfl⟩ : ∃ ψ φ, ψs v = some ψ ∧ φs v = some φ ∧ P = fullP ψ φ := by
    simp only [fullLocks] at hl'
    rcases h1 : ψs v with _ | ψ <;> rcases h2 : φs v with _ | φ <;> simp [h1, h2] at hl'
    exact ⟨ψ, φ, rfl, rfl, hl'.symm⟩
  -- the named run: the name exists, its key is undetermined, and the guess is the true one
  have hzc : zcOf (LLab.pad (St := St)) i ≠ 0 := by
    simp only [zcOf, LLab.at, ptOf]; exact mul_ne_zero (Zc_zero_ne hV) (Zc_honest hV hi)
  have hfree : ls.vec = φs := hR.free
  have hvec : ls.vec v = some φ := by rw [hfree]; exact hφ
  have hnot : sndFun 0 ∉ Lin.spanOf (ls.seen v) := by
    intro hmem
    have h1 : Lin.spanOf (ls.seen v) ≤ Submodule.span St.F (Seen sL T v) :=
      Submodule.span_le.2 fun r hr => hI.reads v r hr
    refine snd_key_hidden hV {r | ∃ α a, r = fstFun α a} (fun r hr => hr) (finalizers sL v M)
      (by simp only [Opened, not_le, Setting.D] at hno'; exact hno') (Submodule.span_mono ?_ (h1 hmem))
    intro r hr
    rcases hr with (⟨i', M', dig', c', α', -, -, -, rfl⟩ | ⟨dig', α', -, -, rfl⟩) | ⟨i', M', hi', hv', rfl⟩
    · exact Or.inl ⟨α', _, rfl⟩
    · exact Or.inl ⟨α', _, rfl⟩
    · obtain ⟨-, -, -, hall⟩ := hI.fin i v M hv3'
      have := hall i' M' hv'; subst this
      exact Or.inr ⟨i', by simp [finalizers, hi', hv'], rfl⟩
  have hsplit := elem_split hψ hφ σ hR.known .pad 0 i
  intro b hb
  simp only [runN, tB, advB] at hb
  unfold advNamed at hb
  rw [lawWith_seq, both_inl] at hb
  have hTN' : σ.TN (.pad, dig, i) = some (a, v, 0) := hTN
  simp only [hostNB, PMF.pure_map, PMF.pure_bind, hTN'] at hb
  rw [if_neg hzc, lawWith_seq, lawWith_call] at hb
  simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hb
  rw [if_neg (by simpa [LLab.second, LLab.at, ptOf, lockFun] using hnot)] at hb
  rw [lawWith_seq, lawWith_call] at hb
  simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hb
  have hhit : Lin.Hit ls v (lockFun (LLab.pad (St := St)).second 0 (ptOf (LLab.pad (St := St)).at))
      ((fullP ψ φ 3 0 (St.x i) - knownOf σ v .pad 0 i) / zcOf .pad i) := by
    refine ⟨φ, hvec, by simpa [LLab.second, LLab.at, ptOf, lockFun] using hnot, ?_⟩
    have : fullP ψ φ 3 0 (St.x i) = elemN ψs φs (.pad, dig, i) v 0 := by
      simp [elemN, elemAt, hψ, hφ, elemOf, LLab.second, LLab.at, ptOf]
    rw [this]; simp only [elemN] at hsplit ⊢; rw [hsplit]; field_simp; ring
  refine Or.inr ⟨v, lt_of_lt_of_le ?_ (hits_mono _ _ b hb v)⟩
  simp only [update_self, if_pos hhit]; omega

/-- The coupling of the adversary's call of `G`. -/
theorem moveC_oracle (hV : St.Valid) (a : Rho × Mat) (z : GIn St) (u : LA St) (w : LN St) (hM : RelM u w)
    (hB : ¬ BadN w) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a (.oracle z) u) (hLN St a (.oracle z) w) := by
  obtain ⟨sL, ⟨T, ψs, φs⟩, fl⟩ := u
  obtain ⟨sL', σ, ls⟩ := w
  obtain ⟨e, hfl, hR, hI⟩ := hM
  simp only at e hfl hR hI
  subst e
  have hB' : ¬ BadT (σ, ls) := hB
  refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ⟨trivial, fun _ _ => trivial⟩ fun r hr r' hr' e1 e2 hb => ?_
  simp only [stepL, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  simp only [stepL, via_map, via_call, lawWith_map, PMF.mem_support_map_iff] at hr'
  obtain ⟨y', hy', rfl⟩ := hr'
  rw [lawWith_call] at hy
  simp only [Prod.mk.injEq] at e1
  refine ⟨fun hP => hb (pending_bad hV hI hR z hP y' hy'), ?_⟩
  exact minv_adv hV z sL (T, ψs, φs) (σ, ls) hI hR hB' y hy y' hy' e1.1 e2 hb

/-- The coupling of the moves with no flag: a call of `H`, a key, a table, a party's table and a deal. -/
theorem moveC_plain (hV : St.Valid) (a : Rho × Mat) (x : Move St) (hx : ∀ z, x ≠ .oracle z)
    (hn : ∀ i v M, x ≠ .notarize i v M) (hf : ∀ i v M φ listed chks, x ≠ .finalize i v M φ listed chks) (u : LA St)
    (w : LN St) (hM : RelM u w) (hB : ¬ BadN w) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a x u) (hLN St a x w) := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  obtain ⟨sL, ⟨T, ψs, φs⟩, fl⟩ := u
  obtain ⟨sL', σ, ls⟩ := w
  obtain ⟨e, hfl, hR, hI⟩ := hM
  simp only at e hfl hR hI
  subst e
  have hdl : ∀ n b v α, σ.TN n = some (b, v, α) → ψs v ≠ none := fun n b v α h => (hR.wf n b v α h).2.2.2
  cases x with
  | oracle z => exact absurd rfl (hx z)
  | notarize i v M => exact absurd rfl (hn i v M)
  | finalize i v M φ listed chks => exact absurd rfl (hf i v M φ listed chks)
  | hash y =>
    refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ⟨trivial, fun _ _ => trivial⟩ fun r hr r' hr' e1 e2 hb => ?_
    simp only [stepL, lH, lawWith_map, lawWith_call, hostA, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y1, hy1, rfl⟩ := hr
    simp only [stepL, lH, via_map, via_call, tB, lawWith_map, PMF.mem_support_map_iff] at hr'
    refine ⟨by simp [badStep], ?_⟩
    obtain ⟨b, hb', rfl⟩ := hr'
    rw [lawWith_call] at hb'
    simp only [Lin.both, PMF.mem_support_map_iff] at hb'
    obtain ⟨c, hc, rfl⟩ := hb'
    obtain ⟨h1, h2, -⟩ := hostNB_pt_keep _ σ c hc
    exact minv_mono hI rfl rfl rfl rfl (ro_ext _ T y1 hy1) h1 h2 rfl hD1 (fun dig j e => ro_other _ T y1 hy1 _ (by simp)) hdl
  | key κ r o =>
    refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ?_ fun r hr r' hr' e1 e2 hb => ?_
    · simp only [stepL]; split_ifs
      · exact fun _ _ _ _ => trivial
      · trivial
    · refine ⟨by simp [badStep], ?_⟩
      simp only [stepL] at hr hr'
      split_ifs at hr hr' with hc
      · simp only [lawWith_sample_seq, lawWith_pure, via_bind, via_sample, via_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hr hr'
        obtain ⟨sh, -, coins, -, rfl⟩ := hr
        obtain ⟨sh', -, coins', -, rfl⟩ := hr'
        exact minv_mono hI rfl rfl rfl rfl (fun _ _ h => h) rfl rfl rfl hD1 (fun _ _ _ => rfl) hdl
      · simp only [lawWith_pure, via_pure, PMF.mem_support_pure_iff] at hr hr'
        subst hr; subst hr'; exact hI
  | table κ g =>
    refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ?_ fun r hr r' hr' e1 e2 hb => ?_
    · simp only [stepL]; split_ifs
      · exact fun _ _ _ _ => trivial
      · trivial
    · refine ⟨by simp [badStep], ?_⟩
      simp only [stepL] at hr hr'
      split_ifs at hr hr' with hc
      · simp only [lawWith_sample_seq, lawWith_pure, via_bind, via_sample, via_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hr hr'
        obtain ⟨sh, -, coins, -, rfl⟩ := hr
        obtain ⟨sh', -, coins', -, rfl⟩ := hr'
        exact minv_mono hI rfl rfl rfl rfl (fun _ _ h => h) rfl rfl rfl hD1 (fun _ _ _ => rfl) hdl
      · simp only [lawWith_pure, via_pure, PMF.mem_support_pure_iff] at hr hr'
        subst hr; subst hr'; exact hI
  | entry i κ ex ents =>
    refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ?_ fun r hr r' hr' e1 e2 hb => ?_
    · simp only [stepL]; split_ifs
      · exact ⟨by simp [WFC, LockPt], fun _ _ => trivial⟩
      · trivial
    · refine ⟨by simp [badStep], ?_⟩
      simp only [stepL] at hr hr'
      split_ifs at hr hr' with hc
      · simp only [lG, lawWith_seq, lawWith_call, hostA, lawWith_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨y1, ⟨y1, hy1, rfl⟩, rfl⟩ := hr
        simp only [lG, via_bind, via_call, via_pure, tB, lawWith_seq, lawWith_call, lawWith_pure, Lin.both,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr'
        obtain ⟨b, ⟨c, hc', rfl⟩, rfl⟩ := hr'
        obtain ⟨h1, h2, -⟩ := hostNB_pt_keep _ σ c hc'
        refine minv_tabs hI rfl rfl rfl (fun j κ' hj => ?_) (fun j κ' tab ent hj h0 => ?_) (ro_ext _ T y1 hy1) h1 h2 rfl hD1
          (fun dig j e => ro_other _ T y1 hy1 _ (by simp)) hdl
        · simp only
          by_cases e : j = i
          · subst e; by_cases e' : κ' = κ
            · subst e'; exact absurd hc.2.2.1 hj
            · simp [update_of_ne e']
          · simp [update_of_ne e]
        · simp only at hj
          by_cases e : j = i
          · subst e; by_cases e' : κ' = κ
            · subst e'; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              exact ⟨ex, ents, rfl, ro_rec _ T y1 hy1⟩
            · simp only [update_self, update_of_ne e'] at hj; rw [hj] at h0; cases h0
          · simp only [update_of_ne e] at hj; rw [hj] at h0; cases h0
      · simp only [lawWith_pure, via_pure, PMF.mem_support_pure_iff] at hr hr'
        subst hr; subst hr'; exact hI
  | deal v ψ =>
    refine moveC_gen a _ _ _ ⟨rfl, hfl, hR, hI⟩ ?_ fun r hr r' hr' e1 e2 hb => ?_
    · simp only [stepL]; split_ifs
      · exact ⟨trivial, fun _ _ => trivial⟩
      · trivial
    · refine ⟨by simp [badStep], ?_⟩
      simp only [stepL] at hr hr'
      split_ifs at hr hr' with hc
      · rcases hI.locks v with ⟨-, h2, h3⟩ | ⟨ψ', φ', h1, -, -⟩
        · simp only at h2 h3
          simp only [lawWith_seq, lawWith_call, hostA, h3, lawWith_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
          obtain ⟨y, ⟨φ, -, rfl⟩, rfl⟩ := hr
          simp only [via_bind, via_call, via_pure, tB, lawWith_seq, lawWith_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hr'
          obtain ⟨b, hb1, rfl⟩ := hr'
          obtain ⟨a1, ha1, hb2⟩ := hb1
          rw [both_inl] at ha1
          simp only [hostNB, PMF.pure_map, PMF.mem_support_pure_iff] at ha1
          subst ha1
          rw [both_inr] at hb2
          have hfree := hR.free; simp only at hfree
          simp only [Lin.lockHost, hfree, h3, PMF.map_comp, PMF.mem_support_map_iff] at hb2
          obtain ⟨x, -, rfl⟩ := hb2
          refine minv_gen hI rfl rfl rfl (fun w => ?_) (fun _ _ h => h) rfl rfl (fun _ _ h => h) (fun _ => rfl) hD1
            (fun _ _ _ => rfl)
            (fun w hw => ?_) hdl (fun w hw => ?_)
          · by_cases e : w = v
            · subst e; exact Or.inr ⟨ψ, φ, by simp, by simp, by simp⟩
            · simp only [update_of_ne e]; exact hI.locks w
          · have e : w ≠ v := fun e => hw (e ▸ h2)
            simp [update_of_ne e]
          · by_cases e : w = v
            · subst e; simp
            · simp only [update_of_ne e]; exact hw
        · exact absurd h1 (by rw [hc]; simp)
      · simp only [lawWith_pure, via_pure, PMF.mem_support_pure_iff] at hr hr'
        subst hr; subst hr'; exact hI

end Freshet.Views
