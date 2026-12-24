import Freshet.Proof.Views.Inv
import Freshet.Proof.Views.Table
/-! # Two locks: the invariant along a run

`inv_start` and `inv_keeps`: the first state is good, and a move whose flag stays down takes a good state to a good one
(`good_step`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- A good state stays good as the table grows. -/
theorem Good.mono {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T T' : PTab St} (hG : Good a κ b s T)
    (hE : Extends T T') : Good a κ b s T' := by
  obtain ⟨hb, hp⟩ := hG.settled T' hE
  refine ⟨hG.settled.mono hE, hG.stand, hG.consistent, hG.share, hG.noKey, hG.noTable, hG.rising, hG.tabsShown,
    hG.together, fun j v M dig c hj h1 => ?_, fun j v M hv hj h3 => ?_, fun j v M hv hj h3 => ?_, hG.views,
    hG.v3tab, fun j j' w w' M' M'' z hw hw' hj hj' h3 ho h3' hz hz' => ?_,
    fun v₁ v₂ n bd₁ bd₂ h₁ h₂ e₁ e₂ => ?_⟩
  · intro h; exact hG.mults j v M dig c hj h1 (by
      rcases hT : T (.g (.mult dig)) with _ | w
      · rfl
      · rw [hE _ _ hT] at h; cases h)
  · rw [(hp j v hv).1]; exact hG.pads j v M hv hj h3
  · rw [hb v hv]; exact hG.bound j v M hv hj h3
  · rw [(hp j w hw).2] at hz; rw [(hp j' w' hw').2] at hz'
    exact hG.padOne j j' w w' M' M'' z hw hw' hj hj' h3 ho h3' hz hz'
  · rw [hb v₁ h₁] at e₁; rw [hb v₂ h₂] at e₂; exact hG.slots v₁ v₂ n bd₁ bd₂ h₁ h₂ e₁ e₂

theorem settled_empty (a : Rho × Mat) (κ : ℕ) (T : PTab St) : Settled a κ (.empty : State St) T := fun T' _ =>
  ⟨fun v _ => by simp [bindingOf_empty], fun i v _ => ⟨by simp [padOf, State.empty], by simp [padPoint, State.empty]⟩⟩

/-- **The first state is good.** -/
theorem inv_start (a : Rho × Mat) (κ : ℕ) (b : Pair) : Inv a κ b (j1Start St) := by
  refine Or.inr ⟨settled_empty a κ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v₁ v₂ n bd₁ bd₂ _ _ h => by
      rw [show (j1Start St).1 = .empty from rfl, bindingOf_empty] at h; cases h⟩ <;>
    simp [j1Start, State.empty, VotesStand, Voted, Consistent, NoneOf]


theorem bindingOf_full {a : Rho × Mat} {s : State St} {T : PTab St} {v : ℕ} {n : Fin St.L} {bd : Core.Binding}
    (h : bindingOf a s T v = some (n, bd)) : ∃ M dig i c w1, fullOf s v = some (M, dig, i) ∧ s.v1 i v = some (M, dig, c) ∧
      i ∉ St.C ∧ entOf s i v = some (n, w1) ∧ St.D ≤ (notarizers s v dig).card ∧ bd.msg = St.body M := by
  rw [bindingOf_eq] at h
  rcases hf : fullOf s v with _ | ⟨M, dig, i⟩
  · rw [hf] at h; cases h
  · rw [hf] at h
    obtain ⟨hi, ⟨c, hc⟩, hD⟩ := fullOf_spec hf
    simp only [bindingVia] at h
    rcases he : entOf s i v with _ | ⟨n', w1⟩
    · rw [he] at h; cases h
    · rw [he] at h
      rcases hk : s.keys (v / St.L) with _ | k
      · rw [hk] at h; simp at h
      · rw [hk] at h
        rcases hφ : keyOf s T v dig with _ | φ
        · rw [hφ] at h; simp at h
        · rw [hφ] at h
          obtain ⟨salt, -, hs⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨M, dig, i, c, w1, rfl, hc, hi, he, hD, rfl⟩

theorem entAt_slot_inj {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (hr : Rising ent) {v₁ v₂ : ℕ}
    {x₁ x₂ : Fin St.L × Vec 6 (ZMod 16)} (h₁ : entAt ent v₁ = some x₁) (h₂ : entAt ent v₂ = some x₂) (hx : x₁.1 = x₂.1) :
    v₁ % St.L = v₂ % St.L := by
  simp only [entAt] at h₁ h₂
  split_ifs at h₁ with l₁; split_ifs at h₂ with l₂
  rcases lt_trichotomy (v₁ % St.L) (v₂ % St.L) with lt | eq | gt
  · exact absurd hx (ne_of_lt (hr ⟨_, l₁⟩ ⟨_, l₂⟩ lt x₁ x₂ h₁ h₂))
  · exact eq
  · exact absurd hx.symm (ne_of_lt (hr ⟨_, l₂⟩ ⟨_, l₁⟩ gt x₂ x₁ h₂ h₁))

/-- **Two views of the target bind two slots**, from consistent votes and rising tables alone. -/
theorem slots_of (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) {s : State St} (T : PTab St) (hc : Consistent s)
    (hr : ∀ i κ' tab ent, s.tabs i κ' = some (tab, ent) → Rising ent) :
    ∀ v₁ v₂ n bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T v₁ = some (n, bd₁) →
      bindingOf a s T v₂ = some (n, bd₂) → v₁ = v₂ := by
  intro v₁ v₂ n bd₁ bd₂ h₁ h₂ e₁ e₂
  obtain ⟨M₁, d₁, i₁, c₁, w₁, -, hv₁, hi₁, he₁, hD₁, -⟩ := bindingOf_full e₁
  obtain ⟨M₂, d₂, i₂, c₂, w₂, -, hv₂, hi₂, he₂, hD₂, -⟩ := bindingOf_full e₂
  by_contra hne
  -- the two sets of voters meet in an honest party
  have hsub : ∀ v d, notarizers s v d ⊆ univ.filter fun i : Fin St.N => i ∉ St.C := fun v d i hi => by
    rw [mem_notarizers] at hi; simp [hi.1]
  have hmeet : (notarizers s v₁ d₁ ∩ notarizers s v₂ d₂).Nonempty := by
    rw [← card_pos]
    have hu := card_union_add_card_inter (notarizers s v₁ d₁) (notarizers s v₂ d₂)
    have hle := card_le_card (union_subset (hsub v₁ d₁) (hsub v₂ d₂))
    rw [honest_card hV] at hle
    have h3 := hV.1
    simp only [Setting.D] at hD₁ hD₂
    omega
  obtain ⟨p, hp⟩ := hmeet
  rw [mem_inter, mem_notarizers, mem_notarizers] at hp
  obtain ⟨⟨hpc, M₁', c₁', hp₁⟩, ⟨-, M₂', c₂', hp₂⟩⟩ := hp
  have t₁ := (hc v₁ p i₁ M₁' M₁ d₁ c₁' c₁ hpc hi₁ hp₁ hv₁).2
  have t₂ := (hc v₂ p i₂ M₂' M₂ d₂ c₂' c₂ hpc hi₂ hp₂ hv₂).2
  rw [h₁] at t₁; rw [h₂] at t₂
  simp only [entOf, h₁, h₂] at he₁ he₂
  rw [← t₁] at he₁; rw [← t₂] at he₂
  rcases htab : s.tabs p κ with _ | ⟨tab, ent⟩
  · rw [htab] at he₁; cases he₁
  · rw [htab] at he₁ he₂
    simp only [Option.bind_some] at he₁ he₂
    have hm := entAt_slot_inj (hr p κ tab ent htab) he₁ he₂ rfl
    exact hne (by rw [← Nat.div_add_mod v₁ St.L, ← Nat.div_add_mod v₂ St.L, h₁, h₂, hm])


/-- Settled passes to a state with the same bindings and pads of the target's views. -/
theorem settled_congr {a : Rho × Mat} {κ : ℕ} {s s' : State St} {T : PTab St}
    (hb : ∀ T'' w, w / St.L = κ → bindingOf a s' T'' w = bindingOf a s T'' w)
    (hp : ∀ T'' i w, w / St.L = κ → padOf s' T'' i w = padOf s T'' i w ∧ padPoint s' T'' i w = padPoint s T'' i w)
    (h : Settled a κ s T) : Settled a κ s' T := fun T' e => by
  obtain ⟨h1, h2⟩ := h T' e
  exact ⟨fun w hw => by rw [hb, hb, h1 w hw]; all_goals exact hw,
    fun i w hw => ⟨by rw [(hp _ i w hw).1, (hp _ i w hw).1, (h2 i w hw).1], by rw [(hp _ i w hw).2, (hp _ i w hw).2, (h2 i w hw).2]⟩⟩

/-- A good state passes to a state with the same records of the target's votes and bindings. -/
theorem good_congr (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s s' : State St} {T : PTab St}
    (hG : Good a κ b s T)
    (hb : ∀ T'' w, w / St.L = κ → bindingOf a s' T'' w = bindingOf a s T'' w)
    (hp : ∀ T'' i w, w / St.L = κ → padOf s' T'' i w = padOf s T'' i w ∧ padPoint s' T'' i w = padPoint s T'' i w)
    (hstand : VotesStand s') (hcons : Consistent s') (hshare : ∀ k, s'.keys κ = some k → k.s = b)
    (hnoKey : s'.keys κ = none → NoneOf κ s')
    (hnoTable : (∀ n, s'.nonces κ n = none) → ∀ i v, v / St.L = κ → s'.v1 i v = none ∧ s'.v3 i v = none)
    (hrise : ∀ i κ' tab ent, s'.tabs i κ' = some (tab, ent) → Rising ent)
    (hshown : ∀ i tab ent, s'.tabs i κ = some (tab, ent) → (s'.keys κ).isSome ∧ ∀ n < St.L, (s'.nonces κ n).isSome)
    (htog : ∀ n, (s'.nonces κ n).isSome → ∀ m < St.L, (s'.nonces κ m).isSome)
    (hmults : ∀ j v M dig c, j ∉ St.C → s'.v1 j v = some (M, dig, c) → T (.g (.mult dig)) ≠ none)
    (h3 : ∀ j v, v / St.L = κ → s'.v3 j v = s.v3 j v)
    (hviews : ∀ i v M d c, s'.v1 i v = some (M, d, c) → St.view M = v)
    (hfull : ∀ w, w / St.L = κ → fullOf s' w = fullOf s w)
    (htabV : ∀ j w, w / St.L = κ → Voted s j w → s'.tabs j (w / St.L) = s.tabs j (w / St.L)) : Good a κ b s' T := by
  refine ⟨settled_congr hb hp hG.settled, hstand, hcons, hshare, hnoKey, hnoTable, hrise, hshown, htog, hmults,
    fun j v M hv hj h => ?_, fun j v M hv hj h => ?_, hviews, fun j w M M' d q hw hj h hf => ?_,
    fun j j' w w' M' M'' z hw hw' hj hj' h ho h' hz hz' => ?_, slots_of hV a κ T hcons hrise⟩
  · rw [(hp T j v hv).1]; rw [h3 j v hv] at h; exact hG.pads j v M hv hj h
  · rw [hb T v hv]; rw [h3 j v hv] at h; exact hG.bound j v M hv hj h
  · rw [h3 j w hw] at h; rw [hfull w hw] at hf
    obtain ⟨-, ⟨c, hqv⟩, -⟩ := fullOf_spec hf
    rw [htabV j w hw (Or.inr (by simp [h])), htabV q w hw (Or.inl (by simp [hqv]))]
    exact hG.v3tab j w M M' d q hw hj h hf
  · rw [h3 j w hw] at h; rw [h3 j' w' hw'] at h'
    rw [(hp T j w hw).2] at hz; rw [(hp T j' w' hw').2] at hz'
    have ho' : ¬ Opened s w M' := fun hh => ho ((opened_congr (fun i => h3 i w hw) M').2 hh)
    exact hG.padOne j j' w w' M' M'' z hw hw' hj hj' h ho' h' hz hz'


theorem step1Pre_leaves {a : Rho × Mat} {κ : ℕ} {b : Pair} {x : Move St} {s : State St} {P : State St → Prop}
    (h : Leaves (fun r => P r.2) (stepPre St a κ b x s)) : Leaves (fun r => P r.2) (step1Pre St a κ b x s) :=
  leaves_bind (leaves_mono h fun _ hr => leaves_bind_all _ fun _ => leaves_pure hr)

theorem good_same {a : Rho × Mat} {κ : ℕ} {b : Pair} {s s' : State St} {T T' : PTab St} (hG : Good a κ b s T)
    (hs : s' = s) (hE : Extends T T') : Good a κ b s' T' := hs ▸ hG.mono hE

/-- The state with key `κ'` fixed. -/
theorem good_withKey (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) (κ' : ℕ) (k : Key St) (hnone : s.keys κ' = none) (hk : κ' = κ → k.s = b) :
    Good a κ b (withKey κ' k s) T := by
  have hv1 : ∀ w, w / St.L = κ → κ' = κ → ∀ i, s.v1 i w = none := fun w hw e i => by
    subst e; exact ((hG.noKey hnone).2.2 i w hw).1
  have hb : ∀ T'' w, w / St.L = κ → bindingOf a (withKey κ' k s) T'' w = bindingOf a s T'' w := fun T'' w hw => by
    by_cases e : κ' = κ
    · rw [bindingOf_novote a (withKey κ' k s) T'' w (hv1 w hw e), bindingOf_novote a s T'' w (hv1 w hw e)]
    · have hkw : (withKey κ' k s).keys (w / St.L) = s.keys (w / St.L) := by
        simp [withKey, hw, update_of_ne (Ne.symm e)]
      rw [bindingOf_eq, bindingOf_eq]
      rw [show fullOf (withKey κ' k s) w = fullOf s w from rfl]
      rcases fullOf s w with _ | ⟨M, dig, i⟩
      · rfl
      · simp only [bindingVia, hkw]; rfl
  refine good_congr hV hG hb (fun _ _ _ _ => ⟨rfl, rfl⟩) hG.stand hG.consistent (fun k' hk' => ?_) (fun h => ?_)
    hG.noTable hG.rising (fun i tab ent ht => ?_) hG.together hG.mults (fun _ _ _ => rfl) hG.views
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · by_cases e : κ' = κ
    · subst e; simp [withKey] at hk'; rw [← hk']; exact hk rfl
    · simp [withKey, update_of_ne (Ne.symm e)] at hk'; exact hG.share k' hk'
  · have e : κ' ≠ κ := fun e => by subst e; simp [withKey] at h
    have h0 : s.keys κ = none := by simpa [withKey, update_of_ne (Ne.symm e)] using h
    exact hG.noKey h0
  · obtain ⟨h1, h2⟩ := hG.tabsShown i tab ent ht
    refine ⟨?_, h2⟩
    by_cases e : κ' = κ
    · subst e; simp [withKey]
    · simpa [withKey, update_of_ne (Ne.symm e)] using h1


theorem good_withNonces (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) (κ' : ℕ) (ys : Fin St.L → Pair) (g : Fin St.L → ZMod 512) (co : Fin St.L → St.C → Share St)
    (hk : (s.keys κ').isSome) : Good a κ b (withNonces κ' (noncesOf ys g co) s) T := by
  have hL : 0 < St.L := hV.2.2.2.2.2.2.2.2
  have hsome : ∀ n < St.L, (noncesOf ys g co n).isSome := fun n hn => by simp [noncesOf, hn]
  refine good_congr hV hG (fun _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩) hG.stand hG.consistent hG.share (fun h => ?_)
    (fun h => ?_) hG.rising (fun i tab ent ht => ?_) (fun n hn m hm => ?_) hG.mults (fun _ _ _ => rfl) hG.views
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · have e : κ' ≠ κ := fun e => by subst e; simp [withNonces] at h; rw [h] at hk; cases hk
    obtain ⟨h1, h2, h3⟩ := hG.noKey h
    exact ⟨fun n => by simp [withNonces, update_of_ne (Ne.symm e), h1 n], h2, h3⟩
  · by_cases e : κ' = κ
    · subst e; have := h 0; simp [withNonces] at this; exact absurd this (Option.isSome_iff_ne_none.1 (hsome 0 hL))
    · exact hG.noTable (fun n => by simpa [withNonces, update_of_ne (Ne.symm e)] using h n)
  · obtain ⟨h1, h2⟩ := hG.tabsShown i tab ent ht
    refine ⟨h1, fun n hn => ?_⟩
    by_cases e : κ' = κ
    · subst e; simp [withNonces]; exact hsome n hn
    · simpa [withNonces, update_of_ne (Ne.symm e)] using h2 n hn
  · by_cases e : κ' = κ
    · subst e; simp [withNonces]; exact hsome m hm
    · simp only [withNonces, update_of_ne (Ne.symm e)] at hn ⊢; exact hG.together n hn m hm

/-- The state with party `i`'s table of key `κ'`. -/
def withTab (i : Fin St.N) (κ' : ℕ) (t : Dig × (Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))) (s : State St) :
    State St := { s with tabs := update s.tabs i (update (s.tabs i) κ' (some t)) }

theorem withTab_tabs (i : Fin St.N) (κ' : ℕ) (t : Dig × (Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))))
    (s : State St) (j : Fin St.N) (κ'' : ℕ) :
    (withTab i κ' t s).tabs j κ'' = if j = i ∧ κ'' = κ' then some t else s.tabs j κ'' := by
  simp only [withTab]
  by_cases hj : j = i
  · subst hj; by_cases hk : κ'' = κ' <;> simp [hk]
  · simp [hj]

theorem good_withTab (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) (i : Fin St.N) (κ' : ℕ) (tab : Dig) (ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))
    (hn0 : (s.nonces κ' 0).isSome) (hnone : s.tabs i κ' = none) (hr : Rising ent) :
    Good a κ b (withTab i κ' (tab, ent) s) T := by
  set s' := withTab i κ' (tab, ent) s with hs'
  have ht : ∀ j κ'', s'.tabs j κ'' = if j = i ∧ κ'' = κ' then some (tab, ent) else s.tabs j κ'' := fun j κ'' =>
    withTab_tabs i κ' (tab, ent) s j κ''
  -- a party that voted in a view of κ' had a table of κ' before
  have hvoted : ∀ w, w / St.L = κ' → ¬ Voted s i w := fun w hw hvt => (hG.stand i w hvt).1 (hw ▸ hnone)
  have htabs : ∀ j w, Voted s j w → s'.tabs j (w / St.L) = s.tabs j (w / St.L) := fun j w hvt => by
    rw [ht, if_neg]; rintro ⟨rfl, e⟩; exact hvoted w e hvt
  have hent : ∀ j w, Voted s j w → entOf s' j w = entOf s j w := fun j w hvt => by simp only [entOf, htabs j w hvt]
  have hb : ∀ T'' w, w / St.L = κ → bindingOf a s' T'' w = bindingOf a s T'' w := fun T'' w hw => by
    rw [bindingOf_eq, bindingOf_eq, show fullOf s' w = fullOf s w from rfl]
    rcases hf : fullOf s w with _ | ⟨M, dig, j⟩
    · rfl
    · obtain ⟨-, ⟨c, hc⟩, -⟩ := fullOf_spec hf
      simp only [bindingVia, hent j w (Or.inl (by simp [hc]))]; rfl
  have hp : ∀ T'' j w, w / St.L = κ → padOf s' T'' j w = padOf s T'' j w ∧ padPoint s' T'' j w = padPoint s T'' j w :=
    fun T'' j w hw => by
      have h3' : s'.v3 = s.v3 := rfl
      have hl' : s'.locks = s.locks := rfl
      rcases h3 : s.v3 j w with _ | M
      · exact ⟨by simp [padOf, h3', h3], by simp [padPoint, h3', h3]⟩
      · have hd : digOf s' T'' j w M = digOf s T'' j w M := by
          simp only [digOf, htabs j w (Or.inr (by simp [h3]))]
        refine ⟨?_, ?_⟩
        · simp only [padOf, h3', hl', h3]; cases s.locks w <;> simp [hd]
        · simp only [padPoint, h3', hl', h3]; cases s.locks w <;> simp [hd]
  have hv1 : s'.v1 = s.v1 := rfl
  refine good_congr hV hG hb hp (fun j w hvt => ?_) (fun w j j' M M' d c c' hj hj' h1 h2 => ?_) hG.share (fun h => ?_)
    hG.noTable (fun j κ'' tab' ent' htj => ?_) (fun j tab' ent' htj => ?_) hG.together hG.mults (fun _ _ _ => rfl) hG.views
    (fun _ _ => rfl) (fun j w _ hvt => htabs j w hvt)
  · rw [htabs j w hvt]; exact hG.stand j w hvt
  · rw [hv1] at h1 h2
    rw [htabs j w (Or.inl (by simp [h1])), htabs j' w (Or.inl (by simp [h2]))]
    exact hG.consistent w j j' M M' d c c' hj hj' h1 h2
  · obtain ⟨h1, h2, h3⟩ := hG.noKey h
    refine ⟨h1, fun j => ?_, h3⟩
    rw [ht, if_neg]
    · exact h2 j
    · rintro ⟨-, rfl⟩; rw [h1 0] at hn0; cases hn0
  · rw [ht] at htj; split_ifs at htj with e
    · cases htj; exact hr
    · exact hG.rising j κ'' tab' ent' htj
  · rw [ht] at htj; split_ifs at htj with e
    · obtain ⟨-, rfl⟩ := e
      have hk : (s.keys κ).isSome := by
        by_contra hk; rw [Option.not_isSome_iff_eq_none] at hk; rw [(hG.noKey hk).1 0] at hn0; cases hn0
      exact ⟨hk, fun n hn => hG.together 0 hn0 n hn⟩
    · exact hG.tabsShown j tab' ent' htj


/-- The state with the polynomials of view `v` dealt. -/
def withLock (v : ℕ) (P : Fin 4 → St.F → St.F → St.F) (s : State St) : State St :=
  { s with locks := update s.locks v (some P) }

theorem good_withLock (hV : St.Valid) {a : Rho × Mat} {κ : ℕ} {b : Pair} {s : State St} {T : PTab St}
    (hG : Good a κ b s T) (v : ℕ) (P : Fin 4 → St.F → St.F → St.F) (hnone : s.locks v = none) :
    Good a κ b (withLock v P s) T := by
  set s' := withLock v P s with hs'
  have hlk : ∀ w, (∃ j, Voted s j w) → s'.locks w = s.locks w := fun w ⟨j, hvt⟩ => by
    by_cases e : w = v
    · subst e; exact absurd hnone (hG.stand j w hvt).2
    · simp [hs', withLock, update_of_ne e]
  have hb : ∀ T'' w, w / St.L = κ → bindingOf a s' T'' w = bindingOf a s T'' w := fun T'' w hw => by
    rw [bindingOf_eq, bindingOf_eq, show fullOf s' w = fullOf s w from rfl]
    rcases hf : fullOf s w with _ | ⟨M, dig, j⟩
    · rfl
    · obtain ⟨-, ⟨c, hc⟩, -⟩ := fullOf_spec hf
      have hk : keyOf s' T'' w dig = keyOf s T'' w dig := by
        simp only [keyOf, hlk w ⟨j, Or.inl (by simp [hc])⟩]
      simp only [bindingVia, hk]; rfl
  have hp : ∀ T'' j w, w / St.L = κ → padOf s' T'' j w = padOf s T'' j w ∧ padPoint s' T'' j w = padPoint s T'' j w :=
    fun T'' j w hw => by
      rcases h3 : s.v3 j w with _ | M
      · exact ⟨by simp [padOf, show s'.v3 = s.v3 from rfl, h3], by simp [padPoint, show s'.v3 = s.v3 from rfl, h3]⟩
      · have hl := hlk w ⟨j, Or.inr (by simp [h3])⟩
        exact ⟨by simp only [padOf, show s'.v3 = s.v3 from rfl, h3, hl]; rfl,
          by simp only [padPoint, show s'.v3 = s.v3 from rfl, h3, hl]; rfl⟩
  refine good_congr hV hG hb hp (fun j w hvt => ?_) hG.consistent hG.share hG.noKey hG.noTable hG.rising hG.tabsShown
    hG.together hG.mults (fun _ _ _ => rfl) hG.views (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  refine ⟨(hG.stand j w hvt).1, ?_⟩
  by_cases e : w = v
  · subst e; simp [hs', withLock]
  · simpa [hs', withLock, update_of_ne e] using (hG.stand j w hvt).2

end Freshet.Views
