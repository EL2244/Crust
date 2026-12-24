import GyreHelped.Engine.Proof.Carry.Key.Sealed
/-! # The honest helpers' views of a key generation that counts

A run counts once an honest helper has sent `ρ`'s sealed list. That helper passed batch 1's last echo and the echo after the coin of
the test of form, so every honest helper's view begins alike up to that coin; and the helpers that accepted both sealed lists
accepted the same lists (`cellShape`). Batch 2 then runs on the rest of their views (`twoView`), in which echoes bind, coins agree
and each coin follows an echo after the batch's second take. Each prefix of an honest view on which key generation has not stopped
falls in one phase (`KeyPhase`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

theorem takesIn_append {κ : ℕ} (V W : List (Input κ)) : takesIn (V ++ W) = takesIn V + takesIn W := by simp [takesIn]
theorem sealedIn_append {κ : ℕ} (V W : List (Input κ)) : sealedIn (V ++ W) = sealedIn V + sealedIn W := by simp [sealedIn]

section Shape
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {π : State p L} {r : Run p}
/-- An echo that an honest helper passed after `W` binds every honest helper's view. -/
theorem keyEcho_binds (hr : Reached H expandA sl ω π) {a : Fin p.M} {x : Proc p 1} (hx : π.keyProc (.inl a) r = some x)
    {W : List (Input 1)} (hW : W ++ [.echoed] <+: x.view) {b : Fin p.M} (hb : b ∉ p.Ch) :
    ∃ y, π.keyProc (.inl b) r = some y ∧ W <+: y.view := by
  obtain ⟨y, hy, hWy, -⟩ := (hr.basic.said _ _ (hr.basic.keyEchoed r a x W hx hW b hb)).2
  exact ⟨y, hy, hWy⟩

/-- **The common part of the honest helpers' views** of a run that counts. -/
theorem cellShape (hp : p.Ok) (hr : Reached H expandA sl ω π) (hb : r ∈ π.born) :
    ∃ U₁ pc δ pf pr pt, CellShape π r U₁ pc δ pf pr pt := by
  obtain ⟨a, V, v, hs⟩ := hr.basic.born r hb
  obtain ⟨-, x, hx, hV, w, k, e, -⟩ := hr.basic.said _ _ hs
  obtain ⟨k₀, e₀⟩ := keyAt_sealed_skel (keyProc_mem hx).2.1 e
  obtain ⟨-, U₁, o, pc, δ, pf₀, ho, hform⟩ := keySkel_sealed expandA sl e₀
  have hW : (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ])) ++ [.echoed] <+: x.view := by
    refine List.IsPrefix.trans ?_ hV
    rcases hform with ⟨rfl, -⟩ | ⟨pr, rfl, -⟩
    · exact ⟨[.listed pf₀], by simp⟩
    · exact ⟨[.listed pf₀, .sealed pr], by simp⟩
  have views : ∀ b, b ∉ p.Ch → ∃ y R, π.keyProc (.inl b) r = some y ∧
      y.view = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: R) := fun b hb => by
    obtain ⟨y, hy, R, hR⟩ := keyEcho_binds hr hx hW hb
    exact ⟨y, R, hy, by rw [← hR]; simp⟩
  by_cases h2 : ∃ b y pf pr pt R, b ∉ p.Ch ∧ π.keyProc (.inl b) r = some y ∧
      y.view = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: .echoed :: .listed pf :: .sealed pr :: .sealed pt :: R)
  swap
  · exact ⟨U₁, pc, δ, [], [], [], ⟨o, ho⟩, views, fun b y pf pr pt R hb hy e => absurd ⟨b, y, pf, pr, pt, R, hb, hy, e⟩ h2⟩
  obtain ⟨b, y, pf, pr, pt, R, hb, hy, e⟩ := h2
  refine ⟨U₁, pc, δ, pf, pr, pt, ⟨o, ho⟩, views, fun b' y' pf' pr' pt' R' hb' hy' e' => ?_⟩
  have hV₁ : (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf, .sealed pr])) ++ [.sealed pt] <+:
      y.view := ⟨R, by rw [e]; simp⟩
  obtain ⟨w', h1, -⟩ := sealed_true hp hr hb hy hV₁
  obtain ⟨z, -, hz, ⟨R₁, hR₁⟩, -⟩ := h1 b' hb'
  obtain rfl := Option.some.inj (hz.symm.trans hy')
  rw [e'] at hR₁
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and, List.append_cancel_left_eq,
    Input.listed.injEq, Input.sealed.injEq] at hR₁
  obtain ⟨rfl, rfl, -⟩ := hR₁
  exact ⟨rfl, rfl, sealed_unique hp hr hb' hb hy' hy ⟨R', by rw [e']; simp⟩ hV₁⟩
end Shape

/-! ## The views of batch 2 -/

/-- The view up to `t`'s sealed list, after which batch 2 begins. -/
def twoPre (U₁ : List (Input 1)) (pc : List Fq[X]) (δ : Ext Fq) (pf pr pt : List Fq[X]) : List (Input 1) :=
  .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf, .sealed pr, .sealed pt])
/-- Helper `b`'s view of batch 2: the rest of its view after `twoPre`, if its view extends it, and else nothing. -/
def twoView (π : State p L) (r : Run p) (U₁ : List (Input 1)) (pc : List Fq[X]) (δ : Ext Fq) (pf pr pt : List Fq[X])
    (b : Fin p.M) : List (Input 1) :=
  match π.keyProc (.inl b) r with
  | some y => if twoPre U₁ pc δ pf pr pt <+: y.view then y.view.drop (twoPre U₁ pc δ pf pr pt).length else []
  | none => []

section Two
variable {π : State p L} {r : Run p} {U₁ : List (Input 1)} {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]}
theorem prefix_twoView {b : Fin p.M} {y : Proc p 1} (hy : π.keyProc (.inl b) r = some y) {W : List (Input 1)}
    (h : twoPre U₁ pc δ pf pr pt ++ W <+: y.view) : W <+: twoView π r U₁ pc δ pf pr pt b := by
  obtain ⟨R, hR⟩ := h
  unfold twoView
  rw [hy]
  dsimp only
  rw [if_pos ⟨W ++ R, by rw [← hR, List.append_assoc]⟩, ← hR, List.append_assoc, List.drop_left]
  exact List.prefix_append _ _
theorem of_prefix_twoView {b : Fin p.M} {W : List (Input 1)} (h : W <+: twoView π r U₁ pc δ pf pr pt b) (hW : W ≠ []) :
    ∃ y, π.keyProc (.inl b) r = some y ∧ twoPre U₁ pc δ pf pr pt ++ W <+: y.view := by
  unfold twoView at h
  split at h
  · rename_i y hy
    split_ifs at h with hv
    · obtain ⟨R, hR⟩ := hv
      rw [← hR, List.drop_left] at h
      exact ⟨y, hy, by rw [← hR]; exact (List.prefix_append_right_inj _).2 h⟩
    · exact absurd (List.prefix_nil.1 h) hW
  · exact absurd (List.prefix_nil.1 h) hW

variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
/-- In the views of batch 2, an echo binds the views before it. -/
theorem twoView_echoBound (hr : Reached H expandA sl ω π) : Hide.EchoBound p.Ch (twoView π r U₁ pc δ pf pr pt) := by
  intro j _ j' hj' W hW
  obtain ⟨y, hy, h⟩ := of_prefix_twoView hW (by simp)
  obtain ⟨y', hy', h'⟩ := keyEcho_binds hr hy (by rwa [← List.append_assoc] at h) hj'
  exact prefix_twoView hy' h'
/-- In the views of batch 2, coins agree at one prefix. -/
theorem twoView_coinBound (hc : KeyCoinsAgree π) : Hide.CoinBound p.Ch (twoView π r U₁ pc δ pf pr pt) := by
  intro j hj j' hj' W c c' hW hW'
  obtain ⟨y, hy, h⟩ := of_prefix_twoView hW (by simp)
  obtain ⟨y', hy', h'⟩ := of_prefix_twoView hW' (by simp)
  exact hc r j j' y y' (twoPre U₁ pc δ pf pr pt ++ W) c c' hj hj' hy hy' (by rwa [List.append_assoc])
    (by rwa [List.append_assoc])
/-- Batch 1 makes two takes before it passes. -/
theorem takesIn_batch1 {U : List (Input 1)} {o : Option (Key.Out1 PUnit)} (h : (batch1Skel p).run U = .pass o) :
    takesIn U = 2 := by
  have sh : Shape 2 (fun _ => 2) (fun _ m => m.takes = 2) (batch1Skel p) ⟨0, 0, false, 0⟩ :=
    shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 0 false 0 (by omega) le_rfl fun _ => rfl
  have hr := sh.run U
  rw [h] at hr
  exact (markOf_spec U).1.symm.trans hr
/-- The view up to `t`'s sealed list holds three takes. -/
theorem CellShape.takesIn_twoPre (hs : CellShape π r U₁ pc δ pf pr pt) : takesIn (twoPre U₁ pc δ pf pr pt) = 3 := by
  obtain ⟨o, ho⟩ := hs.pass
  have := takesIn_batch1 ho
  rw [takesIn_append] at this
  have e : twoPre U₁ pc δ pf pr pt = [.dealt, .taken] ++ (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf, .sealed pr,
      .sealed pt]) := rfl
  rw [e, takesIn_append, takesIn_append]
  simp only [takesIn, List.filter_cons, List.filter_nil] at this ⊢
  simp at this ⊢
  omega
/-- In the views of batch 2, each coin follows an echo after the batch's second take. -/
theorem twoView_coinAfter (hr : Reached H expandA sl ω π) (hs : CellShape π r U₁ pc δ pf pr pt) :
    ∀ j ∉ p.Ch, ∀ W c, W ++ [.coin c] <+: twoView π r U₁ pc δ pf pr pt j → ∃ W₀, W₀ ++ [.echoed] <+: W ∧ 2 ≤ takesIn W₀ := by
  intro j _ W c hW
  obtain ⟨y, hy, h⟩ := of_prefix_twoView hW (by simp)
  obtain ⟨t, k, e⟩ := (hr.core.keyView hy).coined (twoPre U₁ pc δ pf pr pt ++ W) c (by rwa [List.append_assoc])
  have sh := shape_key expandA sl ω y (twoPre U₁ pc δ pf pr pt ++ W)
  rw [e] at sh
  obtain ⟨hn, U, hU, hU'⟩ := sh.atCoin
  have h2 : 2 ≤ sealedIn (twoPre U₁ pc δ pf pr pt ++ W) := by
    have e₂ : twoPre U₁ pc δ pf pr pt = (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf])) ++
        [.sealed pr, .sealed pt] := by simp [twoPre]
    have : sealedIn ([.sealed pr, .sealed pt] : List (Input 1)) = 2 := rfl
    rw [sealedIn_append, e₂, sealedIn_append, this]
    omega
  rw [keyNeed, if_pos h2] at hn
  have h3 := hs.takesIn_twoPre
  rcases List.prefix_or_prefix_of_prefix hU (List.prefix_append (twoPre U₁ pc δ pf pr pt) W) with h₁ | h₁
  · have := takesIn_mono ((List.prefix_append U _).trans h₁)
    omega
  · rcases List.prefix_concat_iff.1 h₁ with h₂ | ⟨W₀, rfl⟩
    · have := takesIn_snoc U (.echoed : Input 1)
      rw [← h₂] at this
      simp at this
      omega
    · rw [List.append_assoc, List.prefix_append_right_inj] at hU
      rw [takesIn_append] at hU'
      exact ⟨W₀, hU, by omega⟩
end Two

/-! ## The phases of a view -/

/-- The phases of a prefix of an honest helper's view of key generation, with its view `two` of batch 2. -/
inductive KeyPhase (U₁ : List (Input 1)) (pc : List Fq[X]) (δ : Ext Fq) (pf pr pt : List Fq[X]) (two : List (Input 1)) :
    List (Input 1) → Prop
  /-- Before the dealing of the forms, and before their take. -/
  | start : KeyPhase U₁ pc δ pf pr pt two []
  | dealt : KeyPhase U₁ pc δ pf pr pt two [.dealt]
  /-- In batch 1, up to its last echo. -/
  | one (U : List (Input 1)) (h : U <+: U₁) : KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: U)
  /-- At the coin's list, at the coin, at the echo on the coin, and at the list of the test of form. -/
  | coins : KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: (U₁ ++ [.echoed]))
  | toss : KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc]))
  | coinEcho : KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ]))
  | form : KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed]))
  /-- At `ρ`'s sealed list, and at `t`'s. -/
  | rho (pf' : List Fq[X]) :
      KeyPhase U₁ pc δ pf pr pt two (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf']))
  | tee (pf' pr' : List Fq[X]) : KeyPhase U₁ pc δ pf pr pt two
      (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf', .sealed pr']))
  /-- In batch 2 and after it. -/
  | two (U : List (Input 1)) (h : U <+: two) : KeyPhase U₁ pc δ pf pr pt two (twoPre U₁ pc δ pf pr pt ++ U)

/-- **Each prefix of an honest helper's view falls in one phase**, or key generation has stopped there. -/
theorem CellShape.phase {π : State p L} {r : Run p} {U₁ : List (Input 1)} {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]}
    (hs : CellShape π r U₁ pc δ pf pr pt) (expandA : Rho → Mat) (sl : Key.Slots L) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : π.keyProc (.inl b) r = some y) {W : List (Input 1)} (hW : W <+: y.view) :
    KeyPhase U₁ pc δ pf pr pt (twoView π r U₁ pc δ pf pr pt b) W ∨ (keySkel expandA sl p).run W = .stop := by
  by_cases hstop : (keySkel expandA sl p).run W = .stop
  · exact Or.inr hstop
  refine Or.inl ?_
  rcases keySkel_head expandA sl hstop with rfl | rfl | ⟨U, rfl⟩
  · exact .start
  · exact .dealt
  obtain ⟨y', R₀, hy', ev⟩ := hs.views b hb
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  have hU : U <+: (U₁ ++ [.echoed]) ++ .listed pc :: .coin δ :: R₀ := by
    rw [ev] at hW
    simpa using hW
  rcases List.prefix_or_prefix_of_prefix hU (List.prefix_append _ _) with h₁ | ⟨R, rfl⟩
  · rcases List.prefix_concat_iff.1 h₁ with rfl | h₂
    · exact .coins
    · exact .one U h₂
  obtain ⟨o, ho⟩ := hs.pass
  rw [keySkel_run_rest expandA sl ho R] at hstop
  rw [List.prefix_append_right_inj] at hU
  have cons₁ : ∀ {pc' R'}, .listed pc' :: R' <+: .listed pc :: .coin δ :: R₀ → pc' = pc ∧ R' <+: .coin δ :: R₀ := fun h => by
    simpa using h
  have cons₂ : ∀ {pc' δ' R'}, .listed pc' :: .coin δ' :: R' <+: .listed pc :: .coin δ :: R₀ → pc' = pc ∧ δ' = δ ∧ R' <+: R₀ :=
    fun h => by simpa using h
  rcases rest_cases hstop with ⟨rfl | ⟨pc', rfl⟩ | ⟨pc', δ', rfl⟩ | ⟨pc', δ', rfl⟩ | ⟨pc', δ', pf', pr', pt', U, rfl⟩, -⟩ |
    ⟨pc', δ', pf', rfl, -⟩ | ⟨pc', δ', pf', pr', rfl, -⟩
  · rw [List.append_nil]; exact .coins
  · obtain ⟨rfl, -⟩ := cons₁ hU
    simpa using KeyPhase.toss
  · obtain ⟨rfl, rfl, -⟩ := cons₂ hU
    simpa using KeyPhase.coinEcho
  · obtain ⟨rfl, rfl, -⟩ := cons₂ hU
    simpa using KeyPhase.form
  · obtain ⟨rfl, rfl, R₁, hR₁⟩ := cons₂ hU
    obtain ⟨rfl, rfl, rfl⟩ := hs.two b y' pf' pr' pt' (U ++ R₁) hb hy (by rw [ev, ← hR₁]; simp)
    have e : (.dealt :: .taken :: (U₁ ++ [.echoed] ++ .listed pc' :: .coin δ' :: .echoed :: .listed pf' :: .sealed pr' ::
        .sealed pt' :: U) : List (Input 1)) = twoPre U₁ pc' δ' pf' pr' pt' ++ U := by simp [twoPre]
    rw [e] at hW ⊢
    exact .two U (prefix_twoView hy hW)
  · obtain ⟨rfl, rfl, -⟩ := cons₂ hU
    simpa using KeyPhase.rho pf'
  · obtain ⟨rfl, rfl, -⟩ := cons₂ hU
    simpa using KeyPhase.tee pf' pr'
end GyreHelped.Engine
