import GyreHelped.Engine.Proof.Luck.FactsBatch
import GyreHelped.Engine.Proof.Luck.FactsRun
import GyreHelped.Engine.Proof.Luck.MassBatch
/-! # Armed inputs along a run

Signing batches and key generations meet `Good` in every reached state and `Keeps` as the state extends. So armed inputs stay
armed with the same bad values (`armedStays`), an input that an honest helper reads before it is armed is never armed
(`doomed`), and luck is a value of the table at an armed input among its bad values (`luckyArmed`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common Polynomial
namespace Facts

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-- A list that a helper accepts goes through its values at their degrees. -/
theorem through_opens (hp : p.Ok) {b : Fin p.M} {v : List (Fq × ℕ)} {Ls : Fin p.M → List Fq} (h : Opens b v Ls) :
    Batch.Through b v (polysOf p.M v.length Ls) := by
  refine ⟨by simp [polysOf], fun i hi => ?_⟩
  have e : (polysOf p.M v.length Ls).getD i 0 = throughPts fun a => (Ls a).getD i 0 := by
    unfold polysOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e]
  constructor
  · by_cases hd : (v.getD i (0, 0)).2 < p.M
    · exact pts_natDegree_le hp.helperPt_injective hd (h.2.2 i hi)
    · exact (pts_natDegree_lt (Fin.pos b) _).le.trans (not_lt.1 hd)
  · rw [pts_eval hp.helperPt_injective, h.2.1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases v[i]? with _ | ⟨a, d⟩ <;> simp

theorem unit_list {α : Type} {c : Plan κ Fq α} {v : List (Fq × ℕ)} {k : List Fq[X] → Plan κ Fq α} (h : c = .list v k) :
    ∃ k', (c.map id fun _ => ()) = .list v k' := ⟨_, by rw [h, Plan.map, Key.pairsMap_id]⟩
theorem unit_sealed {α : Type} {c : Plan κ Fq α} {v : List (Fq × ℕ)} {k : List Fq[X] → Plan κ Fq α} (h : c = .sealed v k) :
    ∃ k', (c.map id fun _ => ()) = .sealed v k' := ⟨_, by rw [h, Plan.map, Key.pairsMap_id]⟩

variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s s' : State p L}

/-! ## Signing batches -/

section Sign
variable {rid : Rid p}
/-- The view of a helper's process in a signing batch. -/
def signView (s : State p L) (rid : Rid p) (b : Fin p.M) : List (Input p.κ) := ((s.member rid b).map (·.view)).getD []
theorem signView_eq {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y) : signView s rid b = y.view := by
  rw [signView, hy]; rfl
theorem signView_member {b : Fin p.M} {V : List (Input p.κ)} {e : Input p.κ} (h : V ++ [e] <+: signView s rid b) :
    ∃ y, s.member rid b = some y ∧ V ++ [e] <+: y.view := by
  cases hy : s.member rid b with
  | none => rw [signView, hy] at h; simp at h
  | some y => exact ⟨y, rfl, signView_eq hy ▸ h⟩
theorem signPlan_mem {b : Fin p.M} {f : List (Input p.κ) → Plan p.κ Fq Unit} (hf : f ∈ (signBatch E ω s rid).plan b) :
    ∃ y, s.member rid b = some y ∧ f = fun V => (y.signAt E ω V).map id fun _ => () :=
  let ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hf; ⟨y, hy, e.symm⟩
theorem mem_signPlan {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y) :
    (fun V => (y.signAt E ω V).map id fun _ => ()) ∈ (signBatch E ω s rid).plan b := Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩

theorem good_sign (hp : p.Ok) (hc : Core E sl ω s) (hB : Basic E sl ω s) {a : Fin p.M} {x : Proc p p.κ}
    (hx : s.member rid a = some x) : Good (signBatch E ω s rid) (signSkel rid.task (E x.pk.1)) (signView s rid) := by
  have skel : ∀ {b y}, s.member rid b = some y → ∀ V,
      ((y.signAt E ω V).map id fun _ => ()).map nil id = (signSkel rid.task (E x.pk.1)).run V := fun {b y} hy V => by
    obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
    rw [signAt_skel E ω h1 h2, h4, member_pk hB hx hy]
  refine ⟨fun b _ f hf V => ?_, fun W hW b hb => ?_, fun b _ V hV => ?_, fun b _ f hf V ps hV => ?_,
    fun b _ f hf V ps hV => ?_, fun V t k hk => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := signPlan_mem hf
    exact skel hy V
  · obtain ⟨y, hy, h1, k, hk⟩ := (hB.said _ _ (hW b hb)).2
    exact ⟨Option.isSome_iff_exists.2 ⟨_, mem_signPlan hy⟩, by rw [signView_eq hy]; exact h1, _, by rw [← skel hy W, hk]; rfl⟩
  · obtain ⟨y, hy, h⟩ := signView_member hV
    exact hB.echoed rid b y V hy h
  · obtain ⟨y, hy, rfl⟩ := signPlan_mem hf
    obtain ⟨v, k, Ls, h1, h2, rfl⟩ := (hc.memberView hy).listed V ps (signView_eq hy ▸ hV)
    obtain ⟨k', hk'⟩ := unit_list h1
    exact ⟨v, k', hk', through_opens hp h2⟩
  · obtain ⟨y, hy, rfl⟩ := signPlan_mem hf
    obtain ⟨v, k, Ls, h1, h2, rfl, -⟩ := (hc.memberView hy).sealed V ps (signView_eq hy ▸ hV)
    obtain ⟨k', hk'⟩ := unit_sealed h1
    exact ⟨v, k', hk', through_opens hp h2⟩
  · obtain ⟨k₁, h1, -⟩ := Plan.map_eq_coin ((skel hx V).trans hk)
    obtain ⟨k₂, h2, -⟩ := Plan.map_eq_coin h1
    have hn := near_sign E ω x V
    rw [h2] at hn
    exact nearOf_ne_zero hn.1

theorem keeps_sign (hc : Core E sl ω s) (e : Extends s s') :
    Keeps (signBatch E ω s rid) (signBatch E ω s' rid) (signView s rid) (signView s' rid) := by
  refine ⟨fun W hW b hb => e.said.subset (hW b hb), fun b _ => ?_, fun b _ f hf => ?_⟩
  · cases hy : s.member rid b with
    | none => rw [signView, hy]; exact List.nil_prefix
    | some y =>
      obtain ⟨y', hy', g, -⟩ := e.member hy
      rw [signView_eq hy, signView_eq hy']
      exact g.view
  · obtain ⟨y, hy, rfl⟩ := signPlan_mem hf
    obtain ⟨y', hy', g, hn⟩ := e.member hy
    exact ⟨_, mem_signPlan hy', fun V hV => signAt_map_stable g hn (hc.member hy).counted (signView_eq hy ▸ hV)⟩

theorem good_sign_later (hp : p.Ok) (hc' : Core E sl ω s') (hB' : Basic E sl ω s') (e : Extends s s') {a : Fin p.M}
    {x : Proc p p.κ} (hx : s.member rid a = some x) :
    Good (signBatch E ω s' rid) (signSkel rid.task (E x.pk.1)) (signView s' rid) := by
  obtain ⟨x', hx', g, -⟩ := e.member hx
  rw [← g.same.2.2.2]
  exact good_sign hp hc' hB' hx'

theorem armed_member {V : List (Input p.κ)} {t : Tag} (hB : Basic E sl ω s) (h₀ : (signBatch E ω s rid).Armed V t)
    {b : Fin p.M} (hb : b ∉ p.Ch) : ∃ y, s.member rid b = some y ∧ takesIn V ≤ takesIn y.view ∧ ∃ k, y.signAt E ω V = .coin t k := by
  obtain ⟨W, U, rfl, h⟩ := armed_iff.1 h₀
  obtain ⟨y, hy, h1, -⟩ := (hB.said _ _ (h.1 b hb)).2
  obtain ⟨k, hk⟩ := h.2.2.2.2 b hb _ (mem_signPlan hy)
  obtain ⟨k', hk', -⟩ := Plan.map_eq_coin hk
  exact ⟨y, hy, h.takes ▸ takesIn_mono h1, k', hk'⟩

/-- The bad coins at an armed view of a signing batch stay. -/
theorem signBad_stable (hc : Core E sl ω s) (hB : Basic E sl ω s) (hc' : Core E sl ω s') (e : Extends s s')
    {V : List (Input p.κ)} {t : Tag} (h : (signBatch E ω s rid).Armed V t) (pk : Rho × Vec 6 Fq) :
    signBad E ω s' rid pk V t = signBad E ω s rid pk V t := by
  have h2 : 2 ≤ takesIn V := by
    obtain ⟨-, -, -, -, -, -, ⟨b, hb, -⟩, -⟩ := id h
    obtain ⟨y, -, -, k, hk⟩ := armed_member hB h hb
    exact (Shape.atCoin (hk ▸ shape_sign E ω y V)).1
  have all : ∀ b, b ∉ p.Ch → ∃ y y', s.member rid b = some y ∧ s'.member rid b = some y' ∧ Proc.Grows y y' ∧
      y'.nonces = y.nonces ∧ Counted y ∧ takesIn V ≤ takesIn y.view := fun b hb => by
    obtain ⟨y, hy, ht, -⟩ := armed_member hB h hb
    obtain ⟨y', hy', g, hn⟩ := e.member hy
    exact ⟨y, y', hy, hy', g, hn, (hc.member hy).counted, ht⟩
  have e1 : signTapes ω s' rid = signTapes ω s rid := funext fun b => by
    unfold signTapes
    by_cases hb : b ∈ p.Ch
    · rw [hc.member_none rid hb, hc'.member_none rid hb]
    · obtain ⟨y, y', hy, hy', g, -, hcy, ht⟩ := all b hb
      rw [hy, hy']
      simp only [Option.map_some, held_view_stable ω g hcy _ (show 0 < takesIn y.view by omega),
        held_view_stable ω g hcy _ (show 1 < takesIn y.view by omega)]
  have e3 : ∀ b V', takesIn V' = takesIn V →
      ((s'.member rid b).map fun y => (y.signAt E ω V').map id fun _ => ()).getD .stop =
      ((s.member rid b).map fun y => (y.signAt E ω V').map id fun _ => ()).getD .stop := fun b V' hV' => by
    by_cases hb : b ∈ p.Ch
    · rw [hc.member_none rid hb, hc'.member_none rid hb]
    · obtain ⟨y, y', hy, hy', g, hn, hcy, ht⟩ := all b hb
      rw [hy, hy']
      simp only [Option.map_some, signAt_map_stable g hn hcy (hV'.le.trans ht)]
  unfold signBad
  dsimp only
  rw [e1, sentAfter_congr e3]
end Sign

/-! ## Key generation -/

section Key
variable {r : Run p}
/-- The view of a helper's process in a key generation. -/
def keyView (s : State p L) (r : Run p) (b : Fin p.M) : List (Input 1) := ((s.keyProc (.inl b) r).map (·.view)).getD []
theorem keyView_eq {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) : keyView s r b = y.view := by
  rw [keyView, hy]; rfl
theorem keyView_proc {b : Fin p.M} {V : List (Input 1)} {e : Input 1} (h : V ++ [e] <+: keyView s r b) :
    ∃ y, s.keyProc (.inl b) r = some y ∧ V ++ [e] <+: y.view := by
  cases hy : s.keyProc (.inl b) r with
  | none => rw [keyView, hy] at h; simp at h
  | some y => exact ⟨y, rfl, keyView_eq hy ▸ h⟩
theorem keyPlan_mem {b : Fin p.M} {f : List (Input 1) → Plan 1 Fq Unit} (hf : f ∈ (keyBatch E sl ω s r).plan b) :
    ∃ y, s.keyProc (.inl b) r = some y ∧ f = fun V => (y.keyAt E sl ω V).map id fun _ => () :=
  let ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hf; ⟨y, hy, e.symm⟩
theorem mem_keyPlan {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) :
    (fun V => (y.keyAt E sl ω V).map id fun _ => ()) ∈ (keyBatch E sl ω s r).plan b := Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩

theorem good_key (hp : p.Ok) (hc : Core E sl ω s) (hB : Basic E sl ω s) {a : Fin p.M} {x : Proc p 1}
    (hx : s.keyProc (.inl a) r = some x) : Good (keyBatch E sl ω s r) ((keySkel p E sl).map id fun _ => ()) (keyView s r) := by
  have skel : ∀ {b y}, s.keyProc (.inl b) r = some y → ∀ V,
      ((y.keyAt E sl ω V).map id fun _ => ()).map nil id = ((keySkel p E sl).map id fun _ => ()).run V := fun {b y} hy V => by
    rw [Plan.run_map, ← keyAt_skel E sl ω (keyProc_mem hy).2.1, Key.plan_map_map, Key.plan_map_map]
    rfl
  refine ⟨fun b _ f hf V => ?_, fun W hW b hb => ?_, fun b _ V hV => ?_, fun b _ f hf V ps hV => ?_,
    fun b _ f hf V ps hV => ?_, fun V t k hk => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := keyPlan_mem hf
    exact skel hy V
  · obtain ⟨y, hy, h1, k, hk⟩ := (hB.said _ _ (hW b hb)).2
    exact ⟨Option.isSome_iff_exists.2 ⟨_, mem_keyPlan hy⟩, by rw [keyView_eq hy]; exact h1, _, by rw [← skel hy W, hk]; rfl⟩
  · obtain ⟨y, hy, h⟩ := keyView_proc hV
    exact hB.keyEchoed r b y V hy h
  · obtain ⟨y, hy, rfl⟩ := keyPlan_mem hf
    obtain ⟨v, k, Ls, h1, h2, rfl⟩ := (hc.keyView hy).listed V ps (keyView_eq hy ▸ hV)
    obtain ⟨k', hk'⟩ := unit_list h1
    exact ⟨v, k', hk', through_opens hp h2⟩
  · obtain ⟨y, hy, rfl⟩ := keyPlan_mem hf
    obtain ⟨v, k, Ls, h1, h2, rfl, -⟩ := (hc.keyView hy).sealed V ps (keyView_eq hy ▸ hV)
    obtain ⟨k', hk'⟩ := unit_sealed h1
    exact ⟨v, k', hk', through_opens hp h2⟩
  · obtain ⟨k₁, h1, -⟩ := Plan.map_eq_coin ((skel hx V).trans hk)
    obtain ⟨k₂, h2, -⟩ := Plan.map_eq_coin h1
    have hn := near_key E sl ω x V
    rw [h2] at hn
    exact nearOf_ne_zero hn.1

theorem keeps_key (hc : Core E sl ω s) (e : Extends s s') :
    Keeps (keyBatch E sl ω s r) (keyBatch E sl ω s' r) (keyView s r) (keyView s' r) := by
  refine ⟨fun W hW b hb => e.said.subset (hW b hb), fun b _ => ?_, fun b _ f hf => ?_⟩
  · cases hy : s.keyProc (.inl b) r with
    | none => rw [keyView, hy]; exact List.nil_prefix
    | some y =>
      obtain ⟨y', hy', g⟩ := e.keyProc hy
      rw [keyView_eq hy, keyView_eq hy']
      exact g.view
  · obtain ⟨y, hy, rfl⟩ := keyPlan_mem hf
    obtain ⟨y', hy', g⟩ := e.keyProc hy
    refine ⟨_, mem_keyPlan hy', fun V hV => ?_⟩
    dsimp only
    rw [keyAt_stable E sl ω g (hc.keyProc hy).counted (keyView_eq hy ▸ hV)]

/-- The bad coins at an armed view of a key generation stay. -/
theorem keyBad_stable (h : Core E sl ω s) (hB : Basic E sl ω s) (h' : Core E sl ω s') (e : Extends s s') {V : List (Input 1)}
    {tag : Tag} (hA : (keyBatch E sl ω s r).Armed V tag) : keyBad E sl ω s' r V tag = keyBad E sl ω s r V tag := by
  obtain ⟨U, Z, eV, hv⟩ := armed_iff.1 hA
  have hUt : takesIn U = takesIn V := by rw [eV, hv.takes]
  have all : ∀ b, b ∉ p.Ch → ∃ y y', s.keyProc (.inl b) r = some y ∧ s'.keyProc (.inl b) r = some y' ∧ Proc.Grows y y' ∧
      Counted y ∧ takesIn V ≤ takesIn y.view ∧ U <+: y.view ∧ y.keyAt E sl ω U ≠ .stop := fun b hb => by
    obtain ⟨y, hy, hUy, k', hk'⟩ := (hB.said _ _ (hv.1 b hb)).2
    obtain ⟨y', hy', g⟩ := e.keyProc hy
    exact ⟨y, y', hy, hy', g, (h.keyProc hy).counted, hUt ▸ takesIn_mono hUy, hUy, by rw [hk']; simp⟩
  have hn : keyNeed (sealedIn V) ≤ takesIn V := by
    obtain ⟨b, hb, -⟩ := hv.2.2.2.1
    obtain ⟨y, -, hy, -⟩ := all b hb
    obtain ⟨k, hk⟩ := hv.2.2.2.2 b hb _ (mem_keyPlan hy)
    obtain ⟨k', hk', -⟩ := Plan.map_eq_coin hk
    rw [← eV] at hk'
    exact (Shape.atCoin (hk' ▸ shape_key E sl ω y V)).1
  have h3 : 3 ≤ takesIn V := le_trans (by unfold keyNeed; split_ifs <;> omega) hn
  have same : ∀ {β : Type} (f : Proc p 1 → β), (∀ y y', Proc.Grows y y' → Counted y → takesIn V ≤ takesIn y.view → f y' = f y) →
      ∀ b, (s'.keyProc (.inl b) r).map f = (s.keyProc (.inl b) r).map f := fun f hf b => by
    by_cases hb : b ∈ p.Ch
    · rw [h.keyProc_none r hb, h'.keyProc_none r hb]
    · obtain ⟨y, y', hy, hy', g, hc, ht, -⟩ := all b hb
      rw [hy, hy', Option.map_some, Option.map_some, hf y y' g hc ht]
  have hheld : ∀ i, i < takesIn V → ∀ b, (s'.keyProc (.inl b) r).map (fun y => (y.held ω (.inr ()) y.view i).1) =
      (s.keyProc (.inl b) r).map (fun y => (y.held ω (.inr ()) y.view i).1) := fun i hi =>
    same _ fun y y' g hc ht => by rw [held_view_stable ω g hc _ (hi.trans_le ht)]
  have hF := same (fun y => y.forms sl ω y.view) fun y y' g hc ht => forms_view_stable g hc (by omega)
  have hS : sentAfter (fun b V' => ((s'.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop) V =
      sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop) V :=
    sentAfter_congr fun b V' hV' => by
      rw [same (fun y => y.keyAt E sl ω V') (fun y y' g hc ht => keyAt_stable E sl ω g hc (hV'.le.trans ht)) b]
  unfold keyBad
  dsimp only
  simp only [hF, hS, hheld 1 (by omega), hheld 2 (by omega)]
  cases h1 : sealedAt V 1 with
  | none => cases sealedAt V 0 <;> rfl
  | some y₁ =>
    have h5 : 5 ≤ takesIn V := le_trans (by have := sealedAt_some h1; unfold keyNeed; split_ifs <;> omega) hn
    have hB1 : ∀ b, batch1Out ω s' b r = batch1Out ω s b r := fun b => by
      by_cases hb : b ∈ p.Ch
      · unfold batch1Out
        rw [h.keyProc_none r hb, h'.keyProc_none r hb]
      · obtain ⟨y, -, hy, -, -, -, -, hUy, hs⟩ := all b hb
        exact batch1Out_stable h e hy hUy (hUt ▸ h5) hs
    simp only [hB1, hheld 3 (by omega), hheld 4 (by omega)]
end Key

theorem mem_union_ite {γ : Type} [DecidableEq γ] {A D : Finset γ} {r : γ} {t : Tag} (h : r ∈ A ∨ t = .degree ∧ r ∈ D) :
    r ∈ A ∪ if t = .degree then D else ∅ := by
  rcases h with h | ⟨rfl, h⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (by rw [if_pos rfl]; exact h)

/-! ## The facts -/

/-- An armed input stays armed, with the same bad values, when a reached state extends to a reached state. -/
theorem armed_later (hp : p.Ok) (hc : Core E sl ω s) (hB : Basic E sl ω s) (hc' : Core E sl ω s') (hB' : Basic E sl ω s')
    (e : Extends s s') (x : CoinIn p) (hx : ArmedIn E sl ω s x) :
    ArmedIn E sl ω s' x ∧ BadAt E sl ω s' x = BadAt E sl ω s x := by
  rcases x with ⟨⟨rid, X⟩ | ⟨r, X⟩, t⟩
  · obtain ⟨V, hV, rfl⟩ := hx
    obtain ⟨-, -, -, -, -, -, ⟨b, hb, -⟩, -⟩ := id hV
    obtain ⟨y₀, hy₀, -⟩ := armed_member hB hV hb
    have g := good_sign hp hc hB hy₀
    have g' := good_sign_later hp hc' hB' e hy₀
    have k := keeps_sign (rid := rid) hc e
    refine ⟨⟨V, armed_mono k g hV, rfl⟩, Set.ext fun c => ⟨?_, ?_⟩⟩
    · rintro ⟨V', a, y', hV', hh, ha, hy', hc₀⟩
      have back := armed_back k g g' hV hV' hh
      obtain ⟨y, hy, -⟩ := armed_member hB back ha
      obtain ⟨y'', hy'', gy, -⟩ := e.member hy
      obtain rfl : y'' = y' := Option.some.inj (hy''.symm.trans hy')
      exact ⟨V', a, y, back, hh, ha, hy, by rwa [signBad_stable hc hB hc' e back, gy.same.2.2.2] at hc₀⟩
    · rintro ⟨V', a, y, hV', hh, ha, hy, hc₀⟩
      obtain ⟨y', hy', gy, -⟩ := e.member hy
      exact ⟨V', a, y', armed_mono k g hV', hh, ha, hy', by rwa [signBad_stable hc hB hc' e hV', gy.same.2.2.2]⟩
  · obtain ⟨V, hV, rfl⟩ := hx
    obtain ⟨-, -, -, -, -, -, ⟨b, -, hs⟩, -⟩ := id hV
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨y₀, hy₀, -⟩ := keyPlan_mem hf
    obtain ⟨y₀', hy₀', -⟩ := e.keyProc hy₀
    have g := good_key hp hc hB hy₀
    have g' := good_key hp hc' hB' hy₀'
    have k := keeps_key (r := r) hc e
    refine ⟨⟨V, armed_mono k g hV, rfl⟩, Set.ext fun c => ⟨?_, ?_⟩⟩
    · rintro ⟨V', hV', hh, hc₀⟩
      have back := armed_back k g g' hV hV' hh
      exact ⟨V', back, hh, by rwa [keyBad_stable hc hB hc' e back] at hc₀⟩
    · rintro ⟨V', hV', hh, hc₀⟩
      exact ⟨V', armed_mono k g hV', hh, by rwa [keyBad_stable hc hB hc' e hV']⟩

/-- What a toss reads: an honest helper's process stands at a coin, and the input is its view's. -/
theorem tossed_spec (hB : Basic E sl ω s) {mv : Move p L} {x : CoinIn p} (h : tossed E sl ω s mv = some x) :
    (∃ rid a y t k, a ∉ p.Ch ∧ s.member rid a = some y ∧ y.signAt E ω y.view = .coin t k ∧
      x = (.inl (rid, Input.hashed y.view), t)) ∨
    ∃ r a y t k, a ∉ p.Ch ∧ s.keyProc (.inl a) r = some y ∧ y.keyAt E sl ω y.view = .coin t k ∧
      x = (.inr (r, Input.hashed y.view), t) := by
  unfold tossed at h
  split at h
  · split at h
    · rename_i y hy
      split at h
      · rename_i j ns hp hn
        split_ifs at h
        split at h
        · rename_i t k hk
          obtain ⟨j', h1, hj, -, h4, -⟩ := hB.batches _ y hy
          obtain rfl : j' = j := Sum.inl.inj (h1.symm.trans hp)
          exact .inl ⟨⟨y.run, y.task, ns⟩, j', y, t, k, hj, member_iff.2 ⟨by rw [h4 ns hn]; exact hy, hp, hn, rfl, rfl⟩, hk,
            (Option.some.inj h).symm⟩
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i y hy
      split at h
      · rename_i j hp
        split_ifs at h
        split at h
        · rename_i t k hk
          obtain ⟨h1, h2, -⟩ := hB.keys _ y hy
          rw [hp] at h1 h2
          exact .inr ⟨y.run, j, y, t, k, h1, h2, hk, (Option.some.inj h).symm⟩
        · cases h
      · cases h
    · cases h
  · cases h
end Facts

open Facts
/-- **Armed stays.** -/
theorem armedStays : ArmedStays := fun _ _ sl H E ω _ _ hp hr hs x hx =>
  have h := runs_reached hr
  have h' := runs_reached (hr.tail hs)
  armed_later hp (Reached.core h) (Reached.basic h) (Reached.core h') (Reached.basic h') (Next.extends H E sl ω (step_next hs)) x hx

/-- **Doomed.** -/
theorem doomed : Doomed := by
  intro p L sl H E ω st mv x hp hr ht hn st' hl hx
  have h := runs_reached hr
  have h' := runs_reached (hr.trans hl)
  have e := Later.extends H E sl ω (steps_later hl)
  have hc := Reached.core h
  have hB := Reached.basic h
  refine hn ?_
  rcases tossed_spec hB ht with ⟨rid, a, y, t, k, ha, hy, hk, rfl⟩ | ⟨r, a, y, t, k, ha, hy, hk, rfl⟩
  · obtain ⟨V', hV', hh⟩ := hx
    have g := good_sign hp hc hB hy
    obtain ⟨kc, hkc⟩ : ∃ kc, (signSkel rid.task (E y.pk.1)).run (signView st.1 rid a) = .coin t kc :=
      ⟨_, by rw [← g.skel a ha _ (mem_signPlan hy), signView_eq hy, hk]; rfl⟩
    exact ⟨V', armed_back_read (keeps_sign hc e) g (good_sign_later hp (Reached.core h') (Reached.basic h') e hy) ha
      hkc hV' (by rw [signView_eq hy]; exact hh), hh⟩
  · obtain ⟨V', hV', hh⟩ := hx
    obtain ⟨y', hy', -⟩ := e.keyProc hy
    have g := good_key hp hc hB hy
    obtain ⟨kc, hkc⟩ : ∃ kc, ((keySkel p E sl).map id fun _ => ()).run (keyView st.1 r a) = .coin t kc :=
      ⟨_, by rw [← g.skel a ha _ (mem_keyPlan hy), keyView_eq hy, hk]; rfl⟩
    exact ⟨V', armed_back_read (keeps_key hc e) g (good_key hp (Reached.core h') (Reached.basic h') hy') ha
      hkc hV' (by rw [keyView_eq hy]; exact hh), hh⟩

/-- **Luck is armed.** -/
theorem luckyArmed : LuckyArmed := by
  intro p L sl H E ω st hp hr hl
  have h := runs_reached hr
  have hc := Reached.core h
  have hB := Reached.basic h
  obtain ⟨c1, c2⟩ := coinsRead p L sl H E ω st hp hr
  rcases hl with ⟨rid, a, x, V, r, ha, hx, hV, hT, hb⟩ | ⟨run, a, x, V, c, tag, k, ha, hx, hV, hk, hT, hb⟩
  · obtain ⟨t, k, hk, hr⟩ := c1 rid a x V r ha hx hV
    have g := good_sign hp hc hB hx
    have node : ∃ kc, (signSkel rid.task (E x.pk.1)).run V = .coin t kc :=
      ⟨_, by rw [← g.skel a ha _ (mem_signPlan hx), hk]; rfl⟩
    obtain ⟨kc, hkc⟩ := node
    have hA := armed_of_read g ha (Option.isSome_iff_exists.2 ⟨_, mem_signPlan hx⟩)
      (by rw [signView_eq hx]; exact (List.prefix_append _ _).trans hV) hkc hT
    refine ⟨(.inl (rid, Input.hashed V), t), r, ⟨V, hA, rfl⟩, hr, V, a, x, hA, rfl, ha, hx, ?_⟩
    unfold signBad
    dsimp only at hb ⊢
    generalize degreeBad p.D₀ _ _ _ = D at hb ⊢
    generalize soundBad p.toGeometry _ _ _ _ _ V = A at hb ⊢
    exact mem_union_ite (hb.imp id fun h₁ => ⟨let ⟨_, hk'⟩ := h₁.1; (Plan.coin.inj (hk.symm.trans hk')).1, h₁.2⟩)
  · obtain ⟨t, k', hk', hr⟩ := c2 run a x V c ha hx hV
    obtain rfl : t = tag := (Plan.coin.inj (hk'.symm.trans hk)).1
    have g := good_key hp hc hB hx
    have node : ∃ kc, ((keySkel p E sl).map id fun _ => ()).run V = .coin t kc :=
      ⟨_, by rw [← g.skel a ha _ (mem_keyPlan hx), hk]; rfl⟩
    obtain ⟨kc, hkc⟩ := node
    have hT' : ListsTrue (keyBatch E sl ω st.1 run).plan V := fun V₀ ps h₀ b hb' f hf => by
      obtain ⟨y, hy, rfl⟩ := keyPlan_mem hf
      obtain ⟨v, k₀, e1, e2⟩ := hT V₀ ps h₀ b hb' _ (Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩)
      obtain ⟨k₁, e3⟩ := unit_list e1
      exact ⟨v, k₁, e3, e2⟩
    have hA := armed_of_read g ha (Option.isSome_iff_exists.2 ⟨_, mem_keyPlan hx⟩)
      (by rw [keyView_eq hx]; exact (List.prefix_append _ _).trans hV) hkc hT'
    exact ⟨(.inr (run, Input.hashed V), t), c, ⟨V, hA, rfl⟩, hr, V, hA, rfl, hb⟩
end GyreHelped.Engine.Luck
