-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagNoted`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagStay
import MoulinHelped.Adaptive.Static.Proof.Fast.TagTurn
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {k : ℕ} {v u : Vals}

theorem drew_mono {no m : ℕ} (h : (drew s no m).isSome) : (drew (drawnState w s C d k v) no m).isSome := by
  rw [drew_drawn]; split_ifs
  exacts [rfl, rfl, h]
variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d) (st : AtStep C d k)
  (hk : k ∈ Icc 3 5) (un : drew s C.no k = none) (hv : v = noted (C.t.receivers ≠ ∅) k C.r (errs s C d) u)
section
include good hC hk un
theorem drawn_self : (crowds (drawnState w s C d k v) w ds)[C.no]? = some (turned v C) := by
  rw [crowds_drawn good hk un, good.at hC, Pi.single_eq_same, Option.map_some]
omit hC in
theorem drawn_other {m C'} (c : m ≠ C.no) (h : (crowds s w ds)[m]? = some C') : (crowds (drawnState w s C d k v) w ds)[m]? = some C' := by
  rw [crowds_drawn good hk un, h, Pi.single_eq_of_ne c, Option.map_some, turned_zero]
theorem drawn_each {P : Crowd G → Prop} (h1 : P (turned v C)) (h2 : ∀ C' ∈ crowds s w ds, C'.no ≠ C.no → P C') :
    ∀ C' ∈ crowds (drawnState w s C d k v) w ds, P C' := fun C' h => by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
  by_cases c : m = C.no
  · rw [c, drawn_self good hC hk un] at hm; exact Option.some.inj hm ▸ h1
  · rw [crowds_drawn good hk un] at hm
    obtain ⟨C₀, h0, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [Pi.single_eq_of_ne c, turned_zero]
    exact h2 _ (List.mem_of_getElem? h0) ((good.well.tidy.crowds.2 m C₀ h0).1 ▸ c)
omit good hC
theorem notes_self : notes (drawnState w s C d k v) C.no = notes s C.no + v := by rw [notes_drawn hk un, Pi.add_apply, Pi.single_eq_same]
theorem notes_other {m} (c : m ≠ C.no) : notes (drawnState w s C d k v) m = notes s m := by
  rw [notes_drawn hk un, Pi.add_apply, Pi.single_eq_of_ne c, add_zero]
end
include hG good hC ht re st hk un hv
theorem well_drawn : Well (virt w (drawnState w s C d k v)) g (drawnState w s C d k v) ds ∧
    ∀ j d', C.at d' ≤ C.lag k → s.Reached C j d' → (drawnState w s C d k v).Reached (turned v C) j d' := by
  obtain ⟨W, -, reach⟩ := well_bump hG good.well (good.at hC) ht re st hk (fun τ hτ x => by
    have := good.noted.sent C hC ht τ hτ k hk x; rw [un] at this; cases this) (errs s C d) u (drawnAt s C d k v)
  rw [← hv, show shift (virt w s) (Pi.single C.no v) = shift w (Pi.single C.no v) from shift_world ..] at W reach
  exact ⟨by rw [virt, notes_drawn hk un, ← shift_add]; exact W, fun j d' h => (reach j d' h).2⟩
theorem vectors_drawn : ∀ no m y, drew (drawnState w s C d k v) no m = some y → m = 0 ∨ m ∈ Icc 3 5 ∧
    ∃ C' ∈ (crowds (drawnState w s C d k v) w ds)[no]?, Tests C' ∧ ∃ i d', (drawnState w s C d k v).Reached C' i d' ∧ AtStep C' d' m ∧
      ∃ u, y = noted (C'.t.receivers ≠ ∅) m C'.r (errs (drawnState w s C d k v) C' d') u := fun no m y h => by
  have ok := good.ok hC
  have k3 := mem_Icc.1 hk
  have k0 : k ≠ 0 := by omega
  have coin := rep_coin hG good.well.tidy hC ht re (st.2 ▸ lag_lt (by decide) k3.1)
  have reach := (well_drawn hG good hC ht re st hk un hv).2
  have v2 : element v 2 = 0 := hv ▸ noted_off _ (by omega) _ _ _ (by decide) nofun (by split_ifs <;> omega)
  have vr : (turned v C).r = C.r := turned_r hG ok ht (hv ▸ (free_noted hk ok _ u).coin k3.1)
  have tt : (turned v C).t = C.t := rfl
  rw [drew_drawn] at h
  split_ifs at h with c c'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    refine .inr ⟨hk, _, drawn_self good hC hk un, ht, i, d, reach i d st.2.le re, st, u, ?_⟩
    rw [vr, errs_drawn hG ok ht k0 rfl v2, tt, ← hv]; exact (Option.some.inj h).symm
  · exact .inl (Prod.mk.inj c'.2).2
  refine (good.noted.drawn no m y h).imp id fun ⟨hm, C', hC', t, j, d', re', st', x, e⟩ => ⟨hm, ?_⟩
  have m3 := mem_Icc.1 hm
  by_cases z : no = C.no
  · subst z
    obtain rfl := Option.some.inj ((good.at hC).symm.trans hC')
    have le : m ≤ k := by
      by_contra lt
      have := good.sent hC hG ht re' hk (st'.2 ▸ lag_lt (by omega) (by omega))
      rw [un] at this; cases this
    refine ⟨_, drawn_self good hC hk un, t, j, d', reach j d' (st'.2 ▸ (lag_bounds m).2 k le) re', st', x, ?_⟩
    rw [vr, errs_drawn hG ok ht k0 ((rep_coin hG good.well.tidy hC ht re' (st'.2 ▸ lag_lt (by decide) m3.1)).symm.trans coin) v2, tt]; exact e
  · refine ⟨C', drawn_other good hk un z hC', t, j, d', reached_mono (s := s) (fun _ => id) re', st', x, ?_⟩
    rw [errs, first, base_other good hC hk ht (List.mem_of_getElem? hC') t ((good.well.tidy.crowds.2 no C' hC').1 ▸ z), ← first, ← errs]; exact e
omit hv
theorem base_drawn : ∀ C' ∈ crowds (drawnState w s C d k v) w ds, C'.t matches .keygen _ → ∀ b, drew (drawnState w s C d k v) C'.of 0 = some b →
    (drew (drawnState w s C d k v) C'.no 5).isSome ∧ b = cut (2944, 1280) (C'.record (coinDigest (drawnState w s C d k v) C') C'.totT) := by
  have k3 := mem_Icc.1 hk
  have l2 : C.lag 2 < C.at d := st.2 ▸ lag_lt (by decide) k3.1
  refine drawn_each good hC hk un (fun m b h => ?_) fun C' h c m b x => ?_
  · show (drew _ C.no 5).isSome ∧ b = cut _ (C.record (coinDigest s C) (turned v C).totT)
    change C.t matches .keygen _ at m
    obtain ⟨ρ, mk⟩ : ∃ ρ, C.t = .keygen ρ := by revert m; cases C.t <;> simp
    rw [turned_record hG (good.ok hC) ht]
    change drew _ C.of 0 = _ at h
    rw [drew_drawn, if_neg fun c => by have := (Prod.mk.inj c).2; omega] at h
    split_ifs at h with c
    · obtain rfl : k = 5 := by omega
      exact ⟨by rw [drew_self]; rfl, by rw [← Option.some.inj h, good.first_make hC hG ht re mk l2,
        record_congr (rep_coin hG good.well.tidy hC ht re l2)]⟩
    · exact ⟨drew_mono (good.noted.base C hC m b h).1, (good.noted.base C hC m b h).2⟩
  · have t : Tests C' := fun z => by revert m z; cases C'.t <;> simp
    have kn : C'.keyNo = C'.of := by unfold Crowd.keyNo; revert m; cases C'.t <;> simp
    rw [← kn, base_other good hC hk ht h t c, kn] at x
    exact ⟨drew_mono (good.noted.base C' h m b x).1, (good.noted.base C' h m b x).2⟩
omit re st
theorem rest_drawn : let s' := drawnState w s C d k v; let cs := crowds s' w ds
    (∀ C' ∈ cs, Tests C' → (∀ m ∈ [0, 1, 3, 4], element (C'.totT .tagTest) m = element (notes s' C'.no) m) ∧
      (C'.t.receivers = ∅ → cut (16, 32) (C'.totT .macKeys) = 0)) ∧ (∀ C' ∈ cs, Tests C' → (drew s' C'.no 5).isSome → (drew s' C'.keyNo 0).isSome) ∧
    ∀ of b, drew s' of 0 = some b → ∃ C' ∈ cs, C'.t matches .keygen _ ∧ C'.of = of := by
  have N := good.noted
  have ok := good.ok hC
  have k0 : k ≠ 0 := by have := mem_Icc.1 hk; omega
  refine ⟨drawn_each good hC hk un (fun _ => ⟨fun m hm => ?_, fun x => ?_⟩) fun C' h c t => notes_other hk un c ▸ N.zero C' h t,
    drawn_each good hC hk un (fun _ h => ?_) fun C' h c t x => drew_mono (N.based C' h t (by rwa [drew_else (by decide) (.inl c)] at x)), fun of b h => ?_⟩
  · rw [turned_test hG ok ht, show (turned v C).no = C.no from rfl, notes_self hk un, element_add, (N.zero C hC ht).1 m hm]
  · rw [turned_totT hG ok ht, Pi.add_apply, Pi.single_eq_of_ne (by nofun), add_zero]; exact (N.zero C hC ht).2 x
  · show (drew _ C.keyNo 0).isSome
    change (drew _ C.no 5).isSome at h
    by_cases c : k = 5
    · rw [drew_drawn, if_neg fun c => k0 (Prod.mk.inj c).2.symm, if_pos ⟨by omega, rfl⟩]; rfl
    · exact drew_mono (N.based C hC ht (by rwa [drew_else (by decide) (.inr (Ne.symm c))] at h))
  · obtain ⟨C', h', m, o⟩ : ∃ C' ∈ crowds s w ds, C'.t matches .keygen _ ∧ C'.of = of := by
      rw [drew_drawn, if_neg fun c => k0 (Prod.mk.inj c).2.symm] at h
      split_ifs at h with c
      · obtain rfl := (Prod.mk.inj c.2).1
        rcases ht.cases with ⟨ρ, e⟩ | ⟨S, y, ρ, e⟩
        · exact ⟨C, hC, by rw [e], by rw [Crowd.keyNo, e]⟩
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((good.hid hC ht).hand (new_hand ok e)).1
          exact N.made _ b hb
      · exact N.made of b h
    exact ⟨turned _ C', List.mem_of_getElem? ((crowds_drawn good hk un C'.no).trans (by rw [good.at h', Option.map_some])), m, o⟩
theorem hides_self : Hides (drawnState w s C d k v) (turned v C) Γ w := by
  have ok := good.ok hC
  have H := good.hid hC ht
  have kg (x : C.t.receivers ≠ ∅) : keyGap (drawnState w s C d k v) C.keyNo = keyGap s C.keyNo := by
    funext a b; rw [keyGap, drew_kept (by have := mem_Icc.1 hk; omega) (.inl (H.hand x).1), keyGap]
  have fl : filled (drawnState w s C d k v) (turned v C) Γ = filled s C Γ := by
    funext x j
    show fill C.t j (vanishing C.t.committee j • keyGap (drawnState w s C d k v) C.keyNo (x 6) (x 7)) (Γ.pre C.no x j) = _
    rw [filled]
    rcases ht.cases with ⟨ρ, e⟩ | ⟨S, y, ρ, e⟩
    · rw [e, fill, fill]
    · rw [kg (new_hand ok e)]
  refine ⟨fun x j hj nb o h1 h2 => ?_, fun m => ⟨(H.make m).1, fun x j hj y a b => ?_⟩, fun m => ⟨drew_mono (H.hand m).1, ?_⟩,
    fun x => by rw [fl]; exact H.test x, fun a f => H.prod a (fit_turned hG ok ht f), H.stuck⟩
  · rw [fl]
    have t := turned_at (v := v) ok (mem_sdiff.1 hj).1
    refine H.sum x j hj nb o (fun y hy => (h1 y hy).trans ?_) (h2.trans ?_)
    · rw [t, Pi.add_apply, lump_ne _ _ _ (by rintro rfl; simp at hy), add_zero]
    · rw [t, show (turned v C).no = C.no from rfl, notes_self hk un, show (turned v C).t = C.t from rfl, lump_add, Pi.add_apply (lump _ _),
        add_sub_add_right_eq_sub]
  · have e : keyWithMasks (turned v C).totT = keyWithMasks C.totT := by unfold keyWithMasks; rw [turned_totT hG ok ht]; simp
    rw [fl, (H.make m).2 x j hj y a b, makeGap, makeGap, e]; rfl
  · rw [fl, show (turned v C).keyNo = C.keyNo from rfl, kg m]; exact (H.hand m).2
omit hG in
theorem hides_other {C'} (h : C' ∈ crowds s w ds) (c : C'.no ≠ C.no) (t : Tests C') : Hides (drawnState w s C d k v) C' Γ w := by
  have H := good.hid h t
  have kg : keyGap (drawnState w s C d k v) C'.keyNo = keyGap s C'.keyNo := by
    funext x y; rw [keyGap, base_other good hC hk ht h t c, keyGap]
  have fl : filled (drawnState w s C d k v) C' Γ = filled s C' Γ := by funext x j; rw [filled, kg, filled]
  refine ⟨?_, ?_, fun m => ⟨drew_mono (H.hand m).1, ?_⟩, ?_, H.prod, H.stuck⟩
  · rw [fl, notes_other hk un c]; exact H.sum
  · rw [fl]; exact H.make
  · rw [fl, kg]; exact (H.hand m).2
  · rw [fl]; exact H.test
include re st hv in
theorem good_drawn : Good (drawnState w s C d k v) Γ g w ds := by
  obtain ⟨h1, h2, h3⟩ := rest_drawn (d := d) (v := v) hG good hC ht hk un
  refine ⟨(well_drawn hG good hC ht re st hk un hv).1, good.len, ⟨vectors_drawn hG good hC ht re st hk un hv,
    drawn_each good hC hk un (fun t τ hτ m hm x => drew_mono (good.noted.sent C hC t τ hτ m hm x))
      fun C' h _ t τ hτ m hm x => drew_mono (good.noted.sent C' h t τ hτ m hm x), h1, base_drawn hG good hC ht re st hk un, h2, h3⟩,
    drawn_each good hC hk un ?_ fun C' h c => ?_⟩
  · rw [if_pos (show Tests (turned v C) from ht)]; exact hides_self hG good hC ht hk un
  · have H := good.hides C' h
    split_ifs at H ⊢ with t
    exacts [hides_other good hC ht hk un h c t, H]
omit hG good hC ht hk un in
theorem bumps : Bumps := fun G g s Γ w ds C a k hG good hC ht re st hk un s' hs' => by
  rw [retag_eq hG good.well hC ht re st hk un] at hs'
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs'
  have := good_drawn hG good (List.mem_of_getElem? hC) ht re st hk un (u := nth u) rfl
  rwa [drawnState, ← shift_world (shift w (notes s))] at this
end MoulinHelped.Adaptive.Tags
