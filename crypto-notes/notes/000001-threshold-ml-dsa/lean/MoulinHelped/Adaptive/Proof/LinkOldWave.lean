import MoulinHelped.Adaptive.Proof.LinkOldBefore
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {τ : ℕ} {i : Party G} {d : Transcript G} {S : Finset (Party G)} {K : Size}
  {π : Party G → Vals}
variable (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (re : s.Reached C i d)
  (M : Midway g w s ds p γ l C key σ π V l₁)
include hG W hC ht re M
theorem Midway.try (h4 : 4 ≤ C.at d) (h : τ ∈ C.ts d) : C.told τ ≠ none ∧ (∀ n P, ¬ s.Shut C τ n P) ∧ γ.extra C.no (.nonce τ) = 0 ∧
    ∃ k T, l₁[key.keyNo]? = some k ∧ k.cls.row = C.t.row ∧ k.live = some (key.pk (g (.a key.rho)), key.t) ∧
      k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T ∧ (σ - V - γ.extra C.no) .key = keyAndGram k.cls.row k.s ∧
      HidesTry g s C key (σ - V - γ.extra C.no) τ k.s T := by
  have hτ := told_of_ts ht re h (by omega)
  have ns := not_shut hG W hC ht re h4 h
  obtain ⟨k, hk, T, hT, H⟩ := M.2.1.tries τ hτ
  obtain ⟨k', hk', h1, h2, -⟩ := M.1.has_key hG W hC (.inl ⟨K, ht⟩)
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk')
  refine ⟨hτ, ns, (M.2.1.long ns).1, k, T, hk, by rw [h1, ht]; rfl, h2, hT, ?_, H⟩
  rw [Pi.sub_apply, (M.2.1.long ns).2.2.1, sub_zero, M.2.1.whole, boxKey, hk]; rfl
theorem steps_w (h4 : C.at d = 4) (h32 : τ < 32) (z : V (.nonce τ) = 0) {tot : OutputShares} (htot : tot (.nonce τ) = C.tot (.nonce τ) - σ (.nonce τ))
    (last : ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩) :
    Steps g w s ds p γ l C key σ π (Needs g C d key) τ V l₁ (Sim.one C.t.row key C.no (C.ts d) (C.msg d) tot
      (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d))) τ) := by
  have hb : C.t matches .batch .. := by rw [ht]
  have hi := old_of_reached re (by rw [ht]; rfl)
  have need {n} (h : τ ∈ C.ts d → 1 ≤ n ∧ n < 3) : Needs g C d key τ n := ⟨fun _ => h, by omega, by omega⟩
  unfold Sim.one; dsimp only
  split_ifs with h
  swap
  · exact steps_none M rfl fun _ _ _ _ => need fun h' => absurd h' h
  obtain ⟨hτ, ns, x0, k, T, hk, row, live, hT, bk, H⟩ := M.try hG W hC ht re (by omega) h
  by_cases md : T.stage = .made
  · have cm : s.Opened C τ := .inl ⟨i, d, re, h4, h, trivial⟩
    have im := H.image (by rw [md]; decide)
    rw [md, if_pos (show level .made = 0 from rfl), Pi.sub_apply, x0, sub_zero, Pi.sub_apply, z, sub_zero] at im
    obtain ⟨tg, b, hb1, -, hb3, pre, wv, e3⟩ := W.tidy.wave_run hC hb re h4.ge hi
    refine steps_stage W M hC ht (all_in W hC ht re h4.ge) hτ hk hT (onTry_addW _) le_rfl (by rw [md]; exact Nat.zero_le _)
      (H.toOpened md (mu := C.mu g d key) (.inl ⟨i, d, re, h4, h, rfl⟩)) (.inr ⟨C.mu g d key, rfl, ⟨_, (W.tidy.fine hC hb1 hb3).spent _ _ _ ht wv,
        rfl, fun j hj => ?_, Crowd.mu_congr g key e3⟩, md, cm⟩) ?_ (need fun _ => ⟨le_rfl, by show 1 < 3; decide⟩)
    · have e : b.transcript.upto (C.len + 3) = d.upto (C.len + 3) := by
        have := pre.2; rw [(re.under.upto 3).length, Crowd.at_upto (by omega)] at this; exact this.symm
      refine .inl (show s.Tagged j _ from ?_)
      rw [e, Transcript.upto_t, re.under.t] at hj
      rw [e]; exact (W.tidy.wave_run hC hb re h4.ge (sdiff_subset_sdiff C.t.keepers_old Subset.rfl hj)).1
    · rw [onBox_map, box_next1 hk live hT _ _ md (M.1.room hG W hC hb hk hT md cm), PMF.pure_map, row, wave_pick_eq h32 h, htot]
      have : imageOf (g (.a key.rho)) (fun k => ((C.tot (.nonce τ) - σ (.nonce τ)) k).2) = _ := imageOf_sub _ C.tot σ
      rw [this, im, show (key.pk (g (.a key.rho))).A = g (.a key.rho) from rfl, ← add_assoc, add_sub_cancel]; rfl
  · refine steps_none M (by rw [onBox_map, box_next1_none hk live hT _ _ md, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ => ?_))
    rcases e : T.stage with _ | _ | _ | _
    · exact absurd e md
    · exact ⟨le_rfl, by show 1 < 3; decide⟩
    · exact ⟨by show 1 ≤ 2; decide, by show 2 < 3; decide⟩
    · obtain ⟨j, d', re', h7, h', -⟩ := (H.done e).resolve_right (ns _ _)
      obtain ⟨b, hb1, rfl, hb3, r, rfl⟩ := last
      have u := (W.tidy.fine hC hb1 hb3).under.1
      have a3 : C.at b.transcript = 3 := by have := u.at_cons r; omega
      obtain ⟨tg, a4, e3⟩ := tagged_at ht re' (n := 4) (by decide) (by decide) (by omega) hi
      have := Crowd.at_mono (C := C) (W.tidy.behind hC hb1 hb3 ⟨hb, a3.ge⟩ tg (re'.under.upto 4) ⟨hb, by omega⟩
        (by rwa [Crowd.ts_pre (b.transcript.pre_cons r) a3.ge]) (by rwa [Crowd.ts_congr e3]))
      omega
theorem steps_gv (h6 : C.at d = 6) (ts msg tot) : Steps g w s ds p γ l C key σ π (Needs g C d key) τ V l₁
    (Sim.one C.t.row key C.no ts msg tot (.testValue (C.c g d key)) τ) := by
  have hi := old_of_reached re (by rw [ht]; rfl)
  have need {n} (h : τ ∈ C.live g d key → 2 ≤ n) : Needs g C d key τ n := ⟨by omega, fun _ => h, by omega⟩
  unfold Sim.one; dsimp only
  cases hc : C.c g d key τ with
  | none => exact steps_none M rfl fun _ _ _ _ => need fun h' => by simpa [hc] using (List.mem_filter.1 h').2
  | some c =>
    have h := live_ts (mem_live hc)
    obtain ⟨hτ, ns, x0, k, T, hk, row, live, hT, bk, H⟩ := M.try hG W hC ht re (by omega) h
    obtain ⟨tg, a4, e3⟩ := tagged_at ht re (n := 4) (by decide) (by decide) (by omega) hi
    have h1 := (H.sent i _ tg (re.under.upto 4)).1 a4 (by rwa [Crowd.ts_congr e3])
    by_cases op : ∃ mu v q, T.stage = .opened mu v q
    · obtain ⟨mu, v, q, op⟩ := op
      obtain ⟨d', e', hq⟩ := came_same hG W.tidy hC ht re (by omega) h le_rfl ((H.opened _ _ _ op).resolve_right (ns _ _))
      refine steps_stage W M hC ht (all_in W hC ht re (by omega)) hτ hk hT (onTry_addGv _) (by show 1 ≤ 2; decide)
        (by rw [op]; show 1 ≤ 2; decide) (H.toGated op (.inl ⟨i, d, re, h6, h, Crowd.pick_congr g key e' ▸ hq, hc⟩)) (.inl rfl) ?_ (need fun _ => le_rfl)
      rw [Option.elim, onBox_map, box_next2 hk live hT c op, PMF.pure_map, row]; rfl
    · refine steps_none M (by rw [Option.elim, onBox_map, box_next2_none hk live hT c fun _ _ _ e => op ⟨_, _, _, e⟩, PMF.pure_map]; rfl)
        (meets_of hk hT (need fun _ => ?_))
      rcases e : T.stage with _ | _ | _ | _ <;> rw [e] at h1
      exacts [absurd h1 (by decide), absurd ⟨_, _, _, e⟩ op, le_rfl, by decide]
theorem steps_acc (h7 : C.at d = 7) (ts msg tot) : Steps g w s ds p γ l C key σ π (Needs g C d key) τ V l₁
    (Sim.one C.t.row key C.no ts msg tot (.accept (gvOf (C.live g d key) (C.gv g d key))) τ) := by
  have hi := old_of_reached re (by rw [ht]; rfl)
  have need {n} (h : τ ∈ C.live g d key → 3 ≤ n) : Needs g C d key τ n := ⟨by omega, by omega, fun _ => h⟩
  unfold Sim.one; dsimp only
  by_cases lv : τ ∈ C.live g d key
  swap
  · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]
    exact steps_none M rfl fun _ _ _ _ => need fun h' => absurd h' lv
  have h := live_ts lv
  obtain ⟨hτ, ns, x0, k, T, hk, row, live, hT, bk, H⟩ := M.try hG W hC ht re (by omega) h
  obtain ⟨tg, a6, e3⟩ := tagged_at ht re (n := 6) (by decide) (by decide) (by omega) hi
  have h2 := (H.sent i _ tg (re.under.upto 6)).2.1 a6 (by rwa [Crowd.live_congr g key e3])
  rw [Crowd.gv, gvOf_live lv, Option.elim]
  rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at h2
  · exact absurd h2 (by decide)
  · exact absurd h2 (by show ¬ 2 ≤ 1; decide)
  · obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ e
    obtain ⟨d', e', hq, hc⟩ := came_same hG W.tidy hC ht re (by omega) h (by decide) (cm.resolve_right (ns _ _))
    obtain ⟨q₀, hq₀, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain rfl : q = some q₀ := hq.trans hq₀
    rw [Crowd.c_congr g key e'] at hc
    refine steps_stage W M hC ht (all_in W hC ht re (by omega)) hτ hk hT ?_ (by decide) (by rw [e]; show 2 ≤ 3; decide)
      (H.toDone e bk ⟨i, d, re, h7, h, hc⟩) (.inl rfl) ?_ (need fun _ => le_rfl)
    · split_ifs
      exacts [onTry_addZ _ _ _, onTry_zero]
    · rw [onBox_map, box_next3 hk live hT e, PMF.pure_map, row, hc, Option.getD_some, H.gvTrue, ← hy]
      split_ifs <;> rfl
  · exact steps_none M (by rw [onBox_map, box_next3_none hk live hT e, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ => e ▸ le_rfl))
omit hG W hC ht re M
end MoulinHelped.Adaptive.Link
