-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkWave`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkBefore
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkSettle
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {τ : ℕ} {i : Party G} {d : Transcript G} {S : Finset (Party G)} {K : Size}
  {π : Party G → Vals}

def Needs (g : Oracles) (C : Crowd G) (d : Transcript G) (key : KeyInfo) (τ n : ℕ) : Prop :=
  (C.at d = 4 → τ ∈ C.ts d → 1 ≤ n ∧ n < 3) ∧ (C.at d = 6 → τ ∈ C.live g d key → 2 ≤ n) ∧ (C.at d = 7 → τ ∈ C.live g d key → 3 ≤ n)
theorem wave_pick_eq (h32 : τ < 32) (h : τ ∈ C.ts d) : C.pick g d key τ = Up.Table.pick g C.t.row (g (.a key.rho)) (C.mu g d key)
    (enc' 14 (imageOf (g (.a key.rho)) (fun k => (C.tot (.nonce τ) k).2) + (C.pool g key).on (C.ts d) τ)) := by
  obtain ⟨h1, h2⟩ := idxOf?_get h
  have lt := (List.getElem?_eq_some_iff.1 h2).1
  simp only [Crowd.pick, Ask.ans, if_pos h32, tildes, h1, Option.map_some, Option.bind_some]
  refine congrArg _ (congrArg _ (funext fun k => congrArg (· + _) ?_))
  have hk : k.val < 1536 := k.2
  have := byTry_at (fun τ => nth (imageOf (g (.a key.rho)) fun k => (C.tot (.nonce τ) k).2)) h2 hk
  rw [nth_fin] at this
  rw [← this, Crowd.w, cut]
  have : 1536 * (C.ts d).idxOf τ + k.val < 1536 * (C.ts d).length := by omega
  exact if_pos this
theorem mem_live {c : Chal} (h : C.c g d key τ = some c) : τ ∈ C.live g d key := by
  refine List.mem_filter.2 ⟨?_, by simp [h]⟩
  by_contra hn
  simp [Crowd.c, Crowd.pick, Ask.ans, tildes, List.idxOf?_eq_none_iff.2 hn] at h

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
omit hG M in
theorem all_in (h4 : 4 ≤ C.at d) : ∀ j ∈ C.t.parties \ G.corrupt, s.Termed C.no j := fun _ hj => by
  obtain ⟨b, h1, h2, h3, -, wv, -⟩ := (W.tidy.wave_run hC (by rw [ht]) re h4 hj).2
  obtain ⟨b', e1, e2, e3, e4⟩ := (W.tidy.fine hC h1 h3).born wv
  exact ⟨b', e1, e2.trans h2, e3.trans h3, e4⟩
omit hG W hC M in
theorem tagged_at {n : ℕ} (h3 : 3 ≤ n) (h7 : n ≤ 7) (hn : n < C.at d) {j} (hj : j ∈ C.t.parties \ G.corrupt) : s.Tagged j (d.upto (C.len + n)) ∧
    C.at (d.upto (C.len + n)) = n ∧ C.rep (d.upto (C.len + n)) 3 = C.rep d 3 := by
  have a : C.at (d.upto (C.len + n)) = n := Crowd.at_upto hn.le
  exact ⟨re.vouched n hn j (by rwa [Crowd.echo_batch (by rw [ht]) (by omega) h7]), a, Crowd.rep_pre (d.pre_upto _) (by omega) (by decide)⟩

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

theorem find_own (j : Party G) (no : ℕ) (x : List (OnlineRun G)) (γ : Gap G) :
    ((x.map (·.less γ)).find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2) =
      ((x.map fun b => (b.party, b.own)).find? fun b => b.1 = j ∧ b.2.1 = no).elim 0 fun b => b.2.2 - γ b.2.1 b.1 := by
  rw [List.find?_map, List.find?_map]
  show (Option.map _ (x.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _ = (Option.map _ (x.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _
  cases x.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
theorem owns_nx (b : OnlineRun G) (τ : ℕ) : C.owns g b (.nonce τ) = C.E b.party (.nonce τ) := by
  unfold Crowd.owns; split_ifs
  exacts [update_of_ne (show Output.nonce τ ≠ .part from nofun) .., rfl]
theorem befores : Befores := by
  intro G g w s ds p γ l C i d hG W J hC re _ s₁ a f k hb hf hd hn owns last
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, C.t = .batch S key K := by
    rcases ht : C.t with _ | _ | _ <;> rw [ht] at hb
    exacts [absurd hb Bool.false_ne_true, ⟨_, _, _, rfl⟩, absurd hb Bool.false_ne_true]
  obtain ⟨σ, π, e, H⟩ := J.batch hC ht
  have M : Midway g w s ds p γ l C key σ π 0 l := by
    unfold Midway; rw [sub_zero, ← e, set_same]; exact ⟨J, H, .refl⟩
  have ta : a.transcript.task = C.t := hd ▸ re.under.t
  have nt : ¬ f.step matches .tag .. := fun h => by
    rcases e : f.step with _ | _ | _ | _ | _ | _ | _ <;> rw [e] at h <;> first | cases h
    exact (tag_step hf e).1 hb
  suffices h : ∀ τ < 32, ∀ V l₁, Midway g w s ds p γ l C key σ π V l₁ → V (.nonce τ) = 0 →
      Steps g w s ds p γ l C key σ π (Needs g C d key) τ V l₁ (Sim.one C.t.row key C.no (d.past.getD 1 {}).request.1
        (d.past.getD 1 {}).request.2 ((s₁.less γ l).sum S C.t.f C.no) f.step τ) by
    obtain ⟨v, l', e', M', m⟩ := before_loop M _ h
    refine ⟨_, l', ?_, M'.1, fun S' key' K' ht' τ k hk T hT => ?_, M'.2.2⟩
    · rw [before_batch (ta.trans ht) nt, onBox_map, ta, hd, hn, e', PMF.pure_map, raised_less e M'.2.2.2.1]
    · obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
      by_cases c : τ < 32
      · exact m τ c k hk T hT
      · have no (h3 : 3 ≤ C.at d) (h : τ ∈ C.ts d) : False := c (told_lt W.tidy hC (told_of_ts ht re h h3))
        exact ⟨fun a b => (no (by omega) b).elim, fun a b => (no (by omega) (live_ts b)).elim,
          fun a b => (no (by omega) (live_ts b)).elim⟩
  intro τ h32 V l₁ M z
  have same {A B : KeyInfo} {S' K'} (h : C.t = .batch S' B K') (hA : A = key := by rfl) : B = A := hA ▸ (Task.batch.inj (h.symm.trans ht)).2.1
  have h := Crowd.does_fly hf
  generalize (C.flow g i d).asks g = x at h
  cases h with
  | wave4 ht' h4 =>
    obtain rfl := (same ht').symm
    rw [re.under.opening h4]
    refine steps_w hG W hC ht re M h4 h32 z ?_ (last h4.ge)
    have hS : S = C.t.parties := by rw [ht]; rfl
    have hh : key.committee = C.t.committee := by rw [ht]; rfl
    have ok := W.tidy.ok hC
    rw [← total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok (by rw [ht]; rfl)).2) σ, Crowd.tot, eq_sub_iff_add_eq, State.sum, hS, ← Pi.add_apply]
    refine (congrFun (total_add ..).symm _).trans (total_congr fun j hj => ?_)
    rw [Pi.add_apply, Pi.add_apply, State.sharesOf, less_runs, find_own, owns.resolve_right (by omega), ← find_own]
    obtain ⟨b, hb1, hb2, hb3, -⟩ := all_in W hC ht re h4.ge j hj
    cases hx : (s.runs.map (·.less γ)).find? fun b => b.party = j ∧ b.own.1 = C.no with
    | none => exact absurd (decide_eq_true ⟨hb2, hb3⟩) (List.find?_eq_none.1 hx _ (List.mem_map_of_mem hb1))
    | some b' =>
      obtain ⟨b, hb1, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
      have hp := List.find?_some hx
      simp only [decide_eq_true_eq] at hp
      obtain ⟨u, hu⟩ := (W.tidy.fine hC hb1 hp.2).own
      obtain rfl : b.party = j := hp.1
      show (b.own.2 - γ b.own.1 b.party) _ + _ = _
      rw [show b.own.1 = C.no from hp.2, e, hu, hh, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (show Output.nonce τ ≠ .wideMask from nofun),
        add_zero, owns_nx]
      dsimp only
      rw [Pi.add_apply, pad_at _ (x := .nonce τ) nofun, Pi.zero_apply, add_zero, sub_add_cancel]
  | wave6 ht' h6 => obtain rfl := (same ht').symm; exact steps_gv hG W hC ht re M h6 ..
  | wave7 ht' h7 => obtain rfl := (same ht').symm; exact steps_acc hG W hC ht re M h7 ..
  | load0 _ h | load1 _ h | wave3 _ h | wave5 _ h | wave8 _ h =>
    exact steps_none M rfl fun _ _ _ _ => ⟨by omega, by omega, by omega⟩
  | key0 h | key1 h | key2 h | key3 h | hand0 h => cases ht.symm.trans h
  | tag h | store h => exact absurd hb h
end MoulinHelped.Adaptive
