import MoulinMajority.Adaptive.Proof.LinkAheadStage
/-! # The calls for one attempt before a step of a signing session -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {τ : ℕ} {i : Party G} {d : Transcript G} {S : Finset (Party G)} {K : Size}

/-- The call for attempt τ before the step x, and the move that it gives. -/
def one (r : Row) (key : KeyInfo) (no : ℕ) (ts : List ℕ) (msg : Bytes) (tot : OutputShares) (M : Mat) (x : Step) (τ : ℕ) : OverIdeal OutputShares :=
  match x with
  | .accept gv => (gv τ).elim (pure 0) fun gv => (·.join.elim 0 (addY r M τ gv)) <$> under key.keyNo (.use (.release (8 * no + τ / 4) (.ofNat 4 τ)))
  | x => Sim.one r key no ts msg tot x τ
theorem steps_weaken {R : ℕ → ℕ → Prop} {x : OverIdeal OutputShares} (h : Steps g w s ds p γ l C key σ R τ V l₁ x) (P : Prop) :
    Steps g w s ds p γ l C key σ (fun τ n => P → R τ n) τ V l₁ x :=
  let ⟨v, l₂, e, hv, M, m, keep⟩ := h
  ⟨v, l₂, e, hv, M, fun k hk T hT _ => m k hk T hT, fun τ' h1 h2 m' k hk T hT a => keep τ' h1 h2 (fun k hk T hT => m' k hk T hT a) k hk T hT⟩

variable (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (re : s.Reached C i d)
  (M : Midway g w s ds p γ l C key σ V l₁)
include hG W hC ht re M
theorem steps_open (h4 : C.at d = 4) (h32 : τ < 32) (z : V (.nonce τ) = 0) {tot : OutputShares}
    (htot : tot (.nonce τ) = C.tot (.nonce τ) - σ (.nonce τ)) (P : Prop)
    (last : P → ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩) :
    Steps g w s ds p γ l C key σ (fun τ n => P → Needs g C d key τ n) τ V l₁ (Sim.one C.t.row key C.no (C.ts d) (C.msg d) tot
      (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d))) τ) := by
  by_cases a : P
  · exact steps_weaken (steps_w hG W hC ht re M h4 h32 z htot (last a)) P
  have hb : C.t matches .batch .. := by rw [ht]
  have hi := old_of_reached re (by rw [ht]; rfl)
  unfold Sim.one; dsimp only
  split_ifs with h
  swap
  · exact steps_none M rfl fun _ _ _ _ => (absurd · a)
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht re (by omega) h
  by_cases md : T.stage = .made
  · have cm : s.Came C τ 4 fun _ => True := ⟨i, d, re, h4, h, trivial⟩
    have im := H.image (by rw [md]; decide)
    rw [md, if_pos (show level .made = 0 from rfl), Pi.sub_apply, z, sub_zero] at im
    obtain ⟨tg, b, hb1, -, hb3, pre, wv, e3⟩ := W.tidy.wave_run hC hb re h4.ge hi
    refine steps_stage W M hC ht (all_in W hC ht re h4.ge) hτ hk hT (onTry_addW _) le_rfl
      (H.toOpened md (mu := C.mu g d key) ⟨i, d, re, h4, h, rfl⟩) (.inr ⟨C.mu g d key, rfl, ⟨_, (W.tidy.fine hC hb1 hb3).spent _ _ _ ht wv,
        rfl, fun j hj => ?_, Crowd.mu_congr g key e3⟩, md, cm⟩) ?_ (absurd · a)
    · have e : b.transcript.upto (C.len + 3) = d.upto (C.len + 3) := by
        have := pre.2; rw [(re.under.upto 3).length, Crowd.at_upto (by omega)] at this; exact this.symm
      show s.Tagged j _
      rw [e]; exact (W.tidy.wave_run hC hb re h4.ge (by rwa [e, Transcript.upto_t, re.under.t] at hj)).1
    · rw [onBox_map, box_next1 hk live hT _ _ md (M.1.room hG W hC hb hk hT md cm), PMF.pure_map, row, wave_pick_eq h32 h, htot]
      have : imageOf (g (.a key.rho)) (fun k => ((C.tot (.nonce τ) - σ (.nonce τ)) k).2) = _ := imageOf_sub _ C.tot σ
      rw [this, im, show (key.pk (g (.a key.rho))).A = g (.a key.rho) from rfl, ← add_assoc, add_sub_cancel]; rfl
  · exact steps_none M (by rw [onBox_map, box_next1_none hk live hT _ _ md, PMF.pure_map]; rfl) fun _ _ _ _ => (absurd · a)
theorem steps_done (h7 : C.at d = 7) (ts msg tot A) : Steps g w s ds p γ l C key σ (Needs g C d key) τ V l₁
    (one C.t.row key C.no ts msg tot A (.accept (gvOf (C.live g d key) (C.gv g d key))) τ) := by
  have hi := old_of_reached re (by rw [ht]; rfl)
  have need {n} (h : τ ∈ C.live g d key → 3 ≤ n) : Needs g C d key τ n := ⟨by omega, by omega, fun _ => h⟩
  unfold one; dsimp only
  by_cases lv : τ ∈ C.live g d key
  swap
  · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]
    exact steps_none M rfl fun _ _ _ _ => need fun h' => absurd h' lv
  have h := live_ts lv
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht re (by omega) h
  obtain ⟨tg, a6, e3⟩ := tagged_at ht re (n := 6) (by decide) (by decide) (by omega) hi
  have h2 := (H.sent i _ tg (re.under.upto 6)).2.1 a6 (by rwa [Crowd.live_congr g key e3])
  rw [Crowd.gv, gvOf_live lv, Option.elim]
  rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at h2
  · exact absurd h2 (by decide)
  · exact absurd h2 (by show ¬ 2 ≤ 1; decide)
  · obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ e
    obtain ⟨d', e', hq, hc⟩ := came_same hG W.tidy hC ht re (by omega) h (by decide) cm
    obtain ⟨q₀, hq₀, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain rfl : q = some q₀ := hq.trans hq₀
    rw [Crowd.c_congr g key e'] at hc
    have bk : (σ - V) .key = keyAndGram k.cls.row k.s := by rw [M.2.1.whole, boxKey, hk]; rfl
    refine steps_stage W M hC ht (all_in W hC ht re (by omega)) hτ hk hT ?_ (by decide)
      (toDone H e bk ⟨i, d, re, h7, h, hc⟩ A) (.inl rfl) ?_ (need fun _ => le_rfl)
    · split_ifs
      exacts [onTry_addY _ _ _ _, onTry_zero]
    · rw [onBox_map, box_next3 hk live hT e, PMF.pure_map, row, hc, Option.getD_some, H.gvTrue, ← hy]
      split_ifs <;> rfl
  · exact steps_none M (by rw [onBox_map, box_next3_none hk live hT e, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ => e ▸ le_rfl))
end MoulinMajority.Adaptive.Link
