import MoulinHelped.Adaptive.Proof.SplitLaterOpen
/-! # Each move after the commit point takes a family to a mixture of families -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {i i₀ : Kin G} {s s' : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {a b : OnlineRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {but : Option (ℕ × ℕ)}

/-- Before the first message of step k the hiding values are drawn again. -/
theorem drawing' (blinds : Blinds') (draws : Draws') (visible : Visible) (logs : Logs) (hG : G.Ok) (B : Lower g none i F F') (fine : Fine g i)
    (un : ¬ i.Marred) (f : Response G → β) (hb : i.s.runs[c]? = some b) (hC : i.cs[b.own.1]? = some C) (t : Tests C) {k} (hk : k ∈ Icc 3 5)
    (x : AtStep C (b.took r).transcript k) (re : i.s.Reached C b.party (b.took r).transcript) (none : drew i.s C.no k = none)
    (tk : b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript))) :
    i.mean (onMove g (.next c r p) f F) ≤ i.mean (onMove g (.next c r p) f F') := by
  have no := crowd_no fine.good hC
  have k3 := mem_Icc.1 hk
  have mC := List.mem_of_getElem? hC
  obtain ⟨h1, h2⟩ := draws G g i C b.party (b.took r).transcript k hk hG fine (fun x => un (.inl x)) mC t re x.2 none
  dsimp only at h1 h2
  refine le_trans (le_of_eq ?_) ((h2 (onMove g (.next c r p) f F)).trans_le ((Up.mean_mono _ fun u _ => ?_).trans
    ((h2 (onMove g (.next c r p) f F')).symm.trans_le ?_)))
  · refine Up.mean_congr _ fun n _ => ?_
    by_cases met : Met i.s C (b.took r).transcript k n
    · have z : onMove g (.next c r p) f F (i.at n) = 0 :=
        (congrArg (avg · _) (fixed_next g _ c r p)).trans ((Up.mean_pure ..).trans (B.dead _ _
          ((visible G g i n hG).2 C c b r p k fine un hb hC t x re none tk met)))
      simp only [z, ite_self, met, not_true, and_false, if_false]
    · simp only [met, not_false_eq_true, and_true]; rfl
  · obtain ⟨even, told, ur⟩ := h1 u
    generalize hv : noted (C.t.receivers ≠ ∅) k C.r (errs i.s C (b.took r).transcript) (nth u) = v
    have hs : Tags.after i.w i.s C (b.took r).transcript k u = drawnState i.w i.s C (b.took r).transcript k v := hv ▸ rfl
    rw [hs] at even told ur ⊢
    have hb' : (drawnState i.w i.s C (b.took r).transcript k v).runs[c]? = some ((shift i.w (Pi.single C.no v)).run b) :=
      (state_get ..).trans (by rw [hb]; rfl)
    have lag {C' : Crowd G} (base : C'.base = C.base) (k') : AtStep C' (b.took r).transcript k' ↔ AtStep C (b.took r).transcript k' := by
      simp only [AtStep, Crowd.Under, Crowd.at, Crowd.len, Crowd.lag, Crowd.t, base]
    have fo : Follows Option.none i ⟨drawnState i.w i.s C (b.took r).transcript k v, i.Γ, i.w, i.ds,
        fun n => i.W n ∧ ¬ Met i.s C (b.took r).transcript k n⟩ := ⟨rfl, rfl, rfl, fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact .inl ⟨a, ha, rfl, rfl⟩⟩
    refine next_calm' blinds logs hG (B.later fo) even told ur f (fun b' C' h' hC' _ _ _ => ?_) fun C' hC' k' e => ?_
    · obtain rfl := Option.some.inj (hb'.symm.trans h')
      obtain ⟨base, no'⟩ := crowd_base hC hC'
      have e (k') (y : AtStep C' (b.took r).transcript k') : C.lag k' = C.lag k := ((lag base k').1 y).2.symm.trans x.2
      refine ⟨fun y => absurd (lag_inj (by decide) (by omega) (e 2 y)) (by omega), fun k' hk' y => ?_⟩
      obtain rfl := lag_inj (by have := (mem_Icc.1 hk').1; omega) (by omega) (e k' y)
      show (drew (drawnState _ _ _ _ _ _) C'.no k').isSome
      rw [no', drew_self]; rfl
    · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 (Option.some.inj e)
      obtain ⟨base, -⟩ := crowd_base (fine.good.at mC) (show _ = some C' from (show C'.no = C.no from e1) ▸ even.good.at hC')
      obtain ⟨q, hd, -⟩ := flies_tag (g := g) (i := b.party) t hk x.2
      have m : b.party ∈ C.t.testers := (re.rows 2 (by decide) t (x.2 ▸ lag_lt (by decide) (by omega))).1
      have t' : ((shift i.w (Pi.single C.no v)).run b).take (drawnState i.w i.s C (b.took r).transcript k' v).tags (fun _ => False) r p = _ := tk
      refine ⟨(b.party, (b.took r).transcript, ((C.tagSent b.party (b.took r).transcript k').body
        (((shift i.w (Pi.single C.no v)).run b).took r).own.2).entry), ?_, (lag base k').2 x⟩
      simp only [nextOf, hb', t', State.ends, hd, State.sends, Run.send]
      rw [if_pos (by exact m)]
      exact List.mem_cons_self
  · refine Up.mean_mono _ fun n _ => ?_
    by_cases h : i.W n ∧ ¬ Met i.s C (b.took r).transcript k n
    · rw [if_pos h, if_pos h.1]; rfl
    · rw [if_neg h]; exact zero_le
theorem next_le' (blinds : Blinds') (draws : Draws') (visible : Visible) (logs : Logs) (hG : G.Ok) (B : Lower g none i F F') (fine : Fine g i)
    (un : ¬ i.Marred) (f : Response G → β) : i.mean (onMove g (.next c r p) f F) ≤ i.mean (onMove g (.next c r p) f F') := by
  by_cases h : ∀ b C, i.s.runs[c]? = some b → i.cs[b.own.1]? = some C →
      b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → i.s.Reached C b.party (b.took r).transcript → Tests C →
      (AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → ¬ Shut i.s C i.Γ) ∧
        ∀ k ∈ Icc 3 5, AtStep C (b.took r).transcript k → (drew i.s C.no k).isSome
  · exact next_calm' blinds logs hG B fine.toEven fine.told (fun x => un (.inl x)) f h fun _ _ _ e => nomatch e
  simp only [not_forall, not_and_or] at h
  obtain ⟨b, C, hb, hC, tk, re, t, ⟨x, m, fl, sh⟩ | ⟨k, hk, x, none⟩⟩ := h
  · exact opening' blinds logs hG B fine (fun x => un (.inl x)) f hb hC (not_not.1 sh) x m fl tk
  · exact drawing' blinds draws visible logs hG B fine un f hb hC t hk x re (Option.not_isSome_iff_eq_none.1 none) tk
theorem both_le' (logs : Logs) (hG : G.Ok) (B : Lower g none i F F') (fine : Fine g i) (x : OnlineMove G) (f : x.Reply → β)
    (h : ∀ (Δ : Tags.Gap G) dr (s₁ : State G), s₁.fast = i.s.fast → s₁.runs.length = i.s.runs.length →
      (∀ (c : ℕ) b₁, s₁.runs[c]? = some b₁ → ∃ b, i.s.runs[c]? = some b ∧ b₁.result = b.result ∧
        (b₁.own.1 = b.own.1) ∧ ((∀ C, i.cs[b.own.1]? = some C → i.s.Fine g C b → ¬ Tests C) → Δ.post b.own.1 = 0)) →
      fixed g (State.answer real x (lift Δ dr s₁)) = (fixed g (State.answer real x s₁)).map fun y => (y.1, lift Δ dr y.2))
    (calm : ∀ y ∈ (fixed g (State.answer real x i.s)).support, Calm i.s i.Γ i.w i.ds y.2 none) :
    i.mean (onMove g x f F) ≤ i.mean (onMove g x f F') := by
  have e (F : β × Z3 G → ℝ≥0∞) (n) : onMove g x f F (i.at n) =
      avg (fixed g (State.answer real x i.s)) fun y => F (f y.1, (i.at n).1, above i.s i.Γ i.w i.ds n y.2, false) := by
    have one := h (coins i.s i.Γ i.w i.ds n) id i.s rfl rfl fun c b hb =>
      ⟨b, hb, rfl, rfl, fun t => (batch_run (List.mem_of_getElem? hb) fine.good t n).1⟩
    have two := h (realGap i.s i.Γ i.cs n) (fun _ => []) (lift (coins i.s i.Γ i.w i.ds n) id i.s) rfl (List.length_map ..) fun c b₁ hb => by
      obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.1 ((lift_get _ id i.s c).symm.trans hb)
      exact ⟨b, h0, rfl, rfl, fun t => (batch_run (List.mem_of_getElem? h0) fine.good t n).2⟩
    show avg (fixed g (State.answer real x (lift (realGap i.s i.Γ i.cs n) (fun _ => []) (lift (coins i.s i.Γ i.w i.ds n) id i.s)))) _ = _
    rw [two, one, Up.mean_map, Up.mean_map]; rfl
  simp only [Kin.mean, e]
  exact calm_le' hG B fine.toEven fine.told _ (fun y hy =>
    ⟨keeps_move logs hG fine.toEven x (fits_padded g) y hy, calm y hy, fun _ _ _ e => nomatch e⟩) f
theorem laters_of (blinds : Blinds') (draws : Draws') (visible : Visible) (logs : Logs) (grown : Grown) : Laters' := by
  intro G β g i x f F F' hG fine B
  have good := fine.good
  have L := (locals G g).1
  by_cases bad : i.Marred
  · refine le_trans (Up.mean_le _ fun n _ => ?_) zero_le
    split_ifs
    · refine Up.mean_le _ fun y hy => (B.dead _ _ ?_).le
      have gr := (grown G g).2 (i.at n).2.1
      exact (gr.2.2 _ (gr.1 x y hy)).1 ((visible G g i n hG).1 fine bad)
    · rfl
  cases x with
  | ora z => exact both_le' logs hG B fine _ f (fun _ _ _ _ _ _ => pure_eq _ _ rfl) fun y hy =>
      (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
  | look =>
    refine both_le' logs hG B fine _ f (fun Δ _ s₁ _ _ _ => pure_eq _ _ ?_) fun y hy => (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
    simp only [lift, Gap.state, List.map_map]; rfl
  | peek c r =>
    refine both_le' logs hG B fine _ f (fun Δ dr s₁ _ _ _ => ?_) fun y hy => ?_
    · rw [fixed_peek, fixed_peek, PMF.pure_map, peeked_eq (s := s₁) (s' := lift Δ dr s₁) (by rw [lift_get, Option.isSome_map]) rfl]
    · rw [fixed_peek] at hy; exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
  | next c r p => exact next_le' blinds draws visible logs hG B fine bad f
  | sign c ts msg =>
    refine both_le' logs hG B fine _ f (fun Δ _ s₁ _ _ h => wave_lift false ts msg fun b₁ pool hb hk => ?_) fun y hy => ?_
    · obtain ⟨b, -, e, e', z⟩ := h c b₁ hb
      exact e' ▸ z fun C _ fine => kept_batch fine (e ▸ hk)
    · rw [answer_wave] at hy
      split at hy
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
      rename_i b hb
      split at hy
      swap
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
      rename_i pool hk
      split_ifs at hy
      swap
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
      rw [fixed_settle g _ _ _ (waved_get ..), PMF.mem_support_pure_iff] at hy
      obtain ⟨C, hC, fn⟩ := good.well.tidy.runs b (List.mem_of_getElem? hb)
      exact hy ▸ calm_ends (a := b.wave ts msg) (s₁ := i.s.waved c b pool ts msg) good (List.mem_of_getElem? hC) rfl rfl (fn.under.1.cons _)
        fun _ _ _ _ t => absurd t (kept_batch fn hk)
  | fastSign c ts msg x =>
    refine both_le' logs hG B fine _ f (fun Δ _ s₁ _ _ h => open_lift L false ts msg x fun b₁ pool hb hk => ?_) fun y hy => ?_
    · obtain ⟨b, -, e, e', z⟩ := h c b₁ hb
      exact e' ▸ z fun C _ fine => kept_batch fine (e ▸ hk)
    · rw [answer_brief] at hy
      split at hy
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
      split at hy
      · split_ifs at hy
        exacts [briefly_calm (briefly_of g _ L.1 (briefed_get ..) x _ y hy) rfl rfl, (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩]
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
  | fastNext c r x =>
    refine both_le' logs hG B fine _ f (fun Δ _ s₁ sd _ h => onward_lift L false x fun b₁ k hb hk => ?_) fun y hy => ?_
    · obtain ⟨b, hb', -, e', z⟩ := h c b₁ hb
      obtain ⟨a, ha, C, hC, ⟨-, S, key, K, ht, hd⟩, -⟩ := good.well.shorts.waits c k (mem_lookup (sd ▸ hk))
      obtain rfl := Option.some.inj (hb'.symm.trans ha)
      obtain ⟨C', hC', fn⟩ := good.well.tidy.runs b (List.mem_of_getElem? hb')
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      refine ⟨e' ▸ z fun C' h' _ t => t (by rw [← Option.some.inj (hC.symm.trans h'), ht]), fun key' share m => ?_⟩
      rw [Crowd.brief_next fn.under.1 hd] at m
      rcases Crowd.brief_asks _ m with h | ⟨-, h⟩ <;> cases h
    · rw [answer_onward] at hy
      split at hy
      · rename_i a k ha _; exact briefly_calm (briefly_of g _ L.1 (onward_get ha r) x _ y hy) rfl rfl
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
end MoulinHelped.Adaptive.Rift
