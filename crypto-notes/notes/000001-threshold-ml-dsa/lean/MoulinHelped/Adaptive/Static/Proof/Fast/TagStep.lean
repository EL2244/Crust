-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagStep`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagOpen
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {s s' : State G} {Γ : Ghost G} {w w' : World G} {ds : List (Due G)} {C C' : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {pad : Pad G} {c : ℕ} {r : Broadcast G} {p : Private G} {b : OnlineRun G}

theorem crowd_base {n : ℕ} (h : (crowds s w ds)[n]? = some C) (h' : (crowds s' w' ds)[n]? = some C') : C'.base = C.base ∧ C'.no = C.no := by
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 ((crowds_get n).symm.trans h)
  obtain ⟨D', hD', rfl⟩ := Option.map_eq_some_iff.1 ((crowds_get n).symm.trans h')
  obtain rfl := Option.some.inj (hD.symm.trans hD')
  exact ⟨rfl, rfl⟩
theorem pot_le : pot s Γ w ds ≤ 1 + (200 * G.maxRuns + 194 * ds.length : ℕ) * (1 / 2 ^ 346) := by
  refine add_le_add (by split_ifs; exacts [le_rfl, zero_le]) (mul_le_mul_left (Nat.cast_le.2 (add_le_add (by omega) ?_)) _)
  refine (sum_le_card_nsmul _ _ 194 fun n _ => ?_).trans (by simp [mul_comm])
  cases (crowds s w ds)[n]?
  · exact Nat.zero_le _
  · dsimp only [Option.elim]; split_ifs <;> omega
theorem lag_inj {k k' : ℕ} (h : 1 ≤ k) (h' : 1 ≤ k') (e : C.lag k = C.lag k') : k = k' := by unfold Crowd.lag at e; split at e <;> omega
theorem flies_tag {i d k} (t : Tests C) (hk : k ∈ Icc 3 5) (x : C.at d = C.lag k) :
    ∃ q, (C.flow g i d).head g = .send (C.tagSent i d k) q ∧ (C.flow g i d).asks g = [] := by
  obtain ⟨h3, h5⟩ := mem_Icc.1 hk
  rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩
  · rw [Crowd.flow_make e, x, Crowd.lag_make e]; interval_cases k <;> exact ⟨_, rfl, rfl⟩
  · exact absurd (by rw [e]) t
  · rw [Crowd.flow_hand e, x, Crowd.lag_hand e]; interval_cases k <;> exact ⟨_, rfl, rfl⟩
variable (stays : Stays) (turns : Turns) (blinds : Blinds) (draws : Draws) (bumps : Bumps) (truth : Truth) (kept : Kept') (hG : G.Ok)
  (B : Bounds g F F') (good : Good s Γ g w ds) (un : ¬ Bad s Γ w ds) (f : Response G → β)
include stays blinds draws bumps truth kept hG B good un in
theorem drawing (hb : s.runs[c]? = some b) (hC : (crowds s w ds)[b.own.1]? = some C) (t : Tests C) {k} (hk : k ∈ Icc 3 5)
    (x : AtStep C (b.took r).transcript k) (re : s.Reached C b.party (b.took r).transcript) (none : drew s C.no k = none)
    (tk : b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript))) :
    avg (unif (Noise G)) (realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F) ≤
      avg (unif (Noise G)) (idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F') + pot s Γ w ds := by
  have no := crowd_no good hC
  have k3 := mem_Icc.1 hk
  have dr : UpTag.Draws s b.own.1 k := fun c => c.elim (by omega) fun c => by rw [← no, show s.fast.drawn.lookup _ = _ from none] at c; cases c
  obtain ⟨h1, h2⟩ := draws G g s Γ w ds C (b.took r) k (fun z => avg (fixed g (State.answer (plainly pad) (.next c r p) z.2.1))
    fun y => F (f y.1, z.1, y.2, false)) hG good un hC t re x hk none fun z => Up.mean_le _ fun _ _ => B.one _
  set L := fixed g (s.retag (b.took r) k C.keyNo (C.record (b.took r).transcript) (C.sums (b.took r).transcript)) with hL
  have each : ∀ s' ∈ L.support, avg (unif (Noise G)) (realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s' Γ w ds F) ≤
      avg (unif (Noise G)) (idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s' Γ w ds F') + pot s' Γ w ds := fun s' hs' => by
    by_cases bad : Bad s' Γ w ds
    · exact bad_le bad _ (fun n => Up.mean_le _ fun _ _ => B.one _) _
    have good' := bumps G g s Γ w ds C (b.took r) k hG good hC t re x hk none s' hs'
    rw [hL, UpTag.fixed_retag (a := b.took r) dr] at hs'
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs'
    refine next_calm f stays blinds truth kept hG B good' bad fun b' C' hb' hC' _ _ _ => ?_
    obtain rfl : UpTag.lifted (b.took r) _ b = b' := Option.some.inj ((by rw [UpTag.bumped, List.getElem?_map, hb]; rfl : _ = _).symm.trans hb')
    rw [(UpTag.lifted_seat _).2.1] at hC'
    obtain ⟨base, no'⟩ := crowd_base hC hC'
    have e {v} (k') (y : AtStep C' (OnlineRun.took (UpTag.lifted (b.took r) v b) r).transcript k') : C.lag k' = C.lag k := by
      have := y.2
      rw [UpTag.lifted_took, (UpTag.lifted_seat _).2.2.1] at this
      simp only [Crowd.at, Crowd.len, Crowd.lag, Crowd.t, base] at this
      exact this.symm.trans x.2
    refine ⟨fun y => absurd (lag_inj (by decide) (by omega) (e 2 y)) (by omega), fun k' hk' y => ?_⟩
    obtain rfl := lag_inj (by have := (mem_Icc.1 hk').1; omega) (by omega) (e k' y)
    rw [no', no]; simp [drew, UpTag.bumped, OnlineRun.took]
  have side (n) : idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F' n =
      avg L fun s' => idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s' Γ w ds F' n := by
    obtain ⟨q, hd, ha⟩ := flies_tag (g := g) (i := b.party) t hk x.2
    rw [idealNext, UpTag.draws_mid (s := (ideal s Γ w ds n).2.1) (b := (coins s Γ w ds n).run b) ((state_get ..).trans (by rw [hb]; rfl)) tk hd ha rfl dr, Up.mean_bind]
    refine (congrArg (avg · _) (h2 n).1).trans ((Up.mean_map ..).trans (Up.mean_congr _ fun s' hs' => ?_))
    simp only [idealNext, ideal, (h2 n).2 s' hs']
  have fin : avg L (fun s' => pot s' Γ w ds) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)⟩) (Up.mean_le _ fun _ _ => pot_le)
  refine (ENNReal.add_le_add_iff_right fin).1 (h1.trans ((add_le_add (Up.mean_mono _ each) le_rfl).trans_eq ?_))
  rw [Up.mean_add, Up.mean_comm, add_right_comm]
  exact congrArg (· + _ + _) (congrArg _ (funext fun n => (side n).symm))
include stays turns blinds draws bumps truth kept hG B good un in
theorem next_le : avg (unif (Noise G)) (realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F) ≤
    avg (unif (Noise G)) (idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F') + pot s Γ w ds := by
  by_cases h : ∀ b C, s.runs[c]? = some b → (crowds s w ds)[b.own.1]? = some C →
      b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → s.Reached C b.party (b.took r).transcript → Tests C →
      (AtStep C (b.took r).transcript 2 → b.party ∈ C.t.testers → Flies g C b.party (b.took r).transcript → ¬ Shut s C Γ) ∧
        ∀ k ∈ Icc 3 5, AtStep C (b.took r).transcript k → (drew s C.no k).isSome
  · exact next_calm f stays blinds truth kept hG B good un h
  simp only [not_forall, not_and_or] at h
  obtain ⟨b, C, hb, hC, tk, re, t, ⟨x, m, fl, sh⟩ | ⟨k, hk, x, none⟩⟩ := h
  · exact opening stays turns blinds truth kept hG B good un f hb hC (not_not.1 sh) x m fl tk
  · exact drawing stays blinds draws bumps truth kept hG B good un f hb hC t hk x re (Option.not_isSome_iff_eq_none.1 none) tk

theorem mem_lookup {γ : Type} {l : List (ℕ × γ)} {c k} (h : l.lookup c = some k) : (c, k) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem batch_run (ha : b ∈ s.runs) (good : Good s Γ g w ds) (h : ∀ C, (crowds s w ds)[b.own.1]? = some C → s.Fine g C b → ¬ Tests C) (n : Noise G) :
    (coins s Γ w ds n).post b.own.1 = 0 ∧ (realGap s Γ (crowds s w ds) n).post b.own.1 = 0 := by
  obtain ⟨C, hC, fine⟩ := good.well.tidy.runs b ha
  have no := crowd_no good hC
  exact no ▸ post_batch (no ▸ hC) (h C hC fine) n
theorem kept_batch {pool} (fine : s.Fine g C b) (h : b.result = some (some pool)) : ¬ Tests C := by
  obtain ⟨-, -, -, S, key, K, ht, -⟩ := fine.kept pool h
  exact fun t => t (by rw [ht])
variable {Δ : Gap G} {dr} {wide : Bool → X MoulinMajority.Vals}
theorem settle_any (tag : Bool) {P} (h : s.runs[c]? = some b) (st : UpTag.Still g s b.own.1 P) :
    fixed g (State.settle (hooksOf wide tag pad) c P s) = PMF.pure (s.ends g c b P) := by
  cases tag
  exacts [fixed_settle g wide P s h, UpTag.settle_still h st]
theorem wave_lift (tag : Bool) (ts msg) (h : ∀ b pool, s.runs[c]? = some b → b.result = some (some pool) → Δ.post b.own.1 = 0) :
    fixed g (State.answer (hooksOf wide tag pad) (.sign c ts msg) (lift Δ dr s)) =
      (fixed g (State.answer (plainHooks wide pad) (.sign c ts msg) s)).map fun y => (y.1, lift Δ dr y.2) := by
  rw [answer_wave, answer_wave, lift_get]
  rcases hb : s.runs[c]? with _ | b
  · exact pure_eq _ _ rfl
  simp only [Option.map_some, show (Δ.run b).result = b.result from rfl]
  rcases hk : b.result with _ | _ | pool
  iterate 2 exact pure_eq _ _ rfl
  have z := h b pool hb hk
  have zb : Δ.run b = b := gap_zero Δ (congrFun z _)
  have e : (lift Δ dr s).waved c b pool ts msg = lift Δ dr (s.waved c b pool ts msg) := by
    simp only [State.waved, lift, Gap.state, List.map_append, List.map_set, List.map_cons, List.map_nil,
      gap_zero Δ (a := b.left pool ts) (congrFun z _), gap_zero Δ (a := b.wave ts msg) (congrFun z _)]; rfl
  rw [zb]
  dsimp only
  by_cases o : s.Opens b pool ts
  swap
  · rw [if_neg o, if_neg (show ¬ (lift Δ dr s).Opens b pool ts from o)]; exact pure_eq _ _ rfl
  rw [if_pos o, if_pos (show (lift Δ dr s).Opens b pool ts from o)]
  have hd : PartySteps.head g ((fun _ => (none : Option ReadyBatch)) <$> signing b.transcript.task b.party pool ts msg) = .send { echo := b.transcript.task.parties } _ := rfl
  have len : (lift Δ dr s).runs.length = s.runs.length := List.length_map ..
  rw [settle_any tag (waved_get ..) (fun f k _ _ _ _ e e' => by cases hd.symm.trans e; cases e'), fixed_settle g wide _ _ (waved_get ..), e, len,
    PMF.pure_map]
  refine congrArg PMF.pure (Eq.trans ?_ (ends_lift g Δ dr _ (waved_get ..) ⟨fun _ _ m => ?_, fun f k e => ?_, fun _ e => ?_⟩))
  · rw [gap_zero Δ (a := b.wave ts msg) (congrFun z _)]
  · cases (List.mem_singleton.1 m :)
  · cases hd.symm.trans e; rfl
  · cases hd.symm.trans e
theorem open_lift (L : Local g pad) (tag : Bool) (ts msg x) (h : ∀ b pool, s.runs[c]? = some b → b.result = some (some pool) → Δ.post b.own.1 = 0) :
    fixed g (State.answer (hooksOf wide tag pad) (.fastSign c ts msg x) (lift Δ dr s)) =
      (fixed g (State.answer (plainHooks wide pad) (.fastSign c ts msg x) s)).map fun y => (y.1, lift Δ dr y.2) := by
  rw [answer_brief, answer_brief, lift_get]
  rcases hb : s.runs[c]? with _ | b
  · exact pure_eq _ _ rfl
  simp only [Option.map_some, show (Δ.run b).result = b.result from rfl]
  rcases hk : b.result with _ | _ | pool
  iterate 2 exact pure_eq _ _ rfl
  have z := h b pool hb hk
  have e : (lift Δ dr s).briefed c b pool ts msg = lift Δ dr (s.briefed c b pool ts msg) := by
    simp only [State.briefed, lift, Gap.state, List.map_append, List.map_set, List.map_cons, List.map_nil,
      gap_zero Δ (a := b.left pool ts) (congrFun z _), gap_zero Δ (a := b.short ts msg) (congrFun z _)]; rfl
  rw [gap_zero Δ (congrFun z _)]
  dsimp only
  by_cases o : s.Opens b pool ts ∧ b.party ∈ b.transcript.task.signers
  swap
  · rw [if_neg o, if_neg (show ¬ ((lift Δ dr s).Opens b pool ts ∧ _) from o)]; exact pure_eq _ _ rfl
  rw [if_pos o, if_pos (show (lift Δ dr s).Opens b pool ts ∧ _ from o), e, show (lift Δ dr s).runs.length = s.runs.length from List.length_map ..]
  exact brief_lift g Δ dr _ L (briefed_get ..) z tag false x _ fun _ _ m => by rw [short_eq] at m; cases (List.mem_singleton.1 m :)
theorem onward_lift (L : Local g pad) (tag : Bool) (x) (h : ∀ b k, s.runs[c]? = some b → s.fast.waits.lookup c = some k →
      Δ.post b.own.1 = 0 ∧ ∀ key share, Ask.store key share ∉ (k r 0).asks g) :
    fixed g (State.answer (hooksOf wide tag pad) (.fastNext c r x) (lift Δ dr s)) =
      (fixed g (State.answer (plainHooks wide pad) (.fastNext c r x) s)).map fun y => (y.1, lift Δ dr y.2) := by
  rw [answer_onward, answer_onward, lift_get, show (lift Δ dr s).fast.waits = s.fast.waits from rfl]
  rcases hb : s.runs[c]? with _ | b
  · exact pure_eq _ _ rfl
  rcases hk : s.fast.waits.lookup c with _ | k
  · exact pure_eq _ _ rfl
  obtain ⟨z, st⟩ := h b k hb hk
  have e : (lift Δ dr s).onward c b r = lift Δ dr (s.onward c b r) := by
    simp only [State.onward, lift, Gap.state, List.map_set, gap_zero Δ (a := b.on r) (congrFun z _)]
  simp only [Option.map_some, gap_zero Δ (congrFun z _), e]
  exact brief_lift g Δ dr _ L (onward_get hb r) z tag false x _ st
theorem briefly_calm {a p y} (h : s'.Briefly g c a p y) (e : s'.tags = s.tags) (e' : s'.fast.drawn = s.fast.drawn) : Calm s Γ w ds y.2 none := by
  obtain ⟨h1, h2⟩ := called_tags (g := g) (s := s') (a := a) p
  unfold State.Briefly at h
  split at h
  · obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    exact ⟨(congrArg FastState.drawn h2).trans e', .inl (h1.trans e)⟩
  · exact h ▸ ⟨(congrArg FastState.drawn h2).trans e', .inl (h1.trans e)⟩
theorem both_le (stays : Stays) (kept : Kept') (hG : G.Ok) (L : Local g pad) (B : Bounds g F F') (good : Good s Γ g w ds) (x : OnlineMove G) (f : x.Reply → β)
    (h : ∀ (Δ : Gap G) dr tag (s₁ : State G), s₁.fast = s.fast → s₁.runs.length = s.runs.length →
      (∀ (c : ℕ) b₁, s₁.runs[c]? = some b₁ → ∃ b, s.runs[c]? = some b ∧ b₁.result = b.result ∧
        (b₁.own.1 = b.own.1) ∧ ((∀ C, (crowds s w ds)[b.own.1]? = some C → s.Fine g C b → ¬ Tests C) → Δ.post b.own.1 = 0)) →
      fixed g (State.answer (hooksOf (fun _ => drawWideMask) tag pad) x (lift Δ dr s₁)) =
        (fixed g (State.answer (plainHooks (fun _ => drawWideMask) pad) x s₁)).map fun y => (y.1, lift Δ dr y.2))
    (calm : ∀ y ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) pad) x s)).support, Calm s Γ w ds y.2 none) :
    avg (unif (Noise G)) (fun n => let z := member s Γ w ds n
      avg (fixed g (State.answer (plainly pad) x z.2.1)) fun r => F (f r.1, z.1, r.2, false)) ≤
    avg (unif (Noise G)) (fun n => let z := ideal s Γ w ds n
      avg (fixed g (State.answer (ideally pad) x z.2.1)) fun r => F' (f r.1, z.1, r.2, false)) + pot s Γ w ds := by
  have one (n tag) := h (coins s Γ w ds n) id tag s rfl rfl fun c b hb =>
    ⟨b, hb, rfl, rfl, fun t => (batch_run (List.mem_of_getElem? hb) good t n).1⟩
  refine le_trans (le_of_eq (congrArg _ (funext fun n => ?_))) ((calm_le stays hG B good _ (fun y hy =>
    ⟨((kept G g hG).2 _ _ _ good.well).2.2.2 x _ pad L.1 y hy, calm y hy⟩) f).trans_eq (congrArg (· + _) (congrArg _ (funext fun n => ?_))))
  · have two := h (realGap s Γ (crowds s w ds) n) (fun _ => []) false (lift (coins s Γ w ds n) id s) rfl (List.length_map ..) fun c b₁ hb => by
      obtain ⟨b, h0, rfl⟩ := Option.map_eq_some_iff.1 ((lift_get _ id s c).symm.trans hb)
      exact ⟨b, h0, rfl, rfl, fun t => (batch_run (List.mem_of_getElem? h0) good t n).2⟩
    show avg (fixed g (State.answer (hooksOf _ false pad) x (lift (realGap s Γ (crowds s w ds) n) (fun _ => []) (lift (coins s Γ w ds n) id s)))) _ = _
    rw [two, ← hooksOf_plain, one n false, Up.mean_map, Up.mean_map]; rfl
  · show _ = avg (fixed g (State.answer (hooksOf _ true pad) x (lift (coins s Γ w ds n) id s))) _
    rw [one n true, Up.mean_map]; rfl
theorem laters_of (stays : Stays) (turns : Turns) (blinds : Blinds) (draws : Draws) (bumps : Bumps) (truth : Truth) (kept : Kept') : Laters := by
  intro G β g pad F F' s Γ w ds x f hG L B good
  by_cases bad : Bad s Γ w ds
  · exact bad_le bad _ (fun n => Up.mean_le _ fun _ _ => B.one _) _
  cases x with
  | ora z => exact both_le stays kept hG L B good _ f (fun _ _ _ _ _ _ _ => pure_eq _ _ rfl) fun y hy =>
      (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
  | look =>
    refine both_le stays kept hG L B good _ f (fun Δ _ _ s₁ _ _ _ => pure_eq _ _ ?_) fun y hy => (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
    simp only [lift, Gap.state, List.map_map]; rfl
  | peek c r =>
    refine both_le stays kept hG L B good _ f (fun Δ dr tag s₁ _ _ _ => ?_) fun y hy => ?_
    · rw [fixed_peek_of g (fun _ => rfl), fixed_peek, PMF.pure_map,
        peeked_eq (s := s₁) (s' := lift Δ dr s₁) (by rw [lift_get, Option.isSome_map]) rfl]
    · rw [fixed_peek] at hy; exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
  | next c r p => exact next_le stays turns blinds draws bumps truth kept hG B good bad f
  | sign c ts msg =>
    refine both_le stays kept hG L B good _ f (fun Δ _ tag s₁ _ _ h => wave_lift tag ts msg fun b₁ pool hb hk => ?_) fun y hy => ?_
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
      obtain ⟨C, hC, fine⟩ := good.well.tidy.runs b (List.mem_of_getElem? hb)
      exact hy ▸ calm_ends (a := b.wave ts msg) (s₁ := s.waved c b pool ts msg) good (List.mem_of_getElem? hC) rfl rfl (fine.under.1.cons _)
        fun _ _ _ _ t => absurd t (kept_batch fine hk)
  | fastSign c ts msg x =>
    refine both_le stays kept hG L B good _ f (fun Δ _ tag s₁ _ _ h => open_lift L tag ts msg x fun b₁ pool hb hk => ?_) fun y hy => ?_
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
    refine both_le stays kept hG L B good _ f (fun Δ _ tag s₁ sd _ h => onward_lift L tag x fun b₁ k hb hk => ?_) fun y hy => ?_
    · obtain ⟨b, hb', -, e', z⟩ := h c b₁ hb
      obtain ⟨a, ha, C, hC, ⟨-, S, key, K, ht, hd⟩, -⟩ := good.well.shorts.waits c k (mem_lookup (sd ▸ hk))
      obtain rfl := Option.some.inj (hb'.symm.trans ha)
      obtain ⟨C', hC', fine⟩ := good.well.tidy.runs b (List.mem_of_getElem? hb')
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      refine ⟨e' ▸ z fun C' h' _ t => t (by rw [← Option.some.inj (hC.symm.trans h'), ht]), fun key' share m => ?_⟩
      rw [Crowd.brief_next fine.under.1 hd] at m
      rcases Crowd.brief_asks _ m with h | ⟨-, h⟩ <;> cases h
    · rw [answer_onward] at hy
      split at hy
      · rename_i a k ha _; exact briefly_calm (briefly_of g _ L.1 (onward_get ha r) x _ y hy) rfl rfl
      · exact (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨rfl, .inl rfl⟩
end MoulinHelped.Adaptive.Tags
