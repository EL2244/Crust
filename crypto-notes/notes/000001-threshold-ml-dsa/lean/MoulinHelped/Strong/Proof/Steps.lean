import MoulinHelped.Strong.Proof.Link
import MoulinHelped.Strong.Proof.TightShort
/-! # Each move keeps the meaning of the list -/
open Common Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (KeyState)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {B : List (ℕ × Bytes)}

theorem short_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (h : Booked ds s (l, B)) {C : Crowd G} {S key K}
    (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) {s₁ : State G} (Y : Tight.Sided g s₁ (w.crowds ds) γ l) {c : ℕ} {a} (ha : s₁.runs[c]? = some a) (na : a.own.1 = C.no)
    (u : C.Under a.transcript) (sh : C.Short a.transcript) (x : Vals) (z : Response G × State G) (gr : Grows s z.2) (W' : Well w g z.2 ds)
    (hz : z ∈ (fixed g (State.fastSettle midHooks c x (C.brief g a.party a.transcript key) s₁)).support) :
    ∀ r ∈ (onBook G.caps g (State.fastSettle hooks c x (C.brief g a.party a.transcript key) (s₁.less γ l)) (l, B)).support, Booked ds z.2 r.2 := by
  intro r hr
  have h' := h.grow (List.prefix_refl _) gr
  rcases brief_support x _ _ (less_get ha) r hr with e | ⟨f, k, hf, y, hy, e⟩
  · exact e ▸ h'
  rcases pad_support (a := a.less γ) (u.t.trans ht) f x _ y hy with e' | ⟨⟨holds, last⟩, y', hy', e'⟩
  · exact e ▸ e' ▸ h'
  obtain ⟨st, hd⟩ := UpBrief.brief_cases (g := g) (C := C) (i := a.party) (d := a.transcript) (key := key)
  obtain ⟨h3, h6, k', hd⟩ := hd.resolve_left (by rw [hf]; nofun)
  obtain ⟨rfl, rfl⟩ := PartySteps.send.inj (hf.symm.trans hd)
  set P := C.brief g a.party a.transcript key
  set f := C.briefSent g a.party a.transcript key with hfe
  rw [show (s₁.less γ l).called g (a.less γ) P = (s₁.called g a P).less γ l from less_foldl _ _ fun k share m => absurd m (st k share)] at holds last hy'
  rw [fixed_brief g (fun _ => rfl) x P s₁ ha, hd] at hz
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  change v ∈ (fixed g (State.ideal a f x _)).support at hv
  rw [UpBrief.fixed_ideal, if_pos (by exact holds)] at hv
  obtain ⟨u', -, ev⟩ := (PMF.mem_support_map_iff ..).1 hv
  have lt : c < v.2.runs.length := by rw [← ev]; show c < (s₁.called g a P).runs.length; rw [called_runs]; exact (List.getElem?_eq_some_iff.1 ha).1
  have mem : { a with log := (f, { sum := v.1 }) :: a.log } ∈ (v.2.flew c a f k v.1).2.runs := List.mem_of_getElem? (List.getElem?_set_self lt)
  have mk : (v.2.flew c a f k v.1).2.fast.marks.map (·.1) = (a.party, a.transcript) :: (s₁.called g a P).fast.marks.map (·.1) := by rw [← ev]; rfl
  have dn : (v.2.flew c a f k v.1).2.Done a.transcript := UpBrief.done_of mk last
  have Y₂ : Tight.Sided g (s₁.called g a P) (w.crowds ds) γ l := Y.rise (foldl_did_side _ _) .refl ⟨rfl, rfl, rfl⟩
  have A : UpBrief.At g w (v.2.flew c a f k v.1).2 (s₁.called g a P) ds C key a _ S K := ⟨W', hC, ht, ⟨mem, na, sh⟩, ⟨rfl, rfl, rfl⟩, by
    show _ = (v.2.runs.set c { a with log := (f, { sum := v.1 }) :: a.log }).map _
    rw [show v.2.runs = (s₁.called g a P).runs from ev ▸ rfl]
    exact (map_set_same (a := a) _ (by rwa [called_runs]) (by rfl)).symm, Y₂.extra.1⟩
  have dn₀ : (v.2.flew c a f k v.1).2.Done (a.transcript.upto (C.len + 3)) := by
    rcases h3.eq_or_lt with e | lt
    exacts [by rw [e, Crowd.upto_at u]; exact dn, UpBrief.done_upto W' hC dn u (by decide) lt]
  rw [calls_eq, onBook_map, PMF.mem_support_map_iff] at hy'
  obtain ⟨y'', hy'', rfl⟩ := hy'
  rw [show (a.less γ).transcript = a.transcript from rfl, show (a.less γ).own.1 = C.no from na, u.t] at hy''
  rw [e, e']
  refine calls_noted hG W W' J hC ht h' u h3 (fun j hj => .inr (dn₀ j hj)) ((W'.tidy.fine hC mem na).spent S key K ht sh.1)
    ⟨_, mem, na, rfl, List.drop_suffix _ _, _, List.mem_cons_self, rfl⟩ ?_ ?_ ?_ y'' hy''
  all_goals
    rw [hfe]; unfold Crowd.briefSent
    obtain e | e | e | e : C.at a.transcript = 3 ∨ C.at a.transcript = 4 ∨ C.at a.transcript = 5 ∨ C.at a.transcript = 6 := by omega
  all_goals rw [e]
  any_goals first | (intro _ _ h; cases h; done) | (intro _ h; cases h; done)
  · intro _ _ _
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, UpBrief.past_rep u (by omega), e]; exact ⟨rfl, rfl⟩
  · rintro _ ⟨⟩
    refine ⟨rfl, fun τ hτ => ?_⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hτ
    exact (UpBrief.live'_ts (UpBrief.mem_live' hc)).1
  · rintro _ ⟨⟩ τ v hv
    change (if Tight.Fine g C key _ a.transcript τ then gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ else none) = some v at hv
    split_ifs at hv with fine
    have lv : τ ∈ C.live' g a.transcript key := by_contra fun n => by rw [gvOf, List.idxOf?_eq_none_iff.2 n] at hv; cases hv
    have hτ := (UpBrief.live'_ts lv).1
    refine ⟨hτ, by rw [if_pos sh.2]; exact ⟨rfl, dn, _, rfl, hv⟩, fun k₀ hk T hT mu w' q c₀ y₀ st => ?_⟩
    have cl := (A.clear' Y₂ e (A.done mk dn (by decide) (by omega)) (A.done mk dn (by decide) (by omega)) (idxOf?_get lv).2 ((A.fine Y₂ e lv).1 fine)).2
    obtain ⟨σ', π, -, H⟩ := J.batch hC ht
    obtain ⟨k₁, a', T', hT', H⟩ := H.tries τ ((UpBrief.tries_le W' hC mem na sh).1 τ hτ)
    cases Eq.trans (Eq.symm hk) a'
    cases Eq.trans (Eq.symm hT) hT'
    obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ st
    have hc := (UpBrief.shut_pre W' hC mem na sh (cm.elim (fun c => absurd (c.more gr.1) (UpBrief.not_came W' hC mem na sh (by decide) hτ))
      fun ⟨d, u, dn, r⟩ => ⟨d, u, fun j hj => gr.2.2.1 _ _ (dn j hj), r⟩) hτ).2.2
    rw [UpBrief.c'_pre (a.transcript.pre_upto _) (Crowd.at_upto (by omega)).ge] at hc
    rw [cl, hc, Option.getD_some, H.gvTrue, ← hy] at hv
    exact (Option.some.inj hv).symm
theorem next_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (h : Booked ds s (l, B)) (c : ℕ) (γ₀ y) :
    ∀ r ∈ (onBook G.caps g (State.answer Sim.hooks (.next c γ₀ y) (s.less γ l)) (l, B)).support,
      ∀ z ∈ (fixed g (State.answer midHooks (.next c γ₀ y) s)).support, Booked ds z.2 r.2 := by
  intro r hr z hz
  have gr := grows_answer _ z hz
  have h' := h.grow (List.prefix_refl _) gr
  have still {β : Type} {y : β} {r : β × Kept} (hr : r ∈ (onBook G.caps g (pure y) (l, B)).support) : Booked ds z.2 r.2 :=
    (PMF.mem_support_pure_iff ..).1 hr ▸ h'
  have keep (st) := ((kept_holds G g hG).2 w s ds W).2.2.2 (.next c γ₀ y) _ _ (fits_ideal g) z (mid_still _ st ▸ hz)
  rw [answer_next] at hr hz
  cases ha : s.runs[c]? with
  | none => rw [less_runs, List.getElem?_map, ha] at hr; exact still hr
  | some a =>
    rw [less_get ha] at hr
    rw [ha] at hz
    change r ∈ (onBook G.caps g (match a.take s.tags _ γ₀ y with | none => _ | some (.inl x) => _ | some (.inr P) => _) _).support at hr
    dsimp only at hz
    rcases hx : a.take s.tags (fun _ => False) γ₀ y with _ | x | P <;> rw [hx] at hr hz
    · exact still hr
    · exact still hr
    dsimp only at hr hz
    have hm := List.mem_of_getElem? ha
    obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
    rcases (truth G g s _ hG W.tidy a hm C hC).1 γ₀ y P hx with rfl | ⟨rfl, re⟩
    · exact still hr
    change s.Reached C a.party (a.took γ₀).transcript at re
    change z ∈ (fixed g (State.settle _ _ (C.flow g a.party (a.took γ₀).transcript) _)).support at hz
    change r ∈ (onBook G.caps g (State.settle _ _ (C.flow g a.party (a.took γ₀).transcript) _) _).support at hr
    set d := (a.took γ₀).transcript with hd
    by_cases hb : C.t matches .batch ..
    swap; · exact settle_plain (put_get (less_get ha) _) (fun _ _ _ => .inl (by rwa [show ((a.less γ).took γ₀).transcript.task = C.t from re.under.t])) h' r hr
    obtain ⟨S, key, K, ht⟩ : ∃ S key K, C.t = .batch S key K := by
      rcases ht : C.t with _ | _ | _ <;> rw [ht] at hb
      exacts [absurd hb Bool.false_ne_true, ⟨_, _, _, rfl⟩, absurd hb Bool.false_ne_true]
    rcases settle_support _ _ (put_get (less_get ha) _) r hr with e | ⟨f, k, hf, y', hy', e⟩
    · exact e ▸ h'
    have kind : f.step = .other ∨ (C.at d = 4 ∧ ∃ A img, f.step = .w A img) ∨ (C.at d = 6 ∧ f.step = .testValue (C.c g d key)) ∨
        C.at d = 7 ∧ f.step = .accept (gvOf (C.live g d key) (C.gv g d key)) := by
      have does := Crowd.does_fly hf
      generalize (C.flow g a.party d).asks g = L at does
      cases does with
      | wave4 h e => exact .inr (.inl ⟨e, _, _, rfl⟩)
      | wave6 h e => cases h.symm.trans ht; exact .inr (.inr (.inl ⟨e, rfl⟩))
      | wave7 h e => cases h.symm.trans ht; exact .inr (.inr (.inr ⟨e, rfl⟩))
      | tag h => exact absurd hb h
      | _ => exact .inl rfl
    rcases kind with e' | kind
    · exact e ▸ calm_keeps (calm_before _ _ _ (.inr e')) h' y' hy'
    have nt : ¬ f.step matches .tag .. := by rcases kind with ⟨-, _, _, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact Bool.false_ne_true
    have h4 : 4 ≤ C.at d := by omega
    have W' := keep fun c' r' x' a' Q e₁ e₂ e₃ f' k' e₄ n of x₁ y₁ e₅ => by
      cases e₁; cases ha.symm.trans e₂; cases hx.symm.trans e₃; cases hf.symm.trans e₄; exact absurd (by rw [e₅]) nt
    rw [UpTag.settle_still (put_get ha _) fun f' k' n of x₁ y₁ e₄ e₅ => by cases hf.symm.trans e₄; exact absurd (by rw [e₅]) nt,
      PMF.mem_support_pure_iff] at hz
    have mem : ((a.took γ₀).send f (f.body a.own.2) k ((s.put c (a.took γ₀)).called g (a.took γ₀) (C.flow g a.party d)).tags).1 ∈ z.2.runs := by
      rw [hz, State.ends]; erw [hf]
      exact List.mem_of_getElem? (List.getElem?_set_self (by rw [called_runs]; exact (List.getElem?_eq_some_iff.1 (put_get ha _)).1))
    rw [before_batch (a := (a.less γ).took γ₀) (re.under.t.trans ht) nt, onBook_map, PMF.mem_support_map_iff] at hy'
    obtain ⟨y'', hy'', rfl⟩ := hy'
    rw [show ((a.less γ).took γ₀).transcript = d from rfl, show ((a.less γ).took γ₀).own.1 = C.no from hn, re.under.t] at hy''
    rw [e]
    refine calls_noted hG W W' J hC' ht h' re.under (by omega) (fun j hj => .inl ?_) ((W'.tidy.fine hC' mem hn).spent S key K ht ⟨hb, by exact le_of_lt h4⟩)
      ⟨_, mem, hn, rfl, List.drop_suffix _ _, _, List.mem_cons_self, rfl⟩ (fun A img e => ?_) (fun cs e => ⟨rfl, fun τ hτ => ?_⟩) (fun tv e τ v hv => ?_) y'' hy''
    · exact (W.tidy.wave_run hC' hb re h4 (sdiff_subset_sdiff C.t.keepers_old Subset.rfl (by rwa [Transcript.upto_t, re.under.t] at hj))).1.more gr.1
    · rcases kind with ⟨h4, -⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
      · rw [re.under.opening h4]; exact ⟨rfl, rfl⟩
      all_goals cases e.symm.trans e'
    · rcases kind with ⟨-, _, _, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ <;> cases e.symm.trans e'
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hτ
      exact live_ts (mem_live hc)
    · rcases kind with ⟨-, _, _, e'⟩ | ⟨-, e'⟩ | ⟨h7, e'⟩ <;> cases e.symm.trans e'
      have lv : τ ∈ C.live g d key := by_contra fun n => by rw [gvOf, List.idxOf?_eq_none_iff.2 n] at hv; cases hv
      have hτ := live_ts lv
      refine ⟨hτ, by rw [if_neg fun f => re.long ⟨⟨hb, by omega⟩, f⟩], fun k₀ hk T hT mu w' q c₀ y₀ st => ?_⟩
      obtain ⟨σ', π, -, H⟩ := J.batch hC' ht
      obtain ⟨k₁, a', T', hT', H⟩ := H.tries τ (told_of_ts ht re hτ (by omega))
      cases Eq.trans (Eq.symm hk) a'
      cases Eq.trans (Eq.symm hT) hT'
      obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ st
      obtain ⟨d', e', -, hc⟩ := came_same hG W.tidy hC' ht re h4 hτ (by decide) (cm.resolve_right (not_shut hG W hC' ht re h4 hτ _ _))
      rw [Crowd.gv, gvOf_live lv, ← Crowd.c_congr g key e', hc, Option.getD_some, H.gvTrue, ← hy] at hv
      exact (Option.some.inj hv).symm
theorem answer_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (Y : Tight.Sided g s (w.crowds ds) γ l) (h : Booked ds s (l, B))
    (x : OnlineMove G) : ∀ r ∈ (onBook G.caps g (State.answer hooks x (s.less γ l)) (l, B)).support,
      ∀ z ∈ (fixed g (State.answer midHooks x s)).support, Booked ds z.2 r.2 := by
  intro r hr z hz
  have gr := grows_answer x z hz
  have h' := h.grow (List.prefix_refl _) gr
  have still {β : Type} {y : β} {r : β × Kept} (hr : r ∈ (onBook G.caps g (pure y) (l, B)).support) : Booked ds z.2 r.2 :=
    (PMF.mem_support_pure_iff ..).1 hr ▸ h'
  have keep (st) := ((kept_holds G g hG).2 w s ds W).2.2.2 x _ _ (fits_ideal g) z (mid_still x st ▸ hz)
  cases x with
  | ora y => exact calm_keeps (p := State.answer hooks (.ora y) _) ⟨trivial, fun _ => trivial⟩ h' r hr
  | look => exact still hr
  | peek c y =>
    rw [Tight.answer_hooks (.peek c y) _ (by simp), answer_peek] at hr; split at hr
    exacts [calm_keeps (tidy_map' (calm_peek ..) fun _ _ => trivial) h' r hr, still hr]
  | next c γ₀ y => exact next_noted hG W J h c γ₀ y r (by rwa [Tight.answer_hooks (.next c γ₀ y) _ (by simp)] at hr) z hz
  | sign c ts msg =>
    rw [Tight.answer_hooks (.sign c ts msg) _ (by simp), answer_wave] at hr; split at hr
    · exact still hr
    · split at hr
      · split_ifs at hr
        · exact settle_plain (waved_get ..) (fun f k e => .inr (by cases e; rfl)) h' r hr
        · exact still hr
      · exact still hr
  | fastSign c ts msg x =>
    have W' := keep nofun
    rw [answer_brief] at hr hz
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha] at hr; exact still hr
    | some a =>
      rw [less_get ha] at hr
      rw [ha] at hz
      change r ∈ (onBook G.caps g (match a.result with | some (some pool) => _ | _ => _) _).support at hr
      dsimp only at hz
      rcases hk : a.result with _ | _ | pool <;> rw [hk] at hr hz
      · exact still hr
      · exact still hr
      change r ∈ (onBook G.caps g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _) _).support at hr
      dsimp only at hz
      split_ifs at hr hz with ho
      swap; · exact still hr
      obtain ⟨C, hC, F⟩ := W.tidy.runs a (List.mem_of_getElem? ha)
      obtain ⟨-, h2, -, S, key, K, ht, k1, k2, k3, k4, -⟩ := F.kept pool hk
      obtain ⟨e, a3, sh⟩ := UpBrief.brief_open (i := a.party) (msg := msg) F.under.1 h2 k1 k2 k3 k4 ho.1.2.2.1
      have wv : (s.less γ l).briefed c (a.less γ) pool ts msg = (s.briefed c a pool ts msg).less γ l := by
        simp only [State.briefed, State.less, List.map_append, List.map_set]; rfl
      change r ∈ (onBook G.caps g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _) _).support at hr
      rw [e] at hz
      rw [e, wv, less_runs, List.length_map] at hr
      exact short_noted (a := a.short ts msg) (s₁ := s.briefed c a pool ts msg) hG W J h (W.tidy.at_no hC) ht (Y.rise rfl .refl ⟨rfl, rfl, rfl⟩) (briefed_get ..) (W.tidy.no_eq hC).symm (F.under.1.cons _)
        ⟨⟨by rw [ht], a3.ge⟩, sh⟩ x z gr W' hz r hr
  | fastNext c γ₀ x =>
    have W' := keep nofun
    rw [answer_onward] at hr hz
    rw [show (s.less γ l).fast.waits = s.fast.waits from rfl] at hr
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha] at hr; exact still hr
    | some a =>
      rw [less_get ha] at hr
      cases hw : s.fast.waits.lookup c with
      | none => rw [hw] at hr; exact still hr
      | some k =>
        rw [ha, hw] at hz
        rw [hw] at hr
        obtain ⟨a', ha', C, hC, ⟨sh, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (pair_of_lookup hw)
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        have u := (W.tidy.fine (W.tidy.at_no hC) (List.mem_of_getElem? ha) (W.tidy.no_eq hC).symm).under.1
        have hon : (s.less γ l).onward c (a.less γ) γ₀ = (s.onward c a γ₀).less γ l := by
          simp only [State.onward, State.less, List.map_set]; rfl
        dsimp only at hr hz
        rw [UpBrief.brief_next u hd] at hz
        rw [UpBrief.brief_next u hd, hon] at hr
        exact short_noted (a := a.on γ₀) (s₁ := s.onward c a γ₀) hG W J h (W.tidy.at_no hC) ht (Tight.sided_waits Y rfl) (onward_get ha γ₀) (W.tidy.no_eq hC).symm (u.cons γ₀)
          ⟨sh.1.of_pre (a.transcript.pre_cons γ₀), (congrArg (·.fast) (Crowd.rep_pre (a.transcript.pre_cons γ₀) sh.1.2 (by decide))).symm.trans sh.2⟩
          x z gr W' hz r hr
end MoulinHelped.Strong
