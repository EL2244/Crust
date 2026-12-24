import MoulinHelped.Adaptive.Proof.LinkLiftBlind
/-! # Moves at the runs of honest parties, in the state and in a member -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Tags (lift pure_eq)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {h : Held G} {Φ : Fam G} {u : Noise G} {C : Crowd G}
  {a : OnlineRun G} {Δ : Tags.Gap G} {wide : Bool → X Vals} {pad : Pad G} {c : ℕ}

theorem wave_lift (ts msg) (z : ∀ b pool, s.runs[c]? = some b → b.result = some (some pool) → Δ.post b.own.1 b.party = 0) :
    fixed g (State.answer (plainHooks wide pad) (.sign c ts msg) (lift Δ id s)) =
      (fixed g (State.answer (plainHooks wide pad) (.sign c ts msg) s)).map fun y => (y.1, lift Δ id y.2) := by
  rw [answer_wave, answer_wave, Tags.lift_get]
  rcases hb : s.runs[c]? with _ | b
  · exact pure_eq _ _ rfl
  simp only [Option.map_some, show (Δ.run b).result = b.result from rfl]
  rcases hk : b.result with _ | _ | pool
  iterate 2 exact pure_eq _ _ rfl
  replace z := z b pool hb hk
  have e : (lift Δ id s).waved c b pool ts msg = lift Δ id (s.waved c b pool ts msg) := by
    simp only [State.waved, lift, Tags.Gap.state, List.map_append, List.map_set, List.map_cons, List.map_nil,
      Tags.gap_zero Δ (a := b.left pool ts) z, Tags.gap_zero Δ (a := b.wave ts msg) z]; rfl
  rw [Tags.gap_zero Δ z]
  dsimp only
  by_cases o : s.Opens b pool ts
  swap
  · rw [if_neg o, if_neg (show ¬ (lift Δ id s).Opens b pool ts from o)]; exact pure_eq _ _ rfl
  rw [if_pos o, if_pos (show (lift Δ id s).Opens b pool ts from o)]
  have hd : PartySteps.head g ((fun _ => (none : Option ReadyBatch)) <$> signing b.transcript.task b.party pool ts msg) = .send { echo := b.transcript.task.parties } _ := rfl
  have len : (lift Δ id s).runs.length = s.runs.length := List.length_map ..
  rw [fixed_settle g wide _ _ (waved_get ..), fixed_settle g wide _ _ (waved_get ..), e, len, PMF.pure_map]
  refine congrArg PMF.pure (Eq.trans ?_ (Tags.ends_lift g Δ id _ (waved_get ..) ⟨fun _ _ m => ?_, fun f k e => ?_, fun _ e => ?_⟩))
  · rw [Tags.gap_zero Δ (a := b.wave ts msg) z]
  · cases (List.mem_singleton.1 m :)
  · cases hd.symm.trans e; rfl
  · cases hd.symm.trans e
theorem next_lift {r o} (bl : ∀ a P, s.runs[c]? = some a → a.take s.tags (fun _ => False) r o = some (.inr P) → Tags.Blind g Δ (a.took r) P) :
    fixed g (State.answer (plainHooks wide pad) (.next c r o) (lift Δ id s)) =
      (fixed g (State.answer (plainHooks wide pad) (.next c r o) s)).map fun y => (y.1, lift Δ id y.2) := by
  rw [Tags.fixed_next, Tags.fixed_next, Tags.next_lift g Δ id s bl]; exact pure_eq _ _ rfl
theorem enter_lift (e : Entry G) (o : OutputShares) (run : ∀ x, Entry.run { e with out := o } (lift Δ id s) x = Δ.run (e.run s x))
    (bl : ∀ x, Tags.Blind g Δ (e.run s x) e.flow) : fixed g (State.enter (plainHooks wide pad) { e with out := o } (lift Δ id s)) =
      (fixed g (State.enter (plainHooks wide pad) e s)).map fun y => (y.1, lift Δ id y.2) := by
  rw [enter_eq, enter_eq, fixed_bind, fixed_bind, PMF.map_bind]
  refine congrArg₂ PMF.bind rfl (funext fun x => ?_)
  rw [fixed_settle g wide _ _ (add_get ..), fixed_settle g wide _ _ (add_get ..), run, show (lift Δ id s).runs.length = s.runs.length from List.length_map ..,
    PMF.pure_map]
  refine congrArg PMF.pure (Eq.trans ?_ (Tags.ends_lift g Δ id _ (add_get ..) (bl x)))
  simp only [State.add, lift, Tags.Gap.state, List.map_append, List.map_cons, List.map_nil]; rfl

theorem ready_batch (W : Well w g s ds) {b : OnlineRun G} {pool} (hb : b ∈ s.runs) (hk : b.result = some (some pool)) :
    ∃ C, (w.crowds ds)[b.own.1]? = some C ∧ b.transcript.task = C.t ∧ ∃ S key K, C.t = .batch S key K := by
  obtain ⟨C, hC, F⟩ := W.tidy.runs b hb
  obtain ⟨-, -, -, S, key, K, ht, -⟩ := F.kept pool hk
  exact ⟨C, hC, F.under.1.t, S, key, K, ht⟩
variable (hG : G.Ok) (W : Well w g h.s ds) (M : Members g w ds Φ h)
include W M in
theorem ready_zero {b : OnlineRun G} {pool} (hb : h.s.runs[c]? = some b) (hk : b.result = some (some pool)) : (Fam.gap w Φ u).post b.own.1 = 0 := by
  obtain ⟨C, hC, -, S, key, K, ht⟩ := ready_batch W (List.mem_of_getElem? hb) hk
  exact M.post_zero hC (by simp [ht])
include hG W M in
theorem answer_lift (x : OnlineMove G) (still : Still g w h.s ds (· ∈ Φ.shut) x) :
    fixed g (State.answer (plainHooks wide State.ideal) x ((Fam.gap w Φ u).state h.s)) =
      (fixed g (State.answer (plainHooks wide State.ideal) x h.s)).map fun y => (y.1, (Fam.gap w Φ u).state y.2) := by
  have L := (Tags.locals G g).2
  cases x with
  | ora z => exact pure_eq _ _ rfl
  | look =>
    refine pure_eq _ _ ?_
    simp only [Tags.Gap.state, List.map_map]; rfl
  | peek c r =>
    rw [fixed_peek, fixed_peek, PMF.pure_map, peeked_eq (s := h.s) (s' := (Fam.gap w Φ u).state h.s) (by rw [Tags.state_get, Option.isSome_map]) rfl]
  | next c r o =>
    refine next_lift fun a P ha tk => ?_
    have hm := List.mem_of_getElem? ha
    obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
    rcases (truth G g h.s _ hG W.tidy a hm C hC).1 r o P tk with rfl | ⟨rfl, re⟩
    · exact Tags.blind_fail g _
    · have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := (W.tidy.fine hC' hm hn).under.1.at_cons r
      exact M.blind (a := a.took r) W hC' hn (fun e => by omega) fun hb op =>
        M.early hG W hC' re hb op fun e => op (still c r o a C rfl ⟨⟨ha, hC⟩, tk, re, hb, e⟩)
  | sign c ts msg => exact wave_lift ts msg fun b pool hb hk => congrFun (ready_zero W M hb hk) _
  | fastSign c ts msg x => exact Tags.open_lift (Δ := Fam.gap w Φ u) (dr := id) (s := h.s) (wide := wide) L false ts msg x fun b pool hb hk => ready_zero W M hb hk
  | fastNext c r x =>
    refine Tags.onward_lift (Δ := Fam.gap w Φ u) (dr := id) (s := h.s) (wide := wide) L false x fun b k hb hk => ?_
    obtain ⟨a, ha, C, hC, ⟨-, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (pair_of_lookup hk)
    obtain rfl := Option.some.inj (hb.symm.trans ha)
    obtain ⟨C', hC', fine⟩ := W.tidy.runs b (List.mem_of_getElem? hb)
    obtain rfl := Option.some.inj (hC.symm.trans hC')
    refine ⟨M.post_zero hC (by simp [ht]), fun key' share m => ?_⟩
    rw [Crowd.brief_next fine.under.1 hd] at m
    rcases Crowd.brief_asks _ m with h | ⟨-, h⟩ <;> cases h
theorem briefly_tags {P y} (h : s.Briefly g c a P y) : y.2.tags = s.tags := by
  have t := (Tags.called_tags (g := g) (s := s) (a := a) P).1
  unfold State.Briefly at h
  split at h
  · obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    exact t
  · exact h ▸ t
theorem ends_new {P} {τ : Tag G} (m : τ ∈ (s.ends g c a P).2.tags) : τ ∈ s.tags ∨ (∃ f k, P.head g = .send f k) ∧ τ.2.1 = a.transcript := by
  rcases (Tags.ends_tags (g := g) (s := s) (a := a) c P).2 with e | ⟨f, k, hf, -, e⟩ <;> rw [e] at m
  · exact .inl m
  · exact (List.mem_cons.1 m).symm.imp_right fun e => ⟨⟨f, k, hf⟩, by rw [e]⟩
include hG W in
theorem answer_tags {shut : ℕ → Prop} (x : OnlineMove G) (still : Still g w h.s ds shut x) :
    ∀ y ∈ (fixed g (State.answer (plainHooks wide State.ideal) x h.s)).support, ∀ τ ∈ y.2.tags,
      τ ∈ h.s.tags ∨ ∀ C ∈ w.crowds ds, C.t matches .reshare .. → C.Under τ.2.1 → C.at τ.2.1 = C.lag 4 → shut C.no := by
  have same {β : Type} {r : β} {s' : State G} (e : s'.tags = h.s.tags) : ∀ y ∈ (fixed g (pure (r, s') : X _)).support, ∀ τ ∈ y.2.tags,
      τ ∈ h.s.tags ∨ ∀ C ∈ w.crowds ds, C.t matches .reshare .. → C.Under τ.2.1 → C.at τ.2.1 = C.lag 4 → shut C.no := fun y hy τ m => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hy; rw [hy, e] at m; exact .inl m
  cases x with
  | ora z => exact same rfl
  | look => exact same rfl
  | peek c r => rw [fixed_peek]; exact same rfl
  | next c r o =>
    rw [answer_next]; split
    · exact same rfl
    rename_i a ha
    split
    · exact same rfl
    · exact same rfl
    rename_i P tk
    intro y hy τ m
    rw [fixed_settle g wide _ _ (put_get ha _), PMF.mem_support_pure_iff] at hy
    subst hy
    refine (ends_new (s := h.s.put c (a.took r)) m).imp_right fun ⟨⟨f, k, hf⟩, e⟩ C' hC' hb un four => ?_
    have hm := List.mem_of_getElem? ha
    obtain ⟨C, hC, hC₁, hn, -⟩ := W.crowd hm
    rcases (truth G g h.s _ hG W.tidy a hm C hC).1 r o P tk with rfl | ⟨rfl, re⟩
    · cases hf
    · rw [e] at un four
      obtain rfl := Hand.crowd_unique W.tidy hC' (List.mem_of_getElem? hC) un re.under
      exact still c r o a _ rfl ⟨⟨ha, hC⟩, tk, re, hb, four⟩
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same rfl
    rename_i b hb
    split
    swap
    · exact same rfl
    rename_i pool hk
    split_ifs
    swap
    · exact same rfl
    intro y hy τ m
    rw [fixed_settle g wide _ _ (waved_get ..), PMF.mem_support_pure_iff] at hy
    subst hy
    refine (ends_new (s := h.s.waved c b pool ts msg) m).imp_right fun ⟨_, e⟩ C' _ hb' un _ => ?_
    obtain ⟨C, -, t, S, key, K, ht⟩ := ready_batch W (List.mem_of_getElem? hb) hk
    rw [← un.t, e, show (b.wave ts msg).transcript.task = _ from t.trans ht] at hb'
    cases hb'
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same rfl
    · split
      · split_ifs
        exacts [fun r hr _ m => .inl (briefly_tags (briefly_of g wide (fits_ideal g) (briefed_get ..) x _ r hr) ▸ m :), same rfl]
      · exact same rfl
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy _ m => .inl (briefly_tags (briefly_of g wide (fits_ideal g) (onward_get ha r) x _ y hy) ▸ m :)
    · exact same rfl
end MoulinHelped.Adaptive.Link
