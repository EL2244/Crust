import MoulinUnaided.Proof.Whole.Channels.AfterLift
import MoulinUnaided.Whole.Commit.CheckKeys
open MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (Ora X)
open MoulinUnaided.Whole.CheckLayer (Reading valued up upMember upWave ups_inj Agrees)
variable {G : Setup} (β : ℕ → Reading G) {s : State G} {r : ℕ} {j : Party G} {u : Run G}

theorem upTag_inj : Injective (upTag β) := fun a b e => by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [upTag, CheckLayer.upTag, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, e, rfl⟩ := e
  rw [ups_inj _ e]
theorem tagged_lift {P L x} : (lift β s).Tagged P r (L.map (up (β r))) x ↔ s.Tagged P r L x :=
  forall₂_congr fun i _ => List.mem_map_of_injective (a := (i, r, L, x i)) (upTag_inj β)
theorem lift_put (a : PartyRun G) : lift β (s.put r j a) = (lift β s).put r j (upMember (β r) a) := by
  have : (fun r' j' => upMember (β r') (update s.place r (update (s.place r) j a) r' j')) =
      update (fun r j => upMember (β r) (s.place r j)) r (update (fun j => upMember (β r) (s.place r j)) j (upMember (β r) a)) := by
    funext r' j'
    by_cases e : r' = r
    · subst e; simp only [update_self]; exact apply_update (fun _ => upMember (β r')) _ _ _ _
    · simp only [update_of_ne e]
  simp only [lift, State.put, this]
theorem lift_echo (a : PartyRun G) (x) : lift β (s.echo r j a x) = (lift β s).echo r j (upMember (β r) a) x :=
  congrArg (fun t : State G => { t with tags := (j, r, a.seen.map (up (β r)), x) :: s.tags.map (upTag β) }) (lift_put β a)
theorem lift_store (L key) : lift β (s.store r j L key) = (lift β s).store r j (L.map (up (β r))) key :=
  congrArg (fun t : State G => { t with stored := (j, key) :: s.stored }) (lift_echo β ⟨L, .stored key⟩ none)
theorem lift_wave (c a) : lift β (s.request c a) = (lift β s).request c (upWave (β a.run) a) := by simp only [lift, State.request, List.map_set]
abbrev lifts (o : Option (Msg × State G)) : Option (Msg × State G) := o.map (Prod.map id (lift β))
theorem lifts_ite {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} (e : p ↔ p') {m t t'} (h : lift β t = t') :
    (if p then some (m, t') else none) = lifts β (if p' then some (m, t) else none) := by
  subst h; simp only [e]; split_ifs <;> rfl
theorem lifts_if {p p' : Prop} {_ : Decidable p} {_ : Decidable p'} {a a' : X (Option (Msg × State G))} (e : p ↔ p')
    (h : a' = lifts β <$> a) : (if p then a' else pure none) = lifts β <$> (if p' then a else pure none) := by
  subst h; simp only [e]; split_ifs <;> rfl
theorem after_lift (L y yq k) : (lift β s).after r j u (L.map (up (β r))) y yq k = lifts β <$> s.after r j u L y yq k := by
  cases k <;> simp only [State.after, _root_.map_bind, map_pure, Option.map_some, Prod.map, id, lift_put, lift_echo]
  · rfl
  · exact congrArg pure (lifts_ite β .rfl (lift_store β _ _))
  · rfl
  · rfl
  · exact congrArg pure (lifts_ite β .rfl (lift_echo β _ _))
theorem begin_lift (key L d dw pool ts m) :
    (lift β s).begin r j u key (L.map (up (β r))) d dw pool ts m = lifts β <$> s.begin r j u key L d dw pool ts m := by
  unfold State.begin
  dsimp only
  rw [show (lift β s).met = s.met from rfl]
  split_ifs
  any_goals rfl
  all_goals
    rw [_root_.map_bind]
    refine bind_congr fun mu => congrArg (fun t => pure (some (Msg.quiet, t))) ?_
    rw [show (⟨L.map (up (β r)), Stage.serving d dw _⟩ : PartyRun G) = upMember (β r) ⟨L, .serving d dw _⟩ from rfl, ← lift_put]
    simp only [lift, List.map_append]; rfl
theorem step_lift (y : Item G) (hy : CheckLayer.Agrees (β r) s r j u y) : (lift β s).step r j u (up (β r) y) = lifts β <$> s.step r j u y := by
  rcases ha : s.place r j with ⟨L, st⟩
  have e : (lift β s).place r j = upMember (β r) ⟨L, st⟩ := congrArg (upMember (β r)) ha
  unfold State.step
  rw [e, ha]
  cases y <;> cases st <;> try rfl
  case sums.made | sums.resharing | sums.entered | opened.sums | shift.entered =>
    simp only [map_pure, Option.map_some, Prod.map, id, lift_put, lift_echo]; rfl
  case coms.coms => exact congrArg pure (lifts_ite β (tagged_lift β) (lift_echo β _ _))
  case opens.opens l yq y c k =>
    obtain ⟨c', L', h1, h2, h3⟩ := hy l yq rfl
    rw [ha] at h1 h3
    cases h1; cases h3 _ _ _ rfl
    exact lifts_if β (and_congr (tagged_lift β) (and_congr_left' (iff_of_true h2 fun _ _ => rfl))) (after_lift β (_ :: _) _ _ _)
  case echo.stored key =>
    exact congrArg pure (lifts_ite β (tagged_lift β)
      (congrArg (fun t : State G => { t with reports := (j, key) :: s.reports }) (lift_put β ⟨_, .done⟩)))
  case request.serving => cases u <;> first | rfl | exact begin_lift β ..
theorem follow_lift (L : Seen G) : (lift β s).follow r j u (L.map (up (β r))) = lifts β <$> s.follow r j u L := by
  rcases ha : s.place r j with ⟨L₀, st⟩
  have e : (lift β s).place r j = upMember (β r) ⟨L₀, st⟩ := congrArg (upMember (β r)) ha
  unfold State.follow
  rw [e, ha]
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
  iterate 3 cases st <;> first | rfl | (cases a <;> first | rfl | (cases b <;> rfl))
  cases a <;> try (cases st <;> rfl)
  cases b <;> try (cases st <;> rfl)
  cases c <;> try (cases st <;> rfl)
  cases st
  case waiting =>
    rcases L with _ | ⟨d, _ | _⟩ <;> try rfl
    · cases d <;> try rfl
      refine lifts_if β (tagged_lift β (L := [_, _, _, _])) ?_
      simp only [_root_.map_bind, map_pure, Option.map_some, Prod.map, id, lift_put]; rfl
    · cases d <;> rfl
  case listed =>
    cases u
    iterate 2 rcases L with _ | ⟨d, _ | _⟩ <;> first | rfl | (cases d <;> rfl)
    have e1 {a b a' b' : Seen G} (ha : a.map (up (β r)) = a') (hb : b.map (up (β r)) = b') : a' = b' ↔ a = b := ha ▸ hb ▸ (ups_inj (β r)).eq_iff
    have e2 {P} {a a' : Seen G} (ha : a.map (up (β r)) = a') : (lift β s).Tagged P r a' ↔ s.Tagged P r a := ha ▸ tagged_lift β
    rcases L with _ | ⟨d, _ | _⟩ <;> (try cases d) <;> refine congrArg pure (lifts_ite β ?_ (by rw [lift_store]; try rfl)) <;>
      exact and_congr (e1 (by rfl) (by rfl)) (and_congr (e2 (by rfl)) .rfl)
  all_goals rcases L with _ | ⟨d, _ | _⟩ <;> first | rfl | (cases d <;> rfl)
theorem turn_lift (c a x) : (lift β s).turn u c (upWave (β a.run) a) x = lifts β <$> s.turn u c a x := by
  have pad (b) : lifts β (s.padded c b) = (lift β s).padded c (upWave (β b.run) b) := by
    simp only [lifts, State.padded, Option.map_some, Prod.map, id, lift, State.request, List.map_set, List.map_cons]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ts, _, _, _⟩ := a
  cases x <;> cases ts <;> try rfl
  all_goals
    simp only [State.turn, _root_.map_bind, map_pure, apply_ite (Option.map _), pad, Option.map_some, Prod.map, id, lift_wave]
    rfl
theorem inRun_lift {f f'} (h : ∀ u ∈ s.runs[r]?, f' u = lifts β <$> f u) :
    (lift β s).inRun r f' = Prod.map id (lift β) <$> s.inRun r f := by
  unfold State.inRun State.tried
  rw [show (lift β s).runs = s.runs from rfl]
  cases e : s.runs[r]? with
  | none => rfl
  | some u =>
    rw [Option.elim_some, Option.elim_some, h u e, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl)
theorem inWave_lift {c f f'} (h : ∀ u a, f' u (upWave (β a.run) a) = lifts β <$> f u a) :
    (lift β s).inRequest c f' = Prod.map id (lift β) <$> s.inRequest c f := by
  unfold State.inRequest
  rw [show (lift β s).requests[c]? = (s.requests[c]?).map (fun a => upWave (β a.run) a) from List.getElem?_map]
  cases s.requests[c]?
  exacts [rfl, inRun_lift β fun u _ => h u _]
theorem lift_start {s : State G} {f st} (h : ∀ j y c k, st j ≠ .opens y c k) :
    (lift β s).start u f st = Prod.map id (lift β) (s.start u f st) := by
  have : update (fun r j => upMember (β r) (s.place r j)) s.runs.length (fun j => ⟨[], if j ∈ G.C then .idle else st j⟩) =
      fun r j => upMember (β r) (update s.place s.runs.length (fun j => ⟨[], if j ∈ G.C then .idle else st j⟩) r j) := by
    funext r j
    by_cases e : r = s.runs.length
    · subst e
      simp only [update_self, upMember, List.map_nil]
      split <;> simp_all
    · simp only [update_of_ne e]
  simp only [lift, State.start, this, Prod.map, id]
theorem lift_made {ρ rid fair held own two} : (lift β s).addKeygen ρ rid fair held own two =
    Prod.map id (lift β) (s.addKeygen ρ rid fair held own two) :=
  lift_start β (s := { s.keep fair held with made := s.made + 1 }) fun _ _ _ _ => by split_ifs <;> nofun
theorem lift_batch {P key A π π' own three} : (lift β s).addBatch P key A π π' own three =
    Prod.map id (lift β) (s.addBatch P key A π π' own three) :=
  lift_start β (s := { s with batches := s.batches + 1 }) fun _ _ _ _ => by split_ifs <;> nofun
theorem lift_hand {P key ρ rid fair π held own two} : (lift β s).addReshare P key ρ rid fair π held own two =
    Prod.map id (lift β) (s.addReshare P key ρ rid fair π held own two) :=
  lift_start β (s := { s.keep fair held with reshares := s.reshares + 1 }) fun _ _ _ _ => by split_ifs <;> nofun
theorem gate_lift (x : Call G) (hx : ¬ Outer x) (s : State G) :
    Box.answer x (lift β s) = (fun o => (o.1, lift β o.2)) <$> Box.answer x s := by
  cases x with
  | toss ρ v =>
    simp only [Box.answer, State.toss, show (lift β s).tosses = s.tosses from rfl]
    split_ifs <;> rfl
  | keygen N =>
    simp only [Box.answer, show (lift β s).canKeygen N = s.canKeygen N from rfl]
    split
    · simp only [_root_.map_bind, map_pure]
      exact bind_congr fun _ => bind_congr fun _ => congrArg pure (lift_made β)
    · rfl
  | batch P key nb y =>
    simp only [Box.answer, show (lift β s).canBatch P key nb y = s.canBatch P key nb y from rfl]
    split
    · simp only [_root_.map_bind, map_pure]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        congrArg pure (lift_batch β)
    · rfl
  | reshare P key N =>
    simp only [Box.answer, show (lift β s).canReshare P key N = s.canReshare P key N from rfl]
    split
    · simp only [_root_.map_bind, map_pure]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        congrArg pure (lift_hand β)
    · rfl
  | _ => exact absurd trivial hx
theorem unlisted_all : Unlisted (verdict (G := G) Unmet) ∧ Unlisted (verdict (G := G) Unsigned) ∧ Unlisted (brokenAt (G := G)) ∧
    Unlisted (leaked (G := G)) ∧ Unlisted (unfitAt (G := G)) := by
  have signs (β : ℕ → Reading G) (s : State G) (a : Request G) (n) : (lift β s).Signs (upWave (β a.run) a) n ↔ s.Signs a n :=
    exists_congr fun u => and_congr_right' (and_congr_right' (and_congr_right' (tagged_lift β)))
  have k (New : State G → StoredShare → Bytes → Bytes → Prop) (h : ∀ β s, New (lift β s) = New s) : Unlisted (verdict New) :=
    fun β b s => by cases b <;> simp only [verdict, h] <;> rfl
  exact ⟨k _ fun β s => funext₃ fun _ _ _ => propext (List.forall_mem_map.trans (forall₂_congr fun a _ => imp_congr (signs ..) .rfl)),
    k _ fun β s => funext₃ fun _ _ _ => propext (List.forall_mem_map.trans (forall₂_congr fun a _ => imp_congr (signs ..) .rfl)),
    fun _ _ _ => rfl, fun _ b _ => by cases b <;> rfl, fun _ _ _ => rfl⟩
end MoulinUnaided.Whole.CheckKeys
