import Graupel.Turns.Request.Proof.Blind
/-! # Graupel on request: the relay, the store, the converse, and the two moments written out -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type}

theorem success_relay {win : Goal (Graupel.scheme F T N) α} (b : (rule F T N).Blind (Graupel.model F T N) win) (C A) :
    success F T N win C A = (Graupel.model F T N).adv (.random Oracle.dist) C win (relay F T N A) :=
  (relays_hold _ _ _ _ _ _).1 _ win _ C A b
theorem transfers_hold : Transfers := fun _ _ _ _ C =>
  ⟨fun m => success_relay (blind_goal m) C, success_relay blind_more C, success_relay blind_strong C,
    fun _ => (relays_hold _ _ _ _ _ _).2⟩

/-! ## The store, and asking at once -/
theorem serve_response (rid a) (s : Store) : (serve (.response rid a) s).1 =
    ((s.held rid a).elim (.same .refused) fun y => .response y.2) ∧
    ∀ a', a' ≠ a → (serve (.response rid a) s).2.held rid a' = s.held rid a' := by
  simp only [serve]
  cases s.held rid a
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun a' ne => by simp [update_of_ne ne]⟩
theorem serveAll_responses (rid) (l : List Attempt) (nd : l.Nodup) (s : Store) :
    ((rule F T N).serveAll (l.map (.response rid)) s).1 = l.map fun a => (s.held rid a).elim (.same .refused) fun y => .response y.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    refine congrArg₂ List.cons (serve_response rid a s).1 ((ih nd _).trans (List.map_congr_left fun a' m => ?_))
    rw [(serve_response rid a s).2 a' fun e => out (e ▸ m)]
theorem keep_responses (run x z) (s : Store) : keep run x (.responseShares z) s = ⟨s.session, update s.held (s.session run).1
    fun a => ((z a).map fun y => ((s.session run).2, y.2)).or (s.held (s.session run).1 a)⟩ := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _) | _ <;> rfl
theorem reply_eq (rid a) (s : Store) : reply rid a s = (s.held rid a).elim (.same .refused) fun y => .response y.2 :=
  (serve_response rid a s).1
theorem keeps_hold : Keeps := by
  refine ⟨fun run x y a u z s e => ⟨⟨_, rfl, by simp [e]⟩, by simp [keep_responses, e]⟩, fun rid a view z s held =>
    ⟨by rw [reply_eq, held]; rfl, by simp [serve, held], fun view' => ?_, fun rid' run h S msg I view' m g => ?_,
      fun rid' a' ne => ?_, fun run x y e => ?_, fun run x y n n' => ?_⟩, fun rid a s e => by simp [serve, e], fun _ _ _ _ _ _ => rfl,
    fun rid a s e => ⟨fun x => ?_, fun run x y => ?_⟩⟩
  · by_cases c : view' = view
    · simp [serve, held, c, Option.filter]
    · simp [serve, held, c, Ne.symm c, Option.filter]
  · by_cases c : rid' = rid
    · simp [keep, Store.opened, c]
    · simp [keep, Store.opened, c, update_of_ne (Ne.symm c), held]
  · by_cases c : rid' = rid
    · subst c
      rw [(serve_response rid' a' s).2 a fun c => ne (by rw [c]), held]
    · simp only [serve]
      cases s.held rid' a' <;> simp [update_of_ne (Ne.symm c), held]
  · rw [keep_responses]
    by_cases c : rid = (s.session run).1
    · simp [← c, e.resolve_right (not_not.2 c.symm), held]
    · simp [update_of_ne c, held]
  · cases y <;> first | exact (n _ _ _ rfl).elim | exact (n' _ rfl).elim | skip
    all_goals rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _) | _ <;> exact held
  · rcases x with ⟨rid', a'⟩ | view
    · simp only [serve]
      cases u : s.held rid' a'
      · exact e
      · by_cases c : rid = rid'
        · subst c
          by_cases d : a = a' <;> simp_all
        · simpa [update_of_ne c] using e
    · simp [serve, e]
  · cases y
    case responseShares z =>
      rw [keep_responses]
      by_cases c : rid = (s.session run).1
      · cases u : z a
        · exact .inl (by simp [← c, u, e])
        · exact .inr ⟨_, rfl, by simp [u], c⟩
      · exact .inl (by simp [update_of_ne c, e])
    case openers =>
      rcases x with (_ | _ | ⟨_, _, _, _ | ⟨rid', _⟩⟩ | _ | _) | _ <;> first | exact .inl e | skip
      exact .inl (by by_cases c : rid = rid' <;> simp [keep, Store.opened, c, e, update_of_ne])
    all_goals rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _) | _ <;> exact .inl e
theorem askAll_whole : (askAll F T N).Whole := by
  intro run x y s
  cases y with
  | responseShares z =>
    have k := keep_responses run x z s
    have l : List.ofFn (Ask.response (s.session run).1) = (List.finRange 56).map (.response (s.session run).1) := by
      rw [List.finRange, List.map_ofFn]; rfl
    refine congrArg Output.responseShares (funext fun a => ?_)
    simp only [askAll, sent, k, l, serveAll_responses _ _ (List.nodup_finRange 56), update_self, List.getElem?_map,
      List.getElem?_eq_getElem (show a.val < (List.finRange 56).length by simp), List.getElem_finRange]
    show Option.bind _ _ = _
    have : (Fin.cast List.length_finRange ⟨a.val, by simp⟩ : Fin 56) = a := rfl
    simp only [this, Option.map_some]
    cases z a <;> rfl
  | _ => rfl
theorem success_atOnce {win : Goal (Graupel.scheme F T N) α} (b : (rule F T N).Blind (Graupel.model F T N) win) (C A) :
    success F T N win C (atOnce F T N A) = (Graupel.model F T N).adv (.random Oracle.dist) C win A :=
  (recalls_hold _ _ _ _ _ _ (askAll F T N)).1 _ win _ C A b askAll_whole
theorem converse_holds : Converse := fun _ F T N C =>
  ⟨fun m => success_atOnce (blind_goal m) C, success_atOnce blind_more C, success_atOnce blind_strong C, fun _ =>
    ⟨(recalls_hold _ _ _ _ _ _ (askAll F T N)).2.1 56 fun _ y _ => by cases y <;> simp [askAll],
      (recalls_hold _ _ _ _ _ _ (askAll F T N)).2.2⟩⟩

/-! ## The moments written out -/
variable {g' : Config (scheme F T N)} {k : Party → Option Store} {g : Config (Graupel.scheme F T N)}
theorem locked_eq (h : (rule F T N).Tied g' (k, g)) : Locked F T N g'.log = Finished F T N g.log := by
  have a := h.agree (M := Graupel.model F T N)
  ext y c r
  unfold Locked Finished
  rw [a.started, a.noted]
  refine and_congr_right fun _ => exists_congr fun run => ⟨?_, ?_⟩
  · rintro ⟨x, x', s, n, u, v⟩
    obtain ⟨_, e, u⟩ := (h.events.step_iff c run (.inr (.openers _)) _ _).1 u
    obtain ⟨_, e', v⟩ := (h.events.step_iff c run (.inr (.values _)) _ _).1 v
    obtain rfl := sent_same e
    obtain ⟨x', rfl⟩ := sent_locks e'
    exact ⟨x, x', s, n, u, v⟩
  · rintro ⟨x, x', s, n, u, v⟩
    exact ⟨x, _, s, n, (h.events.step_iff c run (.inr (.openers _)) _ _).2 ⟨_, rfl, u⟩,
      (h.events.step_iff c run (.inr (.values _)) _ _).2 ⟨_, rfl, v⟩⟩
theorem valid_eq (h : (rule F T N).Tied g' (k, g)) (l f) :
    (model F T N).valid g'.log l f = (Graupel.model F T N).valid g.log l f := by
  unfold Model.valid model
  rw [(h.agree (M := Graupel.model F T N)).protects]; rfl
/-- A goal on the new game that agrees with a goal of Graupel on tied states has the chance of the relay. -/
theorem adv_relay {win' : Goal (scheme F T N) α} {win : Goal (Graupel.scheme F T N) α}
    (e : ∀ a g' k g, (rule F T N).Tied g' (k, g) → win' a g' = win a g) (C A) :
    (model F T N).adv (.random Oracle.dist) C win' A = (Graupel.model F T N).adv (.random Oracle.dist) C win (relay F T N A) :=
  Rule.relayed cut_allows (fun _ => rfl) e _ C A
theorem writtenOut_holds : WrittenOut := fun _ F T N C => by
  refine ⟨fun A => ?_, fun α A => ?_⟩
  swap
  · rw [← bind_pure (Model.play ..)]
    exact Hop.leaves_bind (Rule.tied_play C A) fun r ⟨⟨k, g⟩, h⟩ => by
      show _ = _
      rw [h.log, cut_finished, locked_eq h]
  constructor <;> refine (success_relay (blind_goal _) C A).trans (adv_relay (fun f g' k g h => ?_) C A).symm <;>
    have a : Agree (model F T N) g'.log _ _ := h.agree (M := Graupel.model F T N)
  · simp only [goal, Model.forged, valid_eq h, Unsigned, a.new, a.released]
  · simp only [goal, Model.forged, valid_eq h, Unsigned, a.new, locked_eq h]
end Graupel.OnRequest
