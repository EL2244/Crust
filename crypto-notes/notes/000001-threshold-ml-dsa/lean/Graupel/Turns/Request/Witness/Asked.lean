import Graupel.Turns.Request.Witness.Claims
import Graupel.Turns.Request.Proof.Filed
/-! # Graupel on request: an adversary that asks at once meets the count at the request -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold

section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {W : Rule S} {M : Model S}
/-- A list of new inputs to an honest party gets the answers of its store, and the log gains these answers alone. -/
theorem asked_all (i run) (l : List W.Ask) (g : Config W.scheme) (ok : ¬ g.log.Corrupt i) :
    Leaves (fun r => r.1.filterMap (Option.map (·.1)) = (W.serveAll l (g.state i).2).1 ∧
      r.2.state = update g.state i ((g.state i).1, (W.serveAll l (g.state i).2).2) ∧ g.log.events ⊆ r.2.log.events ∧
      (∀ e ∈ r.2.log.events, e ∈ g.log.events ∨ ∃ a o, e = .step i run (.inr (.inr a)) o []) ∧
      ∀ p ∈ l.zip (W.serveAll l (g.state i).2).1, .step i run (.inr (.inr p.1)) p.2 [] ∈ r.2.log.events)
      ((l.mapM fun a => Rule.stepping i run (.inr (.inr a))).serve (W.model M).answer g) := by
  induction l generalizing g with
  | nil => exact ⟨rfl, (update_eq_self ..).symm, fun _ => id, fun _ => .inl, nofun⟩
  | cons a l ih =>
    rw [List.mapM_cons, serve_seq, serve_call, Model.answer, if_pos ⟨ok, nofun, nofun⟩]
    intro _
    let g₁ : Config W.scheme := ⟨g.log.add (.step i run (.inr (.inr a)) (W.serve a (g.state i).2).1 []),
      update g.state i ((g.state i).1, (W.serve a (g.state i).2).2), g.shared⟩
    show Leaves _ ((l.mapM (fun a => Rule.stepping i run (.inr (.inr a))) >>= fun r =>
      pure (some ((W.serve a (g.state i).2).1, []) :: r)).serve (W.model M).answer g₁)
    rw [serve_seq]
    refine Hop.leaves_bind (ih g₁ (mt Rule.corrupt_add.1 ok)) fun r ⟨h₁, h₂, h₃, h₄, h₅⟩ => ?_
    simp only [g₁, update_self, update_idem] at h₁ h₂ h₅
    refine ⟨congrArg (List.cons _) h₁, h₂, fun e m => h₃ (.tail _ m), fun e m => ?_, fun p m => ?_⟩
    · rcases h₄ e m with m | m
      exacts [(List.mem_cons.1 m).elim (fun e => .inr ⟨_, _, e⟩) .inl, .inr m]
    · rcases List.mem_cons.1 m with rfl | m
      exacts [h₃ (.head _), h₅ p m]
end

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type}
/-- The batch of a signing run. -/
def batchOf : Run E → Option Digest | .opened _ rid .. | .told _ rid .. => some rid | _ => none
/-- What holds between the moves of an adversary that asks at once. -/
structure Asked (e : Party → Store) (g : Config (scheme F T N)) : Prop where
  store : ∀ c, e c = (g.state c).2
  tracks : ∀ c, Tracks (g.state c)
  once : ∀ c run t t', g.log.Started c run t → g.log.Started c run t' → t = t'
  named : ∀ c run rid, batchOf ((g.state c).1.run run) = some rid →
    ∃ r I, g.log.Started c run (.sign r) ∧ r.aux = .inr (rid, I)
  sent : ∀ c run v x n, .step c run (.inr (.inl (.values v))) (.locks x) n ∈ g.log.events → ∃ r rid I,
    g.log.Started c run (.sign r) ∧ r.aux = .inr (rid, I) ∧
    ∀ a, (v a).isSome → ∃ z, .step c run (.inr (.inr (.response rid a))) (.response z) [] ∈ g.log.events
theorem input_values {p x v} (h : input p x = some (.values v)) : x = .inr (.values v) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  iterate 3 cases h
  · simp only [input] at h
    split_ifs at h
    cases h
  iterate 3 cases h
  cases x <;> cases h
  rfl
theorem serveAll_session (l : List Ask) (s : Store) : ((rule F T N).serveAll l s).2.session = s.session := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (serve_session a s)
theorem up_self {ι β : Type} {d : DecidableEq ι} (f : ι → β) (a v) : @update ι (fun _ => β) d f a v a = v := update_self ..
theorem up_ne {ι β : Type} {d : DecidableEq ι} {a a' : ι} (h : a' ≠ a) (f : ι → β) (v) :
    @update ι (fun _ => β) d f a v a' = f a' := update_of_ne h ..
theorem asked_step (x e) (g : Config (scheme F T N)) (h : Asked e g) :
    Leaves (fun r => Asked r.1.2 r.2) (((askAll F T N).host x e).serve (model F T N).answer g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact fun _ => h
  rotate_left
  · rw [Rule.Recall.host_corrupt, serve_map, serve_call, Model.answer, if_neg fun c => c.1]
    exact h
  · exact x.elim
  rw [Rule.Recall.host_step, serve_seq, serve_call, model, Rule.answer_whole]
  split_ifs with c
  swap; · exact h
  simp only [LawfulMonad.bind_assoc]
  refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind
    (leaves_serve (leaves_and (whole_step F T N i run x (g.state i).1) (Hop.leaves_true _)) _ _) ?_
  rintro ⟨⟨⟨y, n⟩, s'⟩, _⟩ ⟨step, -⟩
  simp only [pure_bind, Option.elim, serve_seq]
  refine Hop.leaves_bind (asked_all (W := rule F T N) (M := Graupel.model F T N) i run _ _ (mt Rule.corrupt_add.1 c.1)) ?_
  rintro r ⟨h₁, h₂, h₃, h₄, h₅⟩
  simp only [update_self, update_idem, h.store i] at h₁ h₂ h₅
  have old {ev} (m : ev ∈ g.log.events) : ev ∈ r.2.log.events := h₃ (.tail _ m)
  have started {j run' t} (m : g.log.Started j run' t) : r.2.log.Started j run' t := let ⟨o, n, m⟩ := m; ⟨o, n, old m⟩
  have fresh {j run' t} (m : r.2.log.Started j run' t) : g.log.Started j run' t ∨ j = i ∧ run' = run ∧ x = .inl t := by
    obtain ⟨o, n, m⟩ := m
    rcases h₄ _ m with m | ⟨_, _, m⟩
    · rcases List.mem_cons.1 m with e | m
      · rcases x with t' | _ <;> cases e
        exact .inr ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨o, n, m⟩
    · cases m
  have tracks : Tracks (s', keep run x y (g.state i).2) := by
    rcases step with e | ⟨x', e, u, -⟩
    · cases e; exact (congrArg (fun k => Tracks ((g.state i).1, k)) (keep_refused run x _)).mpr (h.tracks i)
    · exact u.tracks e (h.tracks i)
  have here := (congrFun h₂ i).trans (up_self ..)
  have there {j} (ne : j ≠ i) := (congrFun h₂ j).trans (up_ne ne ..)
  refine ⟨fun j => ?_, fun j => ?_, fun j run' t t' a b => ?_, fun j run' rid a => ?_, fun j run' v L n' m => ?_⟩ <;>
    dsimp only at *
  · by_cases ne : j = i
    · subst ne
      rw [here, h₁, h.store j]
      exact (up_self ..).trans (congrArg (fun y' => ((rule F T N).serveAll _ (keep run x y' _)).2) (askAll_whole run x y _))
    · rw [there ne]; exact (up_ne ne ..).trans (h.store j)
  · by_cases ne : j = i
    · subst ne
      rw [here]
      intro r'
      have := tracks r'
      rwa [← serveAll_session (F := F) (T := T) (N := N)] at this
    · rw [there ne]; exact h.tracks j
  · rcases fresh a with a' | ⟨e₁, e₂, e₃⟩ <;> rcases fresh b with b' | ⟨f₁, f₂, f₃⟩
    · exact h.once _ _ _ _ a' b'
    · subst f₁ f₂ f₃; exact (c.2.2 rfl _ a').elim
    · subst e₁ e₂ e₃; exact (c.2.2 rfl _ b').elim
    · exact Sum.inl.inj (e₃.symm.trans f₃)
  · have before (a : batchOf ((g.state j).1.run run') = some rid) : ∃ q I, r.2.log.Started j run' (.sign q) ∧ q.aux = .inr (rid, I) :=
      let ⟨q, I, u, v⟩ := h.named j run' rid a; ⟨q, I, started u, v⟩
    by_cases ne : j = i
    swap; · rw [there ne] at a; exact before a
    subst ne
    rw [here] at a
    rcases step with e | ⟨x', e, e' | ⟨X, u, v⟩, -⟩
    · cases e; exact before a
    · cases e'; exact before a
    dsimp only at a u
    rw [u] at a
    by_cases ne : run' = run
    swap; · rw [update_of_ne ne] at a; exact before a
    subst ne
    rw [update_self] at a
    obtain v | ⟨_, _, I, _, _, _, _, _, _, _, _, -, rfl, -, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, b, -, rfl⟩ := v
    · cases X <;> first | exact (v.1 trivial).elim | cases a
    · obtain ⟨_, rfl⟩ := input_sign e
      cases a
      exact ⟨_, I, ⟨_, _, h₃ (.head _)⟩, rfl⟩
    · exact before (by rw [b]; exact a)
  · rcases h₄ _ m with m | ⟨_, _, m⟩
    swap; · cases m
    rcases List.mem_cons.1 m with ev | m
    swap
    · obtain ⟨r₀, rid, I, a, b, d⟩ := h.sent _ _ _ _ _ m
      exact ⟨r₀, rid, I, started a, b, fun a u => (d a u).imp fun _ => old⟩
    obtain ⟨rfl, rfl, ex, ey, rfl⟩ := Event.step.inj ev
    obtain ⟨z, rfl⟩ := sent_locks ey
    rcases step with e | ⟨x', e, -, last⟩
    · cases e
    obtain ⟨t, rid, view, live, v', told, rfl, all⟩ := last z rfl
    obtain rfl := input_values e
    cases ex
    obtain ⟨r₀, I, a, b⟩ := h.named j run' rid (by rw [told]; rfl)
    have filed : ((g.state j).2.session run').1 = rid := by have := h.tracks j run'; rwa [told] at this
    refine ⟨r₀, rid, I, started a, b, fun a u => ?_⟩
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 (all a u)
    refine ⟨p.2, h₅ (.response rid a, .response p.2) ?_⟩
    have l : List.ofFn (Ask.response rid) = (List.finRange 56).map (.response rid) := by
      rw [List.finRange, List.map_ofFn]; rfl
    simp only [askAll, sent, filed, l, serveAll_responses _ _ (List.nodup_finRange 56), List.zip_map', keep_responses, update_self]
    exact List.mem_map.2 ⟨a, List.mem_finRange _, by simp [ep]⟩
theorem asked_play (C) (A : Threshold.Adversary (Graupel.scheme F T N) α) :
    Leaves (fun r => ∃ e, Asked e r.2) ((model F T N).play C (atOnce F T N A)) := by
  have all (p : Prog (Move (Graupel.scheme F T N)) Move.Reply α) (e) (g : Config (scheme F T N)) (h : Asked e g) :
      Leaves (fun r => Asked r.1.2 r.2) ((p.serve (askAll F T N).host e).serve (model F T N).answer g) := by
    induction p generalizing e g with
    | ret a => exact h
    | draw q k ih => exact fun b => ih b e g h
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call, serve_seq]
      exact Hop.leaves_bind (asked_step x e g h) fun r u => ih _ _ _ u
  have start : Leaves (fun d => ∀ i, (d.2.1 i).2 = (rule F T N).empty ∧ ∀ r, (d.2.1 i).1.run r = .idle) (scheme F T N).setup := by
    refine Proof.Text.leaves_then (P := fun d => ∀ i r, (d.2.1 i).run r = .idle) (Proof.Text.leaves_then
      (P := fun d => ∀ i r, (d.2 i).run r = .idle) ?_ fun _ u => u) fun _ u i => ⟨rfl, u i⟩
    unfold deal
    iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact fun _ _ => rfl
  refine Hop.leaves_bind start fun d u => ?_
  show Leaves _ ((Prod.fst <$> (A _).serve (askAll F T N).host _).serve _ _)
  rw [serve_map]
  refine Hop.leaves_bind (all _ _ _ ⟨fun c => (u c).1.symm, fun c r => ?_, ?_, fun c r rid a => ?_, ?_⟩) fun _ v => ⟨_, v⟩
  · rw [(u c).2]; trivial
  · simp [Log.Started]
  · rw [(u c).2] at a; cases a
  · simp
theorem responded_atOnce (C A) :
    forgeAt F T N (Responded F T N) C (atOnce F T N A) = forge F T N .answered C (atOnce F T N A) := by
  refine .trans (congrArg (Env.random Oracle.dist).Pr (bind_leaves (asked_play C A) fun r ⟨e, h⟩ => ?_))
    ((writtenOut_holds E F T N C).1 _).2.symm
  have same : Responded F T N r.2.log = Locked F T N r.2.log := by
    ext y c q
    refine and_iff_left_of_imp fun ⟨⟨a, u⟩, run, _, _, s, _, _, m⟩ => ?_
    obtain ⟨_, rid, I, s', b, d⟩ := h.sent _ _ _ _ _ m
    cases h.once _ _ _ _ s s'
    obtain ⟨z, d⟩ := d a u
    exact ⟨run, rid, I, a, z, b, u, d⟩
  simp only [Model.forged, same]
theorem metAtOnce : MetAtOnce := ⟨fun _ _ _ _ => responded_atOnce, fun E F T N C t I msg a b c d e passes lie =>
  ((responded_atOnce ..).trans ((converse_holds E F T N C).1 _ _)).trans_lt (stopped_loses E F T N C t I msg a b c d e passes lie)⟩
end Graupel.OnRequest
