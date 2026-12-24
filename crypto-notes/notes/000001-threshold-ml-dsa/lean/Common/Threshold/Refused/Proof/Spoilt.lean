import Common.Threshold.Proof.Idle
import Common.Threshold.Refused.Proof.Recorded
/-! # Plays that begin with commands which make the key count as lost -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S}
theorem log_grows (x) (g : Config S) :
    Leaves (fun r => r.2.log.pub = g.log.pub ∧ ∀ e ∈ g.log.events, e ∈ r.2.log.events) (M.answer x g) := by
  rcases x with z | ⟨j, run, x⟩ | j | ⟨c, x⟩
  · exact fun _ => ⟨rfl, fun _ a => a⟩
  · rw [answer_step]
    split_ifs
    · intro v
      show Leaves _ (g.step j run x v >>= _)
      exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ⟨rfl, fun _ a => .tail _ a⟩
    · exact ⟨rfl, fun _ a => a⟩
  · rw [Model.answer]
    split_ifs
    exacts [⟨rfl, fun _ a => .tail _ a⟩, ⟨rfl, fun _ a => a⟩]
  · rw [Model.answer]
    split_ifs
    exacts [Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ a => a⟩) _), ⟨rfl, fun _ a => a⟩]
theorem via_leaves {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (p : Prog Q R β) (v : (x : Q) → Prog Q' R' (R x))
    (u : Leaves P p) : Leaves P (p.via v) := by
  induction p with
  | ret a => exact u
  | draw l k ih => exact fun b => ih b (u b)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r (u r)
/-- The machines of the list were told t in run 0, and those of C are corrupt. -/
def Told (C : Finset τ.Id) (l : List τ.Id) (t : Command τ) (pub : τ.Pub) (w : Log S) : Prop :=
  w.pub = pub ∧ (∀ j ∈ l, w.Started j 0 t) ∧ ∀ j ∈ C, w.Corrupt j
theorem Told.stays {C l t pub} (x) (g : Config S) (h : Told C l t pub g.log) : Leaves (fun r => Told C l t pub r.2.log) (M.answer x g) :=
  (log_grows x g).mono fun _ ⟨e, k⟩ =>
    ⟨e.trans h.1, fun j m => let ⟨o, n, a⟩ := h.2.1 j m; ⟨o, n, k _ a⟩, fun j a => k _ (h.2.2 j a)⟩
/-- The log holds the first corruptions and commands t to the machines of the list, and nothing else. -/
def Only (C : Finset τ.Id) (l : List τ.Id) (t : Command τ) (w : Log S) : Prop :=
  ∀ e ∈ w.events, (∃ j ∈ C, e = .corrupt j) ∨ ∃ j ∈ l, ∃ o n, e = .step j 0 (.inl t) o n
theorem told_all {C : Finset τ.Id} {t pub} (allowed : ∀ l (w : Log S) i, Only C l t w → M.allows w i 0 (.inl t))
    (l done : List τ.Id) (nd : l.Nodup) (apart : ∀ j ∈ l, j ∉ C ∧ j ∉ done) (g : Config S) (h : Told C done t pub g.log)
    (only : Only C done t g.log) : Leaves (fun r => Told C (l ++ done) t pub r.2.log)
      ((l.forM fun i => (fun _ => ()) <$> call (R := Move.Reply) (Move.step (S := S) i 0 (.inl t))).serve M.answer g) := by
  induction l generalizing done g with
  | nil => exact h
  | cons i l ih =>
    have hi := apart i (.head _)
    rw [List.forM, serve_seq, serve_map, serve_call, bind_map_left, answer_step, if_pos]
    · intro v
      show Leaves _ ((g.step i 0 (.inl t) v >>= _) >>= _)
      rw [LawfulMonad.bind_assoc]
      refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ?_
      refine Leaves.mono (ih (i :: done) (List.nodup_cons.1 nd).2 (fun j m => ⟨(apart j (.tail _ m)).1, fun a => ?_⟩)
        ⟨g.log.add (.step i 0 (.inl t) r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩
        ⟨h.1, fun j m => ?_, fun j m => .tail _ (h.2.2 j m)⟩ fun e m => ?_) fun r a => And.intro a.1 (And.intro (fun j m => a.2.1 j (by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at m ⊢; tauto)) a.2.2)
      · rcases List.mem_cons.1 a with rfl | a
        exacts [(List.nodup_cons.1 nd).1 m, (apart j (.tail _ m)).2 a]
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨_, _, .head _⟩
        · obtain ⟨o, n, a⟩ := h.2.1 j m; exact ⟨o, n, .tail _ a⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inr ⟨i, .head _, _, _, rfl⟩
        · exact (only e m).imp_right fun ⟨j, a, b⟩ => ⟨j, .tail _ a, b⟩
    · refine ⟨fun m => ?_, allowed done _ i only, fun _ t' ⟨o, n, m⟩ => ?_⟩
      · rcases only _ m with ⟨j, a, b⟩ | ⟨j, -, _, _, b⟩ <;> cases b
        exact hi.1 a
      · rcases only _ m with ⟨j, -, b⟩ | ⟨j, a, _, _, b⟩ <;> cases b
        exact hi.2 a
theorem told_start (C : Finset τ.Id) (t pub) : Told C [] t pub (⟨pub, C.toList.map .corrupt⟩ : Log S) ∧
    Only C [] t (⟨pub, C.toList.map .corrupt⟩ : Log S) :=
  ⟨⟨rfl, nofun, fun j c => List.mem_map.2 ⟨j, mem_toList.2 c, rfl⟩⟩, fun _ m =>
    let ⟨j, a, b⟩ := List.mem_map.1 m; .inl ⟨j, mem_toList.1 a, b.symm⟩⟩
theorem told_one {C : Finset τ.Id} {t pub i} (hi : i ∉ C) (allowed : M.allows ⟨pub, C.toList.map .corrupt⟩ i 0 (.inl t)) (state shared) :
    Leaves (fun r => Told C [i] t pub r.2.log) (M.answer (.step i 0 (.inl t)) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩) := by
  rw [answer_step, if_pos]
  · intro v
    show Leaves _ (Config.step _ _ _ _ v >>= _)
    exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ⟨rfl, fun j m => List.mem_singleton.1 m ▸ ⟨_, _, .head _⟩,
      fun j c => .tail _ (List.mem_map.2 ⟨j, mem_toList.2 c, rfl⟩)⟩
  · refine ⟨fun m => ?_, allowed, fun _ t ⟨o, n, m⟩ => ?_⟩
    · obtain ⟨j, a, b⟩ := List.mem_map.1 m
      cases b; exact hi (mem_toList.1 a)
    · obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b
/-- A play that begins with one command, after which no state wins, has chance 0. -/
theorem spoilt {C : Finset τ.Id} {i} (hi : i ∉ C) (t : τ.Pub → Command τ) (P : τ.Pub → α → Prop)
    (allowed : ∀ pub, M.allows ⟨pub, C.toList.map .corrupt⟩ i 0 (.inl (t pub))) {win : Goal S α}
    (never : ∀ pub a g, P pub a → Told C [i] (t pub) pub g.log → Leaves (fun v => ¬ v) (win a g)) {A : Adversary S α}
    (u : ∀ y, Leaves (P y.1) (A y)) (E) :
    M.adv E C win (fun y => call (R := Move.Reply) (Move.step i 0 (.inl (t y.1))) >>= fun _ => A y) = 0 := by
  refine Witness.Idle.pr_zero _ _ (Leaves.bind (P := fun r => ∃ pub, P pub r.1 ∧ Told C [i] (t pub) pub r.2.log) ?_
    fun r ⟨pub, a, b⟩ => never pub _ _ a b)
  refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
  refine Leaves.bind (told_one hi (allowed d.1) d.2.1 d.2.2) fun r b => ?_
  exact (Witness.Idle.lv_serve _ _ Told.stays _ r.2 (u (d.1, _)) b).mono fun r h => ⟨d.1, h⟩
/-- If the told and the corrupt machines reach the threshold, a move toward an empty committee loses the key. -/
theorem Told.lost (tol : ∀ c B, M.tolerates c B → #B < c.T) (fixed : ¬ M.mobile) {C l h label aux pub} {w : Log S}
    (u : Told C l (.reshare h ⟨0, ∅, label⟩ aux) pub w) {D : Finset τ.Card} (most : h.com.T ≤ #D)
    (inside : ∀ c ∈ D, c ∈ h.com.parties ∧ ∃ j, S.card pub j = c ∧ (j ∈ l ∨ j ∈ C)) : ¬ M.Protects w true h := by
  rintro ⟨-, all⟩
  refine Nat.not_lt_zero _ (tol _ _ (all ⟨h.key, ⟨0, ∅, label⟩⟩ (.next .first ⟨aux, ?_⟩)))
  rw [if_pos rfl]
  refine most.trans (card_le_card fun c m => ?_)
  obtain ⟨a, j, e, b⟩ := inside c m
  refine mem_filter.2 ⟨a, b.imp (fun b => ⟨j, u.1 ▸ e, 0, u.2.1 j b⟩) fun b n => n.2 ⟨j, u.1 ▸ e, u.2.2 j b, fun k => fixed k.1⟩⟩
/-- The sieve answers these commands by itself. -/
theorem told_sieved {no} (l : List τ.Id) (h new aux) (w : Log S) : ∃ w', (l.forM fun i => (fun _ => ()) <$>
    call (R := Move.Reply) (Move.step (S := S) i 0 (.inl (.reshare h new aux)))).serve (host M { no }) w = pure ((), w') := by
  induction l generalizing w with
  | nil => exact ⟨w, rfl⟩
  | cons i l ih =>
    rw [List.forM, serve_seq, serve_map, serve_call]
    simp only [host, Model.sieve]
    split_ifs with a b
    · exact ih _
    · exact (b trivial).elim
    · exact ih _
end Common.Threshold.Refused.Proof
