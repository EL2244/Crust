import Graupel.Heeded.Proof.Release
import Graupel.Heeded.Witness.Spec
import Graupel.Witness.LastMessage.Claims
import Graupel.Witness.Release.Claims
import Graupel.Witness.RunWon
/-! # Proof that the stricter game is won after a refused command -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
section
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {R : Refusal S}
theorem grows (x) (g : Config S) :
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
end
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {i : Party} {msg : Bytes}
theorem behind_spoiler : behind F T N C (spoiler F T N i msg) = fun y => Control.breaker F T N y.1.pk msg := by
  funext y
  have e (w) : Prod.fst <$> (Control.breaker F T N y.1.pk msg).serve (host (model F T N) (refusal F T N)) w =
      Control.breaker F T N y.1.pk msg := by
    rw [Control.breaker, Control.asks, serve_asks, Functor.map_map]
    exact id_map _
  rw [behind, run_eq, spoiler, serve_seq, serve_call]
  simp only [host, Model.sieve]
  split_ifs with a b
  · exact e _
  · exact (b trivial).elim
  · exact e _
/-- The command was logged, beside the corrupt parties. -/
def Spoilt (C : Finset Party) (i : Party) (pub : Table) (w : Log (scheme F T N)) : Prop := w.pub = pub ∧
  w.Started i 0 (.reshare ⟨pub.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))) ∧ ∀ j ∈ C, w.Corrupt j
theorem Spoilt.stays {pub} (x) (g : Config (scheme F T N)) (h : Spoilt C i pub g.log) :
    Leaves (fun r => Spoilt C i pub r.2.log) ((model F T N).answer x g) :=
  (grows x g).mono fun _ ⟨e, k⟩ => ⟨e.trans h.1, let ⟨o, n, m⟩ := h.2.1; ⟨o, n, k _ m⟩, fun j a => k _ (h.2.2 j a)⟩
theorem Spoilt.first (hi : i ∉ C) (pub state shared) : Leaves (fun r => Spoilt C i pub r.2.log) ((model F T N).answer
    (.step i 0 (.inl (.reshare ⟨pub.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅))))) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩) := by
  rw [answer_step, if_pos]
  · intro v
    show Leaves _ (Config.step _ _ _ _ v >>= _)
    exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ⟨rfl, ⟨_, _, .head _⟩,
      fun j c => .tail _ (List.mem_map.2 ⟨j, mem_toList.2 c, rfl⟩)⟩
  · refine ⟨fun m => ?_, ⟨?_, ?_⟩, fun _ t ⟨o, n, m⟩ => ?_⟩
    · obtain ⟨j, a, b⟩ := List.mem_map.1 m
      cases b; exact hi (mem_toList.1 a)
    · simp [blocks, Log.add, List.map_map, Function.comp_def]
    · refine le_of_eq_of_le (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, I, ⟨o, n, m⟩, _⟩ => ?_)) (by simp)
      rcases List.mem_cons.1 m with m | m
      · cases m
      · obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b
    · obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b
theorem Spoilt.lost (hi : i ∉ C) (most : #C + 1 = T) (inside : ∀ j ∈ insert i C, j.val < N) {pub} {w : Log (scheme F T N)}
    (h : Spoilt C i pub w) : ¬ (model F T N).Protects w true ⟨pub.pk, committee T N⟩ := by
  rintro ⟨-, all⟩
  have := all ⟨pub.pk, ⟨0, ∅, ()⟩⟩ (.next .first ⟨.inr (0, ∅), ?_⟩)
  · exact Nat.not_lt_zero _ this
  · rw [if_pos rfl]
    show T ≤ _
    refine (most.symm.trans (card_insert_of_notMem hi).symm).le.trans <| card_le_card fun j hj =>
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside j hj⟩, ?_⟩
    rcases mem_insert.1 hj with rfl | c
    · exact .inl ⟨j, rfl, 0, h.2.1⟩
    · exact .inr fun a => a.2 ⟨j, rfl, h.2.2 j c, fun b => b.1⟩
theorem origin (pk : PK) : Leaves (fun f => f.origin = ⟨pk, committee T N⟩) (Control.breaker F T N pk msg) := by
  have via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (p : Prog Q R β) (v : (x : Q) → Prog Q' R' (R x))
      (u : Leaves P p) : Leaves P (p.via v) := by
    induction p with
    | ret a => exact u
    | draw l k ih => exact fun b => ih b (u b)
    | ask x k ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r (u r)
  refine via _ _ ?_
  exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _)
    fun _ _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => rfl
theorem never_forged {P f} {g : Config (scheme F T N)} (h : ¬ (model F T N).Protects g.log true f.origin) :
    Leaves (fun v => ¬ v) ((model F T N).forged 4 P f g) :=
  Leaves.bind (P := fun v => ¬ v) (Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ a => h a.2) fun _ a b => a b.1
theorem won : Won := fun E F T N C i msg most hi inside => by
  have base := Control.won E F T N C msg (by omega)
  have one (moment) : Graupel.forge F T N moment C (fun y => Control.breaker F T N y.1.pk msg) = 1 := by
    cases moment
    · exact base.2
    · exact le_antisymm (Env.pr_le_one ..) (base.2 ▸ Control.later E F T N C _)
  refine ⟨fun x => ⟨⟨le_rfl.trans (Nat.zero_le _), fun _ => (base.1 x).1⟩, ⟨le_rfl, fun _ => (base.1 x).2⟩⟩,
    fun moment => ⟨Witness.Idle.pr_zero _ _ ?_, (transfer _ _).trans (behind_spoiler ▸ one moment)⟩,
    Witness.Idle.pr_zero _ _ ?_, (release_transfer _).trans ?_⟩
  · refine Leaves.bind (P := fun r => ¬ (model F T N).Protects r.2.log true r.1.origin) ?_ fun r h => never_forged h
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    refine Leaves.bind (Spoilt.first hi d.1 d.2.1 d.2.2) fun r b => ?_
    exact (Witness.Idle.lv_serve _ _ Spoilt.stays _ r.2 (origin d.1.pk) b).mono fun r ⟨o, s⟩ => o ▸ s.lost hi most inside
  · refine Leaves.bind (P := fun r => ¬ (model F T N).Protects r.2.1.log true r.1.origin) ?_ fun r h => never_forged h
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    refine Leaves.bind (P := fun r => Spoilt C i d.1 r.2.1.log) (Leaves.map _ (Spoilt.first hi d.1 d.2.1 d.2.2)) fun r b => ?_
    exact (Witness.Idle.lv_serve (fun s => Spoilt C i d.1 s.1.log) (Release.answer F T N)
      (fun x s h => Leaves.map _ (h.stays x s.1)) _ r.2 (origin d.1.pk) b).mono fun r ⟨o, s⟩ => o ▸ s.lost hi most inside
  · rw [behind_spoiler]
    exact le_antisymm (Env.pr_le_one ..) (one .answered ▸ Control.laterStill E F T N C _)
end Graupel.Heeded
