import Refine.GyreHelpedBatch.Proof.Play.Good
import GyreHelped.Links.Proof.Follow.HandoffReceive
/-! # The forger's own moves -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {T : Tab c} {g : F11} {ω : Table c.p lock} {s s' : Rec c}
/-- An entry of key generation. -/
def keyed : Said c.p → Prop | .echo .. | .label _ => False | _ => True
/-- What a free move leaves as it is. -/
structure Untouched (s s' : Rec c) : Prop where
  batches : s'.batches = s.batches
  spent : s'.spent = s.spent
  nonces : s'.nonces = s.nonces
  rounds : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3
  said : ∃ l, s'.said = l ++ s.said ∧ ∀ e ∈ l, keyed e.2
theorem Untouched.set {s₀ : Rec c} (h : Untouched s s₀) {ks sd} (e : ∃ l, sd = l ++ s₀.said ∧ ∀ e ∈ l, keyed e.2) :
    Untouched s { s₀ with keys := ks, said := sd } := by
  obtain ⟨l, rfl, hl⟩ := e
  obtain ⟨l', e', hl'⟩ := h.said
  exact ⟨h.batches, h.spent, h.nonces, h.rounds, l ++ l', by rw [e', List.append_assoc],
    fun z hz => (List.mem_append.1 hz).elim (hl z) (hl' z)⟩
theorem stepPlan_keyed {Q R α} (r : Run c.p) (own) (j cv sent) (P : Plan 1 Fq α) (mv : Move c.p lock) (x said) :
    Leaves (fun y => ∃ l, y.2.2 = l ++ said ∧ ∀ e ∈ l, keyed e.2) (stepPlan (Q := Q) (R := R)
      { echo := .keyEcho r, sealOf := some (.sealed r), coin := (fun V t => (.inr (r, V), t)), ownSend := own } j cv sent P mv x said) := by
  unfold stepPlan
  split
  · exact ⟨[], rfl, by simp⟩
  split <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp [keyed]⟩
    | exact leaves_map _ (leaves_all _ fun _ => ⟨[], rfl, by simp⟩)
theorem keyStep_untouched {Q R} (mv : Move c.p lock) (n : ℕ) : Leaves (fun y => Untouched s y.2)
    (procStep (Q := Q) (R := R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inr n) s) := by
  have same : Untouched s s := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
  unfold procStep
  dsimp only
  split
  · split
    · refine leaves_map _ (leaves_mono (stepPlan_keyed _ _ _ _ _ _ _ _ _) ?_)
      refine fun y hy => Untouched.set ?_ hy
      split
      · split_ifs
        · exact same
        · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
      · split_ifs
        · exact same
        · refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, _, rfl, fun z hz => ?_⟩
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; trivial
      · exact same
    · split
      · show Untouched s _
        split_ifs
        · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
        · exact same
      · exact same
  · exact same
theorem free_untouched {mv : Move c.p lock} (f : Free mv) {v} (u : Under T (answerAt g ω mv s) (v, s')) : Untouched s s' := by
  have same : Untouched s s := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
  have proc {mv n v} (hn : Sum.isRight n = true) (u : Under T (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s) (v, s')) :
      Untouched s s' := by
    obtain ⟨n, rfl⟩ := Sum.isRight_iff.1 hn
    exact u.leaves (keyStep_untouched mv n)
  cases mv with
  | coin x => obtain ⟨_, -, e⟩ := under_map.1 u; cases e; exact same
  | oracle x => obtain ⟨_, -, e⟩ := under_map.1 u; cases e; exact same
  | keygen x r =>
    simp only [answerAt, answer, answerWith, under_pure] at u
    split_ifs at u <;> cases u
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
    · exact same
  | receive i r rc =>
    simp only [answerAt, answer, answerWith, under_pure] at u
    split_ifs at u <;> cases u
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, [], rfl, by simp⟩
    · exact same
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact proc f u
  | _ => exact f.elim
theorem Good.untouched {k x} (h : Good O key ω T k s x) (r : Reach ω s') (ex : Extends s s') (u : Untouched s s') :
    Good O key ω T k s' x := by
  obtain ⟨l, e, hl⟩ := u.said
  have sd (z) (hz : ¬ keyed z.2) : z ∈ s'.said ↔ z ∈ s.said := by
    rw [e, List.mem_append]; exact ⟨fun h => h.resolve_left fun m => hz (hl z m), .inr⟩
  exact ⟨r, h.procs.frame h.reach ex (u.batches ▸ List.prefix_rfl) u.spent (fun _ _ _ => sd _ id) rfl rfl rfl,
    h.labels.frame (fun _ _ => sd _ id) rfl rfl, h.signers.frame h.reach ex List.prefix_rfl rfl rfl u.nonces u.rounds rfl⟩
/-- A holder that stored the last messages has a key. -/
theorem stored_key (r' : Reach ω s) (hB : c.shared = false) {i r rc} (h : (i, r, rc) ∈ s.accepted) :
    (holderKey GyreHelped.expand slots ω s i r).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, h, by simp⟩ :
    (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isSome)
  obtain ⟨j, hj, good⟩ := _root_.GyreHelped.Links.Hand.head_J c.ok
  obtain ⟨i', r₁, rc'⟩ := y
  obtain ⟨rfl, rfl⟩ : i' = i ∧ r₁ = r := by simpa using List.find?_some hy
  obtain ⟨-, z, hz, -, o, ho⟩ := r'.core.said _ _ (r'.core.accepted _ _ _ (List.mem_of_find?_eq_some hy) j good)
  unfold holderKey
  dsimp only
  rw [if_neg (by simp [hB]), hy, Option.bind_some, hj, Option.bind_some, hz, Option.bind_some, ho]
  rfl
theorem step_model (mv) : Step O key (.model mv) := by
  intro ω T k s x g v h k' s' good did
  obtain ⟨r', ex⟩ := did.reach good.reach
  obtain ⟨mv, f⟩ := mv
  have plain (e : shim O key (.model ⟨mv, f⟩) k = (·, .skip, k) <$> move mv) : Follows' O key ω T x g (.model ⟨mv, f⟩) v h k' s' := by
    rw [e] at did
    obtain ⟨a, d, e⟩ := did_map.1 did
    cases e
    exact .inl ⟨rfl, good.untouched r' ex (free_untouched f (did_move.1 d))⟩
  cases mv with
  | receive i r rc =>
    obtain ⟨a, s₁, d, e⟩ := did_bind.1 did
    obtain ⟨e, rfl⟩ := did_pure.1 e
    cases e
    have u := did_move.1 d
    have G := good.untouched r' ex (free_untouched f u)
    refine .inl ⟨rfl, ?_⟩
    split_ifs with hv
    · refine ⟨G.reach, G.procs.frame r' (.refl _) List.prefix_rfl rfl (fun _ _ _ => .rfl) rfl rfl rfl, G.labels.frame (fun _ _ => .rfl) rfl rfl,
        ⟨fun i r z hz => (G.signers.ok i r z hz).frame r' (.refl _) List.prefix_rfl (fun _ _ e => e) (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) rfl,
          G.signers.none, G.signers.apart, fun i' r₁ m => ?_⟩⟩
      rcases List.mem_cons.1 m with e | m
      · cases e
        simp only [answerAt, answer, answerWith, under_pure] at u
        split_ifs at u with hc <;> cases u
        · exact stored_key r' hc.2.1 (rc := rc) (by simp)
        · cases hv
      · exact G.signers.stored _ _ m
    · exact G
  | _ => exact plain rfl
end Refine.GyreHelpedBatch.Play
