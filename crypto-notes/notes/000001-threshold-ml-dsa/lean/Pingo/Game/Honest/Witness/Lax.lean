import Pingo.Statement.Completes
import Common.Threshold.Proof.Copies

/-! # Pingo: a control in which Reveal does not rest on the approval of the application

In `lax` a signer also takes an approval from the coordinator, as a protocol message. All other steps are those of the protocol. The
printed network then forges on each message, at least as often as its first signature is valid in the protocol (`LaxWins`). -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} (J : Job Γ)

/-- The first signature in a report, or a fixed value if there is none. -/
def Job.output (p : Public Γ.X) (r : Report Γ) : Sig :=
  ((r.tried.filterMap fun t => J.signature p t.1 t.2).head?).getD ⟨[], 0, fun _ => false⟩
/-- The verifier accepts this signature. -/
def Job.first : Goal (scheme Γ) (Report Γ × Kept Γ) := fun r c =>
  (scheme Γ).verify c.log.pub c.log.pub.key.pk J.msg (J.output c.log.pub r.1)

/-- An input of the broken signer, as the protocol reads it. A request in a message counts as an approval. -/
def strict : Command (types Γ) ⊕ In Γ ⊕ Request (types Γ) → Command (types Γ) ⊕ In Γ
  | .inl t => .inl t | .inr (.inl y) => .inr y | .inr (.inr r) => .inl (.sign r)
/-- The protocol with this broken step. -/
abbrev lax (Γ : Family) : Scheme (types Γ) (Ora Γ) Ora.Ans :=
  { scheme Γ with In := In Γ ⊕ Request (types Γ), step := fun i n x => (scheme Γ).step i n (strict x) }
/-- An approval becomes a message. Commands that a signer ignores become one such command. -/
def slack : Command (types Γ) → Command (types Γ) ⊕ In Γ ⊕ Request (types Γ)
  | .sign r => .inr (.inr r) | .other a => .inl (.other a) | _ => .inl (.other none)
/-- The runs that got a command. -/
abbrev Begun (Γ : Family) := Party Γ → ℕ → Prop
/-- The moves of the network are passed on. A second command in one run is refused, as the game refuses it. -/
def passing : (x : Move (scheme Γ)) → Begun Γ → Prog (Move (lax Γ)) Move.Reply (x.Reply × Begun Γ)
  | .oracle z, s => (·, s) <$> call (R := Move.Reply) (Move.oracle (S := lax Γ) z)
  | .step i n (.inr y), s => (·, s) <$> call (R := Move.Reply) (Move.step (S := lax Γ) i n (.inr (.inl y)))
  | .step i n (.inl t), s => if s i n then pure (none, s) else
      (·, fun i' n' => i' = i ∧ n' = n ∨ s i' n') <$> call (R := Move.Reply) (Move.step (S := lax Γ) i n (slack t))
  | .corrupt i, s => (·, s) <$> call (R := Move.Reply) (Move.corrupt (S := lax Γ) i)
  | .ideal c x, s => (·, s) <$> call (R := Move.Reply) (Move.ideal (S := lax Γ) c x)
/-- The forger: the printed network, which asks no application for an approval, and its first signature. -/
def Job.thief : Adversary (lax Γ) (Forgery (types Γ)) := fun v =>
  (fun r => ⟨holding v.1, J.msg, J.output v.1 r.1.1⟩) <$> (J.network v).serve passing fun _ _ => False

/-- **A control.** With at most `f` corrupt parties, the forger wins against the broken signer at least as often as the first signature of
the printed network is valid in the protocol. -/
def LaxWins : Prop := ∀ (Γ : Family) (J : Job Γ) (C : Finset (Party Γ)), #C ≤ Γ.row.f → Γ.row.f < Γ.row.T →
  let M : Model (lax Γ) := .static fun _ => Γ.row.f
  (Model.static fun _ => Γ.row.f : Model (scheme Γ)).adv (rom Γ) C J.first J.network ≤ M.adv (rom Γ) C (M.unapproved 4) J.thief

namespace Lax
theorem game_eq {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C win) (A : Adversary S α) :
    M.game C win A = S.setup.bind fun x => ((A (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)).serve M.answer
      ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩).bind fun r => win r.1 r.2 := bind_assoc ..
/-- The two games agree on all but their logs, and the second log shows no approval and no resharing. -/
structure Twin (C : Finset (Party Γ)) (p : Public Γ.X) (g : Config (scheme Γ)) (u : Begun Γ × Config (lax Γ)) : Prop where
  (pub : g.log.pub = p) (pub' : u.2.log.pub = p) (state : u.2.state = g.state) (shared : u.2.shared = g.shared)
  (bad : g.log.Corrupt = (· ∈ C)) (bad' : u.2.log.Corrupt = (· ∈ C))
  begun : ∀ i ∉ C, ∀ n, u.1 i n ↔ ∃ t, g.log.Started i n t
  quiet : ∀ i n t, u.2.log.Started i n t → u.1 i n ∧ ∃ a, t = .other a
abbrev one (Γ : Family) : Model (scheme Γ) := .static fun _ => Γ.row.f
abbrev two (Γ : Family) : Model (lax Γ) := .static fun _ => Γ.row.f
variable {C : Finset (Party Γ)} {p : Public Γ.X} {g : Config (scheme Γ)} {u : Begun Γ × Config (lax Γ)}
theorem run_eq (e : Twin C p g u) {i n x x'} (h : State.step i n (strict x') = State.step i n x) :
    runM (lax Γ) u.2.log.Corrupt i n x' (u.2.state i) u.2.shared = runM (scheme Γ) g.log.Corrupt i n x (g.state i) g.shared := by
  have l : (lax Γ).link (· ∈ C) i = (scheme Γ).link (· ∈ C) i := by funext x z; cases x <;> rfl
  simp only [runM, e.state, e.shared, e.bad, e.bad', h, l]
theorem strict_slack (i n) (t : Command (types Γ)) : State.step i n (strict (slack t)) = State.step i n (.inl t) := by
  cases t <;> rfl
theorem agree (x : Move (scheme Γ)) (e : Twin C p g u) :
    ∃ P : Prog (Ora Γ) Ora.Ans ((x.Reply × Config (scheme Γ)) × (x.Reply × Begun Γ × Config (lax Γ))),
      (one Γ).answer x g = Prod.fst <$> P ∧
      (fun r => (r.1.1, r.1.2, r.2)) <$> (passing x u.1).serve (two Γ).answer u.2 = Prod.snd <$> P ∧
      Leaves (fun r => (r.1.1 = r.2.1 ∧ Twin C p r.1.2 r.2.2) ∨ False) P := by
  cases x with
  | oracle o => exact ⟨(fun v => ((v, g), (v, u))) <$> call o, rfl, rfl, fun _ => .inl ⟨rfl, e⟩⟩
  | corrupt i =>
    refine ⟨.ret ((none, g), (none, u)), ?_, ?_, .inl ⟨rfl, e⟩⟩
    · simp only [Model.answer, Model.static, false_and, if_false]; rfl
    · simp only [passing, serve_map, serve_call, Model.answer, Model.static, false_and, if_false]; rfl
  | ideal c a =>
    by_cases hc : ∀ i ∈ c, i ∈ C
    · refine ⟨.ret ((some (g.shared.answer (· ∈ C) c a).1, { g with shared := (g.shared.answer (· ∈ C) c a).2 }),
        (some (g.shared.answer (· ∈ C) c a).1, u.1, { u.2 with shared := (g.shared.answer (· ∈ C) c a).2 })), ?_, ?_,
        .inl ⟨rfl, e.pub, e.pub', e.state, rfl, e.bad, e.bad', e.begun, e.quiet⟩⟩
      · simp only [Model.answer, e.bad, if_pos hc]; rfl
      · simp only [passing, serve_map, serve_call, Model.answer, e.bad', e.shared, if_pos hc]; rfl
    · refine ⟨.ret ((none, g), (none, u)), ?_, ?_, .inl ⟨rfl, e⟩⟩
      · simp only [Model.answer, e.bad, if_neg hc]; rfl
      · simp only [passing, serve_map, serve_call, Model.answer, e.bad', if_neg hc]; rfl
  | step i n y =>
    by_cases hi : i ∈ C
    · have a : (one Γ).answer (.step i n y) g = .ret (none, g) := answer_step_stop _ _ _ _ _ fun k => k.1 (e.bad ▸ hi)
      have b x : (two Γ).answer (.step i n x) u.2 = .ret (none, u.2) := answer_step_stop _ _ _ _ _ fun k => k.1 (e.bad' ▸ hi)
      rcases y with t | y
      · by_cases s : u.1 i n
        · exact ⟨.ret ((none, g), (none, u)), a, by rw [passing, if_pos s]; rfl, .inl ⟨rfl, e⟩⟩
        · refine ⟨.ret ((none, g), (none, fun i' n' => i' = i ∧ n' = n ∨ u.1 i' n', u.2)), a,
            by rw [passing, if_neg s, serve_map, serve_call, b]; rfl, .inl ⟨rfl, e.pub, e.pub', e.state, e.shared, e.bad, e.bad',
              fun j hj m => (or_iff_right fun k : j = i ∧ m = n => hj (k.1 ▸ hi)).trans (e.begun j hj m),
              fun j m t k => ⟨.inr (e.quiet j m t k).1, (e.quiet j m t k).2⟩⟩⟩
      · exact ⟨.ret ((none, g), (none, u)), a, by rw [passing, serve_map, serve_call, b]; rfl, .inl ⟨rfl, e⟩⟩
    have n₁ : ¬ g.log.Corrupt i := e.bad ▸ hi
    have n₂ : ¬ u.2.log.Corrupt i := e.bad' ▸ hi
    have next {x x' s} {r : (Option (Said Γ) × List (Note (types Γ))) × State Γ} {z}
        (begun : ∀ j ∉ C, ∀ m, s j m ↔ ∃ t, j = i ∧ m = n ∧ x = .inl t ∨ g.log.Started j m t)
        (quiet : ∀ j m t, j = i ∧ m = n ∧ x' = .inl t ∨ u.2.log.Started j m t → s j m ∧ ∃ a, t = .other a) :
        Twin C p (g.next i n x r.1 r.2 z) (s, u.2.next i n x' r.1 r.2 z) :=
      ⟨e.pub, e.pub', by simp only [Config.next, e.state], rfl, (funext fun j => propext (Config.next_corrupt ..)).trans e.bad,
        (funext fun j => propext (Config.next_corrupt ..)).trans e.bad', by simpa only [Config.next_started] using begun,
        by simpa only [Config.next_started] using quiet⟩
    rcases y with t | y
    · by_cases s : u.1 i n
      · refine ⟨.ret ((none, g), (none, u)), answer_step_stop _ _ _ _ _ fun k => ?_, by rw [passing, if_pos s]; rfl, .inl ⟨rfl, e⟩⟩
        exact ((e.begun i hi n).1 s).elim (k.2.2 rfl)
      refine joint_of (runM (scheme Γ) g.log.Corrupt i n (.inl t) (g.state i) g.shared)
        (fun r => (some r.1.1, g.next i n (.inl t) r.1.1 r.1.2 r.2))
        (fun r => (some r.1.1, fun i' n' => i' = i ∧ n' = n ∨ u.1 i' n', u.2.next i n (slack t) r.1.1 r.1.2 r.2))
        (fun r => .inl ⟨rfl, next ?_ ?_⟩)
        (answer_step_ok _ _ _ _ _ ⟨n₁, trivial, fun _ t k => s ((e.begun i hi n).2 ⟨t, k⟩)⟩) ?_
      rotate_left
      · intro j hj m
        rw [e.begun j hj m]
        exact ⟨fun k => k.elim (fun k => ⟨t, .inl ⟨k.1, k.2, rfl⟩⟩) fun ⟨t, k⟩ => ⟨t, .inr k⟩,
          fun ⟨t, k⟩ => k.imp (fun k => ⟨k.1, k.2.1⟩) fun k => ⟨t, k⟩⟩
      · rintro j m t' (⟨a, b, c⟩ | k)
        · refine ⟨.inl ⟨a, b⟩, ?_⟩
          cases t <;> cases c <;> exact ⟨_, rfl⟩
        · exact ⟨.inr (e.quiet j m t' k).1, (e.quiet j m t' k).2⟩
      · rw [passing, if_neg s, serve_map, serve_call, answer_step_ok _ _ _ _ _ ⟨n₂, trivial, fun _ t k => s (e.quiet _ _ _ k).1⟩,
          run_eq e (strict_slack i n t), Prog.map_bind', Prog.map_bind']
        rfl
    · refine joint_of (runM (scheme Γ) g.log.Corrupt i n (.inr y) (g.state i) g.shared)
        (fun r => (some r.1.1, g.next i n (.inr y) r.1.1 r.1.2 r.2))
        (fun r => (some r.1.1, u.1, u.2.next i n (.inr (.inl y)) r.1.1 r.1.2 r.2))
        (fun r => .inl ⟨rfl, next (fun j hj m => by simpa using e.begun j hj m) fun j m t' k => e.quiet j m t' (by simpa using k)⟩)
        (answer_step_ok _ _ _ _ _ ⟨n₁, trivial, fun h => by cases h⟩) ?_
      rw [passing, serve_map, serve_call, answer_step_ok _ _ _ _ _ ⟨n₂, trivial, fun h => by cases h⟩, run_eq (x := .inr y) e rfl, Prog.map_bind',
        Prog.map_bind']
      rfl
variable (e : Twin C p g u) (few : #C ≤ Γ.row.f) (lt : Γ.row.f < Γ.row.T)
include e few
theorem Twin.corrupt {Q : Party Γ → Prop} (no : ∀ c, ¬ Q c) :
    #{c ∈ (holding p).com.parties | Q c ∨ ¬ (two Γ).Honest u.2.log (holding p) c} ≤ Γ.row.f :=
  (card_le_card fun i hi => by
    simpa [no, Model.Honest, Log.Party, Model.static, e.bad'] using (mem_filter.1 hi).2).trans few
include lt
theorem Twin.not_agreed (new) : ¬ (two Γ).Agreed u.2.log (strictAt 4) (holding p) new := fun ⟨_, k⟩ =>
  lt.not_ge (k.trans (e.corrupt few fun _ ⟨_, _, _, s⟩ => let ⟨_, q⟩ := (e.quiet _ _ _ s).2; nomatch q))
theorem Twin.protects : (two Γ).Protects u.2.log (strictAt 4) (holding p) := by
  refine ⟨.inl (e.pub' ▸ rfl), fun k hk => ?_⟩
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (e.not_agreed few lt _)
  have := e.corrupt few (Q := fun _ => False) fun _ => id
  simp only [false_or] at this
  exact ⟨this.trans_lt lt, this⟩
theorem Twin.new (m σ) : (two Γ).New u.2.log u.2.log.Approved false 4 ⟨holding p, m, σ⟩ := fun k hk => by
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a _ _ ih => exact absurd (ih ▸ a) (e.not_agreed few lt _)
  rintro ⟨r, -, k, -⟩
  exact lt.not_ge (k.trans (e.corrupt few fun _ ⟨_, _, _, s⟩ => let ⟨_, q⟩ := (e.quiet _ _ _ s).2; nomatch q))
end Lax
theorem laxWins : LaxWins := fun Γ J C few lt => by
  refine Prog.Le.pr _ ?_
  rw [Lax.game_eq, Lax.game_eq]
  refine Prog.Le.bind fun x => ?_
  rw [Job.thief, serve_map, Prog.serve_serve, Prog.bind_map', Prog.bind_map']
  refine Prog.Le.serve_sim _ _ (Lax.Twin C x.1) (fun _ => False) (fun y g u e _ => Lax.agree y e) (fun _ _ h => h.elim)
    (fun a g => J.first a g) (fun a u => (Lax.two Γ).unapproved 4 ⟨holding x.1, J.msg, J.output x.1 a.1⟩ u.2)
    (fun a g u e _ => ?_) (fun _ _ h => h.elim) _ _ _ (.inl ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩)
  · simp only [Job.first, Model.unapproved, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left,
      e.pub, e.pub']
    rw [Prog.bind_map']
    exact Prog.Le.bind fun v => Prog.Le.ret fun k => ⟨⟨k, e.protects few lt⟩, e.new few lt _ _⟩
  · funext i; simp [Log.Corrupt]
  · funext i; simp [Log.Corrupt]
  · simp [Log.Started]
  · simp [Log.Started]
end Pingo.Honest
