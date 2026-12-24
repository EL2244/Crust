import Pingo.Witness.Signs.Coordinator
import Pingo.Refused.Main
import Pingo.Game.Contents.Stronger

/-! # Pingo: a control in the game with the engine, in which Reveal does not rest on the approval of the application

In `lax` a signer also takes an approval from the coordinator, as a protocol message. All other steps are those of `whole`. The signer
records which approvals came from its application, and the games at complete contents read these alone. The coordinator then forges, in all
three notions, at least as often as its first signature is valid in the protocol (`LaxWins`).

**Limits.** A request in a message, also a refused one, hides an approval of the application in its run, so these two games excuse less than
their names say. The forger does not use this: it asks no application. Corrupt parties take no step, so with one among the signers the chance is zero. -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest
variable {Γ : Family} {κ : Arith Γ}

/-- An input of the broken signer, as the protocol reads it. A request in a message counts as an approval. -/
def strict : Command (types Γ) ⊕ Inbound κ ⊕ Request (types Γ) → Command (types Γ) ⊕ Inbound κ
  | .inl t => .inl t | .inr (.inl y) => .inr y | .inr (.inr r) => .inl (.sign r)
/-- The runs whose last request came from the application. -/
def owned (n : ℕ) (s : ℕ → Prop) : Command (types Γ) ⊕ Inbound κ ⊕ Request (types Γ) → ℕ → Prop
  | .inl (.sign _) => fun m => m = n ∨ s m
  | .inr (.inr _) => fun m => m ≠ n ∧ s m
  | _ => s
/-- The protocol with this broken step. -/
abbrev lax (κ : Arith Γ) : Scheme (types Γ) κ.Ora κ.Ans :=
  { whole κ with
    In := Inbound κ ⊕ Request (types Γ), State := Signer κ × (ℕ → Prop)
    setup := (fun y => (y.1, fun i => (y.2.1 i, fun _ => False), y.2.2)) <$> (whole κ).setup
    step := fun i n x c s => (fun a => (a.1, a.2, owned n s.2 x)) <$> (whole κ).step i n (strict x) c s.1 }
/-- The message of `scheme` that stands for a message. A request binds nothing. -/
def plainly : Inbound κ ⊕ Request (types Γ) → In Γ := Sum.elim (·.plain) fun _ => .roots
/-- The desk with the approvals of the application. -/
def shown (s : Signer κ × (ℕ → Prop)) : Desk Γ := ⟨s.1.state.desk.pool, fun n => if s.2 n then s.1.state.desk.approved n else none⟩
/-- An approval becomes a message. Commands that a signer ignores become one such command. -/
def slack : Command (types Γ) → Command (types Γ) ⊕ Inbound κ ⊕ Request (types Γ)
  | .sign r => .inr (.inr r) | .other a => .inl (.other a) | _ => .inl (.other none)
/-- The moves of the coordinator are passed on. A second command in one run is refused, as the game refuses it. -/
def passing : (x : Move (whole κ)) → Begun Γ → Prog (Move (lax κ)) Move.Reply (x.Reply × Begun Γ)
  | .oracle z, s => (·, s) <$> call (R := Move.Reply) (Move.oracle (S := lax κ) z)
  | .step i n (.inr y), s => (·, s) <$> call (R := Move.Reply) (Move.step (S := lax κ) i n (.inr (.inl y)))
  | .step i n (.inl t), s => if s i n then pure (none, s) else
      (·, fun i' n' => i' = i ∧ n' = n ∨ s i' n') <$> call (R := Move.Reply) (Move.step (S := lax κ) i n (slack t))
  | .corrupt i, s => (fun r => (r.map (·.1), s)) <$> call (R := Move.Reply) (Move.corrupt (S := lax κ) i)
  | .ideal c x, s => (·, s) <$> call (R := Move.Reply) (Move.ideal (S := lax κ) c x)
/-- The forger: the coordinator, which asks no application for an approval. -/
def thief (κ : Arith Γ) (J : Job Γ) : Adversary (lax κ) (Forgery (types Γ)) := fun v =>
  Prod.fst <$> (signer κ J (v.1, fun i => (v.2 i).map (·.1))).serve passing fun _ _ => False

/-- **A control.** The forger wins against the broken signer at least as often as the first signature of the coordinator is valid in the
protocol: at approval, at complete contents, and there also where commands to move the key count for nothing. -/
def LaxWins : Prop := ∀ (Γ : Family) (κ : Arith Γ) (J : Job Γ) (C : Finset (Party Γ)), #C ≤ Γ.row.f → Γ.row.f < Γ.row.T →
  let M : Model (lax κ) := .static fun _ => Γ.row.f
  let x := (Model.static fun _ => Γ.row.f : Model (whole κ)).adv κ.rom C (first κ J) (network κ J)
  x ≤ M.adv κ.rom C (M.unapproved 4) (thief κ J) ∧ x ≤ κ.rom.Pr (Contents.game (lax κ) plainly shown C (thief κ J)) ∧
    x ≤ κ.rom.Pr (Refused.game (lax κ) plainly shown C (thief κ J))

namespace Lax
/-- The record of bindings. -/
abbrev Bound (Γ : Family) := Set (Party Γ × Content Γ)
abbrev one (κ : Arith Γ) : Model (whole κ) := .static fun _ => Γ.row.f
abbrev two (κ : Arith Γ) : Model (lax κ) := .static fun _ => Γ.row.f
abbrev host (κ : Arith Γ) := noting (two κ).answer fun x a g => Contents.bindings (lax κ) plainly (fun i => shown (g.state i)) x a
/-- The two games agree on all but their logs, the second log shows no approval and no resharing, and nothing is bound. -/
structure Twin (C : Finset (Party Γ)) (p : Public Γ.X) (g : Config (whole κ)) (u : Begun Γ × Config (lax κ) × Bound Γ) : Prop where
  (pub : g.log.pub = p) (pub' : u.2.1.log.pub = p) (state : u.2.1.state = fun i => (g.state i, fun _ => False))
  (shared : u.2.1.shared = g.shared) (bad : g.log.Corrupt = (· ∈ C)) (bad' : u.2.1.log.Corrupt = (· ∈ C))
  begun : ∀ i ∉ C, ∀ n, u.1 i n ↔ ∃ t, g.log.Started i n t
  quiet : ∀ i n t, u.2.1.log.Started i n t → u.1 i n ∧ ∃ a, t = .other a
  none : u.2.2 = ∅
variable {C : Finset (Party Γ)} {p : Public Γ.X} {g : Config (whole κ)} {u : Begun Γ × Config (lax κ) × Bound Γ}
theorem unbound {st : Party Γ → Signer κ × (ℕ → Prop)} (h : ∀ i n, ¬ (st i).2 n) (x a) :
    Contents.bindings (lax κ) plainly (fun i => shown (st i)) x a = ∅ := by
  unfold Contents.bindings
  split
  · exact Set.eq_empty_of_forall_notMem fun z ⟨_, k, _, _, _, _, _, _, _, e, _⟩ => by simp [shown, h] at e
  · rfl
theorem Twin.note (e : Twin C p g u) (x a) : u.2.2 ∪ Contents.bindings (lax κ) plainly (fun i => shown (u.2.1.state i)) x a = u.2.2 := by
  rw [unbound (by simp [e.state]), Set.union_empty]
theorem run_eq (e : Twin C p g u) {i n x x'} (h : ∀ s, Signer.step i n s (strict x') = Signer.step i n s x)
    (o : owned n (fun _ => False) x' = fun _ => False) :
    runM (lax κ) u.2.1.log.Corrupt i n x' (u.2.1.state i) u.2.1.shared = (fun r => ((r.1.1, r.1.2, fun _ => False), r.2)) <$>
      runM (whole κ) g.log.Corrupt i n x (g.state i) g.shared := by
  have l : (lax κ).link (· ∈ C) i = (whole κ).link (· ∈ C) i := by funext x z; cases x <;> rfl
  simp only [runM, e.state, e.shared, e.bad, e.bad', h, l, o, Prog.map_bind', serve_map, Functor.map_map]
theorem strict_slack (i n) (t : Command (types Γ)) (s : Signer κ) : Signer.step i n s (strict (slack t)) = Signer.step i n s (.inl t) := by
  cases t <;> rfl
theorem owned_slack (n) (t : Command (types Γ)) : owned (κ := κ) n (fun _ => False) (slack t) = fun _ => False := by
  cases t <;> first | rfl | exact funext fun _ => propext (and_iff_right_of_imp False.elim)
theorem agree (x : Move (whole κ)) (e : Twin C p g u) :
    ∃ P : Prog κ.Ora κ.Ans ((x.Reply × Config (whole κ)) × (x.Reply × Begun Γ × Config (lax κ) × Bound Γ)),
      (one κ).answer x g = Prod.fst <$> P ∧
      (fun r => (r.1.1, r.1.2, r.2)) <$> (passing x u.1).serve (host κ) u.2 = Prod.snd <$> P ∧
      Leaves (fun r => (r.1.1 = r.2.1 ∧ Twin C p r.1.2 r.2.2) ∨ False) P := by
  have same : Twin C p g (u.1, u.2.1, u.2.2 ∪ ∅) := by rw [Set.union_empty]; exact e
  cases x with
  | oracle o => exact ⟨(fun v => ((v, g), (v, u.1, u.2.1, u.2.2 ∪ ∅))) <$> call o, rfl, rfl, fun _ => .inl ⟨rfl, same⟩⟩
  | corrupt i =>
    refine ⟨.ret ((none, g), (none, u.1, u.2.1, u.2.2 ∪ ∅)), ?_, ?_, .inl ⟨rfl, same⟩⟩
    · simp only [Model.answer, Model.static, false_and, if_false]; rfl
    · simp only [passing, serve_map, serve_call, noting, Model.answer, Model.static, false_and, if_false]; rfl
  | ideal c a =>
    refine ⟨.ret ((if ∀ i ∈ c, i ∈ C then some (a.answer c g.shared) else none, g),
      (if ∀ i ∈ c, i ∈ C then some (a.answer c g.shared) else none, u.1, u.2.1, u.2.2 ∪ ∅)), ?_, ?_, .inl ⟨rfl, same⟩⟩
    · simp only [Model.answer, e.bad]; split_ifs <;> rfl
    · simp only [passing, serve_map, serve_call, noting, Model.answer, e.bad', ← e.shared]; split_ifs <;> rfl
  | step i n y =>
    by_cases hi : i ∈ C
    · have a : (one κ).answer (.step i n y) g = .ret (none, g) := answer_step_stop _ _ _ _ _ fun k => k.1 (e.bad ▸ hi)
      have b x : host κ (.step i n x) u.2 = .ret (none, u.2) := by
        rw [host, noting, answer_step_stop _ _ _ _ _ fun k => k.1 (e.bad' ▸ hi)]
        exact congrArg (fun B => Prog.ret (none, u.2.1, B)) (e.note _ _)
      rcases y with t | y
      · by_cases s : u.1 i n
        · exact ⟨.ret ((none, g), (none, u)), a, by rw [passing, if_pos s]; rfl, .inl ⟨rfl, e⟩⟩
        · refine ⟨.ret ((none, g), (none, fun i' n' => i' = i ∧ n' = n ∨ u.1 i' n', u.2)), a,
            by rw [passing, if_neg s, serve_map, serve_call, b]; rfl, .inl ⟨rfl, e.pub, e.pub', e.state, e.shared, e.bad, e.bad',
              fun j hj m => (or_iff_right fun k : j = i ∧ m = n => hj (k.1 ▸ hi)).trans (e.begun j hj m),
              fun j m t k => ⟨.inr (e.quiet j m t k).1, (e.quiet j m t k).2⟩, e.none⟩⟩
      · exact ⟨.ret ((none, g), (none, u)), a, by rw [passing, serve_map, serve_call, b]; rfl, .inl ⟨rfl, e⟩⟩
    have n₁ : ¬ g.log.Corrupt i := e.bad ▸ hi
    have n₂ : ¬ u.2.1.log.Corrupt i := e.bad' ▸ hi
    have st x x' o o' q z z' : (u.2.1.next i n x' o' (q, fun _ => False) z').state = fun j => ((g.next i n x o q z).state j, fun _ => False) :=
      funext fun j => by
        by_cases c : j = i
        · subst c; rw [Config.next_self, Config.next_self]
        · rw [Config.next_ne _ _ _ _ _ _ _ c, Config.next_ne _ _ _ _ _ _ _ c, e.state]
    have next {x x' s} {r : ((Option (Said Γ) × κ.Sent) × List (Note (types Γ))) × Signer κ} {z}
        (begun : ∀ j ∉ C, ∀ m, s j m ↔ ∃ t, j = i ∧ m = n ∧ x = .inl t ∨ g.log.Started j m t)
        (quiet : ∀ j m t, j = i ∧ m = n ∧ x' = .inl t ∨ u.2.1.log.Started j m t → s j m ∧ ∃ a, t = .other a) :
        Twin C p (g.next i n x r.1 r.2 z) (s, u.2.1.next i n x' r.1 (r.2, fun _ => False) z, u.2.2) :=
      ⟨e.pub, e.pub', st _ _ _ _ _ _ _, rfl, (funext fun j => propext (Config.next_corrupt ..)).trans e.bad,
        (funext fun j => propext (Config.next_corrupt ..)).trans e.bad', by simpa only [Config.next_started] using begun,
        by simpa only [Config.next_started] using quiet, e.none⟩
    have runs {x x'} (ok : x'.isLeft → ∀ t, ¬ u.2.1.log.Started i n t) (h : ∀ s, Signer.step i n s (strict x') = Signer.step i n s x)
        (o : owned n (fun _ => False) x' = fun _ => False) : host κ (.step i n x') u.2 =
        (runM (whole κ) g.log.Corrupt i n x (g.state i) g.shared).bind fun r =>
          .ret (some r.1.1, u.2.1.next i n x' r.1.1 (r.1.2, fun _ => False) r.2, u.2.2) := by
      rw [host, noting, answer_step_ok _ _ _ _ _ ⟨n₂, trivial, ok⟩, run_eq e h o, Prog.bind_map', Prog.map_bind']
      refine congrArg _ (funext fun r => congrArg (fun B => Prog.ret (some r.1.1, _, B)) ?_)
      rw [unbound (by simp [st x x' r.1.1 r.1.1 r.1.2 r.2 r.2]), Set.union_empty]
    rcases y with t | y
    · by_cases s : u.1 i n
      · refine ⟨.ret ((none, g), (none, u)), answer_step_stop _ _ _ _ _ fun k => ?_, by rw [passing, if_pos s]; rfl, .inl ⟨rfl, e⟩⟩
        exact ((e.begun i hi n).1 s).elim (k.2.2 rfl)
      refine joint_of (runM (whole κ) g.log.Corrupt i n (.inl t) (g.state i) g.shared)
        (fun r => (some r.1.1, g.next i n (.inl t) r.1.1 r.1.2 r.2))
        (fun r => (some r.1.1, fun i' n' => i' = i ∧ n' = n ∨ u.1 i' n', u.2.1.next i n (slack t) r.1.1 (r.1.2, fun _ => False) r.2, u.2.2))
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
      · rw [passing, if_neg s, serve_map, serve_call, runs (fun _ t k => s (e.quiet _ _ _ k).1) (strict_slack i n t) (owned_slack n t),
          Prog.map_bind', Prog.map_bind']
        rfl
    · refine joint_of (runM (whole κ) g.log.Corrupt i n (.inr y) (g.state i) g.shared)
        (fun r => (some r.1.1, g.next i n (.inr y) r.1.1 r.1.2 r.2))
        (fun r => (some r.1.1, u.1, u.2.1.next i n (.inr (.inl y)) r.1.1 (r.1.2, fun _ => False) r.2, u.2.2))
        (fun r => .inl ⟨rfl, next (fun j hj m => by simpa using e.begun j hj m) fun j m t' k => e.quiet j m t' (by simpa using k)⟩)
        (answer_step_ok _ _ _ _ _ ⟨n₁, trivial, fun h => by cases h⟩) ?_
      rw [passing, serve_map, serve_call, runs (x := .inr y) (fun h => by cases h) (fun _ => rfl) rfl, Prog.map_bind', Prog.map_bind']
      rfl
variable (e : Twin C p g u) (few : #C ≤ Γ.row.f) (lt : Γ.row.f < Γ.row.T)
include e few
theorem Twin.corrupt {Q : Party Γ → Prop} (no : ∀ c, ¬ Q c) :
    #{c ∈ (holding p).com.parties | Q c ∨ ¬ (two κ).Honest u.2.1.log (holding p) c} ≤ Γ.row.f :=
  (card_le_card fun i hi => by
    simpa [no, Model.Honest, Log.Party, Model.static, e.bad'] using (mem_filter.1 hi).2).trans few
include lt
theorem Twin.not_agreed (new) : ¬ (two κ).Agreed u.2.1.log (strictAt 4) (holding p) new := fun ⟨_, k⟩ =>
  lt.not_ge (k.trans (e.corrupt few fun _ ⟨_, _, _, s⟩ => let ⟨_, q⟩ := (e.quiet _ _ _ s).2; nomatch q))
theorem Twin.protects : (two κ).Protects u.2.1.log (strictAt 4) (holding p) := by
  refine ⟨.inl (e.pub' ▸ rfl), fun k hk => ?_⟩
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (e.not_agreed few lt _)
  have := e.corrupt few (Q := fun _ => False) fun _ => id
  simp only [false_or] at this
  exact ⟨this.trans_lt lt, this⟩
theorem Twin.new (m σ) : (two κ).New u.2.1.log u.2.1.log.Approved false 4 ⟨holding p, m, σ⟩ := fun k hk => by
  obtain rfl : k = holding p := by
    induction hk with
    | first => rfl
    | next _ a _ _ ih => exact absurd (ih ▸ a) (e.not_agreed few lt _)
  rintro ⟨r, -, k, -⟩
  exact lt.not_ge (k.trans (e.corrupt few fun _ ⟨_, _, _, s⟩ => let ⟨_, q⟩ := (e.quiet _ _ _ s).2; nomatch q))
theorem Twin.incomplete (m) : ¬ ∃ x : Content Γ, x.msg = m ∧ x.Complete C u.2.2 := fun ⟨x, _, k⟩ => by
  have := card_le_card_of_injOn x.L.S (s := univ) (t := C) (fun j _ => by_contra fun n => by simpa [e.none] using k j n)
    x.L.S.injective.injOn
  simp at this; omega
omit e few lt
/-- The run with the record of bindings, judged by `W` beside the verifier. -/
theorem wins {J : Job Γ} (W : Forgery (types Γ) → Config (lax κ) × Bound Γ → Prop)
    (hW : ∀ p g u σ, Twin C p g u → W ⟨holding p, J.msg, σ⟩ u.2) :
    (one κ).adv κ.rom C (first κ J) (network κ J) ≤ κ.rom.Pr ((lax κ).setup.bind fun y =>
      ((thief κ J (y.1, fun i => if i ∈ C then some (y.2.1 i) else none)).serve (host κ)
        (⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩, ∅)).bind fun r =>
        (· ∧ W r.1 r.2) <$> (lax κ).verify r.2.1.log.pub r.1.origin.key r.1.msg r.1.sig) := by
  refine Prog.Le.pr _ ?_
  rw [Honest.Lax.game_eq, Prog.bind_map']
  refine Prog.Le.bind fun x => ?_
  rw [thief, signer, serve_map, serve_map, serve_map, Prog.serve_serve, Prog.bind_map', Prog.bind_map', Prog.bind_map']
  refine Prog.Le.serve_sim _ _ (Twin C x.1) (fun _ => False) (fun y g u e _ => agree y e) (fun _ _ h => h.elim)
    (fun a g => first κ J a g) (fun a u => (· ∧ W ⟨holding x.1, J.msg, J.output x.1 a⟩ u.2) <$>
      (lax κ).verify u.2.1.log.pub x.1.key.pk J.msg (J.output x.1 a))
    (fun a g u e _ => ?_) (fun _ _ h => h.elim) _ _ _ (.inl ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩)
  · rw [first, e.pub, e.pub', ← bind_pure_comp, ← bind_pure ((whole κ).verify ..)]
    exact Prog.Le.bind fun v => Prog.Le.ret fun k => ⟨k, hW _ _ _ _ e⟩
  · funext i; simp [Log.Corrupt]
  · funext i; simp [Log.Corrupt]
  · simp [Log.Started]
  · simp [Log.Started]
end Lax
theorem laxWins : LaxWins := fun Γ κ J C few lt => by
  refine ⟨(Lax.wins (fun f u => (Lax.two κ).Protects u.1.log (strictAt 4) f.origin ∧ (Lax.two κ).New u.1.log u.1.log.Approved false 4 f)
      fun _ _ _ _ e => ⟨e.protects few lt, e.new few lt _ _⟩).trans_eq (congrArg _ ?_),
    (Lax.wins (fun f u => (Lax.two κ).Protects u.1.log (strictAt 4) f.origin ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C u.2)
      fun _ _ _ _ e => ⟨e.protects few lt, e.incomplete few lt _⟩).trans_eq (congrArg _ ?_),
    (Lax.wins (fun f u => (Lax.two κ).Protects u.1.log.voided (strictAt 4) f.origin ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C u.2)
      fun _ _ _ _ e => ⟨((Common.Threshold.Refused.Proof.swapPlain _ _ _ _ _).1 _ _ _).2.1 (e.protects few lt),
        e.incomplete few lt _⟩).trans_eq (congrArg _ ?_)⟩
  · rw [Honest.Lax.game_eq]
    refine congrArg _ (funext fun y => ?_)
    refine Eq.trans ?_ (congrArg (Prog.bind · _) (Game.Contents.serve_noting _
      (fun x a g => Contents.bindings (lax κ) plainly (fun i => shown (g.state i)) x a) _ (_, ∅)))
    rw [Prog.bind_map']
    simp only [Model.unapproved, Model.forged, Model.valid, bind_pure_comp, Functor.map_map, and_assoc]
  all_goals
    refine congrArg _ (funext fun y => congrArg _ (funext fun r => ?_))
    simp only [Model.valid, bind_pure_comp, Functor.map_map, and_assoc]
end Pingo.Witness.Signs
