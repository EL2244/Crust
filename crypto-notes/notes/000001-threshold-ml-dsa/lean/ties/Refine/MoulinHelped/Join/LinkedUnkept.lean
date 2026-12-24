import Refine.MoulinHelped.Join.LinkedWire
import Refine.MoulinHelped.Join.PlanWireHold
import Refine.MoulinHelped.Join.SettleReply
open MoulinHelped
/-! # A reply before the commit point leaves its link at steps that keep no batch -/
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg Refine.Helped.Wired
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

/-- The steps from number N on keep no batch. -/
def Fresh (N : ℕ) (z : State G) : Prop := ∀ n a, N ≤ n → z.runs[n]? = some a → a.result = none
theorem Fresh.set {N} {s s' : State G} (h : Fresh N s) {c a b} (e : s'.runs = s.runs.set c b) (ha : s.runs[c]? = some a)
    (u : b.result = a.result) : Fresh N s' := fun n x hn hx => by
  rw [e] at hx
  by_cases v : c = n
  · subst v; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hx; cases hx; rw [u]; exact h _ _ hn ha
  · rw [List.getElem?_set_ne v] at hx; exact h _ _ hn hx
theorem enter_fresh {N} (w) (e : Entry G) (s : State G) (h : Fresh N s) : All (fun y => Fresh N y.2) (State.enter (hooks w) e s) := by
  have fin (m k') (own) : All (fun y => Fresh N y.2) (State.settle (hooks w) s.runs.length (.send m k')
      { s with runs := s.runs ++ [⟨e.party, e.transcript, own, [], none, none⟩] }) := by
    have h' : Fresh N { s with runs := s.runs ++ [⟨e.party, e.transcript, own, [], none, none⟩] } := fun n a hn ha => by
      rcases lt_or_ge n s.runs.length with u | u
      · exact h n a hn (by rwa [List.getElem?_append_left u] at ha)
      · rw [List.getElem?_append_right u] at ha
        cases List.mem_singleton.1 (List.mem_of_getElem? ha); rfl
    simp only [State.settle, List.getElem?_concat_length, Option.elim]
    exact .ret (h'.set rfl List.getElem?_concat_length (by simp [Run.send]))
  unfold State.enter
  dsimp only
  split
  · rw [bind_map_left]; exact (all_true _).bind fun _ _ => fin _ _ _
  · exact fin _ _ _
  · exact fin _ _ _
theorem reply_fresh {N} (c r p d v) (z : GameState G) (h : Fresh N z.2) : All (fun y => Fresh N y.2.2) ((StepCall.reply c r p d v).answer z) := by
  have early (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) :
      All (fun y => Fresh N y.2) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run z.2) := by
    cases F
    case done κ =>
      simp only [World.settle, World.commit]
      rcases Transcript.sid _ with _ | I
      · exact .ret h
      simp only [Option.elim]
      split <;> exact (enter_fresh v _ _ h).map fun _ e => e
    all_goals exact .ret h
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  repeat' split
  all_goals first | exact .ret h | exact (early _ _ _ _ _).map fun _ h => h
theorem step_fresh (l : Link G) {e} (he : l.runBelow = .inl e) (r p) (b : Under G) (f : Feed) :
    Fresh b.1.2.runs.length (vaultAt k X ch (.step l r p) b f).2.1.1.2 := by
  let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim (· matches .reply ..) fun _ => True
  have sec (x : SecretCall G) : Asks A (safely x) := .ask trivial fun _ => .ret
  have arc (o i j) : Asks A (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;>
      first | exact sec _ | exact .ret
  have asks : Asks A ((Vault.step l r p).answer false) := by
    simp only [Vault.answer, he]
    refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
    split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
      Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact rfl) fun _ => .ret
  refine asks.keeps (I := fun b' : Under G => Fresh b.1.2.runs.length b'.1.2) ?_ b f fun n a hn ha => ?_
  · rintro (x | x) s f a i
    · cases x
      case reply => exact (reply_fresh _ _ _ _ _ s.1 i).run ch (fun (q : Box.Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f
      all_goals cases a
    · exact i
  · exact absurd (List.getElem?_eq_some_iff.1 ha).1 (by omega)

variable (k X ch) in
/-- x calls the safe alone, so the game's steps stand. -/
def Aside (x : W G α) : Prop := ∀ w b f, (runW k X ch x w b f).2.1.1 = b.1
theorem as_pure (a : α) : Aside k X ch (pure a) := fun _ _ _ => rfl
theorem as_bind {x : W G α} {g : α → W G β} (hx : Aside k X ch x) (hg : ∀ a, Aside k X ch (g a)) : Aside k X ch (x >>= g) := by
  intro w b f
  have := hx w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [this, (hg a w' b' f').trans this]
theorem as_map {x : W G α} (g : α → β) (hx : Aside k X ch x) : Aside k X ch (g <$> x) := by
  rw [map_eq_pure_bind]; exact as_bind hx fun _ => as_pure _
theorem as_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Aside k X ch (g x)) : Aside k X ch (l.mapM g) := by
  induction l with
  | nil => exact as_pure _
  | cons a l ih => rw [List.mapM_cons]; exact as_bind (hg a) fun _ => as_bind ih fun _ => as_pure _
theorem as_message (l : Link G) (B : Message G) : Aside k X ch (l.message B) := by
  have sec (x : SecretCall G) (h) : Aside k X ch (MoulinHelped.down (.sec x h)) := fun _ _ _ => rfl
  have entry (f : MoulinHelped.Field G) : Aside k X ch (l.entry B f) := by
    cases f <;> try exact as_pure _
    simp only [Link.entry]
    split
    exacts [as_map _ (as_mapM fun _ => sec _ _), as_map _ (as_mapM fun _ => sec _ _), fun w b f => by rw [runW_audit]]
  refine as_map _ (as_mapM fun f => as_bind (entry f) fun x => ?_)
  split
  exacts [as_map _ (as_mapM fun _ => sec _ _), as_map _ (as_mapM fun _ => sec _ _), as_pure _]
theorem put_core (l : Link G) (c said w b f) : (runW k X ch (l.put c said) w b f).2.1.1 = b.1 := by
  cases said
  case sent B => exact as_bind (fun _ _ _ => rfl) (fun _ => as_message _ _) w b f
  all_goals rfl
theorem put_length (l : Link G) (c said w b f) : (runW k X ch (l.put c said) w b f).1.2.links.length = w.links.length := by
  have : Wired.Still k X ch (·.links.length = w.links.length) (l.put c said) := by
    cases said
    case sent b => exact still_bind (still_modify fun _ h => List.length_set.trans h) fun _ => still_message _ _
    all_goals exact still_bind (still_modify fun _ h => List.length_set.trans h) fun _ => hold_pure trivial
  exact (this w b f rfl).1

theorem put_link (l : Link G) (c said w b f) : LinkAt c (·.runBelow = l.runBelow) (runW k X ch (l.put c said) w b f).1.2 := by
  cases said
  case sent B =>
    simp only [Link.put]
    rw [runW_bind, runW_modify]
    dsimp only
    refine (still_message (P := LinkAt c (·.runBelow = l.runBelow)) l B _ b f ?_).1
    exact linkAt_set rfl
  all_goals exact linkAt_set (w := w) (l := { l with isOpen := false }) rfl

variable (k X ch) in
/-- From a state in which link c stands before its commit point, x ends where link c keeps no batch. -/
def Lands (c e : ℕ) (x : W G α) : Prop := ∀ w b f, LinkAt c (·.runBelow = .inl e) w →
  ∀ l n a, (runW k X ch x w b f).1.2.links[c]? = some l → l.runBelow = .inr n → (runW k X ch x w b f).2.1.1.2.runs[n]? = some a → a.result = none
theorem lands_bind {c e} {x : W G α} {g : α → W G β} {V} (hx : Hold k X ch (LinkAt c (·.runBelow = .inl e)) x V)
    (hg : ∀ a, V a → Lands k X ch c e (g a)) : Lands k X ch c e (x >>= g) := by
  intro w b f hw
  have := hx w b f hw
  rw [runW_bind]
  rcases u : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [u] at this
  · exact fun l n a x y => nomatch (this.1 l x).symm.trans y
  · exact hg a (this.2 a rfl) w' b' f' this.1
theorem early_unkept {s : OnState G} {c e : ℕ} {l : Link G} (hl : s.1.1.links[c]? = some l) (he : l.runBelow = .inl e)
    (common private' : Bytes) (f : Feed) : Unkept c (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) := by
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl]
  refine (?_ : Lands k X ch c e _) s.1.1 _ f fun l' u => by cases hl.symm.trans u; exact he
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have post (l₁ : Link G) (x r bad) (h : l₁.runBelow = l.runBelow) : Lands k X ch c e (replyPost c l.task l₁ x r bad) := by
    intro w b f _
    have fresh := step_fresh (k := k) (X := X) (ch := ch) l₁ (h.trans he) r ⟨fun _ => none, l₁.received x, bad⟩ b f
    have put (l₂ : Link G) (said w' b' f') (u : l₂.runBelow = .inl e ∨ l₂.runBelow = .inr b.1.2.runs.length) (v : Fresh b.1.2.runs.length b'.1.2) :
        ∀ l n a, (runW k X ch (l₂.put c said) w' b' f').1.2.links[c]? = some l → l.runBelow = .inr n →
          (runW k X ch (l₂.put c said) w' b' f').2.1.1.2.runs[n]? = some a → a.result = none := by
      intro l' n a x y z
      have : l'.runBelow = l₂.runBelow := put_link l₂ c said w' b' f' l' x
      rw [put_core] at z
      rcases u with u | u <;> cases (this.trans u).symm.trans y
      exact v _ a le_rfl z
    unfold replyPost
    rw [runW_bind, runW_down, vaultAt_look]; dsimp only
    rw [runW_bind, runW_down]; dsimp only
    rw [runW_bind, runW_down, vaultAt_look]; dsimp only
    simp only [List.length_map]
    generalize (vaultAt k X ch (.step l₁ r ⟨fun _ => none, l₁.received x, bad⟩) b f) = y at fresh ⊢
    have side : (if b.1.2.runs.length < y.2.1.1.2.runs.length then Sum.inr b.1.2.runs.length else l₁.runBelow) = .inl e ∨
        (if b.1.2.runs.length < y.2.1.1.2.runs.length then Sum.inr b.1.2.runs.length else l₁.runBelow) = .inr b.1.2.runs.length := by
      split
      exacts [.inr rfl, .inl (h.trans he)]
    split
    · rw [runW_bind, runW_modify]; exact put _ _ _ _ _ side fresh
    · exact put _ _ _ _ _ side fresh
  have keyed (l₁ : Link G) (x s) : Hold k X ch (LinkAt c (·.runBelow = .inl e)) (l₁.keyed k x s) fun l' => l'.runBelow = l₁.runBelow :=
    fun w' b f hw => ⟨(hold_keyed l₁ x s _ b f hw).1, (Cored.lv_keyed l₁ x s w' b f).2⟩
  have owe (l₁ : Link G) (x r bad) (h : l₁.runBelow = l.runBelow) : Lands k X ch c e (replyOwe c l.task l₁ x r bad) := fun w b f => by
    obtain ⟨_, _, _, u⟩ := owe_run k X ch w b f c l.task l₁ x r bad
    rw [u]; exact post _ x r bad (by exact h) w b f
  have rest (w₀ x bad) : Lands k X ch c e (wRest k l common (replyOwe c) w₀ x bad) := by
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine owe _ _ _ _ ?_); first | exact rfl | assumption
      | rw [pure_bind] | with_reducible refine lands_bind (keyed _ _ _) fun _ _ => ?_
      | with_reducible refine lands_bind (still_down _) fun _ _ => ?_
      | with_reducible refine lands_bind (still_facts _ _ _ _) fun _ _ => ?_
      | with_reducible refine lands_bind (still_hash _ _) fun _ _ => ?_ | split
  refine lands_bind (V := fun _ => True) (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ _ => lands_bind (still_need _) fun _ _ =>
    lands_bind (still_modify fun _ _ => linkAt_set he) fun _ _ => ?_
  split
  · split
    · exact lands_bind (still_entry _ _ _) fun _ _ => lands_bind (still_need _) fun _ _ => lands_bind (still_spoiled _ _) fun _ _ => rest _ _ _
    · exact lands_bind (still_spoiled _ _) fun _ _ => rest _ _ _
  · exact fun w b f hw l n a x y => nomatch (hw l x).symm.trans y
end Refine.Helped.Cored
