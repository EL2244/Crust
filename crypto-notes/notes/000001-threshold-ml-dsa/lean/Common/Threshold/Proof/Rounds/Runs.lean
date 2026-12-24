import Common.Threshold.Rounds
import Common.Threshold.Proof.Moments
import Common.Threshold.Proof.AverageFrom
import Common.Tools.Mean
/-! # Runs of a coordinator beside any cheaters, at fixed oracles

`Plays` collects what the cheaters can do to the mail and to the state of the game. `value` is the most that cheaters can
get in the mean from a program of the coordinator, and `Leads` says what holds at its end in each run. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable (g : (x : O) → RO x) (K : Coordinator S) (s : ℕ) (M : Model S)

/-- Machine `i` takes a step with the result `y`. -/
def Steps (c : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (y : S.Out × List (Note τ)) (c' : Config S) : Prop :=
  ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) ∧ ∃ k ∈ S.coins.support, ∃ st z,
    ((y, st), z) ∈ (fixed g ((S.step i run x k (c.state i)).serve (S.link c.log.Corrupt i) c.shared)).support ∧
      c' = ⟨c.log.add (.step i run x y.1 y.2), update c.state i st, z⟩
/-- One move of the cheaters that changes something. -/
inductive Moves : Mail S × Config S → Mail S × Config S → Prop
  | foreign {u c i run x y c'} : K.link run ≠ s → M.allows c.log i run x → Steps g c i run x y c' → Moves (u, c) (u, c')
  | carry {u c i run x y c'} : K.link run = s → u (S.card c.log.pub i) = some ((run, x), none) → M.allows c.log i run x →
      Steps g c i run x y c' → Moves (u, c) (update u (S.card c.log.pub i) (some ((run, x), some (some y))), c')
  | refused {u c i run x} : K.link run = s → u (S.card c.log.pub i) = some ((run, x), none) →
      ¬ (¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)) →
      Moves (u, c) (update u (S.card c.log.pub i) (some ((run, x), some none)), c)
  | replay {u c i run x y c'} : ¬ K.authentic → x.isRight → M.allows c.log i run x → Steps g c i run x y c' → Moves (u, c) (u, c')
  | corrupt {u c i} : M.corruptible c.log i → ¬ c.log.Corrupt i → Moves (u, c) (u, { c with log := c.log.add (.corrupt i) })
  | ideal {u c who x r} : (∀ i ∈ who, c.log.Corrupt i) → r ∈ (fixed g (S.ideal c.log.Corrupt who x c.shared)).support →
      Moves (u, c) (u, { c with shared := r.2 })
/-- Any number of such moves. -/
abbrev Plays := Relation.ReflTransGen (Moves g K s M)
/-- A program of the cheaters under the guard, in the game. -/
def guarded (past : List (Frame S)) (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) : PMF ((α × Mail S) × Config S) :=
  fixed g ((p.serve (K.guard s c.log.pub past) u).serve M.answer c)

variable {g K s M} {past : List (Frame S)}
theorem answer_step {c : Config S} {i run x} {y : (Move.step (S := S) i run x).Reply × Config S} {M : Model S}
    (h : y ∈ (fixed g (M.answer (.step i run x) c)).support) :
    (y = (none, c) ∧ ¬ (¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t))) ∨
      M.allows c.log i run x ∧ ∃ o, y.1 = some o ∧ Steps g c i run x o y.2 := by
  simp only [Model.answer] at h
  split_ifs at h with hc
  · rw [sample_bind, fixed_draw, PMF.mem_support_bind_iff] at h
    obtain ⟨k, hk, h⟩ := h
    rw [mem_support_fixed_bind] at h
    obtain ⟨⟨⟨o, st⟩, z⟩, hz, h⟩ := h
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact .inr ⟨hc.2.1, o, rfl, hc.1, hc.2.2, k, hk, st, z, hz, rfl⟩
  · simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
    exact .inl ⟨h, hc⟩
theorem Steps.pub {c c' : Config S} {i run x y} (h : Steps g c i run x y c') : c'.log.pub = c.log.pub := by
  obtain ⟨-, -, k, -, st, z, -, rfl⟩ := h; rfl
theorem Steps.events {c c' : Config S} {i run x y} (h : Steps g c i run x y c') :
    c'.log.events = .step i run x y.1 y.2 :: c.log.events := by
  obtain ⟨-, -, k, -, st, z, -, rfl⟩ := h; rfl
theorem Moves.pub {a b : Mail S × Config S} (h : Moves g K s M a b) : b.2.log.pub = a.2.log.pub := by
  cases h with
  | foreign _ _ h | carry _ _ _ h | replay _ _ _ h => exact h.pub
  | _ => rfl
theorem Moves.suffix {a b : Mail S × Config S} (h : Moves g K s M a b) : a.2.log.events <:+ b.2.log.events := by
  cases h with
  | foreign _ _ h | carry _ _ _ h | replay _ _ _ h => exact h.events ▸ List.suffix_cons _ _
  | corrupt => exact List.suffix_cons _ _
  | ideal | refused => exact List.suffix_rfl
theorem Plays.pub {a b : Mail S × Config S} (h : Plays g K s M a b) : b.2.log.pub = a.2.log.pub := by
  induction h with
  | refl => rfl
  | tail _ m ih => exact m.pub.trans ih
theorem Plays.suffix {a b : Mail S × Config S} (h : Plays g K s M a b) : a.2.log.events <:+ b.2.log.events := by
  induction h with
  | refl => exact List.suffix_rfl
  | tail _ m ih => exact ih.trans m.suffix
/-- What each move keeps holds after all moves. -/
theorem Plays.keeps {I : Mail S × Config S → Prop} (hI : ∀ a b, I a → Moves g K s M a b → I b) {a b : Mail S × Config S}
    (h : Plays g K s M a b) (ha : I a) : I b := by
  induction h with
  | refl => exact ha
  | tail _ m ih => exact hI _ _ ih m
/-- An entry of the mail stays, or gains the step that carried it. -/
theorem Plays.mail {a b : Mail S × Config S} (h : Plays g K s M a b) (c : τ.Card) :
    b.1 c = a.1 c ∨ ∃ x y, a.1 c = some (x, none) ∧ b.1 c = some (x, some y) := by
  induction h with
  | refl => exact .inl rfl
  | @tail b d _ m ih =>
    cases m with
    | @carry u e i run x y e' _ hu _ _ | @refused u e i run x _ hu _ =>
      by_cases hc : c = S.card e.log.pub i
      · subst hc
        simp only [update_self]
        rcases ih with ih | ⟨x', y', -, h'⟩
        · exact .inr ⟨_, _, ih ▸ hu, rfl⟩
        · exact absurd (hu.symm.trans h') (by simp)
      · simpa only [update_of_ne hc] using ih
    | _ => exact ih

/-- One guarded move in the game changes nothing, or is a move of `Moves`. -/
theorem guard_moves (x : Move S) (u : Mail S) (c : Config S) (y : (x.Reply × Mail S) × Config S)
    (h : y ∈ (fixed g ((K.guard s c.log.pub past x u).serve M.answer c)).support) :
    (y.1.2, y.2) = (u, c) ∨ Moves g K s M (u, c) (y.1.2, y.2) := by
  have pass : ∀ (x : Move S) (f : x.Reply → Mail S) (y : (x.Reply × Mail S) × Config S),
      y ∈ (fixed g (((fun r => (r, f r)) <$> call x : Prog (Move S) Move.Reply _).serve M.answer c)).support →
      (y.1.1, y.2) ∈ (fixed g (M.answer x c)).support ∧ y.1.2 = f y.1.1 := by
    intro x f y h
    rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at h
    obtain ⟨z, hz, rfl⟩ := h; exact ⟨hz, rfl⟩
  cases x with
  | oracle o =>
    obtain ⟨a, b⟩ := pass (.oracle o) (fun _ => u) y h
    simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at a
    exact .inl (Prod.ext b (Prod.ext_iff.1 a).2)
  | corrupt i =>
    obtain ⟨a, b⟩ := pass (.corrupt i) (fun _ => u) y h
    simp only [Model.answer, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at a
    split_ifs at a with hc
    · right; rw [b, show y.2 = _ from (Prod.ext_iff.1 a).2]; exact .corrupt hc.1 hc.2
    · exact .inl (Prod.ext b (Prod.ext_iff.1 a).2)
  | ideal who z =>
    obtain ⟨a, b⟩ := pass (.ideal who z) (fun _ => u) y h
    simp only [Model.answer] at a
    split_ifs at a with hc
    · rw [fixed_map, PMF.mem_support_map_iff] at a
      obtain ⟨r, hr, e⟩ := a
      right; rw [b, show y.2 = _ from (Prod.ext_iff.1 e).2.symm]; exact .ideal hc hr
    · simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at a
      exact .inl (Prod.ext b (Prod.ext_iff.1 a).2)
  | step i run x =>
    simp only [Coordinator.guard] at h
    split_ifs at h with h₁ h₂
    · obtain ⟨a, b⟩ := pass (.step i run x) (fun r => update u (S.card c.log.pub i) (some ((run, x), some r))) y h
      right
      rcases answer_step a with ⟨e, n⟩ | ⟨al, o, e, st⟩
      · rw [b, show y.1.1 = none from (Prod.ext_iff.1 e).1, show y.2 = c from (Prod.ext_iff.1 e).2]
        exact .refused h₁.1 h₁.2 n
      · rw [b, show y.1.1 = some o from e]; exact .carry h₁.1 h₁.2 al st
    · obtain ⟨a, b⟩ := pass (.step i run x) (fun _ => u) y h
      rcases answer_step a with ⟨e, -⟩ | ⟨al, o, -, st⟩
      · exact .inl (Prod.ext b (Prod.ext_iff.1 e).2)
      · right; rw [b]; exact h₂.elim (fun q => .foreign q al st) fun q => .replay q.1 q.2.1 al st
    · simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
      subst h; exact .inl rfl
theorem guarded_ask (x : Move S) (k : x.Reply → Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) :
    guarded g K s M past (.ask x k) u c = (fixed g ((K.guard s c.log.pub past x u).serve M.answer c)).bind fun y =>
      guarded g K s M past (k y.1.1) y.1.2 y.2 := by
  unfold guarded
  show fixed g ((K.guard s c.log.pub past x u >>= fun r => (k r.1).serve _ r.2).serve _ c) = _
  rw [Pg.serve_bind, fixed_bind]
  refine Witness.bind_congr_support _ _ _ fun y hy => ?_
  have : y.2.log.pub = c.log.pub := by
    rcases guard_moves x u c y hy with e | m
    · exact congrArg (·.2.log.pub) e
    · exact m.pub
  rw [this]
/-- A potential that no guarded move raises in the mean bounds its mean after any program of the cheaters. -/
theorem mean_guarded_le {I : Mail S × Config S → Prop} (hI : ∀ a b, I a → Moves g K s M a b → I b)
    {Ψ : Mail S × Config S → ℝ≥0∞} (hΨ : ∀ x u c, I (u, c) →
      mean (fixed g ((K.guard s c.log.pub past x u).serve M.answer c)) (fun y => Ψ (y.1.2, y.2)) ≤ Ψ (u, c))
    (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) (h : I (u, c)) :
    mean (guarded g K s M past p u c) (fun y => Ψ (y.1.2, y.2)) ≤ Ψ (u, c) := by
  induction p generalizing u c with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b u c h)
  | ask x k ih =>
    rw [guarded_ask, mean_bind]
    refine (mean_mono _ fun y hy => ih _ _ _ ?_).trans (hΨ x u c h)
    rcases guard_moves x u c y hy with e | m
    · exact e ▸ h
    · exact hI _ _ h m
theorem plays_of_guarded (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) :
    ∀ y ∈ (guarded g K s M past p u c).support, Plays g K s M (u, c) (y.1.2, y.2) := by
  induction p generalizing u c with
  | ret a =>
    intro y hy
    have : y = ((a, u), c) := by simpa [guarded, Prog.serve] using hy
    subst this; exact .refl
  | draw l k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact ih b u c y hb
  | ask x k ih =>
    intro y hy
    rw [guarded_ask, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rcases guard_moves x u c z hz with e | m
    · exact e ▸ ih _ _ _ y hy
    · exact .head m (ih _ _ _ y hy)

/-! ## One round -/
/-- The mail, the rounds so far and the state of the game. -/
abbrev Place (S : Scheme τ O RO) := Mail S × List (List (Frame S)) × Config S
variable (K s) (t : Task τ) (l : List (Record S)) (ask : τ.Card → Option (Input S)) (rs : List (List (Frame S)))
/-- The requests that go out. -/
def sent (c : τ.Card) : Option (Input S) :=
  (ask c).filter fun x => decide (K.Fits s t (rs.flatten ++ l.flatMap (·.frames)) c x)
/-- The mail with the new requests. -/
def opened (u : Mail S) : Mail S := fun c => (sent K s t l ask rs c).elim (u c) fun x => some (x, none)
variable (u : Mail S) (said : τ.Card → Option S.Out)
/-- The requests of this session that wait for a reply. -/
def due : Mail S := fun c => if (sent K s t l ask rs c).isSome ∨ ∃ f ∈ rs.flatten, f.card = c then u c else none
def heard (c : τ.Card) : Option S.Out := (due K s t l ask rs u c).bind fun _ => said c
def closed : Mail S := fun c => if (heard K s t l ask rs u said c).isSome then none else u c
def framesOf : List (Frame S) :=
  t.parties.toList.filterMap fun c => (due K s t l ask rs u c).map fun x => ⟨c, x.1, x.2, said c⟩
/-- The place after a round that ends with the mail `u` and the state `c`. -/
def after (c : Config S) : Place S := (closed K s t l ask rs u said, framesOf K s t l ask rs u said :: rs, c)

variable (g M)
/-- The most that cheaters get in the mean. -/
def value : Prog (Act S) Act.Reply α → Place S → (α → Place S → ℝ≥0∞) → ℝ≥0∞
  | .ret a, z, φ => φ a z
  | .draw p k, z, φ => mean p fun b => value (k b) z φ
  | .ask (.oracle x) k, z, φ => value (k (g x)) z φ
  | .ask (.net x) k, z, φ => if Blind x then mean (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)) fun r =>
      value (k (some r.1)) (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }) φ else value (k none) z φ
  | .ask (.round ask) k, z, φ => ⨆ p : Prog (Move S) Move.Reply (τ.Card → Option S.Out),
      mean (guarded g K s M (z.2.1.flatten ++ l.flatMap (·.frames)) p (opened K s t l ask z.2.1 z.1) z.2.2) fun y =>
        value (k (heard K s t l ask z.2.1 y.1.2 y.1.1)) (after K s t l ask z.2.1 y.1.2 y.1.1 y.2) φ
/-- `Q` holds at the end of each run. -/
def Leads : Prog (Act S) Act.Reply α → Place S → (α → Place S → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, Leads (k b) z Q
  | .ask (.oracle x) k, z, Q => Leads (k (g x)) z Q
  | .ask (.net x) k, z, Q => if Blind x then ∀ r ∈ (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)).support,
      Leads (k (some r.1)) (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }) Q else Leads (k none) z Q
  | .ask (.round ask) k, z, Q => ∀ u c said, Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u, c) →
      Leads (k (heard K s t l ask z.2.1 u said)) (after K s t l ask z.2.1 u said c) Q

variable {g K s M t l}
theorem value_bind (p : Prog (Act S) Act.Reply α) (f : α → Prog (Act S) Act.Reply β) (z : Place S) (φ : β → Place S → ℝ≥0∞) :
    value g K s M t l (p >>= f) z φ = value g K s M t l p z fun a z => value g K s M t l (f a) z φ := by
  induction p generalizing z with
  | ret a => rfl
  | draw p k ih => simp only [Pg.draw_bind, value, ih]
  | ask x k ih => cases x <;> simp only [Pg.ask_bind, value, ih]
theorem leads_bind (p : Prog (Act S) Act.Reply α) (f : α → Prog (Act S) Act.Reply β) (z : Place S) (Q : β → Place S → Prop) :
    Leads g K s M t l (p >>= f) z Q ↔ Leads g K s M t l p z fun a z => Leads g K s M t l (f a) z Q := by
  induction p generalizing z with
  | ret a => rfl
  | draw p k ih => simp only [Pg.draw_bind, Leads, ih]
  | ask x k ih => cases x <;> simp only [Pg.ask_bind, Leads, ih]
theorem Leads.mono {p : Prog (Act S) Act.Reply α} {z : Place S} {Q Q' : α → Place S → Prop} (h : Leads g K s M t l p z Q)
    (i : ∀ a z, Q a z → Q' a z) : Leads g K s M t l p z Q' := by
  induction p generalizing z with
  | ret a => exact i _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Leads] at h ⊢
      split_ifs at h ⊢
      exacts [fun r hr => ih _ (h r hr), ih _ h]
    | round ask => exact fun u c said hp => ih _ (h u c said hp)
theorem Leads.and {p : Prog (Act S) Act.Reply α} {z : Place S} {Q Q' : α → Place S → Prop} (h : Leads g K s M t l p z Q)
    (h' : Leads g K s M t l p z Q') : Leads g K s M t l p z fun a z => Q a z ∧ Q' a z := by
  induction p generalizing z with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h h'
    | net x =>
      simp only [Leads] at h h' ⊢
      split_ifs at h h' ⊢
      exacts [fun r hr => ih _ (h r hr) (h' r hr), ih _ h h']
    | round ask => exact fun u c said hp => ih _ (h u c said hp) (h' u c said hp)
/-- On the ends that can occur, a smaller payoff gives a smaller value. -/
theorem Leads.value_mono {p : Prog (Act S) Act.Reply α} {z : Place S} {φ φ' : α → Place S → ℝ≥0∞}
    (h : Leads g K s M t l p z fun a z => φ a z ≤ φ' a z) : value g K s M t l p z φ ≤ value g K s M t l p z φ' := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact mean_mono _ fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x =>
      simp only [Leads, value] at h ⊢
      split_ifs at h ⊢
      exacts [mean_mono _ fun r hr => ih _ (h r hr), ih _ h]
    | round ask => exact iSup_mono fun p => mean_mono _ fun y hy => ih _ (h _ _ _ (plays_of_guarded p _ _ y hy))
theorem value_const (p : Prog (Act S) Act.Reply α) (z : Place S) (e : ℝ≥0∞) : value g K s M t l p z (fun _ _ => e) ≤ e := by
  induction p generalizing z with
  | ret a => exact le_rfl
  | draw p k ih => exact mean_le _ fun b _ => ih b z
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ z
    | net x =>
      simp only [value]
      split_ifs
      exacts [mean_le _ fun r _ => ih _ _, ih _ _]
    | round ask => exact iSup_le fun p => mean_le _ fun y _ => ih _ _
theorem Leads.value_le {p : Prog (Act S) Act.Reply α} {z : Place S} {φ : α → Place S → ℝ≥0∞} {e : ℝ≥0∞}
    (h : Leads g K s M t l p z fun a z => φ a z ≤ e) : value g K s M t l p z φ ≤ e :=
  h.value_mono.trans (value_const p z e)
/-- A bound on what follows each end of a round bounds the round. -/
theorem value_round_le {ask : τ.Card → Option (Input S)} {k : (τ.Card → Option S.Out) → Prog (Act S) Act.Reply α} {z : Place S}
    {φ : α → Place S → ℝ≥0∞} {e : ℝ≥0∞} (h : ∀ u c said, Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u, c) →
      value g K s M t l (k (heard K s t l ask z.2.1 u said)) (after K s t l ask z.2.1 u said c) φ ≤ e) :
    value g K s M t l (.ask (.round ask) k) z φ ≤ e :=
  iSup_le fun p => mean_le _ fun y hy => h _ _ _ (plays_of_guarded p _ _ y hy)
/-- A property of places that rounds and calls of resources keep holds at the end of each program. -/
theorem leads_inv {I : Place S → Prop}
    (round : ∀ z ask u c said, I z → Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u, c) → I (after K s t l ask z.2.1 u said c))
    (net : ∀ z x, I z → Blind x → ∀ r ∈ (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared)).support,
      I (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 }))
    (p : Prog (Act S) Act.Reply α) (z : Place S) (h : I z) : Leads g K s M t l p z fun _ z => I z := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b z h
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ z h
    | net x =>
      simp only [Leads]
      split_ifs with hb
      exacts [fun r hr => ih _ _ (net z x h hb r hr), ih _ z h]
    | round ask => exact fun u c said hp => ih _ _ (round z ask u c said h hp)

/-- A program of the coordinator beside the cheaters `B` gets no more than the value. -/
theorem mean_host_le (B : Cheaters S) (p : Prog (Act S) Act.Reply α) (b : B.σ) (z : Place S) (φ : α → Place S → ℝ≥0∞) :
    mean (fixed g ((p.serve (K.host B z.2.2.log.pub t l) (b, z.1, z.2.1)).serve M.answer z.2.2))
      (fun y => φ y.1.1 (y.1.2.2.1, y.1.2.2.2, y.2)) ≤ value g K B.name M t l p z φ := by
  induction p generalizing z b with
  | ret a => exact (mean_pure _ _).le
  | draw p k ih => exact (mean_bind _ _ _).le.trans (mean_mono _ fun a _ => ih a b z)
  | ask x k ih =>
    obtain ⟨u, rs, c⟩ := z
    show mean (fixed g ((K.host B c.log.pub t l x (b, u, rs) >>= fun r => (k r.1).serve _ r.2).serve _ c)) _ ≤ _
    rw [Pg.serve_bind, fixed_bind, mean_bind]
    cases x with
    | oracle x =>
      simp only [Coordinator.host, value]
      rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
      simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, mean_pure]
      exact ih _ b (u, rs, c)
    | net x =>
      simp only [Coordinator.host, value]
      split_ifs with hb
      · rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
        simp only [Model.answer, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, fixed_map, mean_map]
        exact mean_mono _ fun r _ => ih _ b (u, [] :: rs, { c with shared := r.2 })
      · rw [Pg.serve_pure, fixed_ret, mean_pure]; exact ih _ b (u, rs, c)
    | round ask =>
      refine le_trans ?_ (le_iSup _ (Prod.fst <$> B.answer (sent K B.name t l ask rs) b))
      simp only [Coordinator.host, guarded]
      rw [Pg.serve_bind, fixed_bind, mean_bind, Pg.serve_map, Pg.serve_map, fixed_map, mean_map]
      refine mean_mono _ fun y hy => ?_
      have e : y.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c y hy).pub
      obtain ⟨⟨⟨said, b'⟩, u'⟩, c'⟩ := y
      simp only [Pg.serve_pure, fixed_ret, mean_pure]
      have := ih (heard K B.name t l ask rs u' said) b' (after K B.name t l ask rs u' said c')
      simp only [after] at this ⊢
      rw [show c'.log.pub = c.log.pub from e] at this
      exact this

/-! ## Many sessions -/
/-- The record of a session that ends at the place `z`. -/
abbrev closing (t : Task τ) (l : List (Record S)) (v : Verdict τ) (z : Place S) : List (Record S) := ⟨t, z.2.1, v⟩ :: l
/-- A bound for each number of sessions that are left. -/
theorem mean_life_le (B : Cheaters S) (V : ℕ → K.Mem → Mail S → List (Record S) → Config S → ℝ≥0∞)
    (φ : List (Record S) → Config S → ℝ≥0∞) (zero : ∀ m u l c, φ l c ≤ V 0 m u l c)
    (succ : ∀ n m u l c (p : Prog (Move S) Move.Reply (Task τ)), mean (guarded g K B.name M (l.flatMap (·.frames)) p u c) (fun y =>
      value g K B.name M y.1.1 l (K.lead c.log.pub B.name y.1.1 m) (y.1.2, [], y.2) fun x z =>
        V n x.2 z.1 (closing y.1.1 l x.1 z) z.2.2) ≤ V (n + 1) m u l c) (n : ℕ) (m b u l) (c : Config S) :
    mean (fixed g ((K.life B c.log.pub n m b u l).serve M.answer c)) (fun y => φ y.1 y.2) ≤ V n m u l c := by
  induction n generalizing m b u l c with
  | zero => exact (mean_pure _ _).le.trans (zero m u l c)
  | succ n ih =>
    refine le_trans ?_ (succ n m u l c (Prod.fst <$> B.pick l b))
    simp only [Coordinator.life, guarded]
    rw [Pg.serve_bind, fixed_bind, mean_bind, Pg.serve_map, Pg.serve_map, fixed_map, mean_map]
    refine mean_mono _ fun y hy => ?_
    have e : y.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c y hy).pub
    obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := y
    dsimp only at e ⊢
    rw [Pg.serve_bind, fixed_bind, mean_bind, ← e]
    have keep : Leads g K B.name M t l (K.lead c'.log.pub B.name t m) (u', [], c') fun _ z => z.2.2.log.pub = c'.log.pub :=
      leads_inv (I := fun z => z.2.2.log.pub = c'.log.pub) (fun z _ _ _ _ h p => p.pub.trans h) (fun _ _ h _ _ _ => h) _ _ rfl
    refine le_trans ?_ ((mean_host_le B (K.lead c'.log.pub B.name t m) b' (u', [], c') fun x z =>
      if z.2.2.log.pub = c'.log.pub then V n x.2 z.1 (closing t l x.1 z) z.2.2 else 0).trans
        (Leads.value_mono (keep.mono fun _ _ h => by rw [if_pos h])))
    have sup : ∀ y ∈ (fixed g (((K.lead c'.log.pub B.name t m).serve (K.host B c'.log.pub t l) (b', u', [])).serve
        M.answer c')).support, y.2.log.pub = c'.log.pub := by
      have := (mean_host_le B (K.lead c'.log.pub B.name t m) b' (u', [], c') fun _ z => ind (¬ z.2.2.log.pub = c'.log.pub)).trans
        (Leads.value_le (e := 0) (keep.mono fun _ _ h => (ind_neg (not_not.2 h)).le))
      exact fun y hy => not_not.1 ((mean_ind_eq_zero _ _).1 (le_zero_iff.1 this) y hy)
    refine mean_mono _ fun y hy => ?_
    have e' := sup y hy
    obtain ⟨⟨⟨v, m'⟩, b'', u'', rs⟩, c''⟩ := y
    dsimp only at e' ⊢
    rw [if_pos e', ← e']
    exact ih m' b'' u'' _ c''
/-- The state in which the game starts. -/
abbrev start (C : Finset τ.Id) (r : τ.Pub × (τ.Id → S.State) × S.Shared) : Config S :=
  ⟨⟨r.1, C.toList.map .corrupt⟩, r.2.1, r.2.2⟩
theorem adv_fixed (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S))) :
    K.adv B M (.fixed g) C n win = (mean (fixed g S.setup) fun r => mean (fixed g
      ((K.life B r.1 n K.fresh (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) (fun _ => none) []).serve
        M.answer (start C r))) fun y => fixed g (win B.name y.1 y.2) True).toReal := by
  rw [Coordinator.adv, Model.adv, Env.Pr_fixed, Model.game, Model.play, fixed_bind, fixed_bind, ← mean_ind_true, mean_bind, mean_bind]
  simp only [mean_ind_true]; rfl
/-- **The rule for upper bounds.** An invariant holds between sessions, and from each state that meets it a session wins the
goal with chance at most `ε`. -/
theorem adv_le (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (P : ℕ → Log S → Record S → List (Record S) → Prop → Prog O RO Prop)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (Inv : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => none) [] (start C r))
    (between : ∀ m l a b, Inv m a.1 l a.2 → Moves g K B.name M a b → Inv m b.1 l b.2)
    (session : ∀ m u l c t, Inv m u l c → Leads g K B.name M t l (K.lead c.log.pub B.name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2)
    (last : ∀ m u l c t, Inv m u l c → value g K B.name M t l (K.lead c.log.pub B.name t m) (u, [], c) (fun x z =>
      fixed g (K.goal B.name M (P B.name) (closing t l x.1 z) z.2.2) True) ≤ ε) :
    K.adv B M (.fixed g) C n (fun s => K.goal s M (P s)) ≤ ε.toReal := by
  rw [adv_fixed]
  refine ENNReal.toReal_mono hε (mean_le _ fun r hr => ?_)
  let φ (l : List (Record S)) (c : Config S) := fixed g (K.goal B.name M (P B.name) l c) True
  let V : ℕ → K.Mem → Mail S → List (Record S) → Config S → ℝ≥0∞
    | 0, _, _, l, c => φ l c
    | _ + 1, m, u, l, c => if Inv m u l c then ε else ⊤
  refine (mean_life_le B V φ (fun _ _ _ _ => le_rfl) (fun n m u l c p => ?_) n _ _ _ _ (start C r)).trans ?_
  · simp only [V]
    split_ifs with h
    · refine mean_le _ fun y hy => ?_
      have pl := plays_of_guarded p u c y hy
      have h' : Inv m y.1.2 l y.2 := Plays.keeps (I := fun a => Inv m a.1 l a.2) (between m l) pl h
      rw [← show y.2.log.pub = c.log.pub from pl.pub]
      cases n with
      | zero => exact last _ _ _ _ _ h'
      | succ n => exact ((session _ _ _ _ _ h').mono fun _ _ i => by simp only [if_pos i, le_refl]).value_le
    · exact le_top
  · cases n with
    | zero => simp [V, φ, Coordinator.goal]
    | succ n => simp only [V, if_pos (init r hr), le_refl]
/-- A goal that no possible answer makes true has chance 0. -/
theorem goal_zero {P : Log S → Record S → List (Record S) → Prop → Prog O RO Prop} {r : Record S} {l : List (Record S)} {c : Config S}
    (h : r.task.Safe M c.log → (K.authentic → Authentic c.log (r :: l)) →
      ∀ d ∈ (fixed g (K.done s M c.log r l)).support, ∀ b ∈ (fixed g (P c.log r l d)).support, ¬ b) :
    fixed g (K.goal s M P (r :: l) c) True = 0 := by
  refine fixed_false_of_support g fun a ha => ?_
  simp only [Coordinator.goal] at ha
  rw [mem_support_fixed_bind] at ha
  obtain ⟨d, hd, ha⟩ := ha
  rw [mem_support_fixed_bind] at ha
  obtain ⟨b, hb, ha⟩ := ha
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact fun ⟨x, y, z⟩ => h x y d hd b hb z
/-- An upper bound that holds at each fixed function holds in the random oracle model. -/
theorem fixedAndRandom_le (p : Prog O RO Prop) {ε : ℝ} (h : ∀ g, (Env.fixed g).Pr p ≤ ε) :
    FixedAndRandom fun E : Env O RO => E.Pr p ≤ ε := by
  refine ⟨h, fun _ ν => ?_⟩
  have h0 : 0 ≤ ε := (Env.pr_nonneg _ p).trans (h fun z => (ν z).support_nonempty.some)
  refine Env.pr_le_ofReal _ h0 ?_
  rw [Env.law_random]
  exact lazy_le_const ν p _ _ fun g => by
    rw [← Env.law_fixed, ← Env.ofReal_pr]; exact ENNReal.ofReal_le_ofReal (h g)
/-- So does a lower bound. -/
theorem fixedAndRandom_ge (p : Prog O RO Prop) {ε : ℝ} (h : ∀ g, 1 - ε ≤ (Env.fixed g).Pr p) :
    FixedAndRandom fun E : Env O RO => 1 - ε ≤ E.Pr p :=
  (fixedAndRandom_le (Not <$> p) (ε := ε) fun g => by rw [Env.pr_not]; linarith [h g]).imp fun E h => by
    rw [Env.pr_not] at h; linarith
end Common.Threshold.Rounds
