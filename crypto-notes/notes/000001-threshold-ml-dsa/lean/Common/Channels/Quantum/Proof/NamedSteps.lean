import Common.Channels.Quantum.Proof.NamedCounts
/-! # The steps of the simulator: at most `2 N` private calls and `b + 3` moves over the board -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Hop
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-- Each commitment of an honest party lies at a place of at most `N` parties. -/
def Sized (loc : τ.Id → Γ.Local) : Prop := ∀ i a, ((loc i).own a).isSome → #a.2 ≤ ρ.N
theorem Sized.set {loc : τ.Id → Γ.Local} (h : Sized loc) (i) {l : Γ.Local} (hl : ∀ a, (l.own a).isSome → #a.2 ≤ ρ.N) :
    Sized (update loc i l) := fun j a => by
  by_cases c : j = i
  · subst c; rw [update_self]; exact hl a
  · rw [update_of_ne c]; exact h j a
theorem sized_update {f : ρ.At → Option (Γ.Hist × Γ.Com × Γ.Rnd)} (h : ∀ a, (f a).isSome → #a.2 ≤ ρ.N) {a : ρ.At} (ha : #a.2 ≤ ρ.N)
    (y) (a') : (update f a y a').isSome → #a'.2 ≤ ρ.N := by
  by_cases c : a' = a
  · subst c; exact fun _ => ha
  · rw [update_of_ne c]; exact h a'
theorem member_small {Id : Type} {ρ : Rounds Id} {i} {a : ρ.At} (h : ρ.Member i a) : #a.2 ≤ ρ.N :=
  (card_le_card subset_union_left).trans h.2
variable (s : QSim Γ)
theorem run_same (c) (p : Γ.Code β) : Leaves (fun r => r.2.loc = s.loc) (s.run c p) :=
  bind_pure (s.run c p) ▸ leaves_bind (run_loc s c (leaves_true p)) fun _ h => h.2

/-! ## Tests -/
theorem offer_calls (a L tags) : (s.offer (.commitments a L tags)).Calls Sum.isRight #a.2 :=
  (calls_mapM (k := 1) (fun _ => (priv_calls (.call_one _)).map) _).map.mono (by simpa using card_filter_le _ _)
theorem offer_blind (e) : (s.offer e).Calls Sum.isLeft 0 := by
  cases e <;> simp only [QSim.offer] <;> try trivial
  exact (calls_mapM (k := 0) (fun _ => (priv_blind _).map) _).map.mono (Nat.zero_mul _).le
theorem simHear_calls (h : Sized s.loc) (i e) : (s.hear i e).Calls Sum.isRight (2 * ρ.N) := by
  have rest {p : SimProg ρ Γ (Option (ρ.At × ρ.D))} {m : ℕ} (hp : p.Calls Sum.isRight m) (y z : Option (ρ.At × ρ.D) → _) :
      (p >>= fun off => look (y off) >>= fun _ => (pure (z off) : SimProg ρ Γ (Prop × QSim Γ))).Calls Sum.isRight m :=
    hp.bind_le (b := 0) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
  by_cases c : ∃ a L tags, e = .commitments a L tags
  · obtain ⟨a, L, tags, rfl⟩ := c
    refine (calls_leaves (n := ρ.N) (run_calls s _ (hear_free ..)) (run_loc s _ (hear_own ..)) fun r hr => ?_).mono (by omega)
    obtain ⟨⟨ok, l⟩, s'⟩ := r
    dsimp only
    split_ifs with k
    · exact rest ((offer_calls ..).mono (h i a (hr.1.2 _ _ _ rfl k))) _ _
    · exact rest (.pure _ _) _ _
  · refine (run_calls s _ (hear_calls ..)).bind_le (b := 0) (fun r => ?_) le_rfl
    obtain ⟨⟨ok, l⟩, s'⟩ := r
    dsimp only
    split_ifs
    · cases e
      case commitments => exact absurd ⟨_, _, _, rfl⟩ c
      all_goals exact rest (.pure _ _) _ _
    · exact rest (.pure _ _) _ _
theorem simHear_looks (i e) : (s.hear i e).Calls Sum.isLeft 1 := by
  refine (run_blind ..).bind_le (b := 1) (fun r => ?_) le_rfl
  obtain ⟨⟨ok, l⟩, s'⟩ := r
  dsimp only
  split_ifs
  · exact (offer_blind ..).bind_le (b := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem simHear_sized (h : Sized s.loc) (i e) : Leaves (fun r => Sized r.2.loc) (s.hear i e) := by
  refine leaves_bind (run_loc s _ (hear_own ..)) fun r hr => ?_
  obtain ⟨⟨ok, l⟩, s'⟩ := r
  have k : Sized (update s'.loc i l) := (hr.2 ▸ h).set i fun a => hr.1.1 ▸ h i a
  dsimp only
  split_ifs
  · exact leaves_bind (leaves_true _) fun _ _ _ => k
  · exact fun _ => k

/-! ## Acts -/
theorem part_calls {M : Type} [AddCommGroup M] [Fintype M] {o m} (i S shown) {y : SimProg ρ Γ (Option M)} (h : y.Calls o m) :
    (s.part i S shown y).Calls o m := by
  simp only [QSim.part]
  split_ifs
  exacts [h.map, .sample _ _]
theorem simEmit_calls {o : Look ρ ⊕ Priv Γ → Bool} {k : ℕ} (run : ∀ {β : Type} (s : QSim Γ) c (p : Γ.Code β), p.Calls isG 0 →
    (s.run c p).Calls o 0) (one : ∀ x, (look x : SimProg ρ Γ _).Calls o k) (i n e x) : (s.emit i n e x).Calls o k := by
  cases x <;> simp only [QSim.emit]
  · split_ifs
    exacts [(run _ _ _ (zeroShare_free ..)).bind_le (fun _ => (part_calls _ _ _ _ (one _)).bind_le (fun _ => .pure _ 0) le_rfl)
      (Nat.zero_add _).le, trivial]
  · split_ifs
    exacts [(run _ _ _ (zeroShare_free ..)).bind_le (fun _ _ => (run _ _ _ (tagsTo_free ..)).bind_le (fun _ => .pure _ 0) le_rfl)
      (Nat.zero_le _), trivial]
  · split
    exacts [(part_calls _ _ _ _ (one _)).bind_le (fun _ _ => (run _ _ _ (tagsTo_free ..)).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl,
      trivial]
  · split_ifs
    exacts [(run _ _ _ (tagsTo_free ..)).map.mono (Nat.zero_le _), trivial]
  · trivial
theorem simEmit_sized (h : Sized s.loc) (i n e x) : Leaves (fun r => Sized r.2.loc) (s.emit i n e x) := by
  have after {V D : Type} (x : Act ρ V D) (a) : (((s.loc i).after i n e x).own a).isSome → #a.2 ≤ ρ.N := by
    rw [after_own]; exact h i a
  cases x <;> simp only [QSim.emit]
  · split_ifs
    · exact leaves_bind (run_same ..) fun _ k => leaves_bind (leaves_true _) fun _ _ => (k ▸ h).set i (after _)
    · exact h
  · split_ifs with c
    · refine leaves_bind (run_same ..) fun _ k => leaves_bind (leaves_true _) fun _ _ =>
        leaves_bind (run_same ..) fun _ k' => (k' ▸ k ▸ h).set i ?_
      exact sized_update (h i) (member_small c.1) _
    · exact h
  · split
    · rename_i own
      have small := h i _ (Option.isSome_iff_exists.2 ⟨_, own⟩)
      refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
        leaves_bind (run_same ..) fun _ k => (k ▸ h).set i ?_
      exact sized_update (h i) small _
    · exact h
  · split_ifs
    · exact leaves_mapped (run_same ..) fun _ k => (k ▸ h).set i (after _)
    · exact h.set i (after _)
  · exact h.set i (after _)
omit [LinearOrder τ.Id] in
theorem emitAll_calls {o : Look ρ ⊕ Priv Γ → Bool} {k : ℕ} {f : QSim Γ → Act ρ Unit Unit → SimProg ρ Γ (Γ.Msg × QSim Γ)}
    (h : ∀ s x, (f s x).Calls o k) : ∀ l s, (emitAll f l s).Calls o (k * l.length)
  | [], _ => trivial
  | x :: l, s => (h s x).bind_le (fun r => (emitAll_calls h l r.2).bind_le (fun _ => .pure _ 0) le_rfl)
      (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem emitAll_sized (i n e) : ∀ (l : List (Act ρ Unit Unit)) (s : QSim Γ), Sized s.loc →
    Leaves (fun r => Sized r.2.loc) (emitAll (fun s x => s.emit i n e x) l s)
  | [], _, h => h
  | x :: l, s, h => leaves_bind (simEmit_sized s h i n e x) fun r k => leaves_bind (emitAll_sized i n e l r.2 k) fun _ k' => k'

/-! ## Moves -/
omit [LinearOrder τ.Id] in
theorem looking_calls {o : Look ρ ⊕ Priv Γ → Bool} {o' : Move P.onBoard ⊕ Priv Γ → Bool} {p : SimProg ρ Γ β} {m : ℕ}
    (hl : ∀ x, o' (.inl (.ideal none (.inr (.inr x)))) = o (.inl x)) (hr : ∀ z, o' (.inr z) = o (.inr z)) (h : p.Calls o m) :
    (looking (P := P) p).Calls o' m :=
  one_mul m ▸ Prog.Calls.via (k := 1) (fun
    | .inl x => by exact ⟨by rw [hl, one_mul], fun _ => trivial⟩
    | .inr z => by exact ⟨by rw [hr, one_mul], fun _ => trivial⟩) h
/-- A message costs at most `2 N` private calls and no call of an oracle. -/
theorem answer_calls (b : ℕ) (x : Move (Real P Γ)) (hx : ¬ quantumMove x) (h : Sized s.loc) :
    (s.answer b x).Calls (Sum.elim Move.isOracle fun _ => true) (2 * ρ.N) := by
  have up {β : Type} {p : SimProg ρ Γ β} {m : ℕ} (h : p.Calls Sum.isRight m) :
      (looking (P := P) p).Calls (Sum.elim Move.isOracle fun _ => true) m := looking_calls (fun _ => rfl) (fun _ => rfl) h
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact absurd rfl hx
  · refine (up (simHear_calls s h ..)).bind_le (b := 0) (fun r => ⟨le_rfl, fun o => ?_⟩) le_rfl
    cases o with
    | none => trivial
    | some o =>
      refine (up (m := 0) ?_).bind_le (fun _ => .pure _ 0) le_rfl
      refine ⟨le_rfl, fun l => ?_⟩
      exact (emitAll_calls (k := 0) (fun s x => simEmit_calls s (fun s c _ h => run_calls s c h)
        (fun _ => ⟨le_rfl, fun _ => trivial⟩) ..) ..).mono (Nat.zero_mul _).le
  · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · cases y
    case G => exact absurd rfl hx
    all_goals
      simp only [QSim.answer]
      split_ifs
      exacts [(up (run_calls s c (m := 0) (by exact ⟨le_rfl, fun _ => trivial⟩))).map.mono (Nat.zero_le _), trivial]
/-- A message costs at most `b + 3` moves over the board that are no calls of an oracle. -/
theorem answer_moves (b : ℕ) (x : Move (Real P Γ)) (hx : ¬ quantumMove x) :
    (s.answer b x).Calls (onBelow (!Move.isOracle ·)) (b + 3) := by
  have up {β : Type} {p : SimProg ρ Γ β} {m : ℕ} (h : p.Calls Sum.isLeft m) :
      (looking (P := P) p).Calls (onBelow (!Move.isOracle ·)) m := looking_calls (fun _ => rfl) (fun _ => rfl) h
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact absurd rfl hx
  · refine (up (simHear_looks s ..)).bind_le (b := b + 2) (fun r => ⟨Nat.le_add_left 1 (b + 1), fun o => ?_⟩) (by omega)
    cases o with
    | none => trivial
    | some o =>
      refine (up (m := b + 1) ?_).bind_le (fun _ => .pure _ 0) le_rfl
      refine ⟨Nat.le_add_left 1 b, fun l => ?_⟩
      exact (emitAll_calls (k := 1) (fun s x => simEmit_calls s (fun s c p _ => run_blind s c p)
        (fun _ => ⟨le_rfl, fun _ => trivial⟩) ..) ..).mono ((one_mul _).trans_le (List.length_take_le ..))
  · trivial
  · exact ⟨Nat.le_add_left 1 (b + 2), fun _ => trivial⟩
  · cases y
    case G => exact absurd rfl hx
    all_goals
      simp only [QSim.answer]
      split_ifs
      exacts [(up (run_blind ..)).map.mono (Nat.zero_le _), trivial]
theorem answer_sized (b : ℕ) (x : Move (Real P Γ)) (hx : ¬ quantumMove x) (h : Sized s.loc) :
    Leaves (fun r => Sized r.2.loc) (s.answer b x) := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩
  · exact absurd rfl hx
  · refine leaves_bind (leaves_via (simHear_sized s h ..)) fun r k => leaves_bind (leaves_true _) fun o _ => ?_
    cases o with
    | none => exact h
    | some o =>
      exact leaves_bind (leaves_via (leaves_bind (leaves_true _) fun _ _ => emitAll_sized _ _ _ _ _ k)) fun _ k' => k'
  · exact h
  · exact fun _ => h
  · cases y
    case G => exact absurd rfl hx
    all_goals
      simp only [QSim.answer]
      split_ifs
      exacts [leaves_mapped (leaves_via (run_same ..)) fun _ k => k ▸ h, h]
theorem sim_steps (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Steps quantumMove (Sum.elim Move.isOracle fun _ => true)
    (fun s => Sized s.loc) (2 * ρ.N) :=
  ⟨fun _ _ _ h => by simp [QSim.init, Local.init] at h,
    fun x s hx h => spends_of (answer_calls s b x hx h).law (answer_sized s b x hx h), fun _ _ _ => trivial⟩
theorem sim_moves (b : ℕ) : (simLayer (P := P) (Γ := Γ) (α := α) b).Steps quantumMove (onBelow (!Move.isOracle ·))
    (fun _ => True) (b + 3) :=
  ⟨fun _ => trivial, fun x s hx _ => spends_of (answer_moves s b x hx).law (leaves_true _), fun _ _ _ => trivial⟩
end Common.Channels.Quantum
