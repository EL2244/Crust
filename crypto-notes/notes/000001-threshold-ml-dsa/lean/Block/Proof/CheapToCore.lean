import Block.Proof.CheapParty
/-! # The step from the scheme to the core is cheap -/
noncomputable section
namespace Block
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Prog.Calls Classical
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
section
variable {c : Core.Call → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
include ha in
theorem core_ora (z) : (Common.call (Core.Call.oracle z) : Cored _).Calls c a := (Prog.Calls.call _).mono (ha z)
include hb in
theorem core_msg (y : Core.Call) (h : y.isOracle = false) : (Common.call y : Cored _).Calls c b := (Prog.Calls.call _).mono (hb y h)
variable (bad : ℕ → Prop) (p : Prep) (B : Board rounds)
include ha hb in
theorem calls_draw (sid t N n) : (Memo.draw bad sid t N n).Calls c (a + b) := by
  refine sample_bind fun _ => ?_
  dsimp only
  split
  · exact bind_le (core_ora ha _) (fun _ => Prog.Calls.bind (core_msg hb _ rfl) fun _ => pure _ 0) le_rfl
  · exact bind_le (core_msg hb _ rfl).map (fun _ => pure _ 0) (by omega)
include hb in
theorem calls_memoOnline (sid t s msg) (L : List In) (n) : (Memo.online bad p B sid t s msg L n).Calls c (L.length * b) := by
  have once {β : Type} (o : Option Val) (f : Val → β) {q : Cored β} (h : q.Calls c b) :
      (o.elim q fun x => Pure.pure (f x)).Calls c b := by cases o; exacts [h, trivial]
  induction L generalizing n with
  | nil => rw [Memo.online]; trivial
  | cons x L ih =>
    by_cases e : L = []
    · subst e; rw [Memo.online]; exact (once _ _ (core_msg hb _ rfl).map).mono (by simp)
    rw [Memo.online]
    swap; · exact e
    refine bind_le (ih n) (fun r => ?_) (b := b) (by simp [Nat.add_mul])
    dsimp only
    split
    iterate 3 exact once _ _ (core_msg hb _ rfl).map
    trivial
include ha hb in
theorem calls_checks (x n) : (Memo.checks bad p B x n).Calls c (a + b) := by
  unfold Memo.checks
  split
  · refine Prog.Calls.ite (Prog.Calls.map ?_) trivial
    unfold Memo.checkAt
    cases n.check (x.1.sid, x.1.view.length) with
    | some _ => trivial
    | none =>
      simp only [Option.elim]
      split
      · exact bind_le (core_msg hb _ rfl) (fun _ => pure _ 0) (by omega)
      · exact bind_le (core_ora ha _) (fun _ => Prog.Calls.bind (core_msg hb _ rfl) fun _ => pure _ 0) le_rfl
      · exact bind_le (core_msg hb _ rfl).map (fun _ => pure _ 0) (by omega)
      · trivial
  · trivial
include hb in
theorem calls_sum (x n) : (Memo.sum bad p B x n).Calls c (4 * b) := by
  unfold Memo.sum
  split
  · refine Prog.Calls.ite (Prog.Calls.map ?_) trivial
    unfold Memo.message
    split
    · split_ifs with h
      · exact (calls_memoOnline hb bad p B _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ h)
      · trivial
    all_goals trivial
  · trivial
include ha hb in
theorem calls_ideal (Q : Caps) (caller x s) : ((shadow Q).ideal bad caller x s).Calls c (a + 4 * b) := by
  obtain ⟨⟨p, n⟩, B⟩ := s
  rcases x with (y | y | y) | y
  · refine Prog.Calls.map ?_
    cases y with
    | name => cases caller <;> trivial
    | fetch sid t new =>
      cases caller with
      | none => trivial
      | some i =>
        simp only [Prep.answer]
        cases p.may bad i sid t new with
        | none => trivial
        | some N =>
          refine bind_le (a := a + b) ?_ (fun _ => pure _ 0) (by omega)
          cases p.drawn sid; exacts [calls_draw ha hb bad _ _ _ _, trivial]
    | join => cases caller <;> trivial
    | coin sid =>
      have e : (Memo.toss sid).Calls c b := (core_msg hb (.coin sid) rfl).map
      cases caller <;> simp only [Prep.answer] <;> exact Prog.Calls.ite (e.map.mono (by omega)) trivial
  · cases y <;> try trivial
    exact Prog.Calls.ite trivial (bind_le (calls_checks ha hb bad p B _ _) (fun _ => pure _ 0) (by omega))
  · cases y <;> try trivial
    · exact (calls_sum hb bad p B _ _).map.mono (by omega)
    · exact (calls_checks ha hb bad p B _ _).map.mono (by omega)
  · trivial
end

/-- The calls of the oracles among those of a step of the scheme on zero values. -/
def stepMark (Q : Caps) : Core.Call ⊕ (shadow Q).Ask → Bool := Sum.elim Core.Call.isOracle fun _ => false
theorem calls_shadowStep (Q : Caps) (c : Core.Call ⊕ (shadow Q).Ask → Bool) (a b : ℕ) (ha : ∀ z, (c (.inl (.oracle z))).toNat ≤ a)
    (hb : ∀ y, (c (.inr y)).toNat ≤ b) (i n x m) : ((shadow Q).step i n x () m).Calls c (39 * a + 3 * b) := by
  let c₁ : IdealSigner.Oracle ⊕ (scheme Q).Ask → Bool := Sum.elim (fun z => c (.inl (.oracle z))) fun y => c (.inr (.inl y))
  let c₀ : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool :=
    Sum.elim (Sum.elim (fun z => c₁ (.inl z)) fun y => c₁ (.inr (.inl y))) fun y => c₁ (.inr (.inr (.inl y)))
  have h₀ := Machine.calls_step (c := c₀) ha (fun _ => hb _) (fun _ => hb _) i n m x
  have h₁ : ((scheme Q).step i n x () m).Calls c₁ (1 * (39 * a + 2 * b)) :=
    Prog.Calls.via (fun y => by rcases y with (y | y) | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h₀
  refine bind_le (Prog.Calls.via (k := 1) (fun y => by rcases y with y | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h₁)
    (fun r => ?_) (b := b) (by omega)
  dsimp only
  split
  · exact ⟨hb _, fun _ => trivial⟩
  · trivial
theorem calls_coreHost {c : Core.Call → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a)
    (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (Q : Caps) (x g) : (coreHost Q x g).Calls c (42 * a + 12 * b) := by
  cases x <;> simp only [coreHost, toShadow, serve_call, Model.answer]
  · exact (core_ora ha _).map.mono (by omega)
  · refine Prog.Calls.ite (sample_bind fun _ => bind_le (Prog.Calls.serve_two (o := stepMark Q) (k := a) (k' := a + 4 * b)
      (fun y s => ?_) (calls_shadowStep Q _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) _ _ _ _)
      (calls_shadowStep Q _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl) _ _ _ _) _) (fun _ => pure _ 0) (by omega)) trivial
    rcases y with y | y
    · refine (Prog.Calls.call y).map.mono ?_
      cases e : y.isOracle
      · simp only [stepMark, Sum.elim_inl, e, Bool.false_eq_true, if_false]; exact (hb y e).trans (by omega)
      · simp only [stepMark, Sum.elim_inl, e, if_true]; cases y <;> first | exact ha _ | cases e
    · exact calls_ideal ha hb _ Q _ y s
  · trivial
  · exact Prog.Calls.ite ((calls_ideal ha hb _ Q _ _ _).map.mono (by omega)) trivial
omit kit in
theorem cheapToCore : CheapToCore := fun Q =>
  ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => serve_call ..⟩ | cases h),
    fun x s => calls_coreHost (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) Q x s,
    fun x s => calls_coreHost (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) Q x s⟩

/-- The step to the core as a host around the adversary. -/
theorem toCore_eq (Q : Caps) (C : Finset ℕ) : ∃ first, ∀ A, toCore Q C A =
    (layerOf first (coreHost Q) fun r : Forgery τ × _ => (r.1.msg, r.1.sig)).run A :=
  ⟨(((), fun i => if i ∈ C then some .init else .none), ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init,
    (.empty, ⟨0, 0, fun _ => .none, fun _ => .none⟩), .init _⟩), fun A => funext fun _ => by
    rw [(lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cheapToCore Q)).1 A]
    refine congrArg (_ <$> ·) ?_
    simp only [Model.play, pure_bind, serve_via]; rfl⟩
theorem simulator_eq (Q : Caps) : ∃ first, ∀ A, Core.simulator Q A =
    (layerOf first (Core.simulate Q) fun r => ⟨some r.1, r.2.2.guesses⟩).run A :=
  ⟨((), .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩), fun A => funext fun _ => by
    rw [(lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Core.cheap Q)).1 A]; rfl⟩
omit kit in
theorem counted : Counted := fun Q C A n M hn hM => by
  obtain ⟨f, e⟩ := toCore_eq Q C; obtain ⟨f', e'⟩ := simulator_eq Q
  obtain ⟨h₁, h₂⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f _ (cheapToCore Q)).2.1 A n M hn hM
  obtain ⟨h₃, h₄⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f' _ (Core.cheap Q)).2.1 _ _ _ h₁ h₂
  simp only [e, e']
  exact ⟨fun i => law_mono (h₃ i) (by omega), fun i => law_mono (h₄ i) (by omega)⟩
end Block
