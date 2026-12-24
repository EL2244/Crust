import Pingo.Game.Wire.Tables.Made
import Pingo.Game.Wire.Tables.Hidden
import Pingo.Game.Wire.Logic

/-! # Pingo: guesses, `again` and calls of oracles -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part}
  {s : Mir Γ} {L : Rec Γ}

/-- A guess with no answer. -/
theorem try_run {x : Inner Γ} {β : Type} {a : x.Ans} (t : tries x) (nr : ∀ G c, x ≠ .read G c) (st : Straight x) {P : Prop}
    (e : Game.truth C key part s.ledger x s.truth = pure (a, s.truth.flag P)) (f : x.Ans → M Γ β) :
    ∃ s', M.run g (M.inner C key part x >>= f) s L = M.run g (f a) s' L ∧ Quiet C s L s' L ∧ s'.book = s.book ∧
      (s'.truth.bad ↔ s.truth.bad ∨ P) :=
  ⟨_, by rw [M.run_bind, M.run_sure g L (by cases x <;> first | trivial | exact t.elim | exact (nr _ _ rfl).elim) st e, PMF.pure_bind]; rfl,
    Quiet.tried a t (fun G c e => (nr G c e).elim) _, rfl, .rfl⟩
/-- What a guess does: it is quiet, raises the flag if it is right, and returns the lock of a released key. -/
theorem guess_run (y : Other Γ) : ∃ a s', M.run g (M.guess C key part y) s L = .pure ((a, s'), L) ∧ Quiet C s L s' L ∧
    s'.book = s.book ∧ (s'.truth.bad ↔ s.truth.bad ∨ s.Flags C y) ∧ (a = none → ¬ s.Waits C y) ∧
    ∀ u, a = some u → s.Waits C y ∧ ∀ key', Tabs g C key' s L → L.Has (.other y) u := by
  have simple (x : Inner Γ) {a} (t : tries x) (nr : ∀ G c, x ≠ .read G c) (st : Straight x) (n : ¬ s.Waits C y)
      (e : Game.truth C key part s.ledger x s.truth = pure (a, s.truth.flag (s.Flags C y)))
      (e' : M.guess C key part y = M.inner C key part x >>= fun _ => pure none) :
      ∃ a s', M.run g (M.guess C key part y) s L = .pure ((a, s'), L) ∧ Quiet C s L s' L ∧
      s'.book = s.book ∧ (s'.truth.bad ↔ s.truth.bad ∨ s.Flags C y) ∧ (a = none → ¬ s.Waits C y) ∧
      ∀ u, a = some u → s.Waits C y ∧ ∀ key', Tabs g C key' s L → L.Has (.other y) u :=
    let ⟨s', h⟩ := try_run (g := g) (L := L) t nr st e fun _ => pure none
    ⟨none, s', e' ▸ h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ => n, nofun⟩
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | ⟨vw, i, x⟩ | _
  case lock =>
    have go {a P} (e : Game.truth C key part s.ledger (.tryKey vw i x) s.truth = pure (a, s.truth.flag P)) :=
      try_run (g := g) (L := L) (x := .tryKey vw i x) trivial nofun trivial e pure
    simp only [bind_pure, M.run_pure] at go
    have nf : s.truth.flag False = s.truth := by simp [Truth.flag]
    rcases hx : s.ledger.scene vw with _ | y
    · obtain ⟨s', e, q, b, f⟩ := go (a := none) (P := False) (by simp [Game.truth, hx, nf])
      exact ⟨_, s', e, q, b, by simpa [Mir.Flags, Mir.Hit, hx] using f, by simp [Mir.Waits, hx], nofun⟩
    rcases hz : s.ledger.place y.ct with _ | ⟨pid, b, Y⟩
    · obtain ⟨s', e, q, b, f⟩ := go (a := none) (P := False) (by simp [Game.truth, hx, hz, nf])
      exact ⟨_, s', e, q, b, by simpa [Mir.Flags, Mir.Hit, hx, hz] using f, by simp [Mir.Waits, hx, hz], nofun⟩
    by_cases c : ∃ p, Y.S p = i ∧ i ∉ C ∧ p ∈ Γ.keepers b ∧ keyAt s.truth.tapes Y vw p = x
    swap
    · obtain ⟨s', e, q, b, f⟩ := go (a := none) (P := False) (by simp only [Game.truth, hx, hz, nf, Option.bind_some, Option.map_some,
        Option.elim_some, dif_neg c])
      refine ⟨_, s', e, q, b, f.trans (or_congr_right (iff_of_false id ?_)), fun _ => ?_, nofun⟩ <;>
        simp only [Mir.Flags, Mir.Hit, Mir.Waits, hx, hz, Option.mem_def, Option.some.injEq, exists_eq_left'] <;>
        exact fun ⟨p, h₁, h₂, h₃, h₄, _⟩ => c ⟨p, h₁, h₂, h₃, h₄⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c.choose_spec
    have rel : s.Released C vw c.choose ↔ y.Clears s.truth.tapes Y C ∧ ∃ a, Γ.seat c.choose b a = c.choose ∧
        ∀ j, Y.S j ∉ C → s.ledger.Has (.part vw j a) := by simp [Mir.Released, hx, hz]
    have one {p} (h : Y.S p = i) : p = c.choose := Y.S.injective (h.trans h₁.symm)
    by_cases r : s.Released C vw c.choose
    · obtain ⟨s', e, q, b, f⟩ := go (a := s.truth.lock vw c.choose) (P := False) (by simp only [Game.truth, hx, hz, nf, Option.bind_some,
        Option.map_some, Option.elim_some, dif_pos c, if_pos (rel.1 r)])
      refine ⟨_, s', e, q, b, f.trans (or_congr_right (iff_of_false id ?_)), fun n => ?_, fun u hu => ⟨⟨y, hx, _, hz, _, h₁, h₂, h₃, h₄, r,
        by simp [hu]⟩, fun _ T => ?_⟩⟩
      · rintro ⟨_, e, _, e', p, h, -, -, -, n⟩; cases hx.symm.trans e; cases hz.symm.trans e'; exact n (one h ▸ r)
      · rintro ⟨_, e, _, e', p, h, -, -, -, -, u⟩; cases hx.symm.trans e; cases hz.symm.trans e'; exact u (one h ▸ n)
      · obtain ⟨-, _, e, _, e', m⟩ := T.lock _ _ u hu
        cases hx.symm.trans e; cases hz.symm.trans e'
        have := m h₃; rwa [h₁, h₄] at this
    · obtain ⟨s', e, q, b, f⟩ := go (a := none) (P := True) (by simp only [Game.truth, hx, hz, Option.bind_some,
        Option.map_some, Option.elim_some, dif_pos c, if_neg (mt rel.2 r)])
      refine ⟨_, s', e, q, b, f.trans (or_congr_right (iff_of_true trivial ⟨y, hx, _, hz, _, h₁, h₂, h₃, h₄, r⟩)), fun _ => ?_, nofun⟩
      rintro ⟨_, e, _, e', p, h, -, -, -, u, -⟩; cases hx.symm.trans e; cases hz.symm.trans e'; exact r (one h ▸ u)
  case digest.leaf => exact simple (.tryLeaf ..) trivial nofun trivial id rfl rfl
  case digest.turn => exact simple (.tryTurn ..) trivial nofun trivial id rfl rfl
  case digest.commit | pad => exact simple (.trySd ..) trivial nofun trivial id rfl rfl
  case cover => exact simple (.tryGate ..) trivial nofun trivial id rfl rfl
  all_goals exact ⟨none, s, rfl, .refl, rfl, (or_iff_left id).symm, fun _ => id, nofun⟩
/-- What `again` does. -/
theorem again_run (P : Other Γ → Prop) : ∃ s', M.run g (M.again C key part P) s L = .pure (((), s'), L) ∧
    (s'.truth.bad ∨ Retried C P s s') := by
  have loop (l : List (Other Γ)) (s : Mir Γ) : ∃ s', M.run g (l.forM fun z => do let _ ← M.guess C key part z) s L = .pure (((), s'), L) ∧
      Quiet C s L s' L ∧ s'.book = s.book ∧ (¬ s'.truth.bad → ¬ s.truth.bad ∧ ∀ y ∈ l, ¬ s.Flags C y) := by
    induction l generalizing s with
    | nil => exact ⟨s, rfl, .refl, rfl, fun h => ⟨h, by simp⟩⟩
    | cons y l ih =>
      obtain ⟨a, s₁, e, q, b, f, -⟩ := guess_run (g := g) (C := C) (key := key) (part := part) (s := s) (L := L) y
      obtain ⟨s₂, e', q', b', f'⟩ := ih s₁
      refine ⟨s₂, ?_, q.trans q', b'.trans b, fun h => ?_⟩
      · exact (M.run_bind ..).trans (by rw [M.run_bind, e, PMF.pure_bind, M.run_pure, PMF.pure_bind]; exact e')
      · obtain ⟨u, v⟩ := f' h
        rw [f, not_or] at u
        exact ⟨u.1, List.forall_mem_cons.2 ⟨u.2, q.flags ▸ v⟩⟩
  obtain ⟨s', e, q, b, f⟩ := loop (s.book.calls.filter fun z => decide (P z))
    { s with book := { s.book with calls := s.book.calls.filter fun z => !decide (P z) } }
  refine ⟨s', e, (Classical.em _).imp_right fun h => ⟨h, b, fun L' => ⟨List.suffix_rfl, by rw [b]; exact fun _ _ => id, by rw [b], q.ledger,
    q.reads, q.foul, q.truth⟩, fun y m p => (f h).2 y (List.mem_filter.2 ⟨m, decide_eq_true p⟩)⟩⟩
theorem Ctx.Tri.again {X : Ctx Γ} {P} {Q : Unit → Mir Γ → Rec Γ → Prop} (o : L.Once) (k : ∀ s', Retried X.C P s s' → Q () s' L) :
    X.Tri (M.again X.C X.p.key X.part P) s L Q := fun r hr => by
  obtain ⟨s', e, h⟩ := again_run (g := X.g) (C := X.C) (key := X.p.key) (part := X.part) (s := s) (L := L) P
  rw [e, PMF.mem_support_pure_iff] at hr; subst hr
  exact h.imp (fun b => .inr ⟨o, b⟩) (k s')
/-- A call of an oracle, for a state in which a right guess at the input raises the flag. -/
theorem oracle_run (z : Ora Γ) (fine : ¬ s.truth.bad) (T : Tabs g C key s L) (safe : ∀ y, z = .other y → s.Hit C y → s.Flags C y) :
    ∀ r ∈ (M.run g (M.oracle C key part z) s L).support, Broken C r.1.2 r.2 ∨
      r.1.1 = g z ∧ ¬ r.1.2.truth.bad ∧ Tabs g C key r.1.2 r.2 ∧ Quiet C s L r.1.2 r.2 ∧ Knows g r.1.2 r.2 z ∧
      ∀ z' a, r.2.Has z' a → L.Has z' a ∨ z' = z := by
  intro r hr
  have new {s₁ : Mir Γ} {z : Ora Γ} (q : Quiet C s L s₁ L) (T₁ : Tabs g C key s₁ L) (e : s₁.book.table z = none) {a L'} (r : L <:+ L') :
      Quiet C s L { s₁ with book := { s₁.book with table := update s₁.book.table z (some a) } } L' :=
    q.trans ⟨r, fun z' u h => (set_ne _ (fun c => by subst c; simp [e] at h) _).trans h, rfl, ⟨[], rfl, by simp⟩, fun _ _ => .inl, rfl, rfl⟩
  by_cases f : IsFips z
  · obtain ⟨y, rfl⟩ := f
    obtain rfl := M.mem_fips.1 hr
    exact .inr ⟨rfl, fine, T.plain (.fips y), .grow (List.suffix_cons ..), List.mem_cons_self, fun _ _ m => .inl ((Rec.Idle.fips y).has.1 m)⟩
  have knows {s' : Mir Γ} {L' : Rec Γ} (T' : Tabs g C key s' L') (e : s'.book.table z = some (g z)) : Knows g s' L' z := by
    rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y) <;> first | exact ⟨e, T'.table _ _ e⟩ | exact (f ⟨y, rfl⟩).elim
  have e : M.oracle C key part z = (do ((← M.book).table z).elim (do
      let a ← M.fresh C key part z; M.change fun s => { s with table := update s.table z (some a) }; pure a) pure) := by
    rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y) <;> first | rfl | exact (f ⟨y, rfl⟩).elim
  rw [e, M.book_seq] at hr
  rcases tb : s.book.table z with _ | a <;> rw [tb] at hr
  swap
  · obtain rfl := M.mem_pure.1 hr
    exact .inr ⟨T.value tb, fine, T, .refl, knows T (T.value tb ▸ tb), fun _ _ => .inl⟩
  obtain ⟨a, s₁, L₁, m, hr⟩ := M.mem_bind.1 hr
  rw [M.change_seq, M.mem_pure] at hr
  subst hr
  have mints {z' a} (m : Rec.Has (⟨.mint z, g z⟩ :: L) z' a) : L.Has z' a ∨ z' = z := (Rec.has_mint.1 m).symm.imp_right (·.1)
  by_cases o : ∃ y, z = .other y
  swap
  · have e : M.fresh C key part z = M.mint z := by cases z <;> first | rfl | exact (o ⟨_, rfl⟩).elim
    rw [e, M.mem_mint fine] at m; cases m
    have T' := T.mint_set (T.unminted tb fun y e => (o ⟨y, e⟩).elim) fun y e => (o ⟨y, e⟩).elim
    exact .inr ⟨rfl, fine, T', new .refl T tb (List.suffix_cons ..), knows T' (set_self ..), fun _ _ => mints⟩
  obtain ⟨y, rfl⟩ := o
  rw [M.fresh, M.change_seq, M.run_bind] at m
  let s₀ : Mir Γ := { s with book := { s.book with calls := y :: s.book.calls } }
  have q₀ : Quiet C s L s₀ L := ⟨List.suffix_rfl, fun _ _ => id, rfl, ⟨[], rfl, by simp⟩, fun _ _ => .inl, rfl, rfl⟩
  have T₀ : Tabs g C key s₀ L := T.quiet q₀ rfl fun _ m => .inl (List.mem_cons_of_mem _ m)
  obtain ⟨u, s₂, e, q, b, fl, no, yes⟩ := guess_run (g := g) (C := C) (key := key) (part := part) (s := s₀) (L := L) y
  rw [e, PMF.pure_bind] at m
  have T₂ : Tabs g C key s₂ L := T₀.quiet q (by rw [b]) fun _ m => .inl (b ▸ m)
  have tb₂ : s₂.book.table (.other y) = none := b ▸ tb
  have mem : y ∈ s₂.book.calls := b ▸ List.mem_cons_self
  by_cases bad : s₂.truth.bad
  · refine .inl (.inr ?_)
    cases u with
    | none => obtain ⟨e₁, e₂⟩ := M.mem_mint_bad bad m; cases e₁; cases e₂; exact ⟨T.once, bad⟩
    | some u => cases M.mem_pure.1 m; exact ⟨T.once, bad⟩
  have nh : ¬ s₂.Hit C y := fun h => bad (fl.2 (.inr (safe y rfl (show s₀.Hit C y from q.hit ▸ h))))
  cases u with
  | none =>
    cases (M.mem_mint bad).1 m
    have T' := T₂.mint_set (T₂.unminted tb₂ fun _ e => by cases e; exact ⟨nh, q.waits ▸ no rfl⟩) fun _ e => by cases e; exact ⟨nh, .inl mem⟩
    exact .inr ⟨rfl, bad, T', new (q₀.trans q) T₂ tb₂ (List.suffix_cons ..), knows T' (set_self ..), fun _ _ => mints⟩
  | some u =>
    cases M.mem_pure.1 m
    have h := (yes _ rfl).2 _ T₀
    have T' := T₂.set h nh (.inl mem)
    have v := T.mints _ _ h
    exact .inr ⟨v, bad, T', new (q₀.trans q) T₂ tb₂ List.suffix_rfl, knows T' ((set_self ..).trans (congrArg some v)), fun _ _ => .inl⟩
/-- Between steps, each right guess raises the flag. -/
theorem Names.flags {h} (N : Names g C key s L h) (S : Shut C s) {y} (H : s.Hit C y) : s.Flags C y := by
  have key {pid b j} (n : ¬ s.ledger.Opened pid b j) : ¬ s.ledger.Openable C pid b j := fun ⟨ct, Y, e, r, u⟩ => by
    obtain ⟨x, m⟩ := (N.opened ct j).1.1 (S ct j ((N.replied ct j).1.2 r) fun y e' k p c i => by
      cases e.symm.trans e'; exact (N.gated ..).2 (u k p c i))
    exact n ⟨ct, Y, x, e, m⟩
  refine hit_cases H (P := fun y => s.Hit C y → s.Flags C y) (fun _ _ _ _ _ _ => id) (fun _ _ _ _ => ?_) (fun _ _ _ _ _ => ?_)
    (fun _ _ _ _ => id) (fun _ _ _ _ => id) (fun _ _ _ => id) H
  all_goals exact fun ⟨Y, e, j, a, b, c, n⟩ => ⟨Y, e, j, a, b, c, key n⟩
theorem calls : Calls := by
  intro Γ X z s L h fine T N safe r hr
  refine (oracle_run z fine T (fun y e H => safe.elim (N.flags · H) fun n => (n y e H).elim) r hr).imp_right
    fun ⟨a, b, c, d, k, _⟩ => ⟨a, b, c, d, ?_⟩
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y) <;> first | exact k.1 | exact k
/-- A loop that sets values at distinct inputs. -/
theorem programs_run {ι : Type} (l : List ι) (c : ι → Prop) [DecidablePred c] (z : ι → Other Γ) (a : (i : ι) → (z i).Ans)
    (inj : ∀ i i', c i → c i' → z i = z i' → i = i') :
    ∃ t, M.run g (l.forM fun i => if c i then M.program (z i) (a i) else pure ()) s L =
      .pure (((), { s with book := { s.book with table := t } }), L) ∧ (∀ i ∈ l, c i → t (.other (z i)) = some (a i)) ∧
      ∀ x, (∀ i ∈ l, c i → x ≠ .other (z i)) → t x = s.book.table x := by
  induction l generalizing s with
  | nil => exact ⟨s.book.table, rfl, by simp, fun _ _ => rfl⟩
  | cons i l ih =>
    by_cases h : c i
    · obtain ⟨t, e, u, v⟩ := ih (s := { s with book := { s.book with table := update s.book.table (.other (z i)) (some (a i)) } })
      refine ⟨t, (M.run_bind ..).trans (by beta_reduce; rw [if_pos h, M.run_program, PMF.pure_bind]; exact e), List.forall_mem_cons.2 ⟨fun _ => ?_, u⟩,
        fun x n => (v x fun i m => n i (List.mem_cons_of_mem _ m)).trans (set_ne _ (n i List.mem_cons_self h) _)⟩
      by_cases m : i ∈ l
      · exact u i m h
      · exact (v _ fun i' m' h' e => m (inj i i' h h' (Folding.Call.other.inj e) ▸ m')).trans (set_self ..)
    · obtain ⟨t, e, u, v⟩ := ih (s := s)
      exact ⟨t, (M.run_bind ..).trans (by beta_reduce; rw [if_neg h, M.run_pure, PMF.pure_bind]; exact e), List.forall_mem_cons.2 ⟨fun q => (h q).elim, u⟩,
        fun x n => v x fun i m => n i (List.mem_cons_of_mem _ m)⟩
/-- The cover of a gate between two honest signers, minted at its first use. -/
theorem covering_run {ct pid b Y j i} (fine : ¬ s.truth.bad) (T : Tabs g C key s L) (hp : s.ledger.place ct = some (pid, b, Y))
    (hj : Y.S j ∉ C) (hi : Y.S i ∉ C) (idle : ¬ Γ.Active b j) (keeper : i ∈ Γ.keepers b) {u : Sd}
    (hu : u = g (.other (.cover ct (Y.S j) (Y.S i) (s.truth.tapes {Y.S j, Y.S i} (.gate ct (Y.S j) (Y.S i)))))) :
    ∃ f L', M.run g (M.covering Y ct j i) s L = .pure ((u, { s with truth := { s.truth with cover := f } }), L') ∧ L <:+ L' ∧
      Tabs g C key { s with truth := { s.truth with cover := f } } L' ∧ f ct j i = some u ∧
      ∀ c p p', f c p p' = s.truth.cover c p p' ∨ s.truth.cover c p p' = none ∧ (c, p, p') = (ct, j, i) := by
  rw [M.covering, M.get_seq]
  rcases hc : s.truth.cover ct j i with _ | v
  · refine ⟨_, _, ?_, List.suffix_cons .., T.on_cover hp hj hi idle keeper hc rfl, by simp [hu], fun c p p' => ?_⟩
    · simp only [hc, Option.elim_none]
      subst hu
      exact (M.run_bind ..).trans ((congrArg (PMF.bind · _) (M.run_mint g L fine _)).trans (PMF.pure_bind ..))
    · split_ifs with e
      · cases e; exact .inr ⟨hc, rfl⟩
      · exact .inl rfl
  · obtain ⟨_, e, m⟩ := T.cover _ _ _ _ hc
    cases hp.symm.trans e
    obtain rfl : u = v := hu.trans (T.mints _ _ m).symm
    exact ⟨s.truth.cover, L, by simp only [hc, Option.elim_some]; rfl, List.suffix_rfl, T, hc, fun _ _ _ => .inl rfl⟩
end Pingo.Game
