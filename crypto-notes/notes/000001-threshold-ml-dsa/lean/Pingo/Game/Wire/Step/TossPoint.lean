import Pingo.Game.Wire.Step.TossList

/-! # Pingo: the point of a signer and the first opening in the mirror -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
section Code
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (Y : Layout Γ) (j : Place Γ)
/-- The vault's code after the listing. -/
def rest (x : Pool Γ) (m : Place Γ → Roots Γ) (lst : Dig) : M Γ F := do
  let (v, a) ← M.inner C key part (.point lst j)
  if let some a := a then
    if ¬ (← M.book).late x.pid then M.opening C key part Y x m lst a
    M.change fun s => { s with late := fun p => s.late p ∨ p = x.pid }
  pure v
theorem vault_point (x m own msg lst) : ∃ P : Other Γ → Prop, (∀ y, P y ↔ ∃ x d a, y = .digest (.turn lst x d a)) ∧
    M.vault C key part Y j (some (.toss m)) (.rooted x own) msg (.point lst) =
    M.cal (.note ((List.finRange _).flatMap fun p => (List.finRange _).filterMap (m p).root)) >>= fun _ =>
    M.book >>= fun B => if ¬ B.listed lst then
        M.inner C key part (.list lst x.pid) >>= fun _ => M.again C key part P >>= fun _ =>
          M.change (fun s => { s with listed := fun c => s.listed c ∨ c = lst }) >>= fun _ => rest C key part Y j x m lst
      else M.change (fun s => { s with listed := fun c => s.listed c ∨ c = lst }) >>= fun _ => rest C key part Y j x m lst := by
  refine ⟨fun | .digest (.turn c ..) => c = lst | _ => False, fun y => ?_, ?_⟩
  · rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp
  · rw [M.vault]; rfl
theorem opening_eq (x : Pool Γ) (m lst a) : M.opening C key part Y x m lst a =
    M.book >>= fun B => (B.table (.other (.digest (.turn lst x.dig x.coins a)))).elim
      (M.mint (.other (.digest (.turn lst x.dig x.coins a)))) pure >>= fun tr : Dig =>
    M.program (.digest (.turn lst x.dig x.coins a)) tr >>= fun _ => M.change (fun s => { s with live := update s.live x.pid (some tr) }) >>= fun _ =>
    (List.finRange _).forM fun b => (List.finRange _).forM fun k => pass C key part Y x.pid tr m b k := rfl
instance steady_rest (x m lst) : Steady (rest C key part Y j x m lst) := by
  unfold rest
  repeat' first | infer_instance | exact Steady.inner .. | refine Steady.seq ?_ ?_ | intro _ | split | dsimp only
instance steady_pass (pid tr m b k) : Steady (pass C key part Y pid tr m b k) := by
  unfold pass
  repeat' first | infer_instance | exact Steady.inner .. | refine Steady.seq ?_ ?_ | refine Steady.fors ?_ _ | intro _ | split | dsimp only
end Code
variable {X : Ctx Γ} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ} {m : Place Γ → Roots Γ} {lst : Dig}

/-- **The first opening.** The digest `tr` is new, and all attempts are tossed under it. -/
theorem opening_run {a} (fine : ¬ s.truth.bad) (T : Tabs X.g X.C X.p.key s L) (lawful : Lawful X.C s.truth.tapes s.ledger)
    (hY : s.ledger.layout x.pid = some Y) (listed : s.ledger.listed lst ≠ none) (opened : s.ledger.Tossed X.C lst)
    (unset : s.book.table (.other (.digest (.turn lst x.dig x.coins a))) = none) (untossed : ∀ b k, s.ledger.tossed x.pid b k = none)
    (shut : ∀ b j, ¬ s.ledger.Opened x.pid b j) (held : ∀ p b r, (m p).root b = some r → L.Saw r) :
    X.Tri (M.opening X.C X.p.key X.part Y x m lst a) s L fun _ s' L' => ∃ tr, Tossing X.g X.C X.p.key s' { s with book := { s.book with
      table := update s.book.table (.other (.digest (.turn lst x.dig x.coins a))) (some tr), live := update s.book.live x.pid (some tr) } }
      L' (⟨.mint (.other (.digest (.turn lst x.dig x.coins a))), tr⟩ :: L) Y x.pid tr m fun _ _ => True := by
  have new : ∀ v, ¬ L.Has (.other (.digest (.turn lst x.dig x.coins a))) v := fun v h => by
    rcases T.covered _ _ h with h | ⟨y, e, h | h⟩
    · simp [unset] at h
    · cases e; exact h.1 opened
    · cases e; exact h
  rw [opening_eq]
  refine .book_seq ?_
  rw [unset]
  refine .after (M.run_mint _ _ fine _) (.after (M.run_program ..) (.change_seq (.unbroken (fun nb r hr => .inr ⟨X.g (.other (.digest (.turn lst x.dig x.coins a))), ?_⟩)
    (Steady.fors (fun _ => Steady.fors (fun _ => steady_pass ..) _) _))))
  generalize e : X.g (.other (.digest (.turn lst x.dig x.coins a))) = tr at nb hr ⊢
  have once := (Rec.once_mint (a := tr)).2 ⟨new, T.once⟩
  have keep : ∀ z v, s.book.table z = some v →
      update s.book.table (.other (.digest (.turn lst x.dig x.coins a))) (some tr) z = some v := fun z v h => by
    rwa [update_of_ne]
    rintro rfl; simp [unset] at h
  have mild : Mild s { s with book := { s.book with
      table := update s.book.table (.other (.digest (.turn lst x.dig x.coins a))) (some tr), live := update s.book.live x.pid (some tr) } } :=
    ⟨keep, rfl, .refl _, rfl, rfl⟩
  refine tosses_run (by exact fine) (by exact hY) (by simp) (by exact shut) (fun p b r h => ?_) ⟨⟨_, [], rfl, by simp⟩, fun _ _ => id,
    List.suffix_rfl, mild.tabs T (List.suffix_cons _ _) (fun z v h => ?_) (fun y v h => ?_) once (fun z v h => ?_) (fun z v h => ?_)
    (fun y h => ?_) fun y h => ?_, lawful, fun b k => by simp [untossed], fun b k i v h => ?_, fun b k y h => ?_⟩ _
    (List.nodup_finRange _) List.mem_finRange r hr
  · exact (held p b r h).mono (List.suffix_cons _ _)
  · rcases List.mem_cons.1 h with h | h
    · cases h; exact e.symm
    · exact T.mints z v h
  · exact T.hashes y v (by simpa using h)
  · by_cases q : z = .other (.digest (.turn lst x.dig x.coins a))
    · subst q; dsimp only at h; rw [update_self] at h; cases h; exact List.mem_cons_self
    · dsimp only at h; rw [update_of_ne q] at h; exact (T.table z v h).tail
  · rcases List.mem_cons.1 h with h | h
    · cases h; exact .inr (by dsimp only; rw [update_self])
    · exact .inl h
  · dsimp only
    rw [update_of_ne]
    · exact T.missed y h
    · rintro ⟨⟩; exact h.1 opened
  · by_cases q : y = .digest (.turn lst x.dig x.coins a)
    · subst q; exact .inr listed
    · dsimp only at h; rw [update_of_ne fun e => q (by cases e; rfl)] at h; exact T.calls y h
  · rcases has_cons h with h | h
    · cases h
    · exact (Rec.not_saw once (fun c => nb (.inl (.inl c))) List.suffix_rfl rfl).1 (h.saw List.mem_cons_self)
  · simp [untossed] at h

/-- What the point of place `j` and a first opening touch. -/
@[simp] def onPoint (lst pid : Dig) (j : Place Γ) (t : Touch Γ) : Prop :=
  t = .call (.point lst j) ∨ (∃ b k x, t = .call (.toss pid b k x)) ∨ t = .late pid ∨ t = .live pid

theorem pointed {s' : Mir Γ} {L' : Rec Γ} {v} (N : Names X.g X.C X.p.key s L h) (hY : s.ledger.layout x.pid = some Y)
    (listed : s.ledger.listed lst = some x.pid) (gave : L.Gave (.list x.pid m) lst) (held : h.held x.pid j = some (x.dig, x.coins))
    (owner : h.owner x.pid j ≠ none) (a : Mild s s') (desk : s'.book.desk = s.book.desk) (record : L <:+ L')
    (ledger : ∃ l, s'.ledger = l ++ ⟨.point lst j, v⟩ :: s.ledger ∧ ∀ e ∈ l, ∃ b k y, e.1 = .toss x.pid b k y)
    (lawful : Lawful X.C s'.truth.tapes s'.ledger) (marks : s'.book.listed = s.book.listed)
    (late : ∀ p, s'.book.late p ↔ s.book.late p ∨ p = x.pid ∧ j ∉ Y.star X.C)
    (live : s'.book.live = s.book.live ∧ (∀ b k, s'.ledger.tossed x.pid b k = s.ledger.tossed x.pid b k) ∧
      (j ∉ Y.star X.C → s.book.late x.pid) ∨ j ∉ Y.star X.C ∧ s.book.live x.pid = none ∧ ∃ tr, s'.book.live = update s.book.live x.pid (some tr) ∧
      L'.Gave (.turn lst x.dig x.coins (Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst))) tr ∧
      (∀ b < Y.blocks, ∀ k < Y.size, s'.ledger.tossed x.pid b k ≠ none) ∧
      ∀ b k y, s'.ledger.tossed x.pid b k = some y → ∀ p, Y.S p ∈ X.C → L'.Has (.other (.twist tr b k (Y.S p))) (y.2 (Y.S p)) ∧
        ∀ κ v, (m p).kappa (turnOf p b) = some κ → L'.Later fun L'' => Rec.Opens L'' Y m x.pid b k p v → y.1 p = some (κ, v)) :
    Names X.g X.C X.p.key s' L' h ∧ Change X.C (onPoint lst x.pid j) s L h s' L' h ∧ s'.ledger.Has (.point lst j) := by
  obtain ⟨l, e, hl⟩ := ledger
  have has : s'.ledger.Has (.point lst j) := ⟨v, by simp [e]⟩
  have hY' : s'.ledger.layout x.pid = some Y := a.ledger.layout ▸ hY
  have listed' : s'.ledger.listed lst = some x.pid := lawful.legal.listed_later a.ledger.suffix listed
  have c : Change X.C (onPoint lst x.pid j) s L h s' L' h := by
    refine a.change desk record ⟨l ++ [⟨.point lst j, v⟩], by simp [e], fun e he => .inr ?_⟩ lawful
      (fun p => ⟨fun h => (late p).2 (.inl h), fun h => ((late p).1 h).imp_right fun h => by simp [h.1]⟩) (fun p => ?_)
      (by rw [marks]; exact fun _ => ⟨id, .inl⟩)
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨b, k, y, e⟩ := hl e he; exact .inr (.inl ⟨b, k, y, congrArg _ e⟩)
      · rw [List.mem_singleton.1 he]; exact .inl rfl
    · rcases live with ⟨e, -⟩ | ⟨-, n, tr, e, -⟩
      · exact .inl (e ▸ rfl)
      · by_cases q : p = x.pid
        · subst q; exact .inr ⟨n, by simp⟩
        · exact .inl (by rw [e, update_of_ne q])
  refine ⟨N.frame c (about := ?_) (point := ?_) (late := ?_) (live := ?_) (tossed := ?_), c, has⟩
  · rintro _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) - y hy
    · rw [Ledger.about, listed'] at hy; cases hy; exact owner
    · cases hy
  · rintro _ _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) - p hp
    cases listed'.symm.trans hp
    refine ⟨by simp [held], fun Y' e n => (late _).2 (.inr ⟨rfl, ?_⟩)⟩
    cases hY'.symm.trans e; exact n
  · rintro _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) now old
    rcases live with ⟨-, -, e⟩ | ⟨-, -, tr, e, -⟩
    · exact (old (e (((late _).1 now).resolve_left old).2)).elim
    · exact .inl (by simp [e])
  · rintro _ tr (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) now
    rcases live with ⟨e, e', -⟩ | ⟨n, -, tr', e, g₁, g₂, -⟩
    · obtain ⟨h₁, lst', j', y, Y', h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := N.live _ tr (e ▸ now)
      exact ⟨(late _).2 (.inl h₁), lst', j', y, Y', a.ledger.layout ▸ h₂, h₃, h₄, lawful.legal.listed_later a.ledger.suffix h₅,
        h₆.mono a.ledger.suffix, h₇.mono record, fun b hb k hk => e' b k ▸ h₈ b hb k hk⟩
    · rw [e, update_self] at now; cases now
      exact ⟨(late _).2 (.inr ⟨rfl, n⟩), lst, j, _, Y, hY', n, held, listed', has, g₁, g₂⟩
  · rintro _ b k _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) old y now
    rcases live with ⟨-, e', -⟩ | ⟨n, -, tr, e, g₁, -, g₃⟩
    · rw [e', old] at now; cases now
    · obtain ⟨list, pool⟩ := (N.layout _ Y hY).2.1
      exact ⟨tr, m, Y, hY', by simp [e], ⟨_, _, _, _, _, pool.mono record, gave.mono record, g₁⟩, g₃ b k y now⟩

/-- **The point of an honest signer**, with the first opening if it is one. -/
theorem pointing (H : X.Held h s L) (hY : s.ledger.layout x.pid = some Y) (hj : Y.S j ∉ X.C) (listed : s.ledger.listed lst = some x.pid)
    (gave : L.Gave (.list x.pid m) lst) (first : ∀ v, s.ledger.listed v = some x.pid → ¬ s.ledger.Has (.point v j))
    (held : h.held x.pid j = some (x.dig, x.coins)) (owner : h.owner x.pid j ≠ none)
    (noted : ∀ p b r, (m p).root b = some r → L.Saw r) :
    X.Tri (rest X.C X.p.key X.part Y j x m lst) s L fun v s' L' => v = Γ.places.point (tossAt s.truth.tapes Y lst) j ∧ X.Held h s' L' ∧
      Mild s s' ∧ s'.book.desk = s.book.desk ∧ Change X.C (onPoint lst x.pid j) s L h s' L' h ∧ s'.ledger.Has (.point lst j) := by
  have N := H.names; have T := H.tabs
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.point lst j) := ⟨_, listed, ⟨Y, hY, hj⟩, first⟩
  have e : Game.truth X.C X.p.key X.part s.ledger (.point lst j) s.truth = pure ((Γ.places.point (tossAt s.truth.tapes Y lst) j,
      if j ∉ Y.star X.C then some (Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst)) else none), s.truth) := by
    rw [Game.truth, listed, Option.bind_some, hY]; rfl
  refine .after (M.run_sure _ _ ok trivial e) ?_
  generalize hv : (_, _) = v
  have lawful : Lawful X.C s.truth.tapes (⟨.point lst j, v⟩ :: s.ledger) := Lawful.cons N.lawful _ ok
  have same : Same s.ledger (⟨.point lst j, v⟩ :: s.ledger) := .cons (x := .point lst j) _ trivial _
  have tabs : ∀ late, Tabs X.g X.C X.p.key { s with book := { s.book with late }, ledger := ⟨.point lst j, v⟩ :: s.ledger } L := fun late => by
    have a : Mild s { s with book := { s.book with late }, ledger := ⟨.point lst j, v⟩ :: s.ledger } := ⟨fun _ _ => id, rfl, same, rfl, rfl⟩
    refine a.tabs T List.suffix_rfl T.mints T.hashes T.once T.table (fun _ _ => .inl) (fun y hit => T.missed y ?_)
      fun y hy => (T.calls y hy).imp_right (made_mono a lawful.legal)
    by_cases ty : turns y
    swap
    · exact (a.hit ty).1 hit
    rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact ty.elim | skip
    exact ⟨fun t => hit.1 (lawful.legal.tossedList_later same.suffix t), hit.2⟩
  by_cases c : j ∉ Y.star X.C
  swap
  · rw [if_neg c] at hv; subst hv
    have a : Mild s { s with ledger := _ :: s.ledger } := ⟨fun _ _ => id, rfl, same, rfl, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := pointed N hY listed gave held owner a rfl List.suffix_rfl ⟨[], rfl, by simp⟩ lawful rfl (by simp [c])
      (.inl ⟨rfl, fun _ _ => rfl, fun n => (c n).elim⟩)
    exact .pure ⟨rfl, ⟨H.fine, tabs _, h₁⟩, a, rfl, h₂, h₃⟩
  rw [if_pos c] at hv; subst hv
  refine .book_seq ?_
  dsimp only
  split_ifs with late
  · have a : Mild s { s with book := { s.book with late := fun p => s.book.late p ∨ p = x.pid }, ledger := _ :: s.ledger } :=
      ⟨fun _ _ => id, rfl, same, rfl, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := pointed N hY listed gave held owner a rfl List.suffix_rfl ⟨[], rfl, by simp⟩ lawful rfl (by simp [c])
      (.inl ⟨rfl, fun _ _ => rfl, fun _ => late⟩)
    exact .change_seq (.pure ⟨rfl, ⟨H.fine, tabs _, h₁⟩, a, rfl, h₂, h₃⟩)
  have dead : s.book.live x.pid = none := by_contra fun n =>
    let ⟨tr, e⟩ := Option.ne_none_iff_exists'.1 n; late (N.live _ tr e).1
  refine .seq (opening_run (by exact H.fine) (tabs _) lawful (by exact hY) (by simp [listed]) ⟨_, Y, j, listed, hY, c, by simp⟩
    (T.missed _ ⟨?_, Y, by simp [listed, hY], rfl⟩) (fun b k => ?_) (fun b p o => ?_) noted) ?_
  · rintro ⟨p, Y', j', e₁, e₂, n, has⟩
    cases listed.symm.trans e₁
    obtain ⟨p, e₃, -, -, u⟩ := N.point _ _ has
    cases listed.symm.trans e₃
    exact late (u _ e₂ n)
  · by_contra n
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨tr, _, _, -, e', -⟩ := N.tossed x.pid b k y e
    simp [dead] at e'
  · obtain ⟨tr, e⟩ := Option.ne_none_iff_exists'.1 (N.quiet _ _ _ (N.legal.of_opened (same.opened.1 o)).2.1)
    exact late (N.ready _ _ _ e).1
  rintro _ s' L' ⟨tr, I⟩
  obtain ⟨t, l, rfl, hl⟩ := I.state
  have keep := I.keep
  have unset := fun z v (h : s.book.table z = some v) => keep z v (by
    dsimp only; by_cases q : z = .other (.digest (.turn lst x.dig x.coins (Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst))))
    · subst q
      have := I.tabs.mints _ _ (I.record.subset List.mem_cons_self)
      rw [update_self, this, T.mints _ _ (T.table _ _ h)]
    · rwa [update_of_ne q])
  have a : Mild s { s with
      book := { s.book with table := t, live := update s.book.live x.pid (some tr), late := fun p => s.book.late p ∨ p = x.pid }
      ledger := l ++ _ :: s.ledger } :=
    ⟨unset, rfl, same.trans (.append l (fun e he => let ⟨_, _, _, h⟩ := hl e he; h ▸ trivial) _), rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := pointed N hY listed gave held owner a rfl ((List.suffix_cons _ _).trans I.record) ⟨l, rfl, hl⟩ I.lawful rfl
    (by simp [c]) (.inr ⟨c, dead, tr, rfl, I.record.subset List.mem_cons_self, fun b hb k hk => (I.done b k).2 ⟨trivial, hb, hk⟩, I.told⟩)
  exact .change_seq (.pure ⟨rfl, ⟨H.fine, { I.tabs with }, h₁⟩, a, rfl, h₂, h₃⟩)
end Pingo.Game.Toss
