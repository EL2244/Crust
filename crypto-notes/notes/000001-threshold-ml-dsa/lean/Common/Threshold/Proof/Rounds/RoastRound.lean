import Common.Threshold.Proof.Rounds.RoastDesk
import Common.Threshold.Proof.Rounds.FrostWorld
/-! # The ROAST-shaped coordinator beside any cheaters: one round, and one session -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F}
variable {K : Coordinator (scheme Φ)} {M : Model (scheme Φ)} {s : ℕ} {l : List (Record (scheme Φ))} {p : Polynomial F}
variable {P : Finset (Fin N)} {m : ℕ} {d : Desk F G N}

/-! ## A round at a fixed hash -/
variable (Φ g) in
/-- The verdict of the check. -/
def okAt (pub : G × (Fin N → G)) (d : Desk F G N) (o : Fin N → Option (Option F × (G × G))) (c : Fin N) : Prop :=
  match d.owes c, o c with
  | some (some r), some y => ∃ z ∈ y.1, Φ.Passes r (chal g r) c (pub.2 c) z
  | _, _ => True
theorem checks_eq {pub o} : ∀ v ∈ (fixed (V := fun _ => F) g (each N (check Φ pub d o))).support, v = okAt Φ g pub d o := by
  refine fun v hv => funext fun c => ?_
  have := mem_support_each (R := fun _ => F) g _ v hv c
  unfold check at this; unfold okAt
  generalize d.owes c = a at *
  generalize o c = b at *
  rcases a with _ | _ | r <;> rcases b with _ | y <;> first | simpa using this | skip
  dsimp only at this ⊢
  rw [fixed_map, fixed_challenge, PMF.pure_map] at this; simpa using this
theorem okAt_share {pub o} : HasShare d o (okAt Φ g pub d o) := fun c r y a b k => by
  simp only [okAt, a, b] at k
  obtain ⟨z, hz, -⟩ := k; simp [Option.mem_def.1 hz]
theorem leads_turn {t pub R x} {z : Place (scheme Φ)} {Q} (h : ∀ u c said,
    Plays (S := scheme Φ) g K s M (opened K s t l (asks Φ s d R x) z.2.1 z.1, z.2.2) (u, c) →
      let o := heard K s t l (asks Φ s d R x) z.2.1 u said
      Q ((d.send R x).hear o (okAt Φ g pub (d.send R x) o)) (after K s t l (asks Φ s d R x) z.2.1 u said c)) :
    Rounds.Leads (S := scheme Φ) g K s M t l (turn Φ pub s d R x) z Q := by
  rw [turn_eq]
  intro u c said pl
  rw [leads_bind, hashing, leads_via]
  intro v hv
  rw [checks_eq v hv]; exact h u c said pl
theorem runs_turn {B : Cheaters (scheme Φ)} {b t pub R x} {z : Place (scheme Φ)} {Q}
    (h : ∀ y ∈ (guarded (S := scheme Φ) g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames)) (B.answer (sent K B.name t l (asks Φ B.name d R x) z.2.1) b)
      (opened K B.name t l (asks Φ B.name d R x) z.2.1 z.1) z.2.2).support,
      let o := heard K B.name t l (asks Φ B.name d R x) z.2.1 y.1.2 y.1.1.1
      Q ((d.send R x).hear o (okAt Φ g pub (d.send R x) o)) y.1.1.2 (after K B.name t l (asks Φ B.name d R x) z.2.1 y.1.2 y.1.1.1 y.2)) :
    Runs (S := scheme Φ) g K M t l B (turn Φ pub B.name d R x) b z Q := by
  rw [turn_eq]
  intro y hy
  rw [runs_bind, hashing, runs_via]
  intro v hv
  rw [checks_eq v hv]; exact h y hy

/-! ## The invariant of a session -/
/-- Each reply that was heard in the name of `c` was its own. -/
def Auth (rs : List (List (Frame (scheme Φ)))) (c : Fin N) : Prop := ∀ f ∈ rs.flatten, f.card = c → f.Kept ∨ f.heard = none
theorem Auth.tail {new rs : List (List (Frame (scheme Φ)))} {c} (h : Auth (new ++ rs) c) : Auth rs c :=
  fun f hf => h f (by rw [List.flatten_append]; exact List.mem_append_right _ hf)
variable (s) in
/-- The request of party `i` is in the mail, and a request to sign echoes the token that the party issued for its run. -/
def Open (d : Desk F G N) (rs : List (List (Frame (scheme Φ)))) (u : Mail (scheme Φ)) (c : Config (scheme Φ)) (i : Fin N)
    (x : Option (Request (types F G N))) : Prop := ∃ k y, d.count i = k + 1 ∧
  u i = some ((Nat.pair s k, .inl (x.elim (.other 0) .sign)), y) ∧
  ((y = none → ∀ t, ¬ c.log.Started i (Nat.pair s k) t) ∧ (y = some none → c.log.Corrupt i)) ∧ ∀ r, x = some r → Auth rs i → ∃ l₀, l₀ <:+ c.log.events ∧
    (∃ run₀ x₀ o₀ n₀, Event.step (S := scheme Φ) i run₀ x₀ o₀ n₀ ∈ l₀ ∧ next run₀ = Nat.pair s k ∧ o₀.2 = r.aux i) ∧
    ∀ t, ¬ (Log.mk c.log.pub l₀).Started i (Nat.pair s k) t
theorem Open.moves (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {rs i x}
    {a b : Mail (scheme Φ) × Config (scheme Φ)} (h : Open s d rs a.1 a.2 i x) (mv : Moves (S := scheme Φ) g K s M a b) :
    Open s d rs b.1 b.2 i x := by
  obtain ⟨k, y, e, u, ⟨f₁, f₂⟩, h⟩ := h
  have rest : ∀ r, x = some r → Auth rs i → ∃ l₀, l₀ <:+ b.2.log.events ∧
      (∃ run₀ x₀ o₀ n₀, Event.step (S := scheme Φ) i run₀ x₀ o₀ n₀ ∈ l₀ ∧ next run₀ = Nat.pair s k ∧ o₀.2 = r.aux i) ∧
      ∀ t, ¬ (Log.mk b.2.log.pub l₀).Started i (Nat.pair s k) t := fun r hr au => by
    obtain ⟨l₀, a₁, a₂, a₃⟩ := h r hr au
    exact ⟨l₀, a₁.trans mv.suffix, a₂, by rw [mv.pub]; exact a₃⟩
  have bad : y = some none → b.2.log.Corrupt i := fun q => mv.suffix.subset (f₂ q)
  cases mv with
  | @foreign u' c j run x' y' c' n _ st =>
    refine ⟨k, y, e, u, ⟨fun q t ⟨o, n', ht⟩ => ?_, bad⟩, rest⟩
    rw [st.events] at ht
    rcases List.mem_cons.1 ht with ht | ht
    · obtain rfl : Nat.pair s k = run := by injection ht
      exact n (by simp [hK])
    · exact f₁ q t ⟨o, n', ht⟩
  | @carry u' c j run x' y' c' _ hu _ st =>
    by_cases q : i = j
    · subst q
      cases hu.symm.trans u
      exact ⟨k, some (some y'), e, by simp, ⟨nofun, nofun⟩, rest⟩
    · refine ⟨k, y, e, by simp only [ne_eq, q, not_false_eq_true, update_of_ne]; exact u, ⟨fun z t ⟨o, n', ht⟩ => ?_, bad⟩, rest⟩
      rw [st.events] at ht
      rcases List.mem_cons.1 ht with ht | ht
      · exact q (by injection ht)
      · exact f₁ z t ⟨o, n', ht⟩
  | @refused u' c j run x' hl hu n =>
    by_cases q : i = j
    · subst q
      cases hu.symm.trans u
      exact ⟨k, some none, e, by simp, ⟨nofun, fun _ => not_not.1 fun z => n ⟨z, free _ _ _ _ hl, fun _ => f₁ rfl⟩⟩, rest⟩
    · exact ⟨k, y, e, by simp only [ne_eq, q, not_false_eq_true, update_of_ne]; exact u, ⟨f₁, bad⟩, rest⟩
  | @replay _ _ _ _ x' _ _ _ r => 
    cases x' with
    | inl _ => cases r
    | inr e => exact e.elim
  | corrupt => exact ⟨k, y, e, u, ⟨fun q t ht => f₁ q t ((started_corrupt _ _ _ _ _ _).1 ht), bad⟩, rest⟩
  | ideal => exact ⟨k, y, e, u, ⟨f₁, bad⟩, rest⟩
theorem Open.plays (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {rs i x}
    {a b : Mail (scheme Φ) × Config (scheme Φ)} (h : Open s d rs a.1 a.2 i x) (pl : Plays (S := scheme Φ) g K s M a b) :
    Open s d rs b.1 b.2 i x := Plays.keeps (I := fun a => Open s d rs a.1 a.2 i x) (fun _ _ h m => h.moves hK free m) pl h
variable (g K s l p) in
/-- What holds between sessions. -/
structure Resting (k : Fin N → ℕ) (rs : List (List (Frame (scheme Φ)))) (u : Mail (scheme Φ)) (c : Config (scheme Φ)) : Prop where
  reg : Regular Φ g p c
  set : Settled K s (rs.flatten ++ l.flatMap (·.frames)) u c
  runs : ∀ f ∈ rs.flatten ++ l.flatMap (·.frames), ∃ j < k f.card, f.input.1 = Nat.pair s j
  refused : ∀ f ∈ rs.flatten, f.step = some none → c.log.Corrupt f.card
variable (g K s l p) in
/-- What holds between rounds. -/
structure Inv (d : Desk F G N) (z : Place (scheme Φ)) : Prop extends Resting g K s l p d.count z.2.1 z.1 z.2.2 where
  token : ∀ c tok, d.token c = some tok → Auth z.2.1 c → ∃ run₀ x₀ o₀ n₀,
    Event.step (S := scheme Φ) c run₀ x₀ o₀ n₀ ∈ z.2.2.log.events ∧ next run₀ = Nat.pair s (d.count c) ∧ o₀.2 = tok
  owes : ∀ c x, d.owes c = some x → (∃ f ∈ z.2.1.flatten, f.card = c) ∧ Open s d z.2.1 z.1 z.2.2 c x
  quiet : ∀ c, d.owes c = none → (∃ f ∈ z.2.1.flatten, f.card = c) → z.1 c = none
  bad : ∀ c ∈ d.bad, ¬ Auth z.2.1 c
  share : ∀ r c v, d.share r c = some v → Φ.Passes r (chal g r) c ((pubOf Φ p).2 c) v
theorem Resting.inv {k u c} (h : Resting g K s l p k [] u c) : Inv g K s l p { count := k } (u, [], c) :=
  ⟨h, nofun, nofun, fun _ _ ⟨_, hf, _⟩ => by simp at hf, nofun, nofun⟩
theorem sent_asks (hK : ∀ run, K.link run = run.unpair.1) {h k rs u c R x} (I : Resting g K s l p k rs u c) (e : d.count = k)
    (sub : R ⊆ P) (cov : ∀ r, x = some r → r.share = h ∧ r.msg = m ∧ r.signers ⊆ h.com.parties) :
    sent K s (.sign h P m) l (asks Φ s d R x) rs = asks Φ s d R x := by
  funext i
  cases q : asks Φ s d R x i with
  | none => simp [sent, q]
  | some y =>
    refine sent_some.2 ⟨q, ?_⟩
    unfold asks at q
    split_ifs at q with hi
    cases q
    refine ⟨by simpa [Task.parties, Task.old, Task.new] using sub hi, by simp [hK], fun y hy => ⟨?_, fun f hf a b => ?_⟩⟩
    · cases hy
      cases x with
      | none => trivial
      | some r => exact cov r rfl
    · obtain ⟨j, hj, q⟩ := I.runs f hf
      rw [q, Nat.pair_eq_pair] at b
      rw [a, ← e] at hj; exact absurd b.2 hj.ne
/-- One round keeps the invariant. Each party that owes a reply has a frame in it, and each reply in it was owed. -/
theorem Inv.round (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {z : Place (scheme Φ)} (I : Inv g K s l p d z) {R x} (sub : R ⊆ P)
    (tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T (d.send R x)) (echo : ∀ r, x = some r → ∀ c ∈ R, d.token c = some (r.aux c))
    {u c said} (pl : Plays (S := scheme Φ) g K s M
      (opened K s (.sign (Φ.holding (pubOf Φ p).1) P m) l (asks Φ s d R x) z.2.1 z.1, z.2.2) (u, c)) :
    let t : Task (types F G N) := .sign (Φ.holding (pubOf Φ p).1) P m
    let o := heard K s t l (asks Φ s d R x) z.2.1 u said; let fs := framesOf K s t l (asks Φ s d R x) z.2.1 u said
    Inv g K s l p ((d.send R x).hear o (okAt Φ g (pubOf Φ p) (d.send R x) o)) (after K s t l (asks Φ s d R x) z.2.1 u said c) ∧
      (∀ i ∈ (d.send R x).owing, ∃ f ∈ fs, f.card = i) ∧ ∀ f ∈ fs, f.card ∈ (d.send R x).owing ∧ (f.heard ≠ none → (o f.card).isSome) := by
  intro t o fs
  have es : sent K s t l (asks Φ s d R x) z.2.1 = asks Φ s d R x := sent_asks hK I.toResting rfl sub fun r hr => by
    have := tid.shape r (by simp [Desk.send, hr]); exact ⟨this.1, this.2.1, subset_univ _⟩
  have set' := I.set.round (said := said) pl
  have reg' : Regular Φ g p c := I.reg.plays pl
  have tidy : Tidy K s _ u c := I.set.opened.plays pl
  -- a party that owes a reply
  have O : ∀ i x', (d.send R x).owes i = some x' → due K s t l (asks Φ s d R x) z.2.1 u i = u i ∧ Open s (d.send R x) z.2.1 u c i x' := by
    intro i x' e
    by_cases hi : i ∈ R
    · have q : sent K s t l (asks Φ s d R x) z.2.1 i = some (Nat.pair s (d.count i), .inl (x.elim (.other 0) .sign)) := by
        rw [es, asks, if_pos hi]
      obtain rfl : x = x' := by simpa [Desk.send, hi] using e
      refine ⟨due_sent q, Open.plays hK free (a := (_, z.2.2)) ⟨d.count i, none, by simp [Desk.send, hi], opened_sent q,
        ⟨fun _ y => I.set.fresh (i := i) (sent_some.1 q).2 y, nofun⟩, fun r hr au => ?_⟩ pl⟩
      exact ⟨_, List.suffix_rfl, I.token i _ (echo r hr i hi) au, fun y => I.set.fresh (i := i) (sent_some.1 q).2 y⟩
    · have q : sent K s t l (asks Φ s d R x) z.2.1 i = none := by rw [es, asks, if_neg hi]
      have e' : d.owes i = some x' := by simpa [Desk.send, hi] using e
      obtain ⟨a, k, y, b₁, b₂, b₃⟩ := I.owes i x' e'
      exact ⟨by simp only [due, a, or_true, if_true],
        Open.plays hK free (a := (_, z.2.2)) ⟨k, y, by simpa [Desk.send, hi] using b₁, (opened_none q).trans b₂, b₃⟩ pl⟩
  -- a party that owes none
  have Q : ∀ i, (d.send R x).owes i = none → due K s t l (asks Φ s d R x) z.2.1 u i = none ∧ ((∃ f ∈ z.2.1.flatten, f.card = i) → u i = none) := by
    intro i e
    have hi : i ∉ R := fun hi => by simp [Desk.send, hi] at e
    have q : sent K s t l (asks Φ s d R x) z.2.1 i = none := by rw [es, asks, if_neg hi]
    have b : (∃ f ∈ z.2.1.flatten, f.card = i) → u i = none := fun a => by
      have n := (opened_none (u := z.1) q).trans (I.quiet i (by simpa [Desk.send, hi] using e) a)
      rcases pl.mail i with r | ⟨_, _, r, -⟩
      · exact r.trans n
      · rw [show (opened K s t l (asks Φ s d R x) z.2.1 z.1, z.2.2).1 i = none from n] at r; cases r
    refine ⟨?_, b⟩
    unfold due; split_ifs with a
    · exact b (a.resolve_left (by simp [q]))
    · rfl
  have owed : ∀ f ∈ fs, ∃ x', (d.send R x).owes f.card = some x' := fun f hf => by
    cases e : (d.send R x).owes f.card with
    | none => have := (mem_framesOf.1 hf).2.1; rw [(Q _ e).1] at this; cases this
    | some x' => exact ⟨x', rfl⟩
  have frame : ∀ i x', (d.send R x).owes i = some x' → ∀ y, u i = some y → o i = said i ∧ (⟨i, y.1, y.2, said i⟩ : Frame _) ∈ fs :=
    fun i x' e y hy => ⟨by simp [o, heard, (O i x' e).1, hy],
      mem_framesOf.2 ⟨by simpa [t, Task.parties, Task.old, Task.new] using (tid.owing i x' e).1, (O i x' e).1.trans hy, rfl⟩⟩
  -- a reply that came and was the party's own is a step in the log
  have came : ∀ i x' y, (d.send R x).owes i = some x' → o i = some y → Auth (fs :: z.2.1) i → ∀ k y', u i =
      some ((Nat.pair s k, .inl (x'.elim (.other 0) .sign)), y') →
      ∃ n, Event.step (S := scheme Φ) i (Nat.pair s k) (.inl (x'.elim (.other 0) .sign)) y n ∈ c.log.events := by
    intro i x' y e ho au k y' hu
    obtain ⟨a, b⟩ := frame i x' e _ hu
    have kept : y'.map (·.map (·.1)) = some (some y) :=
      ((au _ (List.mem_append_left _ b) rfl).resolve_right (by rw [← a, ho]; simp)).trans (congrArg some (a.symm.trans ho))
    rcases y' with _ | _ | v <;> cases kept
    exact ⟨v.2, party_iff.1 (tidy.mail _ _ _ hu)⟩
  have oldToken : ∀ i tok, (d.send R x).token i = some tok → Auth (fs :: z.2.1) i → ∃ run₀ x₀ o₀ n₀,
      Event.step (S := scheme Φ) i run₀ x₀ o₀ n₀ ∈ c.log.events ∧ next run₀ = Nat.pair s ((d.send R x).count i) ∧ o₀.2 = tok := by
    intro i tok e au
    have hi : i ∉ R := fun hi => by simp [Desk.send, hi] at e
    obtain ⟨a, b, c', d', e₁, e₂, e₃⟩ := I.token i tok (by simpa [Desk.send, hi] using e) (Auth.tail (new := [fs]) au)
    exact ⟨a, b, c', d', pl.suffix.subset e₁, by simpa [Desk.send, hi] using e₂, e₃⟩
  refine ⟨⟨⟨reg', set', fun f hf => ?_, fun f hf q => ?_⟩, fun i tok e au => ?_, fun i x' e => ?_, fun i e a => ?_, fun i e au => ?_,
    fun r i v e => ?_⟩, fun i hi => ?_, fun f hf => ?_⟩
  · simp only [after, List.flatten_cons, List.append_assoc] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨x', e⟩ := owed f hf
      obtain ⟨a, k, y, b₁, b₂, -⟩ := O _ _ e
      have := (mem_framesOf.1 hf).2.1
      rw [a, b₂] at this
      exact ⟨k, by rw [hear_count, b₁]; exact Nat.lt_succ_self k, (congrArg (·.1.1) (Option.some.inj this)).symm⟩
    · obtain ⟨j, a, b⟩ := I.runs f hf
      refine ⟨j, a.trans_le ?_, b⟩
      simp only [hear_count, Desk.send]; split_ifs <;> omega
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨x', e⟩ := owed f hf
      obtain ⟨a, k, y, -, b₂, b₃, -⟩ := O _ _ e
      have := (mem_framesOf.1 hf).2.1
      rw [a, b₂] at this
      exact b₃.2 ((congrArg (·.2) (Option.some.inj this)).trans q)
    · exact pl.suffix.subset (I.refused f hf q)
  · rcases hear_cases (d.send R x) o i with q | ⟨x', y, a, b⟩
    · exact oldToken i tok ((hear_quiet q).1 ▸ e) au
    · by_cases k : okAt Φ g (pubOf Φ p) (d.send R x) o i
      · obtain ⟨-, j, y', b₁, b₂, -⟩ := O i x' a
        obtain ⟨n, hn⟩ := came i x' y a b au j y' b₂
        exact ⟨_, _, _, n, hn, by rw [next_pair, hear_count, b₁], Option.some.inj ((hear_good a b k).1.symm.trans e)⟩
      · exact oldToken i tok ((hear_bad a b k).1 ▸ e) au
  · have : (d.send R x).owes i = some x' ∧ o i = none := by
      rcases hear_cases (d.send R x) o i with q | ⟨x'', y, a, b⟩
      · have e' := (hear_quiet q).2.1.symm.trans e; exact ⟨e', q.resolve_left (by simp [e'])⟩
      · by_cases k : okAt Φ g (pubOf Φ p) (d.send R x) o i
        · rw [(hear_good a b k).2.1] at e; cases e
        · rw [(hear_bad a b k).2.1] at e; cases e
    obtain ⟨-, j, y', b₁, b₂, b₃⟩ := O i x' this.1
    refine ⟨⟨_, List.mem_append_left _ (frame i x' this.1 _ b₂).2, rfl⟩, j, y', b₁, ?_, b₃.1,
      fun r hr au => b₃.2 r hr (Auth.tail (new := [fs]) au)⟩
    have n : heard K s t l (asks Φ s d R x) z.2.1 u said i = none := this.2
    simp [after, closed, n, b₂]
  · show closed K s t l (asks Φ s d R x) z.2.1 u said i = none
    unfold closed; split_ifs with hh
    · rfl
    · have n : o i = none := by simpa using hh
      have e' := (hear_quiet (d := d.send R x) (.inr n)).2.1.symm.trans e
      obtain ⟨f, hf, rfl⟩ := a
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨x', q⟩ := owed f hf; rw [q] at e'; cases e'
      · exact (Q _ e').2 ⟨f, hf, rfl⟩
  · have old : i ∈ (d.send R x).bad → False := fun q => I.bad i q (Auth.tail (new := [fs]) au)
    rcases hear_cases (d.send R x) o i with q | ⟨x', y, a, b⟩
    · exact old ((hear_quiet q).2.2.2.1 e)
    · by_cases k : okAt Φ g (pubOf Φ p) (d.send R x) o i
      · exact old ((hear_good a b k).2.2.2.1 e)
      · refine k ?_
        cases x' with
        | none => simp [okAt, a]
        | some r =>
          obtain ⟨-, j, y', -, b₂, -, b₃⟩ := O i _ a
          obtain ⟨n, hn⟩ := came i _ y a b au j y' b₂
          obtain ⟨l₀, c₁, ⟨run₀, x₀, o₀, n₀, c₂, c₃, c₄⟩, c₅⟩ := b₃ r rfl (Auth.tail (new := [fs]) au)
          obtain ⟨m₁, m₂⟩ := (tid.owing i _ a).2.2 r rfl
          have some := reg'.fine.answers c₁ c₂ (c₃ ▸ c₅) (c₃ ▸ hn) (by rw [reg'.pub]; exact (tid.shape r m₁).1) m₂ c₄
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 some
          obtain ⟨r', e₁, -, -, e₂⟩ := reg'.fine.passes hn hv
          cases e₁
          simp only [okAt, a, b]
          exact ⟨v, hv, reg'.pub ▸ e₂⟩
  · rcases hear_cases (d.send R x) o i with q | ⟨x', y, a, b⟩
    · exact I.share r i v ((hear_quiet q).2.2.1 r ▸ e)
    · by_cases k : okAt Φ g (pubOf Φ p) (d.send R x) o i
      · rw [(hear_good a b k).2.2.1] at e
        split_ifs at e with f
        · subst f
          simp only [okAt, a, b] at k
          obtain ⟨v', hv, k⟩ := k
          rwa [Option.some.inj (e.symm.trans hv)]
        · exact I.share r i v e
      · exact I.share r i v ((hear_bad a b k).2.2.1 r ▸ e)
  · obtain ⟨x', e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
    obtain ⟨-, j, y', -, b₂, -⟩ := O i x' e
    exact ⟨_, (frame i x' e _ b₂).2, rfl⟩
  · obtain ⟨x', e⟩ := owed f hf
    obtain ⟨-, j, y', -, b₂, -⟩ := O _ x' e
    refine ⟨by simp [Desk.owing, e], fun hn => ?_⟩
    rw [(frame _ x' e _ b₂).1, ← (mem_framesOf.1 hf).2.2]
    exact Option.isSome_iff_ne_none.2 hn
end Common.Threshold.Rounds.Roast
