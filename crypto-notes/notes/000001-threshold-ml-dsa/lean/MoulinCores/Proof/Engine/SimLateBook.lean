import MoulinCores.Proof.Engine.Relation

/-! # The steps after the message, as calls of the hash followed by a function -/
noncomputable section
namespace MoulinCores.Run.AfterMessage
variable [Draws]
open Common Common.KeyOnly Finset Function Classical Wire Frame Over
variable {p : Profile} (C : Finset p.Party) (N : Counts)

/-- The calls of the hash in a step. -/
def hashes : MoulinCores.Call p → Book p → P Chal
  | .act n (.hear i j w), B => match B.key, B.requests[n]?, B.phase j (n, i) with
    | some k, some _, some (.topped, v) => do pure (← challengeOf call (← digest call k.pk v.msg) w).2
    | _, _, _ => pure 0
  | _, _ => pure 0
/-- An act after the message, with the challenge `c` and the fixed answers of the ideal steps. -/
def acted (B : Book p) (n : ℕ) (r : MoulinCores.Request p) (c : Chal) : (x : Act p) → Option x.Shows × Book p
  | .top i j msg => if (B.phase j (n, i)).map (·.1) = some .ready then
      let tops := update (B.tops (n, i)) j (some msg)
      let B' := { B.setPhase j (n, i) (some (.topped, { msg })) with tops := update B.tops (n, i) tops }
      (some 0, if ∀ l ∈ p.signers r.crew \ C, tops l = some msg then { B' with signed := msg :: B'.signed } else B')
    else (none, B)
  | .hear i j w => match B.phase j (n, i) with
    | some (.topped, v) =>
      (some (), if Admitted c then B.setPhase j (n, i) (some (.before 0, { v with top := w, chal := c })) else B.close j (n, i))
    | _ => (none, B)
  | .open i j kit => match B.phase j (n, i) with
    | some (.before s, v) =>
      if (∀ b, p.stage b = s → B.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → B.Free j r.crew (.kit kit)) then
        let v := if s = p.last then { v with kit } else v
        let opens := update (B.opens (n, i) s) j (some v)
        (some (0, if s = p.last ∧ ∀ l ∈ p.signers r.crew \ C, opens l = some v then some (0, False, none) else none),
          { (B.mark j (fun y => (∃ b, p.stage b = s ∧ y = .block (r.blockAt n i b)) ∨ s = p.last ∧ y = .kit kit) .spent).setPhase j (n, i)
            (some (.after s, v)) with opens := update B.opens (n, i) (update (B.opens (n, i)) s opens) })
      else (none, B)
    | _ => (none, B)
  | .tell i j ψ D => match B.phase j (n, i) with
    | some (.after s, v) =>
      let v := { v with low := fun l => if p.stage (p.slot l) = s then ψ l else v.low l }
      (some (), if ∀ l, p.stage (p.slot l) = s → p.Inside l (ψ l) then
          B.setPhase j (n, i) (some (if s = p.last then (.releasing, { v with mask := D }) else (.before (s + 1), v)))
        else B.close j (n, i))
    | _ => (none, B)
  | .release i j => match B.phase j (n, i) with
    | some (.releasing, v) => if B.held j (.nonce (r.nonce i)) = some (.bound (n, i)) then
        let releases := update (B.releases (n, i)) j (some v)
        (some (if ∀ l ∈ p.signers r.crew \ C, releases l = some v then some False else none),
          { (B.mark j (· = .nonce (r.nonce i)) .spent).close j (n, i) with releases := update B.releases (n, i) releases })
      else (none, B)
    | _ => (none, B)
  | .close i j => (some (), B.close j (n, i))
  | _ => (none, B)
/-- A step after the message. -/
def effect (B : Book p) (c : Chal) : (x : MoulinCores.Call p) → x.Reply × Book p
  | .act n x => match B.key, B.requests[n]? with
    | some _, some r => acted C B n r c x
    | _, _ => (none, B)
  | .drop j y => ((), match B.held j y with
    | some (.bound a) => (B.close j a).mark j (· = y) .dropped
    | some _ => B.mark j (· = y) .dropped
    | none => B)
  | .restart j => ((), { B with
      held := update B.held j fun _ => none, phase := update B.phase j fun _ => none
      status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n })
  | x => (Call.refuse x, B)

variable {Q σ : Type} {R : Q → Type}
/-- Any host that passes the hash on and refuses the ideal steps after the message. -/
theorem serve_step (g : Bytes → Prog Q R Out) (h : (z : Bytes ⊕ Ask p) → σ → Prog Q R (Two (fun _ => Out) Ask.Reply z × σ)) (s : σ)
    (h₁ : ∀ z, h (.inl z) s = (·, s) <$> g z) (h₂ : ∀ z, Ask.Ahead z = false → h (.inr z) s = pure (z.refuse, s))
    {x : MoulinCores.Call p} (hx : Late x) (B : Book p) :
    (Book.step C N x B).serve h s = (fun c => (effect C B c x, s)) <$> (hashes x B).via g := by
  have v (z : Ask p) (hz : Ask.Ahead z = false) : (vault z).serve h s = pure (z.refuse, s) := (serve_call ..).trans (h₂ z hz)
  have w (z : Bytes) : (hash (p := p) z).serve h s = (·, s) <$> g z := (serve_call ..).trans (h₁ z)
  cases x with
  | key | propose => exact hx.elim
  | drop | restart => rfl
  | act n x =>
    rcases hk : B.key with _ | k
    · cases x <;> first | exact hx.elim | simp [Book.step, effect, hashes, hk]
    rcases hr : B.requests[n]? with _ | r
    · cases x <;> first | exact hx.elim | simp [Book.step, effect, hashes, hk, hr]
    cases x with
    | top i j msg =>
      simp only [Book.step, effect, hashes, hk, hr, Book.act, acted, via_pure, map_pure]
      split_ifs <;> simp only [serve_map, serve_pure] <;> first | rfl | (erw [v _ rfl]; rfl)
    | hear i j w' =>
      simp only [Book.step, effect, hashes, hk, hr, Book.act, acted]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, u⟩ <;> simp [digest, challengeOf, w]
    | «open» i j kit =>
      simp only [Book.step, effect, hashes, hk, hr, Book.act, acted, via_pure, map_pure]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try rfl
      dsimp only
      by_cases h₃ : (∀ b, p.stage b = t → B.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (t = p.last → B.Free j r.crew (.kit kit))
      · rw [if_pos h₃, if_pos h₃, serve_map, serve_seq]
        erw [v _ rfl]
        rw [pure_bind]
        dsimp only
        split_ifs <;> first | rfl | (rw [serve_seq]; erw [v _ rfl]; rw [pure_bind, serve_seq]; erw [v _ rfl]; rfl)
      · rw [if_neg h₃, if_neg h₃]; rfl
    | tell i j ψ D =>
      simp only [Book.step, effect, hashes, hk, hr, Book.act, acted, via_pure, map_pure]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> rfl
    | release i j =>
      simp only [Book.step, effect, hashes, hk, hr, Book.act, acted, via_pure, map_pure]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try rfl
      dsimp only
      by_cases h₃ : B.held j (.nonce (r.nonce i)) = some (.bound (n, i))
      · rw [if_pos h₃, if_pos h₃, serve_map]
        split_ifs
        · rw [serve_seq]; erw [v _ rfl]; simp [Ask.refuse]
        · rfl
      · rw [if_neg h₃, if_neg h₃]; rfl
    | close i j => simp only [Book.step, effect, hashes, hk, hr, Book.act, acted, via_pure, map_pure, serve_pure]
    | _ => exact hx.elim
theorem via_step (g : Bytes → Prog Q R Out) (h : (z : Bytes ⊕ Ask p) → Prog Q R (Two (fun _ => Out) Ask.Reply z))
    (h₁ : ∀ z, h (.inl z) = g z) (h₂ : ∀ z, h (.inr z) = pure z.refuse) {x : MoulinCores.Call p} (hx : Late x) (B : Book p) :
    (Book.step C N x B).via h = (effect C B · x) <$> (hashes x B).via g := by
  have := congrArg (Prod.fst <$> ·) (serve_step C N g (fun z (s : Unit) => (·, s) <$> h z) () (fun z => by rw [h₁])
    (fun z _ => by rw [h₂]; rfl) hx B)
  simpa [serve_still] using this

theorem hashes_graft (x : MoulinCores.Call p) (B B' : Book p) : hashes x (graft B B') = hashes x B := by
  cases x with
  | act n x => cases x <;> rfl
  | _ => rfl
theorem effect_graft (x : MoulinCores.Call p) (B B' : Book p) (c : Chal) :
    effect C (graft B B') c x = ((effect C B c x).1, graft (effect C B c x).2 B') := by
  cases x with
  | act n x =>
    show (match B.key, B.requests[n]? with | some _, some r => acted C (graft B B') n r c x | _, _ => (none, graft B B')) = _
    simp only [effect]
    rcases B.key with _ | k
    · rfl
    rcases B.requests[n]? with _ | r
    · rfl
    dsimp only
    cases x with
    | top i j msg =>
      simp only [acted, show (graft B B').phase = B.phase from rfl, show (graft B B').tops = B.tops from rfl]
      split_ifs <;> rfl
    | hear i j w =>
      simp only [acted, show (graft B B').phase = B.phase from rfl]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try rfl
      dsimp only; split_ifs <;> rfl
    | «open» i j kit =>
      simp only [acted, show (graft B B').phase = B.phase from rfl, show (graft B B').held = B.held from rfl,
        show (graft B B').opens = B.opens from rfl, show (graft B B').Free = B.Free from rfl]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try rfl
      dsimp only; split_ifs <;> rfl
    | tell i j ψ D =>
      simp only [acted, show (graft B B').phase = B.phase from rfl]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | t | _, u⟩
      rotate_left 4
      · dsimp only; split_ifs <;> rfl
      all_goals rfl
    | release i j =>
      simp only [acted, show (graft B B').phase = B.phase from rfl, show (graft B B').held = B.held from rfl,
        show (graft B B').releases = B.releases from rfl]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try rfl
      dsimp only; split_ifs <;> rfl
    | _ => rfl
  | drop j y =>
    simp only [effect, show (graft B B').held = B.held from rfl]
    rcases B.held j y with _ | _ | _ | _ | _ | _ <;> rfl
  | _ => rfl

/-- What a step after the message leaves as it is. -/
structure Keeps (B B' : Book p) : Prop where
  (key : B'.key = B.key) (keyed : B'.keyed = B.keyed) (requests : B'.requests = B.requests) (spoiled : B'.spoiled = B.spoiled)
  (agreed : B'.agreed = B.agreed) (rounded : B'.rounded = B.rounded) (tries : B'.tries = B.tries)
  idle : ∀ j n, B'.status j n = .idle ↔ B.status j n = .idle
  passed : ∀ j n, B'.status j n = .passed ↔ B.status j n = .passed
  held : ∀ j y, B'.held j y ≠ none → B.held j y ≠ none
  phase : ∀ j a s v, B'.phase j a = some (s, v) → ∃ s₀ v₀, B.phase j a = some (s₀, v₀) ∧ (s = .after p.last ∨ s = .releasing →
    ((s₀ = .after p.last ∨ s₀ = .releasing) ∧ v.kit = v₀.kit) ∨ B.held j (.kit v.kit) ≠ none)
theorem Keeps.refl (B : Book p) : Keeps B B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ h => h, fun _ _ s v h => ⟨s, v, h, fun e => .inl ⟨e, rfl⟩⟩⟩
theorem held_mark (B : Book p) (j : p.Party) (P : Item p → Prop) (h : Hold) (hP : ∀ y, P y → B.held j y ≠ none) (l y)
    (e : (B.mark j P h).held l y ≠ none) : B.held l y ≠ none := by
  by_cases z : l = j
  · subst z; by_cases w : P y
    · exact hP y w
    · simpa [Book.mark, w] using e
  · simpa [Book.mark, z] using e
theorem phase_set (B : Book p) (j : p.Party) (a : Name) (t) (l a') :
    (B.setPhase j a t).phase l a' = if l = j ∧ a' = a then t else B.phase l a' := by
  by_cases e : l = j <;> simp [Book.setPhase, e, update_apply]
/-- A step that marks held items and sets one phase. -/
theorem Keeps.set {B B' : Book p} {j : p.Party} {a : Name} {t : Option (Phase × View)} {P : Item p → Prop} {h : Hold}
    (e₁ : B'.key = B.key) (e₂ : B'.keyed = B.keyed) (e₃ : B'.requests = B.requests) (e₄ : B'.spoiled = B.spoiled) (e₅ : B'.agreed = B.agreed)
    (e₆ : B'.rounded = B.rounded) (e₇ : B'.tries = B.tries) (e₈ : B'.status = B.status) (hh : B'.held = (B.mark j P h).held)
    (hP : ∀ y, P y → B.held j y ≠ none) (hp : B'.phase = (B.setPhase j a t).phase)
    (ht : ∀ s v, t = some (s, v) → ∃ s₀ v₀, B.phase j a = some (s₀, v₀) ∧ (s = .after p.last ∨ s = .releasing →
      ((s₀ = .after p.last ∨ s₀ = .releasing) ∧ v.kit = v₀.kit) ∨ B.held j (.kit v.kit) ≠ none)) : Keeps B B' := by
  refine ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, fun _ _ => by rw [e₈], fun _ _ => by rw [e₈], fun l y e => held_mark B j P h hP l y (hh ▸ e),
    fun l a' s v e => ?_⟩
  rw [hp, phase_set] at e
  split_ifs at e with z
  · obtain ⟨rfl, rfl⟩ := z; exact ht s v e
  · exact ⟨s, v, e, fun e => .inl ⟨e, rfl⟩⟩
theorem mark_none (B : Book p) (j : p.Party) : B.held = (B.mark j (fun _ => False) .free).held := by simp [Book.mark]
theorem Keeps.close (B : Book p) (j : p.Party) (a : Name) : Keeps B (B.close j a) :=
  Keeps.set (j := j) (a := a) (t := none) rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ e => by simp [e]) rfl (by simp)
theorem Keeps.mark (B : Book p) (j : p.Party) (P : Item p → Prop) (h : Hold) (hP : ∀ y, P y → B.held j y ≠ none) : Keeps B (B.mark j P h) :=
  { Keeps.refl B with held := held_mark B j P h hP }
/-- A step that closes or marks, after another. -/
theorem Keeps.after {B B' B'' : Book p} (a : Keeps B B') (b : Keeps B' B'') (hp : B'.phase = B.phase ∨ B''.phase = B'.phase) : Keeps B B'' := by
  refine ⟨b.key.trans a.key, b.keyed.trans a.keyed, b.requests.trans a.requests, b.spoiled.trans a.spoiled, b.agreed.trans a.agreed,
    b.rounded.trans a.rounded, b.tries.trans a.tries, fun j n => (b.idle j n).trans (a.idle j n), fun j n => (b.passed j n).trans (a.passed j n),
    fun j y e => a.held j y (b.held j y e), fun j x s v e => ?_⟩
  rcases hp with hp | hp
  · obtain ⟨s₀, v₀, e₀, k⟩ := b.phase j x s v e
    exact ⟨s₀, v₀, hp ▸ e₀, fun z => (k z).imp_right (a.held j _)⟩
  · exact a.phase j x s v (hp ▸ e)

theorem keeps_acted (B : Book p) (n : ℕ) (r : MoulinCores.Request p) (c : Chal) (x : Act p) : Keeps B (acted C B n r c x).2 := by
  cases x with
  | top i j msg =>
    simp only [acted]
    split_ifs with h h'
    all_goals first | exact Keeps.refl B | skip
    all_goals
      obtain ⟨⟨s₀, v₀⟩, e, -⟩ := Option.map_eq_some_iff.1 h
      exact Keeps.set (j := j) (a := (n, i)) (t := some (.topped, { msg })) rfl rfl rfl rfl rfl rfl rfl rfl (mark_none B j) (by simp) rfl
        fun s v z => ⟨s₀, v₀, e, by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj z); simp⟩
  | hear i j w =>
    simp only [acted]
    rcases e : B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, u⟩ <;> try exact Keeps.refl B
    dsimp only; split_ifs
    · exact Keeps.set (j := j) (a := (n, i)) rfl rfl rfl rfl rfl rfl rfl rfl (mark_none B j) (by simp) rfl
        fun s v z => ⟨_, _, e, by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj z); simp⟩
    · exact Keeps.close ..
  | «open» i j kit =>
    simp only [acted]
    rcases e : B.phase j (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> try exact Keeps.refl B
    dsimp only
    by_cases h : (∀ b, p.stage b = t → B.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (t = p.last → B.Free j r.crew (.kit kit))
    · rw [if_pos h]
      refine Keeps.set (j := j) (a := (n, i)) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl fun s v z => ⟨_, _, e, fun y => .inr ?_⟩
      · rintro y (⟨b, hb, rfl⟩ | ⟨ht, rfl⟩)
        · simp [h.1 b hb]
        · simp [(h.2 ht).1]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj z)
        obtain rfl : t = p.last := by simpa using y
        simp [(h.2 rfl).1]
    · rw [if_neg h]; exact Keeps.refl B
  | tell i j ψ D =>
    simp only [acted]
    rcases e : B.phase j (n, i) with _ | ⟨_ | _ | _ | t | _, u⟩
    rotate_left 4
    · dsimp only
      by_cases h : ∀ l, p.stage (p.slot l) = t → p.Inside l (ψ l)
      · rw [if_pos h]
        refine Keeps.set (j := j) (a := (n, i)) rfl rfl rfl rfl rfl rfl rfl rfl (mark_none B j) (by simp) rfl
          fun s v z => ⟨_, _, e, fun y => .inl ?_⟩
        by_cases ht : t = p.last
        · rw [if_pos ht] at z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj z); exact ⟨.inl (by rw [ht]), rfl⟩
        · rw [if_neg ht] at z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj z); simp at y
      · rw [if_neg h]; exact Keeps.close ..
    all_goals exact Keeps.refl B
  | release i j =>
    simp only [acted]
    rcases e : B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, u⟩ <;> try exact Keeps.refl B
    dsimp only
    by_cases h : B.held j (.nonce (r.nonce i)) = some (.bound (n, i))
    · rw [if_pos h]
      have k := (Keeps.mark B j (· = .nonce (r.nonce i)) .spent (by rintro _ rfl; simp [h])).after (Keeps.close _ j (n, i)) (.inl rfl)
      exact { k with }
    · rw [if_neg h]; exact Keeps.refl B
  | close i j => exact Keeps.close ..
  | _ => exact Keeps.refl B
theorem keeps_effect (B : Book p) (c : Chal) (x : MoulinCores.Call p) : Keeps B (effect C B c x).2 := by
  cases x with
  | act n x =>
    simp only [effect]
    rcases B.key with _ | k
    · exact Keeps.refl B
    rcases B.requests[n]? with _ | r
    · exact Keeps.refl B
    exact keeps_acted ..
  | drop j y =>
    simp only [effect]
    rcases e : B.held j y with _ | _ | _ | a | _ | _
    · exact Keeps.refl B
    rotate_left 2
    · refine (Keeps.close B j a).after (Keeps.mark _ j _ _ ?_) (.inr rfl)
      rintro _ rfl
      simp [Book.close, Book.setPhase, Book.mark, e]
    all_goals exact Keeps.mark B j _ _ (by rintro _ rfl; simp [e])
  | restart j =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun l n => ?_, fun l n => ?_, fun l y e => ?_, fun l a s v e => ?_⟩
    all_goals by_cases z : l = j
    · subst z; simp only [effect, update_self]; split_ifs with h <;> simp [h]
    · simp [effect, z]
    · subst z; simp only [effect, update_self]; split_ifs with h <;> simp [h]
    · simp [effect, z]
    · subst z; simp [effect] at e
    · simpa [effect, z] using e
    · subst z; simp [effect] at e
    · exact ⟨s, v, by simpa [effect, z] using e, fun e => .inl ⟨e, rfl⟩⟩
  | _ => exact Keeps.refl B

variable {R' : Rings p}
/-- The desk after a step after the message, and what a message reads. -/
theorem note_late (W : Desk R') (named marks) (B : Book p) (c : Chal) {x : MoulinCores.Call p} (hx : Late x) (B' : Book p) :
    let o := W.note named marks B' x (effect C B c x).1
    o.1.book = B' ∧ o.1.named = W.named ∧ o.1.lead = W.lead := by
  cases x with
  | act n x => cases x <;> first | exact hx.elim | (rcases (effect C B c _).1 with _ | _ <;> exact ⟨rfl, rfl, rfl⟩)
  | _ => exact ⟨rfl, rfl, rfl⟩
/-- Two desks with the same marks and tests note the same. -/
theorem note_pair (W W' : Desk R') (named named' marks) {B B' : Book p} (x : MoulinCores.Call p) (r : x.Reply) (hm : W'.marks = W.marks)
    (ht : W'.tested = W.tested) : (W'.note named' marks (graft B B') x r).2 = (W.note named marks B x r).2 ∧
    (W'.note named' marks (graft B B') x r).1.marks = (W.note named marks B x r).1.marks ∧
    (W'.note named' marks (graft B B') x r).1.tested = (W.note named marks B x r).1.tested := by
  cases x with
  | act n x => cases x <;> rcases r with _ | _ <;> first | exact ⟨rfl, hm, ht⟩ | exact ⟨rfl, by simp only [Desk.note, hm]; rfl, by simp only [Desk.note, ht]⟩
  | _ => exact ⟨rfl, hm, ht⟩
/-- The signer of a message stood in the attempt, and a label that reads a kit names one that it held. -/
theorem sends_late (W : Desk R') (named marks) (B : Book p) (c : Chal) (x : MoulinCores.Call p) {j l}
    (e : (W.note named marks (effect C B c x).2 x (effect C B c x).1).2 = some (j, l)) :
    ∃ s v, B.phase j l.attempt = some (s, v) ∧ match l with
      | .top .. => True
      | .stage _ t u => t = p.last → B.held j (.kit u.kit) ≠ none
      | .release _ u => s = .releasing ∧ v = u := by
  cases x with
  | act n x =>
    simp only [effect] at e
    rcases hk : B.key with _ | k
    · rw [hk] at e; cases x <;> simp [Desk.note] at e
    rcases hr : B.requests[n]? with _ | r
    · rw [hk, hr] at e; cases x <;> simp [Desk.note] at e
    rw [hk, hr] at e
    dsimp only at e
    cases x with
    | top i j' msg =>
      simp only [acted] at e
      by_cases h : (B.phase j' (n, i)).map (·.1) = some .ready
      · rw [if_pos h] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨⟨s₀, v₀⟩, e, -⟩ := Option.map_eq_some_iff.1 h
        exact ⟨s₀, v₀, e, trivial⟩
      · rw [if_neg h] at e; simp [Desk.note] at e
    | «open» i j' kit =>
      simp only [acted] at e
      rcases hp : B.phase j' (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> rw [hp] at e <;> try (simp [Desk.note] at e; done)
      dsimp only at e
      by_cases h : (∀ b, p.stage b = t → B.held j' (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (t = p.last → B.Free j' r.crew (.kit kit))
      · rw [if_pos h] at e
        simp only [Desk.note, Book.setPhase, update_self] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨_, _, hp, fun ht => by simp [ht, (h.2 ht).1]⟩
      · rw [if_neg h] at e; simp [Desk.note] at e
    | release i j' =>
      simp only [acted] at e
      rcases hp : B.phase j' (n, i) with _ | ⟨_ | _ | t | _ | _, u⟩ <;> rw [hp] at e <;> try (simp [Desk.note] at e; done)
      dsimp only at e
      by_cases h : B.held j' (.nonce (r.nonce i)) = some (.bound (n, i))
      · rw [if_pos h] at e
        simp only [Desk.note, update_self, Option.getD_some] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨_, _, hp, rfl, rfl⟩
      · rw [if_neg h] at e; simp [Desk.note] at e
    | pass | round => simp [acted, Desk.note] at e
    | _ => revert e; rcases (acted C B n r c _).1 with _ | _ <;> simp [Desk.note]
  | _ => simp [Desk.note] at e

end MoulinCores.Run.AfterMessage
