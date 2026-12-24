import KeyMoves.Bytes.Proof.CallsKnow

/-! # Bytes and symbols: the adversary's calls for strings -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool}
open Case

theorem says_covered {b : Book F} {s e} (f : X.Fine b) {k j x} (h : b.Has (.cover k j x)) (kn : s.Knows X.G.D x) :
    X.Says C i b s e (Tr.bitsOf X.G x) fun a _ => a = X.bits x := by
  obtain ⟨m | ⟨_, rfl⟩, a⟩ := (f.shape _ h).2.2.2.2
  exacts [(Says.bitsOf f (key_of (a m) f.toFit) kn).mono fun _ _ _ q => q.1.trans (Fine.bits_made m).symm, .pure fun _ _ => rfl]
/-- A call whose term the translator finds by look-ups alone. -/
theorem move_term {o : Ora T} {p : Tr F (Book F)} (hw : ∀ z, toldB X.G C i (.str o) z = lift ((fun r => (r.map fun a => ([], [a]), z)) <$> (str o).run))
    (hm : ∀ v, Tr.move X.G (.str o) v = p >>= fun b => (fun a => (some ([], [a]), v)) <$> Tr.get X.G (b.term X.G o)) (hp : X.Still C i p)
    (ho : ∀ u : Store F, u.term X.G o = (u.book.term X.G o, 0) ∧ u.seals X.G o = [])
    (h : ∀ k u s s' tr v e, X.Before C k u s s' tr v e → ∃ Q : Book F → Desk F → Prop, X.Says C i u.book s' e p Q ∧ ∀ a e₁, e.book ≤ e₁.book →
      X.Pub u.book e₁ s' → Q a e₁ → X.Stays u.book (·.term X.G o) (a.term X.G o) ∧ X.Sound s' tr (a.term X.G o) ∧ X.Open s' (a.term X.G o) ∧
        ¬ Prompt (a.term X.G o)) : X.MoveOk C i (.str o) := by
  refine moveOk_call (told_call hw) hm hp (fun v b => .still (.get _) _) fun k u s s' tr v e st => ?_
  obtain ⟨Q, first, rest⟩ := h k u s s' tr v e st
  refine ⟨Q, first, fun a e₁ le pub q => ?_⟩
  obtain ⟨stays, sound, op, late⟩ := rest a e₁ le pub q
  have form := term_stringy (X := X) a o
  generalize a.term X.G o = σ at *
  refine ⟨(· = σ), some _, (·.Has σ), fun _ e => e ▸ ⟨sound, by rintro _ rfl; exact form⟩,
    (stays_gives (S := (· = σ)) stays (ho u).1 (ho u).2 rfl (by rintro _ _ _ rfl; exact late trivial)).sim', fun u' n has => ?_⟩
  exact (Says.get n.fine (has rfl) op (by rintro _ rfl; exact form)).map fun _ _ _ r => ⟨by rw [r.1]; rfl, by rintro _ rfl - c; exact (late c).elim⟩
def Ora.plain : Ora T → Bool | .hash _ | .key .. | .seed .. | .mark .. | .print .. => true | _ => false
theorem move_plain {o : Ora T} (ho : o.plain = true) : X.MoveOk C i (.str o) := by
  refine move_term (p := Tr.note o.strings) (by cases o <;> cases ho <;> exact fun _ => rfl) (by cases o <;> cases ho <;> exact fun _ => rfl) (.note ..)
    (by cases o <;> cases ho <;> exact fun _ => ⟨rfl, rfl⟩) fun k u s s' tr v e h => ⟨_, .note h.base.fine, fun b e₁ _ pub q => ?_⟩
  obtain ⟨rfl, q⟩ := q
  cases o <;> cases ho
  · exact ⟨fun c l f => congrArg Term.hash (q.kept.word c l f), pub.salts _, trivial, id⟩
  case key | seed =>
    refine ⟨fun c l f => ?_, ?_⟩
    · have := Book.Same.cons.1 (q.kept.same l f)
      simp only [Book.term, this.1.key, this.2.nonce]
    · simp only [Book.term]; (repeat' split) <;> exact ⟨trivial, trivial, id⟩
  all_goals
    refine ⟨fun c l f => ?_, trivial, trivial, id⟩
    have := Book.Same.cons.1 (q.kept.same l f)
    simp only [Book.term, this.1.key, this.2.name]
theorem move_prf (s d) : X.MoveOk C i (.str (.prf s d)) :=
  move_term (p := Tr.label X.G s d) (fun _ => rfl) (fun _ => rfl) .label (fun _ => ⟨rfl, rfl⟩) fun k u _ s' tr v e h => ⟨_, .label C i h.base.fine, by
    rintro _ e₁ le pub ⟨rfl, q, g⟩
    exact ⟨fun c l f => by simp only [Book.term, ((q.kept.mono (l' := [d]) (by simp)).name c l f :), (under_stays h le pub q g c l f :)], trivial,
      by simp [Book.term, Open, State.Knows, knows, show knows _ _ _ = true from under_known h pub _], id⟩⟩
theorem move_mac (s d) : X.MoveOk C i (.str (.mac s d)) :=
  move_term (p := Tr.label X.G s d) (fun _ => rfl) (fun _ => rfl) .label (fun _ => ⟨rfl, rfl⟩) fun k u _ s' tr v e h => ⟨_, .label C i h.base.fine, by
    rintro _ e₁ le pub ⟨rfl, q, g⟩
    exact ⟨fun c l f => by simp only [Book.term, ((q.kept.mono (l' := [d]) (by simp)).name c l f :), (under_stays h le pub q g c l f :)], trivial,
      .inl (under_known h pub _), id⟩⟩
theorem move_cell (s c) : X.MoveOk C i (.str (.cell s c)) := by
  refine moveOk_call (c := sealOf (.own s) c) (ans := fun r => r.map fun x => ([], [x.string])) (p := Tr.note [s])
    (q := fun v b => Tr.act (.openSeal (b.key X.G s)) >>= fun r => (fun a => (some ([], [a]), { v with state := r.2 })) <$>
      Tr.get X.G (Book.term X.G { b with sealed := (r.1.elim [] (·.1)).map fun y => (b.key X.G s, y.1) } (.cell s c)))
    (told_call fun _ => rfl) (fun _ => rfl) (.note ..) (fun v b y _ => ?_) fun k u s₀ s' tr v e h => ⟨_, .note h.base.fine, fun b e₁ le pub q => ?_⟩
  · rw [reply_bind, reply_reading rfl]
    exact Views.still (v := { v with state := y.2.1.1.veil }) (.get _) _ y rfl
  obtain ⟨rfl, q⟩ := q
  have known := pub.key (x := s)
  generalize ek : e₁.book.key X.G s = κ at known
  have key : X.Key u.book (.own s) κ := ek ▸ q.kept.key
  refine ⟨(· = .cell κ c), some _, (·.Has (if (κ, c) ∈ u.book.sealed then .seal κ else .cell κ c)),
    fun _ e => e ▸ ⟨.inr fun _ _ _ _ c lt => h.base.trace.salt_ended X.G.H_inj (by simpa using lt) (c ▸ known), nofun⟩,
    (seal_test (S := (· = .cell κ c)) key (by rw [h.mode]) (.inr rfl)).sim', fun u' n has => ?_⟩
  refine (Says.reading (vals := (s'.bound.filter (·.1 = κ)).map (ofCell ·.2)) rfl fun s₁ o => ?_).bind fun r e₂ _ a => ?_
  · simp [KeyMoves.step]
    exact ⟨o.knows known, by rw [o.1]⟩
  have : Book.term X.G { e₁.book with sealed := (r.1.elim [] (·.1)).map fun y => (κ, y.1) } (.cell s c) =
      if (κ, c) ∈ u.book.sealed then .seal κ else .cell κ c := by
    show (if (e₁.book.key X.G s, c) ∈ _ then Term.seal (e₁.book.key X.G s) else .cell (e₁.book.key X.G s) c) = _
    simp [ek, a, h.base.sealed, ofCell]
  rw [this]
  exact (Says.get n.fine (has rfl) (by split <;> trivial) (by split <;> nofun)).map fun _ _ _ r => ⟨by rw [r.1]; rfl, by rintro _ rfl - ⟨⟩⟩
theorem move_pad (s j) : X.MoveOk C i (.str (.pad s j)) := by
  refine moveOk_call (c := str (.pad s j)) (ans := fun r => r.map fun a => ([], [a])) (p := Tr.note [s])
    (q := fun v b => match b.term X.G (.pad s j) with
      | .cover k i x => Tr.act (.unwrap ((v.state.logs.wraps.find? fun w => w.stream = k ∧ w.keys[i]? = some x).getD ⟨k, []⟩)) >>= fun r =>
        (fun a => (some ([], [a]), { v with state := r.2 })) <$> (do pure ((← Tr.get X.G (.cover k i x)) ^^^ (← Tr.bitsOf X.G x)))
      | σ => (fun a => (some ([], [a]), v)) <$> Tr.get X.G σ)
    (told_call fun _ => rfl) (fun v => ?_) (.note ..) (fun v b => ?_) fun k u s₀ s' tr v e h => ⟨_, .note h.base.fine, fun b e₁ le pub q => ?_⟩
  · simp only [Tr.move, Tr.string, map_bind]
    refine congrArg _ (funext fun b => ?_)
    generalize b.term X.G (.pad s j) = σ
    cases σ <;> simp only [map_bind, map_pure, Functor.map_map]
  · split
    · rename_i x _
      intro y _
      have : X.Still C i (Tr.bitsOf X.G x) := by unfold Tr.bitsOf; split; exacts [.pure _, .get _]
      rw [reply_bind]
      refine Views.still (v := { v with state := _ }) ((Still.get _).bind fun _ => this.bind fun _ => .pure _) _ _ ?_
      rw [reply_act _ y.1 y.2]; split <;> rfl
    · exact .still (.get _) _
  obtain ⟨rfl, q⟩ := q
  have known := pub.key (x := s)
  simp only [Book.term]
  generalize ek : e₁.book.key X.G s = κ at known
  have key : X.Key u.book (.own s) κ := ek ▸ q.kept.key
  by_cases c : ∃ x, e₁.book.Has (.cover κ j x)
  · rw [dif_pos c]
    have has := pub.has c.choose_spec
    generalize c.choose = x at has
    refine ⟨fun _ => False, some _, fun _ => True, nofun, (pad_covered key has).sim', fun u' n _ => ?_⟩
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ w ∈ v.state.logs.wraps, decide (w.stream = κ ∧ w.keys[j]? = some x) = true by
      rw [h.view]; simpa [Case.Sound] using h.base.sound _ has))
    have sent := List.mem_of_find?_eq_some found
    obtain ⟨rfl, at_j⟩ : w.stream = κ ∧ w.keys[j]? = some x := by simpa using List.find?_some found
    rw [h.view] at sent
    simp only [found, Option.getD_some]
    refine Says.unwrap sent known fun r e₂ _ => .map (Q := fun a _ => a = X.str (.cover w.stream j x) ^^^ X.bits x) ?_ fun _ _ _ a => ⟨by rw [a]; rfl, nofun⟩
    exact (Says.get n.fine (has.up n.le) trivial nofun).bind fun _ _ _ a => (says_covered n.fine (has.up n.le) (knows_shown
      (List.mem_append_right _ (List.mem_of_getElem? at_j)))).bind fun _ _ _ a' => .pure fun _ _ => by rw [a.1, a']
  · rw [dif_neg c]
    refine ⟨(· = .pad κ j), some _, (·.Has (.pad κ j)), fun _ e => e ▸ ⟨.inl known, nofun⟩, (pad_new (S := (· = .pad κ j)) key (by rw [h.mode])
      (fun x m => c ⟨x, (h.prompt _ m trivial).up le⟩) rfl).sim', fun u' n has => ?_⟩
    exact (Says.get n.fine (has rfl) trivial nofun).map fun _ _ _ r => ⟨by rw [r.1]; rfl, by rintro _ rfl - -; exact r.2⟩

end KeyMoves.Bytes
