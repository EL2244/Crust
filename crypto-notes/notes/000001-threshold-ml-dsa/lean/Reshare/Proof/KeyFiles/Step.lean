import Reshare.Proof.KeyFiles.Inv

/-! Each move keeps the invariant, unless a committee has passed its bound. -/

namespace Reshare.KeyFiles

variable {K P N X : Type} [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
theorem Lst.idle {s : Setup K P N X} {held : X → Option K} {k : K} {c : Place N X}
    (h : c.serves = false) : Lst s held k c :=
  ⟨fun _ e => by simp [h] at e, fun _ e => by simp [due, h] at e⟩

omit [DecidableEq P] [DecidableEq N] [DecidableEq X] in
/-- A record that is due and stores a sharing lies at a host that has passed it. -/
theorem Inv.passed {s : Setup K P N X} {st : State K P N X} (h : Inv s st) {k : K} {p : P} {r : N}
    (o : s.outside k = false) (hd : due (st.held p) k (st.place k p) = true)
    (hn : (st.place k p).name = some r) : Passed s st r p := by
  obtain ⟨sv, x, g, a, b, c⟩ := due_iff.mp hd
  rcases (serves_iff.mp sv).1 with w | w
  · rw [((h.loc k o p).opn w).1] at hn; cases hn
  · obtain ⟨r2, n, ky, _⟩ := (h.loc k o p).sto w
    rw [hn] at n; cases n
    rw [a] at ky; cases ky
    obtain ⟨r', t, e, f⟩ := h.held p _ g b
    exact ⟨r', t, f, by rw [((h.loc k o p).nam r hn).1, e]; exact c⟩

omit [DecidableEq N] [DecidableEq X] in
/-- A closed record may lose any part of its material. -/
theorem Inv.strip {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (k : K) (p : P)
    (w : (st.place k p).word = .closed) (a b m : Bool) :
    Inv s (st.put k p { st.place k p with secrets := a, share := b, memory := m }) := by
  refine h.put k p _ fun o => ?_
  have l := h.loc k o p
  refine ⟨⟨?_, ?_, ?_, l.nam, ?_, l.brk, l.mrk, l.see, l.gar⟩, Mono.refl _,
    Lst.idle (by simp [Place.serves, w])⟩ <;> simp [w]

omit [DecidableEq N] [DecidableEq X] in
/-- A record is closed. -/
theorem Inv.shut {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (k : K) (p : P)
    (l g f : Bool) (hf : (st.place k p).faulty = true → f = true)
    (hg : g = true → (st.place k p).garbled = true)
    (hn : s.outside k = false → ∀ r, (st.place k p).name = some r → f = true ∨ Passed s st r p) :
    Inv s (st.put k p { st.place k p with word := .closed, listed := l, garbled := g, faulty := f }) := by
  refine h.put k p _ fun o => ?_
  have q := h.loc k o p
  refine ⟨⟨by simp, by simp, by simp, fun r e => ?_, by simp, by simp, q.mrk,
    fun e => (q.see e).imp hf id, fun e => hf (q.gar (hg e))⟩, ⟨fun _ => id, id, hf⟩, Lst.idle (by simp [Place.serves])⟩
  obtain ⟨a, b, _, d⟩ := q.nam r e
  exact ⟨a, b, Or.inr (hn o r e), d⟩

theorem exposed_mono {s : Setup K P N X} {u : Rule} {st st' : State K P N X} (a : Action K P N)
    (hs : step s u st a = some st') (k : K) (p : P) (h : (st.place k p).exposed = true) :
    (st'.place k p).exposed = true := by
  cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
    simp only [State.put, State.each, State.fire, State.wipe, set] <;> (repeat' split) <;> simp_all

theorem sent_mono {s : Setup K P N X} {u : Rule} {st st' : State K P N X} (a : Action K P N)
    (hs : step s u st a = some st') (r : N) (h : Sent s st r) : Sent s st' r := by
  refine h.imp id fun h => ?_
  cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
    simp only [State.put, State.each, State.fire, State.wipe] <;> simp_all

theorem over_step {s : Setup K P N X} {u : Rule} {st st' : State K P N X} (a : Action K P N)
    (hs : step s u st a = some st') (h : Over s st) : Over s st' := by
  obtain ⟨k, o, sn, hk⟩ := h
  refine ⟨k, o, sent_mono a hs k sn, hk.trans_le (Finset.card_le_card ?_)⟩
  intro i hi
  simp only [exposed, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, exposed_mono a hs _ i hi.2⟩

omit [DecidableEq N] [DecidableEq X] in
theorem inv_birth {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (k : K) (p : P)
    (hp : p ∈ s.member k) (w : (st.place k p).word = .unborn)
    (b : mayBeBorn s full (st.held p) k = true) :
    Inv s (st.put k p { st.place k p with word := .open, key := s.purpose k, secrets := true }) := by
  refine h.put k p _ fun o => ?_
  have l := h.loc k o p
  obtain ⟨n, _, li⟩ := l.blank w
  have fl : ∀ x, s.purpose k = some x → ∃ g, st.held p x = some g ∧ g < k := by
    intro x hx
    unfold mayBeBorn at b
    rw [hx] at b
    cases e : st.held p x with
    | none => simp [e, full] at b
    | some g => exact ⟨g, rfl, h.apart.2 _ _ (by simpa [e, full] using b)⟩
  refine ⟨⟨by simp, fun _ => ⟨n, rfl, rfl, hp, fun x hx => ?_⟩, by simp,
    fun r e => ?_, by simp, by simp, l.mrk, l.see, l.gar⟩, Mono.refl _,
    ⟨fun e => ?_, fun _ e => ?_⟩⟩
  · obtain ⟨g, a, _⟩ := fl x hx
    obtain ⟨r, t, _, ky⟩ := h.held p x g a
    exact ky ▸ (h.root r (h.apart.1.2 k r (ky ▸ hx) ▸ o) (h.took p r t)).2
  · simp [n] at e
  · simp [li] at e
  · obtain ⟨_, x, g, a, c, d⟩ := due_iff.mp e
    obtain ⟨g', a', d'⟩ := fl x a
    rw [c] at a'; cases a'
    exact absurd d (not_lt.mpr d'.le)

omit [DecidableEq N] [DecidableEq X] in
theorem inv_store {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (r : N) (p : P)
    (w : (st.place (s.home r) p).word = .open) (wg : (st.place (s.home r) p).garbled = false)
    (hf : Fits s r) :
    Inv s (st.put (s.home r) p { st.place (s.home r) p with
      word := .stored, key := some (s.key r), name := some r, share := true }) := by
  refine h.put _ p _ fun o => ?_
  have l := h.loc (s.home r) o p
  obtain ⟨n, ky, se, mem, rt⟩ := l.opn w
  have sv : (st.place (s.home r) p).serves = true := serves_iff.mpr ⟨Or.inl w, wg⟩
  refine ⟨⟨by simp, by simp, fun _ => ⟨r, rfl, rfl, rfl, se⟩, fun r' e => ?_, by simp, by simp,
    fun m => ?_, l.see, l.gar⟩, ⟨fun r' e => by simp [n] at e, id, id⟩, ⟨fun e _ => ?_, fun fr e => ?_⟩⟩
  · cases e
    exact ⟨rfl, hf, Or.inl rfl, fun c => rt _ (hf.resolve_left c)⟩
  · obtain ⟨r', a, _⟩ := l.mrk m
    simp [n] at a
  · obtain ⟨_, x, g, a, c, d⟩ := due_iff.mp ((h.lst _ o p).sound e sv)
    refine due_iff.mpr ⟨by simp [Place.serves, wg], s.key r, g, rfl, ?_, d⟩
    rw [ky] at a
    rcases hf with q | q <;> rw [q] at a <;> cases a
    exact c
  · obtain ⟨_, x, g, a, c, d⟩ := due_iff.mp e
    cases a
    rcases hf with q | q
    · obtain ⟨r1, t, _, k1⟩ := h.held p _ g c
      obtain ⟨r0, f0, k0, g0⟩ := (h.root r1 (h.apart.1.1 r1 r k1 ▸ o) (h.took p r1 t)).2
      obtain rfl := fr r r0 o q g0 (k0.trans k1).symm
      rcases h.whole _ o f0 p mem with z | z
      · simp [n] at z
      · exact Or.inr z.1
    · exact (h.lst _ o p).full fr (due_iff.mpr ⟨sv, _, g, ky.trans q, c, d⟩)

theorem inv_take {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (r : N) (p : P)
    (hf : st.file r = true) (held : P → X → Option K)
    (e : held = set st.held p (s.key r) (raise (st.held p (s.key r)) (s.home r))) :
    Inv s { st.each p fun k c => { c with listed := c.listed || due (held p) k c } with
      held := held, seen := set st.seen p r true, took := set st.took p r true } := by
  obtain ⟨g, g1, g2, g3, g4⟩ := raise_spec (st.held p (s.key r)) (s.home r)
  have here : held p (s.key r) = some g := by simp [e, set, g1]
  have other : ∀ q x, ¬ (q = p ∧ x = s.key r) → held q x = st.held q x := by
    intro q x c; simp only [e, set, if_neg c]
  have up : ∀ q x a, st.held q x = some a → ∃ b, held q x = some b ∧ a ≤ b := by
    intro q x a ha
    by_cases c : q = p ∧ x = s.key r
    · obtain ⟨rfl, rfl⟩ := c; exact ⟨g, here, g4 a ha⟩
    · exact ⟨a, (other q x c).trans ha, le_refl _⟩
  refine h.change _ st.dealt held _ _ (fun k o q => ?_) (fun k o q => ?_) (fun k o q => ?_)
    (fun _ _ => set_true) (fun q x a ha => ?_) (fun q r' t => ?_) (fun q r' t => ?_)
  · have l := h.loc k o q
    simp only [State.each]
    split
    · refine ⟨fun w => ?_, l.opn, l.sto, l.nam, l.gone, l.brk, l.mrk, l.see, l.gar⟩
      obtain ⟨a, b, c⟩ := l.blank w
      have w' : (st.place k q).word = .unborn := w
      exact ⟨a, b, by simp [c, due, Place.serves, w']⟩
    · exact l
  · simp only [State.each]
    split <;> exact Mono.refl _
  · simp only [State.each]
    split
    · next c =>
      subst c
      refine ⟨fun a b => ?_, fun _ a => Or.inl ?_⟩
      · rcases Bool.or_eq_true_iff.mp a with a | a
        · obtain ⟨sv, x, i, a1, a2, a3⟩ := due_iff.mp ((h.lst k o q).sound a b)
          obtain ⟨j, j1, j2⟩ := up q x i a2
          exact due_iff.mpr ⟨sv, x, j, a1, j1, a3.trans_le j2⟩
        · exact a
      · exact Bool.or_eq_true_iff.mpr (Or.inr a)
    · next c =>
      have : held q = st.held q := funext fun x => other q x fun z => c z.1
      rw [this]; exact h.lst k o q
  · by_cases c : q = p ∧ x = s.key r
    · obtain ⟨rfl, rfl⟩ := c
      rw [here] at ha; cases ha
      rcases g3 with z | z
      · exact ⟨r, by simp [set], z.symm, rfl⟩
      · obtain ⟨r', t, z1⟩ := h.held q _ _ z
        exact ⟨r', set_true t, z1⟩
    · obtain ⟨r', t, z1⟩ := h.held q x a ((other q x c).symm.trans ha)
      exact ⟨r', set_true t, z1⟩
  · by_cases c : q = p ∧ r' = r
    · exact c.2 ▸ hf
    · exact h.took q r' (by simpa [set, c] using t)
  · by_cases c : q = p ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c; exact ⟨g, here, g2⟩
    · obtain ⟨a, a1, a2⟩ := h.seen q r' (by simpa [set, c] using t)
      obtain ⟨b, b1, b2⟩ := up q _ a a1
      exact ⟨b, b1, a2.trans b2⟩

omit [DecidableEq N] [DecidableEq X] in
theorem inv_crash {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (p : P) :
    Inv s (st.each p fun k c =>
      { c with memory := false, listed := full.repeats && due (st.held p) k c }) := by
  refine h.change _ st.dealt st.held st.seen st.took (fun k o q => ?_) (fun k o q => ?_)
    (fun k o q => ?_) (fun _ _ => id) h.held h.took h.seen <;> split
  · have l := h.loc k o q
    refine ⟨fun w => ?_, l.opn, l.sto, l.nam, fun w => ?_, l.brk, l.mrk, l.see, l.gar⟩
    · obtain ⟨a, b, _⟩ := l.blank w
      have w' : (st.place k q).word = .unborn := w
      refine ⟨a, ?_, by simp [due, Place.serves, w']⟩
      simp only [Place.material, Bool.or_eq_false_iff] at b ⊢
      exact ⟨b.1, trivial⟩
    · have b := l.gone w
      simp only [Place.material, Bool.or_eq_false_iff] at b ⊢
      exact ⟨b.1, trivial⟩
  · exact h.loc k o q
  · exact Mono.refl _
  · exact Mono.refl _
  · next c => subst c; exact ⟨fun a _ => a, fun _ a => Or.inl a⟩
  · exact h.lst k o q

omit [DecidableEq N] [DecidableEq X] in
theorem inv_lose {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (p : P) :
    Inv s (st.wipe p) := by
  unfold State.wipe
  refine h.change _ st.dealt _ _ st.took (fun k o q => ?_) (fun k o q => ?_) (fun k o q => ?_)
    (fun _ _ => id) (fun q x a ha => ?_) h.took (fun q r t => ?_)
  · have l := h.loc k o q
    simp only [State.each]
    split
    · split
      · refine ⟨by simp, by simp, by simp, fun r e => ?_, by simp [Place.material], by simp, l.mrk,
          fun e => (l.see e).imp (fun z => by simp [z]) id, by simp⟩
        obtain ⟨a, b, c, d⟩ := l.nam r e
        refine ⟨a, b, Or.inr ?_, d⟩
        rcases c with c | c | c
        · exact Or.inl (by simp [c])
        · exact Or.inl (by simp [c])
        · exact Or.inr c
      · exact l
    · exact l
  · simp only [State.each]
    split
    · split
      · exact ⟨fun _ => id, id, fun z => by simp [z]⟩
      · exact Mono.refl _
    · exact Mono.refl _
  · simp only [State.each]
    split
    · split
      · exact Lst.idle (by simp [Place.serves])
      · next c =>
        refine Lst.idle (Bool.eq_false_iff.mpr fun z => c ?_)
        rcases (serves_iff.mp z).1 with w | w <;> simp [Place.stands, w]
    · exact h.lst k o q
  · by_cases c : q = p
    · simp [c] at ha
    · exact h.held q x a (by simpa [c] using ha)
  · by_cases c : q = p
    · simp [c] at t
    · simpa [c] using h.seen q r (by simpa [c] using t)

omit [DecidableEq N] in
theorem inv_loseFile {s : Setup K P N X} {st : State K P N X} (h : Inv s st) (r : N) (p : P)
    (held : P → X → Option K) (e : held = set st.held p (s.key r) none) :
    Inv s { st.each p fun k c => { c with listed := c.listed && due (held p) k c } with
      held := held
      seen := fun q r' => if q = p ∧ s.key r' = s.key r then false else st.seen q r' } := by
  have back : ∀ q x a, held q x = some a → st.held q x = some a := by
    intro q x a ha
    simp only [e, set] at ha
    split at ha
    · cases ha
    · exact ha
  refine h.change _ st.dealt held _ st.took (fun k o q => ?_) (fun k o q => ?_) (fun k o q => ?_)
    (fun _ _ => id) (fun q x a ha => h.held q x a (back q x a ha)) h.took (fun q r' t => ?_)
  · have l := h.loc k o q
    simp only [State.each]
    split
    · refine ⟨fun w => ?_, l.opn, l.sto, l.nam, l.gone, l.brk, l.mrk, l.see, l.gar⟩
      obtain ⟨a, b, c⟩ := l.blank w
      exact ⟨a, b, by simp [c]⟩
    · exact l
  · simp only [State.each]
    split <;> exact Mono.refl _
  · simp only [State.each]
    split
    · next c =>
      subst c
      refine ⟨fun a _ => (Bool.and_eq_true_iff.mp a).2, fun fr a => ?_⟩
      obtain ⟨sv, x, i, a1, a2, a3⟩ := due_iff.mp a
      refine ((h.lst k o q).full fr (due_iff.mpr ⟨sv, x, i, a1, back q x i a2, a3⟩)).imp
        (fun z => Bool.and_eq_true_iff.mpr ⟨z, a⟩) id
    · next c =>
      have : held q = st.held q := funext fun x => by simp [e, set, c]
      rw [this]; exact h.lst k o q
  · by_cases c : q = p ∧ s.key r' = s.key r
    · simp [c] at t
    · obtain ⟨a, a1, a2⟩ := h.seen q r' (by simpa [c] using t)
      exact ⟨a, by simp only [e, set, if_neg c]; exact a1, a2⟩

theorem inv_step {s : Setup K P N X}
    {st st' : State K P N X} (h : Inv s st) (a : Action K P N)
    (hs : step s full st a = some st') : Inv s st' ∨ Over s st' := by
  by_cases over : Over s st
  · exact Or.inr (over_step a hs over)
  left
  cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs
  next k p c => exact inv_birth h k p c.1 c.2.1 c.2.2.1
  next k p c =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨fun w => ?_, l.opn, l.sto, l.nam, fun w => ?_, l.brk, l.mrk, l.see, l.gar⟩,
      Mono.refl _, ⟨(h.lst k o p).sound, (h.lst k o p).full⟩⟩ <;>
      rcases (serves_iff.mp c).1 with z | z <;> simp [z] at w
  next r old c =>
    exact h.change st.place _ st.held st.seen st.took h.loc (fun _ _ _ => Mono.refl _) h.lst
      (fun _ _ => id) h.held h.took h.seen
  next r p c => exact inv_store h r p c.1.1 c.1.2 c.2.1
  next r p c => exact h.send r p (Or.inr c)
  next r p c =>
    refine h.put _ p _ fun o => ?_
    have l := h.loc (s.home r) o p
    exact ⟨⟨l.blank, l.opn, l.sto, l.nam, l.gone, l.brk, fun _ => ⟨r, c.2.1, c.2.2⟩,
      l.see, l.gar⟩, Mono.refl _, ⟨(h.lst _ o p).sound, (h.lst _ o p).full⟩⟩
  next r c =>
    refine h.fire r fun o => ?_
    obtain ⟨m, hm⟩ := Finset.card_pos.mp c
    simp only [signers, Finset.mem_filter] at hm
    exact ⟨m, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2 rfl⟩
  next k p c =>
    have w : (st.place k p).word = .open := (c.resolve_right (by simp [full])).1
    exact h.shut k p _ _ _ id id fun o r e => by simp [((h.loc k o p).opn w).1] at e
  next r p c => exact inv_take h r p c _ rfl
  next k p c => exact h.shut k p _ _ _ id id fun o r e => Or.inr (h.passed o c.2 e)
  next k p c => exact h.strip k p c.1 _ _ _
  next k p c => exact h.strip k p c.1 _ _ _
  next k p c => exact h.strip k p c.1 _ _ _
  next k p c =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨by simp, by simp, by simp, fun r e => ?_, fun _ => c.2 rfl, by simp, l.mrk,
      l.see, l.gar⟩, Mono.refl _, Lst.idle (by simp [Place.serves])⟩
    obtain ⟨a, b, z, d⟩ := l.nam r e
    exact ⟨a, b, Or.inr (z.resolve_left (by simp [c.1.1])), d⟩
  next k p c => exact h.shut k p _ false true (fun _ => rfl) (by simp) fun _ _ _ => Or.inl rfl
  next p => exact inv_crash h p
  next p => exact inv_lose h p
  next p => exact (inv_lose h p).notes _ _
  next r p => exact inv_loseFile h r p _ rfl
  next k p c =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨l.blank, l.opn, l.sto, fun r e => ?_, l.gone, l.brk, l.mrk, fun _ => Or.inl rfl,
      fun _ => rfl⟩, ⟨fun _ => id, id, fun _ => rfl⟩, Lst.idle (by simp [Place.serves])⟩
    obtain ⟨a, b, _, d⟩ := l.nam r e
    exact ⟨a, b, Or.inr (Or.inl rfl), d⟩
  next r c => exact h.notes _ _
  next k p =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨l.blank, l.opn, l.sto, fun r e => ?_, l.gone, l.brk, l.mrk, fun _ => Or.inl rfl,
      fun _ => rfl⟩, ⟨fun _ => id, id, fun _ => rfl⟩, ⟨(h.lst k o p).sound, (h.lst k o p).full⟩⟩
    obtain ⟨a, b, _, d⟩ := l.nam r e
    exact ⟨a, b, Or.inr (Or.inl rfl), d⟩
  next k p c =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨l.blank, l.opn, l.sto, fun r e => ?_, l.gone, fun _ => rfl, l.mrk, fun _ => ?_,
      fun z => by simp [l.gar z]⟩,
      ⟨fun _ => id, fun _ => rfl, fun z => by simp [z]⟩,
      ⟨(h.lst k o p).sound, fun _ _ => Or.inr rfl⟩⟩
    · obtain ⟨a, b, z, d⟩ := l.nam r e
      exact ⟨a, b, z.imp id (Or.imp (fun y => by simp [y]) id), d⟩
    · cases st.filed k <;> simp
  next k p c =>
    refine h.put k p _ fun o => ?_
    have l := h.loc k o p
    refine ⟨⟨by simp, by simp, by simp, fun r e => ?_, by simp, fun _ => rfl, l.mrk,
      fun _ => Or.inl rfl, fun _ => rfl⟩, ⟨fun _ => id, fun _ => rfl, fun _ => rfl⟩,
      Lst.idle (by simp [Place.serves])⟩
    obtain ⟨a, b, _, d⟩ := l.nam r e
    exact ⟨a, b, Or.inr (Or.inl rfl), d⟩
  next r p c => exact h.send r p (Or.inl c)
  next r other c =>
    exact h.fire r fun o => absurd ⟨other, c.resolve_left (by simp [o])⟩ over

theorem inv_run {s : Setup K P N X}
    (moves : List (Action K P N)) :
    ∀ {st st' : State K P N X}, Inv s st ∨ Over s st → run s full st moves = some st' →
      Inv s st' ∨ Over s st' := by
  induction moves with
  | nil => intro st st' h hs; simp only [run] at hs; cases hs; exact h
  | cons a as ih =>
    intro st st' h hs
    simp only [run] at hs
    cases e : step s full st a with
    | none => simp [e] at hs
    | some mid =>
      refine ih ?_ (by simpa [e] using hs)
      rcases h with h | h
      · exact inv_step h a e
      · exact Or.inr (over_step a e h)

theorem Reached.inv {s : Setup K P N X} {st : State K P N X} (h : Reached s st) : Inv s st := by
  obtain ⟨ha, hn, ⟨moves, hs⟩, hb⟩ := h
  rcases inv_run moves (Or.inl (inv_start ⟨ha, hn⟩)) hs with h | ⟨k, o, sn, hk⟩
  · exact h
  · exact absurd (hb k o sn) (not_le.mpr hk)

/-- Three facts that need no bound. -/
structure Side (s : Setup K P N X) (st : State K P N X) : Prop where
  pub : ∀ r, st.published r = true → st.file r = true
  seen : ∀ p r, st.seen p r = true → st.file r = true
  got : ∀ k p r, (st.place k p).name = some r → Sent s st r

theorem side_step {s : Setup K P N X} {st st' : State K P N X} (h : Side s st) (a : Action K P N)
    (hs : step s full st a = some st') : Side s st' := by
  refine ⟨fun r e => ?_, fun p r e => ?_, fun k p r e => ?_⟩
  · have := h.pub r
    cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
      simp only [State.put, State.each, State.fire, State.wipe] at e ⊢ <;> grind
  · have := h.seen p r
    cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
      simp only [State.put, State.each, State.fire, State.wipe, set] at e ⊢ <;> grind
  · refine sent_mono a hs r ?_
    have := h.got k p r
    cases a <;> simp only [step] at hs <;> (try split at hs) <;> cases hs <;>
      simp only [State.put, State.each, State.fire, State.wipe, set] at e <;> grind

theorem Reached.side {s : Setup K P N X} {st : State K P N X} (h : Reached s st) : Side s st := by
  obtain ⟨_, _, ⟨moves, hs⟩, _⟩ := h
  have all : ∀ (l : List (Action K P N)) (a b : State K P N X), Side s a →
      run s full a l = some b → Side s b := by
    intro l
    induction l with
    | nil => intro a b h e; simp only [run] at e; cases e; exact h
    | cons x xs ih =>
      intro a b h e
      simp only [run] at e
      cases m : step s full a x with
      | none => simp [m] at e
      | some mid => exact ih mid b (side_step h x m) (by simpa [m] using e)
  exact all moves start st ⟨by simp [start], by simp [start], by simp [start]⟩ hs

end Reshare.KeyFiles
