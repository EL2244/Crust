import OutsideTables.Proof.Use.Sound
import MoulinTables.Proof.Use.Keeps

/-! # One use -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp Fit firstRank firstAdmitted)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q : ℕ} {B B' : Book p} {σ α : Type}

/-- A link between the book and a host, which each call keeps, holds at the end of the run. -/
theorem around_runs {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ} (m : w.Mono) (L : Book p → σ → Prop)
    (hash : ∀ x B s, L B s → w (.inl x) s fun _ s => L B s)
    (step : ∀ (G : Call p → Prop) B s, (∀ x, G x → B.Lets x) → B.Sound Cs → L B s → Asks C Cs Q G w L B s) (A : Adversary p α) {s} (h : L {} s) :
    Runs w (fun o s => o.2.Sound Cs ∧ L o.2 s) (around C Cs Q A) s := by
  refine Runs.serve m (fun B s => B.Sound Cs ∧ L B s) _ (fun x B s ⟨a, b⟩ => ?_) A {} s ⟨.first, h⟩
  rcases x with x | x
  · exact m _ _ _ _ (fun _ _ e => ⟨a, e⟩) (hash x B s b)
  have g : ∀ y, y = x ∧ B.Lets x → B.Lets y := fun _ e => e.1 ▸ e.2
  have t := step _ B s g a b
  have n {B'} (q : Next Cs Q (fun y => y = x ∧ B.Lets x) B B') : B'.Sound Cs := a.next q g
  exact Asks.step (Φ := fun B s => B.Sound Cs ∧ L B s) m ⟨fun _ q => ⟨n (.quiet q), t.quiet _ q⟩,
    fun c d => m _ _ _ _ (fun _ _ e => ⟨n (.key c), e⟩) (t.key c d), fun _ _ c d => m _ _ _ _ (fun _ _ e => ⟨n (.made d), e⟩) (t.nonce _ _ c d),
    fun _ _ c d => m _ _ _ _ (fun _ _ e => ⟨n (.made d), e⟩) (t.kit _ _ c d),
    fun _ _ c d e f u => m _ _ _ _ (fun _ _ z => ⟨n (.commit d e f), z⟩) (t.commit _ _ c d e f u),
    fun _ _ _ => m _ _ _ _ (fun _ _ e => ⟨a, e⟩) (t.plus _ _ _), fun _ _ _ c d e => m _ _ _ _ (fun _ _ z => ⟨n (.complete d e), z⟩) (t.complete _ _ _ c d e),
    fun _ _ _ _ _ c d e f => (t.mask _ _ _ _ _ c d e f).mono m fun π _ z => match π, z with
      | none, z => ⟨n (.quiet .close), z⟩
      | some _, z => ⟨fun u => ⟨n (.mask d (by simp [e]) f u), z.1 u⟩,
        fun r u v => m _ _ _ _ (fun _ _ y => ⟨n (.masks d (by simp [e]) f u v), y⟩) (z.2 r u v)⟩,
    fun _ _ _ _ c d e f => m _ _ _ _ (fun _ _ z => ⟨n (.ask c d e f), z⟩) (t.ask _ _ _ _ c d e f)⟩
/-- Pick, beside a host that lets the hash give the values `Hs`. -/
theorem pick_runs {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ} (m : w.Mono) (Hs : Bytes → Out → Prop)
    (hash : ∀ x s (Φ : Out → σ → Prop), (∀ r, Hs x r → Φ r s) → w (.inl x) s Φ) {k l e i s} {Φ : Option Pick → σ → Prop}
    (h : w (.inr (.plus e l i)) s fun y s => ∀ a b (o o' : Fin 16 → Out), Hs k.pk.encode a → Hs (take 64 a ++ l.msg) b →
      (∀ t, Hs (take 64 b ++ w1Encode (p.helpers.candidate k.1.2 (l.at i).commit y t)) (o t) ∧ Hs (take 48 (o t)) (o' t)) →
      Φ ((firstRank fun t => sampleInBall (o' t)).map fun t => ⟨take 48 (o t), p.helpers.chosen k.1.2 (l.at i).commit y t, sampleInBall (o' t)⟩) s) :
    Runs w Φ (pick k l e i) s := by
  refine m _ _ _ _ (fun y s z => hash _ _ _ fun a ha => hash _ _ _ fun b hb => ?_) h
  show Runs w Φ (each 16 (fun t => challengeOf OutsideTables.hash (take 64 b) (p.helpers.candidate k.1.2 (l.at i).commit y t)) >>= _) s
  refine Runs.bind m ?_
  refine (Runs.each m _ (fun t c => ∃ o o', c = (take 48 o, sampleInBall o') ∧
    Hs (take 64 b ++ w1Encode (p.helpers.candidate k.1.2 (l.at i).commit y t)) o ∧ Hs (take 48 o) o') fun t => ?_).mono m fun c _ ⟨e, hc⟩ => ?_
  · exact hash _ _ _ fun o ho => hash _ _ _ fun o' ho' => ⟨rfl, o, o', rfl, ho, ho'⟩
  · choose o o' e₁ e₂ using hc
    subst e
    show Φ (Option.map (fun t => Pick.mk (c t).1 _ (c t).2) (firstRank fun t => (c t).2)) _
    simp only [e₁]; exact z a b o o' ha hb e₂
theorem admitted_eq (c : Fin 16 → Chal) : firstAdmitted c = (firstRank c).map c := by rw [firstAdmitted, firstRank, List.find?_map]; rfl
theorem picked {c : Fin 16 → Chal} {g : Fin 16 → Pick} {π : Pick} (h : (firstRank c).map g = some π) (hg : ∀ t, (g t).chal = c t) :
    firstAdmitted c = some π.chal := by
  obtain ⟨t, a, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [admitted_eq, a, hg]; rfl

/-- The masks that have shown are those of the records. -/
structure Masked (B : Book p) (m : Name → Option (Name × Chal × Fp)) : Prop where
  source : ∀ κ, m κ ≠ none → ∃ n r i, B.records n = some r ∧ r.list.At i (.kit κ) ∧ r.masks i ≠ none
  value : ∀ n r i y, B.records n = some r → r.masks i = some y → m (r.list.at i).kit = some ((r.list.at i).attempt, y.1.chal, y.2)
theorem Masked.same {m} (h : Masked B m) (e : B'.records = B.records) : Masked B' m := ⟨e ▸ h.source, e ▸ h.value⟩
/-- One record changes, and keeps its list and masks, or is new and has none. -/
theorem Masked.note {m n r'} (h : Masked B m) (hB : B'.records = update B.records n (some r'))
    (hr : (B.records n = none ∧ r'.masks = fun _ => none) ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ r'.masks = r.masks) : Masked B' m := by
  refine ⟨fun κ e => ?_, fun n' r i y e a => ?_⟩
  · obtain ⟨n', r, i, a, b, c⟩ := h.source κ e
    have := h.source; rw [hB]; simp only [update_apply]; grind
  · have := h.value n'; rw [hB, update_apply] at e; grind
/-- A kit that is free, or masked next, has shown no mask. -/
theorem Masked.free {m j κ} (h : Masked B m) (hs : B.Sound Cs) (f : B.mark j (.kit κ) = .free) : m κ = none := by_contra fun e =>
  let ⟨_, _, _, a, b, c⟩ := h.source κ e; c ((hs.earlier f a b).2.2.1 κ rfl)
theorem Masked.next {m j n o} (h : Masked B m) (hs : B.Sound Cs) (ho : B.lists j n = some o) (lt : o.picks.length < o.list.positions.length) :
    m (o.list.at o.picks.length).kit = none := by_contra fun e => let ⟨_, _, _, a, b, c⟩ := h.source _ e; c (hs.unmasked ho lt a b)
theorem Book.Sound.within (hs : B.Sound Cs) {n r i y} (hr : B.records n = some r) (e : r.masks i = some y) : i < r.list.positions.length :=
  let ⟨j, a⟩ := (hs.valid hr).2.2; (hs.masked j _ _ _ ((hs.records n r hr).masks i y e j a)).2.1
theorem Masked.mask {m j n o r π d} (h : Masked B m) (hs : B.Sound Cs) (ho : B.lists j n = some o) (he : o.seeds ≠ none)
    (lt : o.picks.length < o.list.positions.length) (hr : B.records n = some r)
    (hB : B'.records = update B.records n (some { r with masks := update r.masks o.picks.length (some (π, d)) })) :
    Masked B' (update m (o.list.at o.picks.length).kit (some ((o.list.at o.picks.length).attempt, π.chal, d))) := by
  have al := (hs.aligned ho he hr).1
  have un := h.next hs ho lt
  refine ⟨fun κ e => ?_, fun n' r' i y e a => ?_⟩
  · by_cases x : κ = (o.list.at o.picks.length).kit
    · exact ⟨n, { r with masks := update r.masks o.picks.length (some (π, d)) }, o.picks.length, by rw [hB, update_self], by rw [x, ← al]; exact Listing.at_kit (al ▸ lt), by simp⟩
    · obtain ⟨n', r', i, a, b, c⟩ := h.source κ (by rwa [update_of_ne x] at e)
      by_cases z : n' = n
      · subst z; cases hr.symm.trans a
        exact ⟨n', { r with masks := update r.masks o.picks.length (some (π, d)) }, i, by rw [hB, update_self], b, by simp only [update_apply]; grind⟩
      · exact ⟨n', r', i, by rw [hB, update_of_ne z, a], b, c⟩
  · have := h.value n'; rw [hB, update_apply] at e
    split_ifs at e with z
    · cases e; simp only [update_apply] at a ⊢; grind
    · simp only [update_apply]; grind

theorem completed_rest {j l e nm} : B.made = (B.completed j l e nm).made ∧ B.committed = (B.completed j l e nm).committed ∧
    B.tries = (B.completed j l e nm).tries ∧ B.key = (B.completed j l e nm).key := by simp only [completed, note, listed, calls, Book.put, setMarks, and_self]
theorem masked_rest {j n o π r} : B.made = ((B.masked j n o π).note n r).made ∧ B.committed = ((B.masked j n o π).note n r).committed ∧
    B.tries = ((B.masked j n o π).note n r).tries ∧ B.key = ((B.masked j n o π).note n r).key := by simp only [note, masked, calls, Book.put, setMarks, and_self]

theorem completed_records {j l e nm m} : (B.completed j l e nm).records m = if m = l.coin then some { list := l, seeds := e, named := nm } else B.records m :=
  note_records (B := B.listed j l)
theorem exists_same {n r r'} (hB : B'.records = update B.records n (some r')) (hr : B.records n = some r) (m) (P : Record p → Prop) (e : P r' ↔ P r) :
    (∃ s, B.records m = some s ∧ P s) ↔ ∃ s, B'.records m = some s ∧ P s := by
  rw [hB, update_apply]; split_ifs with z
  exacts [by simp [z, hr, e], .rfl]

/-! ## The calls -/
def plainUse (p : Profile) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) Used
  | .inl _, u, Φ => ∀ r, Φ r u
  | .inr x, u, Φ => u.Allows x ∧ ∀ r, Φ r (u.note x r)
theorem plainUse_mono : (plainUse p).Mono := by
  rintro (x | x) s Φ Φ' h a
  exacts [fun r => h _ _ (a r), ⟨a.1, fun r => h _ _ (a.2 r)⟩]
theorem Runs.obeys {Φ} {c : Code p α} {u : Used} (h : Runs (plainUse p) Φ c u) : Obeys c u := by
  induction c generalizing u with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r)⟩
structure Tied (Cs : Finset p.Holder) (B : Book p) (u : Used) : Prop where
  (made : u.made = B.made) (committed : u.committed = B.committed)
  tested : ∀ a, a ∈ u.tested ↔ ∃ n r i, B.records n = some r ∧ r.list.At i (.attempt a) ∧ r.verdicts i ≠ none
  masks : Masked B u.masks
  lists : ∀ n, u.lists n = (B.records n).map (·.list.positions)
  void : ∀ n ∈ u.void, ∃ r, B.records n = some r ∧ ¬ r.named
  latest : ∀ n r i y, B.records n = some r → r.list.At i y → u.latest y = n ∨ Left Cs B y r.list i
  passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r k, B.records n = some r ∧ r.verdicts k = some true ∧ r.list.At k (.attempt a)
theorem take_at {l : Listing p} {i z} : z ∈ l.positions.take i ↔ ∃ k < i, l.positions[k]? = some z := by
  simp only [List.mem_iff_getElem?, List.getElem?_take]
  exact exists_congr fun k => by split_ifs <;> simp [*]
/-- A move that leaves the records and calls no ideal step. -/
theorem Tied.next {G u} (h : Tied Cs B u) (hs : B.Sound Cs) (q : Next Cs Q G B B') (a : B'.records = B.records) (b : B'.made = B.made)
    (c : B'.committed = B.committed) : Tied Cs B' u :=
  ⟨b ▸ h.made, c ▸ h.committed, a ▸ h.tested, h.masks.same a, a ▸ h.lists, a ▸ h.void,
    fun n r i y e x => (h.latest n r i y (a ▸ e) x).imp id (·.next hs.toLocal q), a ▸ h.passed⟩

theorem asks_plain {G u} (hs : B.Sound Cs) (h : Tied Cs B u) : Asks C Cs Q G (plainUse p) (Tied Cs) B u where
  quiet _ q := h.next hs (Q := Q) (.quiet q) q.rest.1 q.rest.2.1 q.rest.2.2.1
  key _ _ := ⟨trivial, fun _ => { h with masks := h.masks.same rfl }⟩
  nonce _ _ _ a := ⟨fun e => a (h.made ▸ e), fun _ => { h with made := congrArg (insert _) h.made, masks := h.masks.same rfl }⟩
  kit _ _ _ a := ⟨fun e => a (h.made ▸ e), fun _ => { h with made := congrArg (insert _) h.made, masks := h.masks.same rfl }⟩
  commit _ _ _ a b _ _ := ⟨⟨h.made ▸ a, h.committed ▸ b⟩, fun _ => { h with committed := congrArg (insert _) h.committed, masks := h.masks.same rfl }⟩
  plus _ _ _ := ⟨trivial, fun _ => h⟩
  complete j l named _ t ag := by
    have un := hs.untossed t
    refine ⟨⟨by rw [h.lists, un]; rfl, t.valid.2.2, fun x hx => ?_⟩, fun e => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨lt, rfl⟩ := Listing.at_of hi
      have f₁ := (t.items _ (Listing.at_attempt lt).mem).1; have f₂ := (t.items _ (Listing.at_kit lt).mem).1
      have m₁ := hs.stock j (.attempt (l.at i).attempt) (by simp [f₁]); have m₂ := hs.stock j (.kit (l.at i).kit) (by simp [f₂])
      refine ⟨h.committed ▸ m₁, fun e => ?_, h.made ▸ m₂, h.masks.free hs f₂, fun n l' e i' y hy z => ?_⟩
      · obtain ⟨n, r, i', a, b, c⟩ := (h.tested _).1 e; exact c (hs.earlier f₁ a b).2.1
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ((h.lists n).symm.trans e)
        obtain ⟨lt', rfl⟩ := Listing.at_of hy
        obtain ⟨r', a, -, k, b, c⟩ : B.Dead r.list i' := z.elim (fun z => (hs.earlier f₁ hr (z ▸ Listing.at_attempt lt')).1)
          fun z => (hs.earlier f₂ hr (z ▸ Listing.at_kit lt')).1
        rw [(hs.records n r hr).coin, hr] at a; cases a
        exact ⟨_, take_at.2 ⟨k, b, Listing.get_at (b.trans lt')⟩, (h.passed _ _).2 ⟨r, k, hr, c, Listing.at_attempt (b.trans lt')⟩⟩
    · have q : Next Cs Q G B (B.completed j l e named.isSome) := .complete t ag
      have rc (m) : (B.completed j l e named.isSome).records m = if m = l.coin then some { list := l, seeds := e, named := named.isSome } else B.records m :=
        note_records (B := B.listed j l)
      refine ⟨h.made.trans completed_rest.1, h.committed.trans completed_rest.2.1, fun a => (h.tested a).trans ?_,
        h.masks.note (n := l.coin) (r' := { list := l, seeds := e, named := named.isSome }) rfl
        (.inl ⟨un, rfl⟩), fun m => ?_, fun m z => ?_, fun m r i y z x => ?_, fun m a => (h.passed m a).trans ?_⟩
      · simp only [rc]; grind
      · have := h.lists m; simp only [Used.note, rc, update_apply]; grind
      · have := h.void m; simp only [Used.note] at z; rw [rc]; cases named <;> grind
      · show (if _ then _ else _) = _ ∨ _
        rw [rc] at z; split_ifs at z with v
        · cases z; exact .inl (by rw [if_pos x.mem, v])
        · split_ifs with u
          exacts [.inr ((hs.earlier (t.items y u).1 z x).2.2.2.next hs.toLocal q), (h.latest m r i y z x).imp id (·.next hs.toLocal q)]
      · simp only [rc]; grind
  mask k j n o e _ ho he lt := by
    have hn : o.seeds ≠ none := by simp [he]
    refine pick_runs plainUse_mono (fun _ _ => True) (fun _ _ _ a r => a r trivial) ⟨trivial, fun y a b c c' _ _ _ => ?_⟩
    rcases z : Option.map _ _ with _ | π
    · exact h.next hs (Q := Q) (G := G) (.quiet .close) rfl rfl rfl
    refine ⟨fun u => h.next hs (Q := Q) (G := G) (.mask ho hn lt u) rfl rfl rfl, fun r hr ag => ?_⟩
    obtain ⟨al, nm⟩ := hs.aligned ho hn hr
    have q {d} : Next Cs Q G B _ := .masks (d := d) ho hn lt hr ag
    have kit : r.list.At o.picks.length (.kit (o.list.at o.picks.length).kit) := by rw [al]; exact Listing.at_kit lt
    refine ⟨⟨h.masks.next hs ho lt, MoulinTables.fit_first (o := c') (picked z fun _ => by dsimp only), n, o.list.positions, o.picks.length, ?_, (h.lists n).trans (by rw [hr, ← al]; rfl),
      fun v => ?_, _, Listing.get_at lt, rfl, rfl⟩, fun d => ?_⟩
    · refine (h.latest n r _ _ hr kit).resolve_right fun v => ?_
      obtain ⟨s, a, -, -, -, b⟩ := v.next hs.toLocal (q (d := 0))
      exact b _ rfl π (al ▸ ag s (al ▸ a))
    · obtain ⟨r', a, b⟩ := h.void n v; cases hr.symm.trans a; exact b nm
    · have rc (m) := note_records (B := B.masked j n o π) (n := n) (m := m) (r := { r with masks := update r.masks o.picks.length (some (π, d)) })
      have rb : (B.masked j n o π).records = B.records := rfl
      have hB : ((B.masked j n o π).note n { r with masks := update r.masks o.picks.length (some (π, d)) }).records = update B.records n (some _) := rfl
      refine ⟨h.made.trans masked_rest.1, h.committed.trans masked_rest.2.1, fun a => (h.tested a).trans ?_,
        h.masks.mask hs ho hn lt hr rfl, fun m => (h.lists m).trans ?_, fun m z => ?_,
        fun m r' i y z x => ?_, fun m a => (h.passed m a).trans ?_⟩
      · exact exists_congr fun m => by
          simpa only [← exists_and_left] using exists_same hB hr m (fun s => ∃ i, s.list.At i (.attempt a) ∧ s.verdicts i ≠ none) .rfl
      · simp only [rc, rb]; grind
      · have := h.void m z; simp only [rc, rb]; grind
      · rw [rc, rb] at z; split_ifs at z with v
        · cases z; exact (h.latest m r i y (v ▸ hr) x).imp id (·.next hs.toLocal q)
        · exact (h.latest m r' i y z x).imp id (·.next hs.toLocal q)
      · simpa only [← exists_and_left] using exists_same hB hr m (fun s => ∃ i, s.verdicts i = some true ∧ s.list.At i (.attempt a)) .rfl
  ask n i r y hr hy hv ag := by
    obtain ⟨lt, nm, before, nl, un⟩ := hs.asked hr hv ag
    have nd := (hs.valid hr).1.2.2
    have la : u.latest (.attempt (r.list.at i).attempt) = n := (h.latest n r i _ hr (Listing.at_attempt lt)).resolve_right (nl _)
    refine ⟨⟨fun e => ?_, h.masks.value n r i y hr hy, n, r.list.positions, i, ⟨(h.latest n r i _ hr (Listing.at_kit lt)).resolve_right (nl _),
      by rw [h.lists, hr]; rfl, fun v => ?_, _, Listing.get_at lt, rfl, rfl⟩, la, fun z e => ?_⟩, fun z => ?_⟩
    · obtain ⟨m, r', i', a, b, c⟩ := (h.tested _).1 e; exact c (un m r' i' a b)
    · obtain ⟨r', a, b⟩ := h.void n v; cases hr.symm.trans a; exact b nm
    · obtain ⟨k, a, b⟩ := take_at.1 e
      obtain ⟨lk, rfl⟩ := Listing.at_of b
      refine ⟨(h.tested _).2 ⟨n, r, k, hr, Listing.at_attempt lk, by simp [before k a]⟩, fun v => ?_⟩
      obtain ⟨r', k', c, d, f⟩ := (h.passed _ _).1 v
      cases hr.symm.trans c
      rw [f.unique nd (Listing.at_attempt lk), before k a] at d; cases d
    · have q : Next Cs Q G B _ := .ask (b := z.isSome) hr hy hv ag
      have rc (m) := note_records (B := B) (n := n) (m := m) (r := { r with verdicts := update r.verdicts i (some z.isSome) })
      have one {k a} (x : r.list.At k (.attempt a)) : k = i ↔ a = (r.list.at i).attempt :=
        ⟨fun e => by have := x.2; grind, fun e => x.unique nd (e ▸ Listing.at_attempt lt)⟩
      have at' := Listing.at_attempt lt
      refine ⟨h.made, h.committed, fun a => ?_, h.masks.note (n := n) (r' := { r with verdicts := update r.verdicts i (some z.isSome) }) rfl
        (.inr ⟨r, hr, rfl, rfl⟩), fun m => (h.lists m).trans ?_, fun m z => ?_, fun m r' i y z x => ?_, fun m a => ?_⟩
      · show a = _ ∨ a ∈ u.tested ↔ _
        rw [h.tested]
        refine ⟨?_, fun ⟨m, s, k, e, b, c⟩ => ?_⟩
        · rintro (e | ⟨m, s, k, e, b, c⟩)
          · exact ⟨n, _, i, (rc n).trans (if_pos rfl), e ▸ at', by simp⟩
          · by_cases v : m = n
            · subst v; cases hr.symm.trans e
              exact ⟨m, _, k, (rc m).trans (if_pos rfl), b, by simp only [update_apply]; grind⟩
            · exact ⟨m, s, k, (rc m).trans ((if_neg v).trans e), b, c⟩
        · rw [rc] at e; split_ifs at e with v
          · cases e
            by_cases x : k = i
            exacts [.inl ((one b).1 x), .inr ⟨n, r, k, hr, b, by simpa [x] using c⟩]
          · exact .inr ⟨m, s, k, e, b, c⟩
      · simp only [rc]; grind
      · have := h.void m z; simp only [rc]; grind
      · rw [rc] at z; split_ifs at z with v
        · cases z; exact (h.latest m r i y (v ▸ hr) x).imp id (·.next hs.toLocal q)
        · exact (h.latest m r' i y z x).imp id (·.next hs.toLocal q)
      · show (m, a) ∈ (if z = none then u.passed else insert (u.latest _, _) u.passed) ↔ _
        have old := h.passed m a
        rw [la, rc]
        by_cases v : m = n
        · subst v
          simp only [hr, if_true, Option.some.injEq, exists_and_left, exists_eq_left'] at old ⊢
          have : (∃ k, update r.verdicts i (some z.isSome) k = some true ∧ r.list.At k (.attempt a)) ↔
              (z ≠ none ∧ a = (r.list.at i).attempt) ∨ ∃ k, r.verdicts k = some true ∧ r.list.At k (.attempt a) := by
            refine ⟨fun ⟨k, b, c⟩ => ?_, ?_⟩
            · by_cases x : k = i
              exacts [.inl ⟨by rintro rfl; simp [x] at b, (one c).1 x⟩, .inr ⟨k, by simpa [x] using b, c⟩]
            · rintro (⟨b, rfl⟩ | ⟨k, b, c⟩)
              exacts [⟨i, by cases z <;> simp_all, at'⟩, ⟨k, by rw [update_of_ne (by rintro rfl; rw [hv] at b; cases b), b], c⟩]
          rw [this, ← old]; split_ifs with x <;> simp [x]
        · rw [if_neg v, ← old]; split_ifs <;> simp [v]

theorem oneUse : OneUse := fun p C Cs Q _ A _ => Runs.obeys <|
  around_runs plainUse_mono (Tied Cs) (fun _ _ _ h _ => h) (fun _ _ _ _ => asks_plain) A
    ⟨rfl, rfl, by simp, ⟨by simp, by simp⟩, by simp, by simp, by simp, by simp⟩

end OutsideTables
