import ExactSeeds.Robust.Proof.FactsMove
import ExactSeeds.Robust.Proof.Sums
/-! A step in which no party sends keeps the values too, if it changes nothing that a batch which went on or passed has fixed. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Wire)
variable {X : Setup} {p p' : X.Pub} {u v : X.G.Sight} {j : X.G.H} {μ : X.G.Streams} {pend : X.Pend} {a : ℕ}

/-- Two states of the values agree on the name `x`. -/
def Stays (h h' : Held X.ρ) (x : Name) : Prop :=
  h'.kept x = h.kept x ∧ h'.fresh x = h.fresh x ∧ h'.gate x = h.gate x ∧ h'.parts x = h.parts x ∧ h'.slot x = h.slot x
theorem Stays.refl (h : Held X.ρ) (y : Name) : Stays h h y := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Values, masks, blinds, words and named points of earlier batches stay. -/
structure Still (p p' : X.Pub) : Prop where
  values : ∀ x, Going p.st x.1 → Stays p.st.values p'.st.values x
  errors : p'.st.errors = p.st.errors
  masks : ∀ b (x : X.G.Tag), p.m.digest b = some x.1 →
    p.m.streams.mask x = p'.m.streams.mask x ∧ ∀ i, p.m.streams.blind (x, i) = p'.m.streams.blind (x, i)
  words : ∀ b, p.m.passed b → (p.m.streams.word = p'.m.streams.word ∧ p.m.streams.tally = p'.m.streams.tally) ∧
    ∀ c w, Shares.Wire.batch c w = none ∨ Shares.Wire.batch c w = some b → ∀ l, p.m.named l c w = p'.m.named l c w
/-- The values, the errors, the known streams and the named points are the same. -/
theorem Still.same (v : p'.st.values = p.st.values) (e : p'.st.errors = p.st.errors) (k : p'.m.known = p.m.known)
    (n : p'.m.named = p.m.named) : Still p p' := by
  have : p'.m.streams = p.m.streams := by rw [Mem.streams, k]; rfl
  exact ⟨fun x _ => v ▸ .refl _ x, e, fun _ _ _ => this ▸ ⟨rfl, fun _ => rfl⟩, fun _ _ => ⟨this ▸ ⟨rfl, rfl⟩, fun _ _ _ _ => n ▸ rfl⟩⟩

theorem tag_batch {m : X.Mem} {T : X.Tb} (h : X.Leads m T u) (l : a < u.count) : ∃ b, m.digest b = some (u.seen a).tag.1 := by
  obtain ⟨-, k, e, -⟩ := h.seen l
  obtain ⟨d, k⟩ := Option.ne_none_iff_exists'.1 k
  exact ⟨_, k.trans (by rw [e, Mem.tag, k]; rfl)⟩
/-- Each attempt of a view that a party has entered belongs to a run of this party. -/
theorem Order.attempt (o : Order p pend) (h : p.Leads u) (s : Entered p.st j u) (l : a < u.count) :
    ∃ r, Has p.st j r ∧ (u.seen a).name ∈ r.attempts := by
  unfold Entered at s
  rcases e : u.key with r | k <;> rw [e] at s
  · exact ⟨r, HasSent.has s, List.mem_of_getElem? ((Leads.grown h).name e (key_count e ▸ l))⟩
  · rw [(key_list e).2.2] at l
    have := (o.reach.audits j).audits k s _ (List.getElem_mem l)
    exact ⟨_, this.1.has, (Leads.grown h).listed e _ (List.getElem?_eq_getElem l) ▸ this.name⟩
theorem Order.count_pos (o : Order p pend) (s : Entered p.st j u) : 0 < u.count := by
  unfold Entered at s
  rcases e : u.key with r | k <;> rw [e] at s
  · exact key_count e ▸ List.length_pos_iff.2 ((o.reach.runs j).has (HasSent.has s)).ne
  · exact (key_list e).2.2 ▸ List.length_pos_iff.2 ((o.reach.audits j).lists k s).1
/-- The nonce of an attempt of a batch that went on stays. -/
theorem nonce_same {st : X.St} {cap E T} (h : Reach X.C cap E T st) (f : Filled st) {z : Held X.ρ}
    (s : ∀ x, Going st x.1 → Stays st.values z x) {r a} (k : Has st j r) (m : a ∈ r.attempts) : z.nonce a = st.values.nonce a := by
  obtain ⟨ps, ⟨q, hq, l⟩, d⟩ := ((h.runs j).has k).attempt a m
  have g := h.batches.passed ps
  have e := f.parts a q g hq
  rw [List.getD_eq_getElem _ _ l] at e
  have a1 := ((h.items j).part (k := .kept) (y := q.attempts[a.2].1) d ps ⟨q, hq, by simp [Protocol.partsOf, l]⟩).2
  have a2 := ((h.items j).part (k := .fresh) (y := q.attempts[a.2].2) d ps ⟨q, hq, by simp [Protocol.partsOf, l]⟩).2
  rw [Held.nonce, Held.nonce, (s a g).2.2.2.1, e, (s _ (h.batches.passed a1)).1, (s _ (h.batches.passed a2)).2.1]

section Alike
variable (o : Order p pend) (f : Filled p.st) (s : Still p p') (l : p.Leads u) (k : Entered p.st j u)
include o l k f s
theorem Still.alike : Alike u (X.vals μ p.m p.st) (X.vals μ p'.m p'.st) := fun a ha => by
  have ps := (o.parts f l k ha).2
  refine ⟨fun c w r => ?_, ?_⟩
  · have ag (x : Name) (e : Shares.Wire.batch c w = some x.1) : Stays p.st.values p'.st.values x := by
      obtain n | ⟨y, m, n⟩ := r.1 <;> rw [e] at n
      · cases n
      · exact s.values x (o.reach.batches.passed ((o.passed _).1 (Option.some.inj n ▸ ps y m)))
    obtain ⟨q, hq, mem⟩ := o.attempt l k ha
    rcases c with _ | _ | _ <;> cases w <;> simp only [vals, Shares.Wire.value] <;>
      first
      | rw [(ag _ rfl).2.2.2.2]
      | rw [(ag _ rfl).1]
      | rw [(ag _ rfl).2.1]
      | rw [(ag _ rfl).2.2.1]
      | skip
    all_goals rw [r.2 _ rfl, nonce_same o.reach f s.values hq mem]
  · obtain ⟨b, e⟩ := tag_batch l ha
    simp only [vals, Streams.mix, (s.masks b _ e).1]
theorem Still.agree (μ i) : Agree u (X.points μ p.m p.st i) (X.points μ p'.m p'.st i) := by
  refine points_congr (s.alike o f l k) (fun a ha => ⟨fun c w r => ?_, ?_⟩)
    (s.words _ ((o.parts f l k (o.count_pos k)).2 _ List.mem_cons_self)).1
  · have ps := (o.parts f l k ha).2
    obtain n | ⟨y, m, n⟩ := r.1
    · exact (s.words _ (ps _ List.mem_cons_self)).2 c w (.inl n)
    · exact (s.words _ (ps y m)).2 c w (.inr n)
  · obtain ⟨b, e⟩ := tag_batch l ha
    exact (s.masks b _ e).2
theorem Still.own (i) : X.own μ p.m p.st u i = X.own μ p'.m p'.st u i := message_congr (Leads.grown l) (s.agree o f l k μ i)
theorem Still.ownEntry {z} (c : u.check X.t = some z) (i) : X.ownEntry μ p.m p.st u z i = X.ownEntry μ p'.m p'.st u z i := by
  obtain ⟨a, b⟩ := entry_congr (j := i) (Leads.grown l) (s.agree o f l k μ i) c
  simp only [Setup.ownEntry, a, b]
end Alike

/-- The general step. A view that a party has sent in the new state is a first view or was sent before. -/
theorem Tied.move {y : X.Party} {st' : X.St} {L x W} (t : Tied μ p y L x W) (o : Order p pend) (c : Mute p p') (s : Still p p')
    (link : p.tally = x.tally) (back : ∀ j r v, v ≠ [] → HasSent p'.st j r v → HasSent p.st j r v)
    (same : st' = { p'.st with errors := st'.errors, seen := st'.seen }) (filled : Filled p'.st)
    (safe : X.Safe p'.m p'.T (X.vals μ p'.m p'.st)) : Tied μ p' ((st', y.1.2), y.2) L x W where
  same := same
  tally := t.tally
  answers := t.answers
  filled := filled
  safe := safe
  fair := t.fair
  sent u j l k := by
    have k := c.down _ _ k
    have l := o.old c.later l k
    rw [← s.own o t.filled l (o.of_said l k).2.2.1]; exact t.sent u j l k
  stray b j h := let ⟨u, l, e, k⟩ := t.stray b j h; ⟨u, c.later.leads l, e, c.up _ _ k⟩
  made := t.made
  data u z j w l q e := by
    have := t.made u.g j
    rw [e, ← link] at this
    obtain ⟨d, hd, -⟩ := Option.map_eq_some_iff.1 this.symm
    obtain ⟨-, -, -, -, -, -, k, -⟩ := o.seats _ _ _ hd
    have l := o.old c.later l k
    rw [← s.ownEntry o t.filled l (o.of_said l k).2.2.1 q]; exact t.data u z j w l q e
  closed := t.closed
  sound u z r l q h e := by
    obtain ⟨u', w, g, -⟩ := o.tight _ (c.tally ▸ h)
    obtain rfl := c.later.eq_old l w.1 g.symm
    obtain ⟨j, k⟩ := honest w.2.1
    rw [← true_congr (Leads.grown w.1) (s.alike o t.filled w.1 (o.of_said w.1 (w.2.2 j k)).2.2.1) q]
    exact t.sound u z r w.1 q (c.tally ▸ h) e
  record u a z d := by
    have d := d.earlier c.later o c.down
    obtain ⟨j, k⟩ := d.2.2.1
    rw [← truth_congr (Leads.grown d.1) (s.alike o t.filled d.1 (o.of_said d.1 k).2.2.1) d.2.1]; exact t.record u a z d
  blank n z h := t.blank n z fun u a d => h u a (d.later c.later c.up)
  vault tag z h := let ⟨u, a, d, e⟩ := t.vault tag z h; ⟨u, a, d.later c.later c.up, e⟩
  errors n side h := let ⟨u, a, d, e⟩ := t.errors n side (s.errors ▸ h); ⟨u, a, d.later c.later c.up, e⟩
  shift u r a side w q e d k := let ⟨a, b⟩ := t.shift u r a side (w.earlier c.later o c.down) q e d k; ⟨s.errors ▸ a, c.keeps.seen b⟩
  mark u r a side w q e k := c.keeps.seen (t.mark u r a side (w.earlier c.later o c.down) q e k)
  low r v a g j e hj n := by
    have n := back j r v (by rintro rfl; cases e) n
    obtain ⟨_, _, _, _, _, _, -, lg, la, -⟩ := low_shape e
    have e1 := nonce_same o.reach t.filled s.values n.has (List.mem_of_getElem? (name_of_lt la))
    have e2 := (s.values _ (o.reach.batches.passed
      (((o.reach.runs j).has n.has).gate (r.gates.getD g default) (by simp [lg])).2.1)).2.2.1
    have : lowOf p'.st.values r v a g = lowOf p.st.values r v a g := by unfold lowOf; rw [e1, e2]
    rw [this]; exact c.keeps.seen (t.low r v a g j e hj n)
  band r v a g D j e hj n := by
    have n := back j r v (by rintro rfl; cases e) n
    obtain ⟨_, _, _, _, _, _, -, lg, -⟩ := shape_of e rfl
    rw [(s.values _ (o.reach.batches.passed (((o.reach.runs j).has n.has).gate (r.gates.getD g default) (by simp [lg])).2.1)).2.2.1]
    exact c.keeps.seen (t.band r v a g D j e hj n)
/-- The table gains calls on no name and no chain, and the memory changes in tasks, refused attempts, rounds and accounts only. -/
theorem Tied.aside {y : X.Party} {L x W T'} (t : Tied μ p y L x W) (h : Aside p.T T') (a b c d e) :
    Tied μ { p with m := { p.m with tasks := a, ended := b, trail := c, proved := d, signed := e }, T := T' } y L x W :=
  have l {u} : X.Leads { p.m with tasks := a, ended := b, trail := c, proved := d, signed := e } T' u ↔ p.Leads u := h.leads rfl rfl
  { t with
    safe := (h.safe rfl rfl).2 t.safe
    sent := fun u j k => t.sent u j (l.1 k)
    stray := fun b j k => let ⟨u, k, e⟩ := t.stray b j k; ⟨u, l.2 k, e⟩
    data := fun u z j w k => t.data u z j w (l.1 k)
    sound := fun u z c k => t.sound u z c (l.1 k)
    record := fun u a z k => t.record u a z ⟨l.1 k.1, k.2⟩
    blank := fun n z k => t.blank n z fun u a q => k u a ⟨l.2 q.1, q.2⟩
    vault := fun tag z k => let ⟨u, a, q, e⟩ := t.vault tag z k; ⟨u, a, ⟨l.2 q.1, q.2⟩, e⟩
    errors := fun n side k => let ⟨u, a, q, e⟩ := t.errors n side k; ⟨u, a, ⟨l.2 q.1, q.2⟩, e⟩
    shift := fun u r a side k => t.shift u r a side ⟨l.1 k.1, k.2⟩
    mark := fun u r a side k => t.mark u r a side ⟨l.1 k.1, k.2⟩ }
/-- The invariant under such a change. -/
theorem Inv.aside {m : X.Mem} {y : X.Party} {L T T' x s} (h : Inv μ pend ((m, y), L, T) ((m, x), s, T)) (k : Aside T T') (a b c) :
    Inv μ pend (({ m with trail := a, proved := b, signed := c }, y), L, T') (({ m with trail := a, proved := b, signed := c }, x), s, T') :=
  ⟨rfl, rfl, h.order.aside k a b c, h.tied.aside k _ _ a b c⟩
end ExactSeeds.Robust.Proof.Setup
