import EarnedProperties.Proof.SetsSteps
/-! # Any signer set: the relation between the game with all parties and the layer over the static game -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses)
variable {G : Sharing} {V : PieceSet G} {s : State G} {d : Desk G} {t t' : Any.State (moved G V)} {p p' : Purses (moved G V) Bytes} {i : Party G} {k h : ℕ}

def Opens (x : Trace G) (u : Any.Opened G) : Prop := x.S = u.S.1 ∧ x.seat = (fun n => some (u.S.at n)) ∧ x.sums = u.sums ∧ x.vw = u.vw
def Refines (x : Trace G) (u : Any.Refined G) : Prop := Opens x u.toOpened ∧ x.lows = u.lows ∧ ∀ j, ∀ y ∈ u.kept j, x.sets j = some (y.e, y.I)
/-- The layer's values are those of the state. -/
def Traced (x : Trace G) : Any.Session G → Prop
  | .opened u => Opens x u
  | .refined u => Refines x u
  | .revealed u => Refines x u.toRefined ∧ x.mu = u.mu ∧ x.live = u.live ∧ ∀ j, (u.live j).isSome → (u.kept j).isSome
  | .flagged u r => Opens x u ∧ ∀ j, ∀ y ∈ r j, x.hits j = (y.2, y.1.c)
  | _ => True
/-- The state k of the holder i is the state h below. -/
def Placed (d : Desk G) (t : Any.State (moved G V)) (p : Purses (moved G V) Bytes) (i : Party G) (v : Seat G) (k h : ℕ) (u : Any.Session G) : Prop :=
  v.state.sessions[k]? = some (i, u) ∧ t.sessions[h]? = some (i, sessionAt V u) ∧ (v.purse.owner[k]? = p.owner[h]? ∧ p.sent h = v.purse.sent k) ∧
    Traced (d.trace h) u
structure Holds (d : Desk G) (t : Any.State (moved G V)) (p : Purses (moved G V) Bytes) (i : Party G) (v : Seat G) : Prop where
  len : (d.place i).length = v.state.sessions.length
  own : v.purse.owner.length = v.state.sessions.length
  nodup : (d.place i).Nodup
  placed : ∀ k h, (d.place i)[k]? = some h → ∃ u, Placed d t p i v k h u
  fresh : ∀ k, v.state.sessions.length ≤ k → v.purse.sent k = ∅
  books : t.books i = v.state.books i
  credit : ∀ c, p.credit (i, c) = v.purse.credit (i, c)
structure Rel (s : State G) (d : Desk G) (t : Any.State (moved G V)) (p : Purses (moved G V) Bytes) : Prop where
  game : d.game.key = s.key ∧ d.game.gid = s.gid ∧ d.game.fallen = s.fallen
  low : t.key = s.key ∧ t.gid = s.gid
  inside : ∀ l ∈ V.1, d.game.seats l = s.seats l ∧ (∀ y ∈ (s.seats l).state.sessions, y.1 ∈ V.1) ∧ (t.books l).att = 0
  next : t.sessions.length = d.next ∧ p.owner.length = d.next
  fresh : ∀ h, d.next ≤ h → p.sent h = ∅
  copies : p.copies = 0
  approved : ∀ msg ∈ t.approved, ∃ i ∉ V.1, msg ∈ (s.seats i).state.approved
  holds : ∀ i ∉ V.1, Holds d t p i (s.seats i)
/-- The state after a request to the party i. -/
abbrev State.with (s : State G) (i : Party G) (v : Seat G) : State G := { s with seats := update s.seats i v }
/-- The state on which a party runs. -/
abbrev State.at (s : State G) (i : Party G) : Any.State G := { (s.seats i).state with key := s.key, gid := s.gid }

theorem Placed.lt {v u} (c : Placed d t p i v k h u) : h < t.sessions.length := (List.getElem?_eq_some_iff.1 c.2.1).1
theorem Rel.apart (R : Rel s d t p) {l k'} (hi : i ∉ V.1) (hl : l ∉ V.1) (hk : (d.place i)[k]? = some h) (hk' : (d.place l)[k']? = some h) :
    l = i ∧ k' = k := by
  obtain ⟨u, -, a, -⟩ := (R.holds i hi).placed k h hk
  obtain ⟨u', -, b, -⟩ := (R.holds l hl).placed k' h hk'
  obtain rfl : l = i := congrArg Prod.fst (Option.some.inj (b.symm.trans a))
  exact ⟨rfl, (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk').1 (R.holds l hl).nodup).1 (hk'.trans hk.symm)⟩
/-- A caller owns a state at its party if and only if it owns the state below. -/
theorem Rel.owns (R : Rel s d t p) (hi : i ∉ V.1) (u : Party G × Bytes) : (p.Owns (d.number i k) u ↔ (s.seats i).purse.Owns k u) ∧
    ((s.seats i).purse.Owns k u → (d.place i)[k]? = some (d.number i k)) := by
  have H := R.holds i hi
  unfold Desk.number Purse.Owns
  rw [List.getD_eq_getElem?_getD]
  rcases e : (d.place i)[k]? with _ | h
  · have := List.getElem?_eq_none_iff.1 e
    rw [List.getElem?_eq_none (H.own.trans_le (H.len ▸ this)), Option.getD_none, List.getElem?_eq_none R.next.2.le]
    exact ⟨.rfl, nofun⟩
  · obtain ⟨_, -, -, ⟨a, -⟩, -⟩ := H.placed k h e
    exact ⟨by rw [a]; rfl, fun _ => rfl⟩
/-- Nothing changes but the list of calls. -/
theorem Rel.idle (R : Rel s d t p) (hi : i ∉ V.1) (c : List (Call G)) : Rel (s.with i ⟨s.at i, (s.seats i).purse, c⟩) d t p := by
  refine ⟨R.game, R.low, fun l hl => ?_, R.next, R.fresh, R.copies, fun m hm => ?_, fun l hl => ?_⟩
  · simpa only [update_of_ne (show l ≠ i from fun q => hi (q ▸ hl))] using R.inside l hl
  · obtain ⟨l, a, b⟩ := R.approved m hm
    refine ⟨l, a, ?_⟩
    by_cases e : l = i
    · subst e; simpa only [update_self] using b
    · simpa only [update_of_ne e] using b
  · by_cases e : l = i
    · subst e
      have H := R.holds l hl
      simp only [update_self]
      exact ⟨H.len, H.own, H.nodup, H.placed, H.fresh, H.books, H.credit⟩
    · simpa only [update_of_ne e] using R.holds l hl
/-- One state of the holder i changes, here and below. -/
theorem Rel.put (R : Rel s d t p) (hi : i ∉ V.1) (hk : (d.place i)[k]? = some h) {v : Seat G} {x : Trace G} {u : Any.Session G} {X : Finset (Fin G.ρ.K)}
    (s1 : v.state.sessions = (s.seats i).state.sessions.set k (i, u)) (t1 : t'.sessions = t.sessions.set h (i, sessionAt V u))
    (kg : t'.key = t.key ∧ t'.gid = t.gid) (b : t'.books = update t.books i (v.state.books i))
    (ap : (∀ m ∈ t'.approved, m ∈ t.approved ∨ m ∈ v.state.approved) ∧ ∀ m ∈ (s.seats i).state.approved, m ∈ v.state.approved)
    (o : v.purse.owner = (s.seats i).purse.owner ∧ p'.owner = p.owner) (se : v.purse.sent = update (s.seats i).purse.sent k X ∧ p'.sent = update p.sent h X)
    (cr : (∀ c, p'.credit (i, c) = v.purse.credit (i, c)) ∧ ∀ l ≠ i, ∀ c, p'.credit (l, c) = p.credit (l, c)) (cp : p'.copies = p.copies)
    (tr : Traced x u) : Rel (s.with i v) (d.note h x) t' p' := by
  have H := R.holds i hi
  obtain ⟨u₀, P⟩ := H.placed k h hk
  have kl := (List.getElem?_eq_some_iff.1 P.1).1
  refine ⟨R.game, ⟨kg.1.trans R.low.1, kg.2.trans R.low.2⟩, fun l hl => ?_, ⟨by rw [t1, List.length_set]; exact R.next.1, o.2 ▸ R.next.2⟩,
    fun n hn => ?_, cp.trans R.copies, fun m hm => ?_, fun l hl => ?_⟩
  · have n : l ≠ i := fun q => hi (q ▸ hl)
    simpa only [update_of_ne n, b, Desk.note] using R.inside l hl
  · rw [se.2, update_of_ne (by have := P.lt; have := R.next.1; change d.next ≤ n at hn; omega)]; exact R.fresh n hn
  · rcases ap.1 m hm with c | c
    · obtain ⟨l, a, c⟩ := R.approved m c
      refine ⟨l, a, ?_⟩
      by_cases e : l = i
      · subst e; simpa only [update_self] using ap.2 m c
      · simpa only [update_of_ne e] using c
    · exact ⟨i, hi, by simpa only [update_self] using c⟩
  have far {l k' h' u'} (hl : l ∉ V.1) (c : (d.place l)[k']? = some h') (n : ¬ (l = i ∧ k' = k)) {w : Seat G} (Q : Placed d t p l (s.seats l) k' h' u')
      (w1 : w.state.sessions[k']? = (s.seats l).state.sessions[k']?) (w2 : w.purse.owner = (s.seats l).purse.owner)
      (w3 : w.purse.sent k' = (s.seats l).purse.sent k') : Placed (d.note h x) t' p' l w k' h' u' := by
    have ne : h' ≠ h := fun q => n (R.apart hi hl hk (q ▸ c))
    exact ⟨w1.trans Q.1, by rw [t1, List.getElem?_set_ne ne.symm]; exact Q.2.1, ⟨by rw [w2, o.2]; exact Q.2.2.1.1,
      by rw [se.2, update_of_ne ne, w3]; exact Q.2.2.1.2⟩, by simpa only [Desk.note, update_of_ne ne] using Q.2.2.2⟩
  by_cases e : l = i
  · subst e
    simp only [update_self]
    refine ⟨by rw [s1, List.length_set]; exact H.len, by rw [s1, o.1, List.length_set]; exact H.own, H.nodup, fun k' h' c => ?_, fun n hn => ?_,
      by rw [b, update_self], cr.1⟩
    · by_cases q : k' = k
      · subst q
        cases hk.symm.trans c
        exact ⟨u, by rw [s1, List.getElem?_set_self kl], by rw [t1, List.getElem?_set_self P.lt], ⟨by rw [o.1, o.2]; exact P.2.2.1.1,
          by rw [se.1, se.2, update_self, update_self]⟩, by simpa only [Desk.note, update_self] using tr⟩
      · obtain ⟨u', Q⟩ := H.placed k' h' c
        exact ⟨u', far hl c (fun z => q z.2) Q (by rw [s1, List.getElem?_set_ne (Ne.symm q)]) o.1 (by rw [se.1, update_of_ne q])⟩
    · rw [s1, List.length_set] at hn
      rw [se.1, update_of_ne (by omega)]; exact H.fresh n hn
  · have L := R.holds l hl
    simp only [update_of_ne e]
    refine ⟨L.len, L.own, L.nodup, fun k' h' c => ?_, L.fresh, by rw [b, update_of_ne e]; exact L.books, fun c => (cr.2 l e c).trans (L.credit c)⟩
    obtain ⟨u', Q⟩ := L.placed k' h' c
    exact ⟨u', far hl c (fun z => e z.1) Q rfl rfl rfl⟩
theorem note_self (d : Desk G) (h : ℕ) : d.note h (d.trace h) = d := by rw [Desk.note, update_eq_self]
/-- A step that leaves the purses as they are. -/
theorem Rel.step (R : Rel s d t p) (hi : i ∉ V.1) (hk : (d.place i)[k]? = some h) {u : Any.Session G} {x : Trace G} (tr : Traced x u) (b : Books G.ρ)
    {l l' : List Bytes} {f f'} (ap : (∀ m ∈ l', m ∈ t.approved ∨ m ∈ l) ∧ ∀ m ∈ (s.seats i).state.approved, m ∈ l) (c : List (Call G)) :
    Rel (s.with i ⟨{ (s.at i).put k i u b with approved := l, flags := f }, (s.seats i).purse, c⟩) (d.note h x)
      { t.put h i (sessionAt V u) b with approved := l', flags := f' } p := by
  obtain ⟨u₀, P⟩ := (R.holds i hi).placed k h hk
  exact R.put hi hk rfl rfl ⟨rfl, rfl⟩ (by simp only [Any.State.put, update_self]) ap ⟨rfl, rfl⟩
    ⟨(update_eq_self ..).symm, by rw [← P.2.2.1.2, update_eq_self]⟩ ⟨(R.holds i hi).credit, fun _ _ _ => rfl⟩ rfl tr
/-- A refusal erases the state, here and below. -/
theorem Rel.lose (R : Rel s d t p) (hi : i ∉ V.1) (hk : (d.place i)[k]? = some h) (u : Any.Session G) (c : List (Call G)) :
    Rel (s.with i ⟨(s.at i).put k i .gone (((s.at i).books i).closed u.slots), (s.seats i).purse, c⟩) d
      (t.put h i .gone ((t.books i).closed (sessionAt V u).slots)) p := by
  have := R.step hi hk (u := .gone) (x := d.trace h) trivial (((s.at i).books i).closed u.slots) (f := (s.at i).flags) (f' := t.flags)
    ⟨fun _ => .inl, fun _ => id⟩ c
  rw [note_self] at this
  rw [slots_at, (R.holds i hi).books]
  exact this
/-- A new state, here and below. -/
theorem Rel.born (R : Rel s d t p) (hi : i ∉ V.1) (u : Committed G.ρ) (c : Bytes) (l : List (Call G)) :
    Rel (s.with i ⟨{ s.at i with sessions := (s.at i).sessions ++ [(i, .committed u)] }, (s.seats i).purse.born (i, c), l⟩)
      { d with place := update d.place i (d.place i ++ [d.next]), next := d.next + 1 } { t with sessions := t.sessions ++ [(i, .committed u)] }
      (p.born (i, c)) := by
  have old {l k h u'} {w : Seat G} (Q : Placed d t p l (s.seats l) k h u') (hl : l ∉ V.1) (w1 : (s.seats l).state.sessions <+: w.state.sessions)
      (w2 : (s.seats l).purse.owner <+: w.purse.owner) (w3 : w.purse.sent = (s.seats l).purse.sent) :
      Placed { d with place := update d.place i (d.place i ++ [d.next]), next := d.next + 1 } { t with sessions := t.sessions ++ [(i, .committed u)] }
        (p.born (i, c)) l w k h u' := by
    have kl := (List.getElem?_eq_some_iff.1 Q.1).1
    obtain ⟨_, w1⟩ := w1; obtain ⟨_, w2⟩ := w2
    exact ⟨by rw [← w1, List.getElem?_append_left kl]; exact Q.1, (List.getElem?_append_left Q.lt).trans Q.2.1,
      ⟨by rw [← w2, List.getElem?_append_left ((R.holds l hl).own ▸ kl)]
          exact Q.2.2.1.1.trans (List.getElem?_append_left (R.next.2 ▸ R.next.1 ▸ Q.lt)).symm, w3 ▸ Q.2.2.1.2⟩, Q.2.2.2⟩
  refine ⟨R.game, R.low, fun l hl => ?_, ⟨by simp [R.next.1], by simp [Purse.born, R.next.2]⟩, fun n hn => R.fresh n (Nat.le_of_succ_le hn), R.copies,
    fun m hm => ?_, fun l hl => ?_⟩
  · simpa only [update_of_ne (show l ≠ i from fun q => hi (q ▸ hl))] using R.inside l hl
  · obtain ⟨l, a, b⟩ := R.approved m hm
    refine ⟨l, a, ?_⟩
    by_cases e : l = i
    · subst e; simpa only [update_self] using b
    · simpa only [update_of_ne e] using b
  have L := R.holds l hl
  by_cases e : l = i
  · subst e
    simp only [update_self]
    refine ⟨by simp [L.len], by simp [Purse.born, L.own], ?_, fun k h q => ?_, fun n hn => L.fresh n (by simp at hn; omega), L.books, L.credit⟩
    · simp only [update_self]
      refine List.nodup_append.2 ⟨L.nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨_, Q⟩ := L.placed n a hn
      have := Q.lt; have := R.next.1; have := List.mem_singleton.1 hb; omega
    simp only [update_self] at q
    by_cases z : k < (d.place l).length
    · obtain ⟨u', Q⟩ := L.placed k h ((List.getElem?_append_left z).symm.trans q)
      exact ⟨u', old Q hl (List.prefix_append ..) (List.prefix_append ..) rfl⟩
    · have kl := (List.getElem?_eq_some_iff.1 q).1
      obtain rfl : k = (d.place l).length := by simp at kl; omega
      obtain rfl : d.next = h := by simpa using q
      exact ⟨.committed u, by simp [L.len], by simp [← R.next.1, sessionAt], ⟨by simp [Purse.born, L.len, ← L.own, ← R.next.2],
        (R.fresh _ le_rfl).trans (L.fresh _ L.len.ge).symm⟩, trivial⟩
  · simp only [update_of_ne e]
    refine ⟨by simpa only [update_of_ne e] using L.len, L.own, by simpa only [update_of_ne e] using L.nodup, fun k h q => ?_, L.fresh, L.books, L.credit⟩
    simp only [update_of_ne e] at q
    obtain ⟨u', Q⟩ := L.placed k h q
    exact ⟨u', old Q hl (List.prefix_refl _) (List.prefix_refl _) rfl⟩
end EarnedProperties.Sets
