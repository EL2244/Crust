import ExactSeeds.Robust.Proof.SumsReadsGate
/-! True replies, lucky coins, messages and entries read only what the places and tests of a view read. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Congr
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g n : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
  {x : X.G.Test} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {V V' : X.Vals} {j : X.G.H} {p p' : X.G.Store}

/-! ## What a view reads -/

/-- The attempt of a wire whose value reads the whole nonce. -/
def topName : (c : Rg) → Wire c → Option Name | .two, .top x .. => some x | _, _ => none
/-- The wires that a view reads for the attempt at position `a`. -/
def Reads (u : X.G.Sight) (a : ℕ) (c : Rg) (w : Wire c) : Prop := (Shares.Wire.batch c w = none ∨
  ∃ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: gates u a, Shares.Wire.batch c w = some x.1) ∧
  ∀ x, topName c w = some x → x = (u.seen a).name
/-- Two lists of values agree on all that a view reads. -/
def Alike (u : X.G.Sight) (V V' : X.Vals) : Prop := ∀ a < u.count,
  (∀ c w, Reads u a c w → V.val c w = V'.val c w) ∧ V.t.mask (u.seen a).tag = V'.t.mask (u.seen a).tag
/-- Two stores agree on all that a view reads. -/
def Agree (u : X.G.Sight) (h h' : X.G.Store) : Prop := (∀ a < u.count, (∀ c w, Reads u a c w → h.wire c w = h'.wire c w) ∧
  h.mask (u.seen a).tag = h'.mask (u.seen a).tag ∧ ∀ i, h.blind ((u.seen a).tag, i) = h'.blind ((u.seen a).tag, i)) ∧
    h.word = h'.word ∧ h.tally = h'.tally
/-- Two stores agree on the wires and masks that a view reads. -/
def Same (u : X.G.Sight) (h h' : X.G.Store) : Prop := ∀ a < u.count,
  (∀ c w, Reads u a c w → h.wire c w = h'.wire c w) ∧ h.mask (u.seen a).tag = h'.mask (u.seen a).tag
theorem reads_owner (pt : Part) {w : Wire c} (h : Shares.Wire.batch c w = some ((u.seen a).owner pt).1) (n : topName c w = none) :
    Reads u a c w :=
  ⟨.inr ⟨(u.seen a).owner pt, by cases pt <;> simp [Seen.owner], h⟩, fun x e => by rw [n] at e; cases e⟩
theorem reads_of : ∀ c w, Touch (u.seen a) (Noted u a) c w → Reads u a c w
  | .two, .top .., rfl => ⟨.inr ⟨(u.seen a).name, by simp, rfl⟩, fun _ e => (Option.some.inj e).symm⟩
  | .two, .rows .., rfl | .two, .columns .., rfl | .two, .lam .., rfl => reads_owner _ rfl rfl
  | .short, .a .., rfl | .short, .b .., rfl | .short, .zeta .., rfl => reads_owner _ rfl rfl
  | .short, .key₁ _, _ | .short, .key₂ _, _ | .long, .key₁ _, _ | .long, .key₂ _, _ => ⟨.inl rfl, nofun⟩
  | .long, .kept .., rfl => reads_owner .kept rfl rfl
  | .long, .fresh .., rfl => reads_owner .fresh rfl rfl
  | .long, .gate .., ⟨g, rfl⟩ => ⟨.inr ⟨(u.seen a).gate, .tail _ (.tail _ (.tail _ g)), rfl⟩, nofun⟩
theorem Touch.mono {s : X.G.Seen} {g g' : Prop} (i : g → g') : ∀ c w, Touch s g c w → Touch s g' c w
  | .two, .top .., h | .two, .rows .., h | .two, .columns .., h | .two, .lam .., h => h
  | .short, .a .., h | .short, .b .., h | .short, .zeta .., h | .short, .key₁ _, h | .short, .key₂ _, h => h
  | .long, .key₁ _, h | .long, .key₂ _, h | .long, .kept .., h | .long, .fresh .., h => h
  | .long, .gate .., h => ⟨i h.1, h.2⟩
theorem Agree.same (s : Agree u p p') : Same u p p' := fun a l => ⟨(s.1 a l).1, (s.1 a l).2.1⟩
theorem Alike.same (s : Alike u V V') : Same u V.store V'.store := fun a l =>
  ⟨fun c w r => by simp only [Vals.store, (s a l).1 c w r], by simp only [Vals.store, (s a l).2]⟩
theorem Alike.after (s : Alike u V V') (h : X.After u v) : Alike v V V' := by
  intro a l
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ := after_names h a
  simp only [Reads, gates, e₁, e₂, e₃, e₄, (after_key h).1, (after_key h).2.2.2.2.2] at l ⊢
  exact s a l
/-- The first attempt of a test is a position of the view. -/
theorem test_zero (l : a < u.count) : ∃ b < u.count, (u.test k a).seen 0 = u.seen b := by
  unfold Sight.test
  split
  exacts [⟨a, l, rfl⟩, ⟨0, by omega, rfl⟩]

namespace Same
variable (s : Same u p p')
include s
theorem near (l : a < u.count) {g : Prop} (o : g → Noted u a) : Near (u.seen a) g p p' :=
  ⟨(s a l).2, fun c w r => (s a l).1 c w (reads_of c w (r.mono o c w))⟩
variable (h : X.Grown u)
include h
theorem part {w} (q : u.Holds X.t a (.plain c w)) (b t) : (u.seen a).part X.A p b c w t = (u.seen a).part X.A p' b c w t :=
  (s.near (h.holds_lt q).1 (holds_noted h q)).part id b t
theorem test (l : a < u.count) (o : c ≠ .long ∨ (k = .second ∨ k = .third → Noted u a)) : Sees (u.test k a) c p p' := by
  refine ⟨let ⟨b, i, e⟩ := test_zero (k := k) l; e ▸ (s b i).2, ?_⟩
  unfold Sight.test
  split
  · exact fun i w r => s.near l fun d => o.elim (fun n => absurd d (not_gated n w)) fun n => n (gated_check r.2 d)
  · rename_i L q
    rintro i w ⟨z, r, r'⟩
    refine s.near ?_ (audit_noted h q r r')
    simpa only [Sight.count, Sight.key, q, Sum.elim_inr] using (List.getElem?_eq_some_iff.1 r).1
theorem clock (q : u.clock X.t = some (a, n)) (l : c ≠ .long) : Sees (u.test .first a) c p p' := s.test h (clock_lt h q) (.inl l)
theorem level (q : u.level X.t c = some (a, n)) : Sees (u.test .first a) c p p' := let ⟨l, _, i⟩ := level_clock q; s.clock h i l
theorem check (q : u.check X.t = some x) : Sees x c p p' :=
  let ⟨_, _, e, l, o⟩ := check_cases h q; e ▸ s.test h l (.inr o)
end Same

/-! ## Values -/

section Values
variable (q : Sees x c V.store V'.store)
include q
theorem rows_congr : V.Rows x c ↔ V'.Rows x c :=
  forall₂_congr fun i w => imp_congr_right fun o => by simp only [(q.row i w o).row id]
theorem level_congr : V.level x c = V'.level x c := by funext n i; simp only [Vals.level, q.atNode, q.mask]
theorem opened_congr : V.opened x c = V'.opened x c := by funext n; simp only [Vals.opened, q.folded]
theorem error_congr : V.error x c = V'.error x c := by funext n; simp only [Vals.error, q.folded]
theorem kept_congr : V.Kept x c = V'.Kept x c := by funext n; simp only [Vals.Kept, level_congr q]
theorem tested_congr (w) : V.tested x w c = V'.tested x w c := by funext i; simp only [Vals.tested, q.tested]
end Values

theorem truth_congr (h : X.Grown u) (s : Alike u V V') : ∀ {z}, u.Holds X.t a z → V.truth u a z = V'.truth u a z
  | .plain .., q => by simp only [Vals.truth, Vals.plain, s.same.part h q]
  | .level .., q => by simp only [Vals.truth, level_congr (s.same.level h q.2.1)]
  | .opened .., q => by simp only [Vals.truth, opened_congr (s.same.clock h q.2.1 q.2.2.1.2.1)]
theorem true_congr (h : X.Grown u) (s : Alike u V V') (q : u.check X.t = some x) : V.True x c ↔ V'.True x c := by
  have o : Sees x c V.store V'.store := s.same.check h q
  simp only [Vals.True, rows_congr o, kept_congr o, opened_congr o]
theorem hidden_congr (h : X.Grown u) (s : Alike u V V') : V.Hidden u ↔ V'.Hidden u := by
  refine exists_congr fun c => or_congr (exists_congr fun a => and_congr_right fun q => ?_) (exists_congr fun x => and_congr_right fun q => ?_)
  · obtain ⟨-, _, i⟩ := level_clock q
    rw [clock_folding i, rows_congr (s.same.level h q), error_congr (s.same.level h q)]
  · rw [rows_congr (s.same.check h q), tested_congr (s.same.check h q)]
theorem luck_congr (h : X.Grown u) (t : X.Takes u e y) (s : Alike u V V') : V.Luck u e y ↔ V'.Luck u e y := by
  have f : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  refine or_congr (hidden_congr (grown_next h t) (s.after f)) (exists₃_congr fun c a n => and_congr_right fun q => ?_)
  obtain ⟨l, _, i⟩ := level_clock q
  have o : Sees ((X.next u e y).test .first a) c V.store V'.store :=
    (s.after f).same.test (grown_next h t) ((clock_lt h i).trans_eq (after_key f).2.2.2.2.2.symm) (.inl l)
  rw [error_congr o, kept_congr o]

/-! ## Messages and entries -/

theorem places_holds : ∀ {e : X.G.Elem c} {w}, w ∈ u.places X.t e → u.Holds X.t w.1 (.plain c w.2)
  | .packed _, _, q | .summed _, _, q => (mem_filter.1 (mem_filter.1 q).1).2.1
  | .bare _, _, q => by
    simp only [Sight.places] at q
    split_ifs at q
    exacts [(mem_filter.1 q).2.1, absurd q (notMem_empty _)]
  | .level .., _, q | .opened _, _, q => absurd q (notMem_empty _)
theorem term_congr (h : X.Grown u) (s : Same u p p') : ∀ e : X.G.Elem c, u.Sends X.t e → u.term X.A X.t j p e = u.term X.A X.t j p' e
  | .packed _, _ | .summed _, _ | .bare _, _ => sum_congr rfl fun w o => by simp only [s.part h (places_holds o)]
  | .level .., ⟨a, q⟩ => by
    obtain ⟨-, _, i⟩ := level_clock q.2.1
    have o := s.level h q.2.1
    rw [← clock_folding i] at o
    simp only [Sight.term, o.atNode, o.mask]
  | .opened _, ⟨a, q⟩ => by
    have o := s.clock h q.2.1 q.2.2.1.2.1
    rw [← clock_folding q.2.1] at o
    simp only [Sight.term, o.folded]
theorem message_congr (h : X.Grown u) (q : Agree u p p') : u.message X.A X.t j p = u.message X.A X.t j p' := by
  funext c e
  simp only [Sight.message]
  split_ifs with o
  · unfold Sight.cover
    rw [term_congr h q.same e o, q.2.1]
  · rfl
theorem entry_congr (h : X.Grown u) (q : Agree u p p') (o : u.check X.t = some x) :
    u.entry X.A x j p = u.entry X.A x j p' ∧ ∀ c i, x.tested X.A p u.last c i = x.tested X.A p' u.last c i := by
  have t (c) : x.tested X.A p u.last c = x.tested X.A p' u.last c := (q.same.check h o).tested _
  obtain ⟨k, a, e, l, -⟩ := check_cases h o
  obtain ⟨b, l', e'⟩ := test_zero (k := k) l
  rw [← e] at e'
  refine ⟨funext fun c => ?_, fun c i => by rw [t]⟩
  simp only [Sight.entry, t, e', (q.1 b l').2.2, q.2.2]
theorem points_congr (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.count, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      ∀ i, m.streams.blind ((u.seen a).tag, i) = m'.streams.blind ((u.seen a).tag, i))
    (p : m.streams.word = m'.streams.word ∧ m.streams.tally = m'.streams.tally) : Agree u (X.points μ m st j) (X.points μ m' st' j) := by
  refine ⟨fun a l => ⟨fun c w r => ?_, ?_, fun i => ?_⟩, ?_, ?_⟩
  · have e : Shares.Wire.value X.A X.s st.values c w = Shares.Wire.value X.A X.s st'.values c w := (s a l).1 c w r
    funext t
    simp only [points, store, wires, e, (n a l).1 c w r]
  · have e : (X.bare μ m).mask (u.seen a).tag = (X.bare μ m').mask (u.seen a).tag := (s a l).2
    simp only [points, store, e]
  · have e : (X.bare μ m).blind ((u.seen a).tag, i) = (X.bare μ m').blind ((u.seen a).tag, i) := by
      simp only [bare, Streams.mix, (n a l).2]
    simp only [points, store, e]
  · simp only [points, store, bare, Streams.mix, p.1]
  · simp only [points, store, bare, Streams.mix, p.2]
end ExactSeeds.Robust.Proof.Setup.Congr
