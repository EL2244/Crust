import Refine.Yedoma.Proof.Deal.Lanes
/-! # Calls on the program, and the words of lines -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire)
variable [X : Engine] {α σ : Type}

omit X in
theorem answers_some {p : Prop} {f : σ → Result (α × σ)} {s r} : answers p f s = some r ↔ p ∧ f s = ok r := by
  unfold answers; split <;> simp [*, returns_eq_some]
omit X in
theorem changes_some {p : Prop} {f : σ → Result σ} {s r} : changes p f s = some r ↔ p ∧ f s = ok r.2 := by
  unfold changes; split <;> simp [*, returns_eq_some, Prod.ext_iff]
theorem on_some {x : Build.Makes α} {c : gates.Builder} {a b} (h : Builder.on x (.of c) = some (a, b)) :
    ∃ p, x c.program = some (a, p) ∧ .of { c with program := p } = b := by
  obtain ⟨⟨a', p⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨p, e, rfl⟩
theorem count_some {w : Wire} {p p' : X.Program} {n} (h : Build.count w p = some (n, p')) :
    p' = p ∧ ∃ k : Usize, X.program_count p w = ok k ∧ k.val = n := by
  obtain ⟨m, e, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨k, e1, e'⟩ := Option.bind_eq_some_iff.1 e
  cases h
  unfold under at e'
  split at e' <;> cases e'
  exact ⟨rfl, k, returns_eq_some.1 e1, rfl⟩
theorem turn_spec (c : gates.Builder) (s : Usize) {n u b} (hs : s.val = n) (run : Builder.turnTo n (.of c) = some (u, b)) :
    gates.Builder.turn_to c s ⦃ c' => Builder.of c' = b ⦄ := by
  subst hs
  obtain ⟨_, t, e, run⟩ := run_bind.1 run
  obtain ⟨p, e1, rfl⟩ := on_some e
  cases run
  have e2 : X.program_turn_to c.program s = ok p := by simpa using (changes_some.1 e1).2
  simp only [gates.Builder.turn_to, yedoma.seed_engine.program.Program.turn_to, e2, bind_tc_ok]
  exact spec_of_eq rfl rfl
theorem concat_spec (c : gates.Builder) (l : Slice (Wire × Usize × Usize)) {x w b} (hl : runs l.val = x)
    (run : Builder.on (Build.concat x) (.of c) = some (w, b)) :
    gates.Builder.Insts.YedomaGatesGatesWirePublic.concat c l ⦃ w' c' => w' = w ∧ Builder.of c' = b ⦄ := by
  subst hl
  obtain ⟨p, e, rfl⟩ := on_some run
  have e : X.program_concat c.program l = ok (w, p) := by simpa [runs, Function.comp_def] using (answers_some.1 e).2
  simp [gates.Builder.Insts.YedomaGatesGatesWirePublic.concat, yedoma.seed_engine.program.Program.concat, e]

omit X in
theorem if_yes {c : Prop} {i : Decidable c} {a b : Result α} {p : α → Prop} (h : c) (ha : a ⦃ p ⦄) : @ite _ c i a b ⦃ p ⦄ := by rwa [if_pos h]
omit X in
theorem if_no {c : Prop} {i : Decidable c} {a b : Result α} {p : α → Prop} (h : ¬ c) (hb : b ⦃ p ⦄) : @ite _ c i a b ⦃ p ⦄ := by rwa [if_neg h]
omit X in
@[step] theorem width_spec (long : Bool) : deal.width long ⦃ r n => r = ringOf long ∧ n.val = width long ⦄ := by
  cases long <;> simp [deal.width, ringOf, width]
omit X in
theorem width_le (long : Bool) : width long ≤ 23 := by cases long <;> simp [width]

/-- The dealing of the code reads as D, whatever its sizes. -/
def Is (d : deal.Dealing) (D : Dealing) : Prop :=
  IsCode d.code D.code ∧ D.code.Known ∧ D = ⟨D.code, d.preparers, d.turn.val, d.entries.val.map .of, d.bins.val.map .of⟩
omit X in
theorem IsDealing.is {d D} (h : IsDealing d D) : Is d D := ⟨h.1, h.2.1, h.2.2.2⟩
omit X in
theorem Is.small {d D} (h : Is d D) (s : D.Small) : IsDealing d D := ⟨h.1, h.2.1, s, h.2.2⟩
omit X in
theorem Is.entries {d D} (h : Is d D) : D.entries = d.entries.val.map .of := by rw [h.2.2]
omit X in
theorem Is.bins {d D} (h : Is d D) : D.bins = d.bins.val.map .of := by rw [h.2.2]
omit X in
theorem Is.preparers {d D} (h : Is d D) : D.preparers = d.preparers := by rw [h.2.2]
omit X in
theorem Is.turn {d D} (h : Is d D) : D.turn = d.turn.val := by rw [h.2.2]

omit X in
theorem part_spec {d D} (h : Is d D) (t : Usize × Usize × Usize) (i : Usize) {y}
    (run : D.part i.val (t.1.val, t.2.1.val, t.2.2.val) = some y) : deal.Dealing.part d t i ⦃ r => (r.1, r.2.1.val, r.2.2.val) = y ⦄ := by
  obtain ⟨a, f, n⟩ := t
  obtain ⟨e, he, run⟩ := Option.bind_eq_some_iff.1 run
  rw [h.entries, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨x, hx, rfl⟩ := he
  obtain ⟨ha, hx⟩ := List.getElem?_eq_some_iff.1 hx
  have := lanes_le
  unfold deal.Dealing.part
  step as ⟨x', hx'⟩
  obtain rfl : x' = x := hx'.trans hx
  simp only [Entry.of] at run
  cases o : x'.owner with
  | Dealer j b first =>
    simp only [o, Owner.of] at run
    split at run
    · next lt =>
      obtain ⟨B, hB, run⟩ := Option.bind_eq_some_iff.1 run
      rw [h.bins, List.getElem?_map, Option.map_eq_some_iff] at hB
      obtain ⟨z, hz, rfl⟩ := hB
      obtain ⟨hb, hz⟩ := List.getElem?_eq_some_iff.1 hz
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 run
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.1 hw
      step as ⟨z', hz'⟩
      obtain rfl : z' = z := hz'.trans hz
      have hi : i.val < z'.inputs.val.length := hi
      step as ⟨w', hw'⟩
      step as ⟨k, hk⟩
      simp [hk, hw', ← hw, Bin.of]
    · cases run
  | Outside U =>
    simp only [o, Owner.of] at run
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 run
    obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.1 hw
    step as ⟨x'', hx''⟩
    obtain rfl : x'' = x' := hx''.trans hx'.symm
    step as ⟨w', hw'⟩
    simp [hw', ← hw]

omit X in
theorem mapM_take {β γ : Type} {f : β → Option γ} {l : List β} {m : List γ} (h : l.mapM f = some m) :
    m.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = m[i]? := by
  induction l generalizing m with
  | nil => cases h; simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m', hm, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨by simp [(ih hm).1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using (ih hm).2 i (by simpa using hi)

theorem digit_spec {d D} (h : Is d D) (c : gates.Builder) (l : Slice (Usize × Usize × Usize)) (i : Usize) {w b}
    (run : D.digit (triples l.val) i.val (.of c) = some (w, b)) :
    deal.Dealing.digit d c l i ⦃ w' c' => w' = w ∧ Builder.of c' = b ⦄ := by
  obtain ⟨parts, t, e, run⟩ := run_bind.1 run
  obtain ⟨parts', e1, e'⟩ := Option.bind_eq_some_iff.1 e
  cases e'
  obtain ⟨len, each⟩ := mapM_take (f := D.part i.val) (l := triples l.val) e1
  clear e e1
  have len : parts.length = l.val.length := by simpa [triples] using len
  have loop : deal.Dealing.digit_loop ⟨0#usize, l.len⟩ d l i (.new _) ⦃ v => runs v.val = parts ⦄ := by
    unfold deal.Dealing.digit_loop
    refine index_loop _ (fun k x => runs x.val = parts.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro k it it' o hk e h1
      have hk : k.val < l.val.length := by simpa using hk
      have hl : o.val.length = k.val := by have := congrArg List.length h1; simp [runs] at this; omega
      have := l.property
      simp only [deal.Dealing.digit_loop.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      have := each k.val (by simpa [triples] using hk)
      rw [List.getElem?_eq_getElem (by omega)] at this
      step with part_spec h t i (by simpa [triples, ht] using this) as ⟨y, hy⟩
      step as ⟨r, hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← h1, ← hy, hr]
      simp [runs]
    · rintro it it' o e h1
      simp only [deal.Dealing.digit_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by simpa [← len] using h1⟩
  unfold deal.Dealing.digit
  step with loop as ⟨v, hv⟩
  by_cases one : v.val.length = 1
  · obtain ⟨⟨x, f, n⟩, hx⟩ := List.length_eq_one_iff.1 one
    obtain rfl : parts = [(x, f.val, n.val)] := by rw [← hv, hx]; rfl
    obtain ⟨m, t, e, run⟩ := run_bind.1 run
    obtain ⟨p, e1, rfl⟩ := on_some e
    obtain ⟨rfl, k, e2, rfl⟩ := count_some e1
    have e2 : X.program_count c.program x = ok k := e2
    have at0 : v.index_usize 0#usize = ok (x, f, n) := by
      simp [alloc.vec.Vec.index_usize, hx]
    rw [if_pos (by simp [UScalar.eq_equiv, one])]
    simp only [at0, bind_tc_ok, gates.Builder.Insts.YedomaGatesGatesWirePublic.count, yedoma.seed_engine.program.Program.count]
    rw [run_ite] at run
    split at run
    · next same =>
      cases run
      simp [e2, show n = k from UScalar.eq_of_val_eq same]
    · next other =>
      have ne : ¬ n = k := fun h => other (congrArg UScalar.val h)
      simpa [e2, ne] using concat_spec c (alloc.vec.Vec.deref v) (by simpa using hv) run
  · rw [if_neg (by simpa [UScalar.eq_equiv] using one)]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    refine concat_spec c _ (by simpa using hv) ?_
    split at run
    · exact absurd (by simpa [runs] using congrArg List.length hv) one
    · exact run

theorem digits_spec {d D} (h : Is d D) (c : gates.Builder) (l : Slice (Usize × Usize × Usize)) (long : Bool) {ws b}
    (run : (List.range (width long)).mapM (D.digit (triples l.val)) (.of c) = some (ws, b)) :
    deal.Dealing.digits d c l long ⦃ v c' => v.val = ws ∧ Builder.of c' = b ⦄ := by
  unfold deal.Dealing.digits deal.Dealing.digits_loop
  step as ⟨_, n, _, hn⟩
  have := width_le long
  have := usize_big
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp [hn]) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
    have hi : i.val < width long := by simpa using hi
    simp only [deal.Dealing.digits_loop.body, e, bind_tc_ok]
    step with digit_spec h c l i (by simpa using run) as ⟨w, c', hw, hc⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, hw], hc⟩
  · rintro it it' ⟨c, out⟩ e h
    simpa [deal.Dealing.digits_loop.body, e] using h

theorem words_follows {d D} (h : Is d D) (c : gates.Builder) (l : deal.Lines) :
    Follows (deal.Dealing.words d c l) (D.words (.of l) (.of c)) (columnsOf ·.val = ·) IsBuilder := by
  intro ws b run
  unfold deal.Dealing.words deal.Dealing.words_loop
  refine map_follows _ _ _ (fun x y t => columnsOf x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp [Lines.of]) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
    have hi : i.val < l.words.val.length := by simpa [Lines.of] using hi
    have hy : out.val.length = i.val := by simpa [columnsOf] using hy
    have := l.words.property
    simp only [deal.Dealing.words_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with digits_spec h c (alloc.vec.Vec.deref v) l.long (by simpa [Lines.of, triples, hv] using run) as ⟨w, c', hw, hc⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [columnsOf, ho, hw], hc⟩
  · rintro it it' ⟨c, out⟩ e h
    simpa [deal.Dealing.words_loop.body, e] using h

end Refine.Yedoma.Deal
