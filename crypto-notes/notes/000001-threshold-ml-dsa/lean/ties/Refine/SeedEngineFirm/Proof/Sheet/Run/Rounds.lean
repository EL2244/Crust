import Refine.SeedEngineFirm.Proof.Sheet.Run.Round
/-! # The vectors and the ends of a round -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}
open Vectors
open seed_engine.firm.account.record (Sent)
open seed_engine.firm.mirror (Mirror)
variable {S : Type} {inst : Sent S} {sent : S} {closed msg} {left : Left} {k : Course}

theorem grows_then {α β : Type} {m : Rowing α} {f : α → Rowing β} (h : Grows m) (h' : ∀ a, Grows (f a)) : Grows (m >>= f) := fun w y e => by
  obtain ⟨a, w', e1, rfl⟩ | ⟨a, w', e1, e2⟩ := then_some e
  · exact h w (.error a, w') e1
  · have a1 := h w (.ok a, w') e1
    have a2 := h' a w' y e2
    exact a1.trans a2
theorem grows_each {f : ℕ → Rowing Unit} (h : ∀ i, Grows (f i)) (l : List ℕ) : Grows (l.forM f) := by
  induction l with
  | nil => rintro w _ ⟨⟩; rfl
  | cons i l ih => exact grows_then (h i) fun _ => ih
theorem ends_grows (c : Scene) (r : ℕ) : Grows (c.ends r) := fun w y e => by
  unfold Scene.ends at e
  split at e
  swap; · cases e; rfl
  rcases ew : c.word with _ | f <;> simp only [ew] at e
  swap; · cases e; rfl
  obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> unfold Scene.bytesIn at e1 <;> split at e1 <;> cases e1
  · rfl
  · generalize entryOf _ _ = o at e2; cases o <;> cases e2 <;> rfl
/-- The rows of round r. -/
def roundRows (c : Scene) (lines : List ℕ) (r : ℕ) : Rowing Unit := do (c.taken lines r).forM (c.vector r); c.ends r
theorem round_grows (c : Scene) (lines : List ℕ) (r : ℕ) : Grows (roundRows c lines r) := grows_then (grows_each (vector_grows c r) _) fun _ => ends_grows c r
theorem vectors_spec (W : Words64) (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) (C : IsCourse c lines last k)
    (H : Holding c p s left w) (r' : Usize) (h1 : 1 ≤ r'.val) (h2 : r'.val ≤ last) (d : Slice store.Data) {L} (live : Live c r'.val d.val L)
    (mine : ∀ i ∈ c.taken lines r'.val, ∀ n ∈ (loads c.P r'.val)[i]!.word, L n) {y} (e : (c.taken lines r'.val).forM (c.vector r'.val) w = some y)
    (b : entries y.2.book < 2 ^ 30) : firm.account.sheet.Sheet.vectors inst s (k, st) sent r' d left ⦃ x s' d' left' => Matches (fun _ _ => True) x y.1 ∧
      Holding c p s' left' y.2 ∧ (Live c r'.val d'.val fun n => L n ∧ (worded c.P r'.val).length ≤ n) ∧ y.2.ends = w.ends ∧ (∀ q, (w.rest q).There → (y.2.rest q).There) ∧
      (y.1 = .ok () → ∀ i ∈ c.taken lines r'.val, ∀ q, (loads c.P r'.val)[i]!.carry = .plain q → IsWholeRing (step c.P q).ring → (y.2.rest q).There) ⦄ := by
  unfold firm.account.sheet.Sheet.vectors firm.account.sheet.Sheet.vectors_loop
  have run := h.plan.facts.1
  simp only [uncurry_apply_pair]
  step as ⟨u, hu⟩
  have lt : u.val < k.rounds.val.length := by rw [C.rounds.1]; omega
  step as ⟨R, hR⟩
  have ht := (C.rounds.2 _ lt).2
  rw [← hR, show u.val + 1 = r'.val by omega] at ht
  set l := c.taken lines r'.val with hl
  have nd : l.Nodup := List.nodup_range.filter _
  have high : ∀ i ∈ l, ∀ n, (loads c.P r'.val)[i]!.word = some n → n < (worded c.P r'.val).length := fun i hi n e => by
    have lt := (taken_mem hi).1
    exact (ask_at run h1 i lt (getElem!_pos (loads c.P r'.val) i lt ▸ e)).1
  refine span_loop stepsSize _ (fun j (x : Sheet × Slice store.Data × Left) => ∃ w', Holding c p x.1 x.2.2 w' ∧ (l.drop j).forM (c.vector r'.val) w' = some y ∧
    (Live c r'.val x.2.1.val fun n => L n ∧ ∀ i ∈ l.take j, (loads c.P r'.val)[i]!.word ≠ some n) ∧ w'.ends = w.ends ∧ (∀ q, (w.rest q).There → (w'.rest q).There) ∧
    ∀ i ∈ l.take j, ∀ q, (loads c.P r'.val)[i]!.carry = .plain q → IsWholeRing (step c.P q).ring → (w'.rest q).There) _ _ _ _
    ⟨w, H, e, fun f hf n hn => live f hf n hn.1, rfl, fun _ => id, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s1, d1, l1⟩ - hj e' ⟨w1, a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a3
    have hj' : j.val < R.taken.val.length := by simpa using hj
    have jl : j.val < l.length := by rw [← ht]; simpa using hj
    simp only [firm.account.sheet.Sheet.vectors_loop.body, e', bind_tc_ok]
    step as ⟨u', hu'⟩
    obtain rfl : u' = u := UScalar.eq_of_val_eq (by omega)
    step as ⟨R', hR'⟩
    obtain rfl : R' = R := by rw [hR, hR']
    step as ⟨i', hi'⟩
    have ei : i'.val = l[j.val] := by simp [← ht, hi', nats]
    have mem : i'.val ∈ l := ei ▸ List.getElem_mem jl
    rw [List.drop_eq_getElem_cons jl, ← ei] at a2
    obtain ⟨z, ez⟩ : ∃ z, c.vector r'.val i'.val w1 = some z := by obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, -⟩ := then_some a2 <;> exact ⟨_, e1⟩
    have room : entries z.2.book < 2 ^ 30 := by
      obtain ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, e2⟩ := then_some a2 <;> rw [ez] at e1 <;> cases e1
      exacts [b, (grows_each (vector_grows c _) _ _ _ e2).trans_lt b]
    refine spec_bind (vector_spec W h T hm C a1 r' i' h1 h2 mem d1 a3 (fun n hn => ⟨mine _ mem n hn, fun i hi e => ?_⟩) ez room)
      fun ⟨x, s2, d2, l2⟩ ⟨b1, b2, b3, b4, b5, b6⟩ => ?_
    · have m := List.mem_of_mem_take hi
      have lt1 := (taken_mem m).1
      have lt2 := (taken_mem mem).1
      obtain rfl := word_inj run lt1 lt2 (getElem!_pos (loads c.P r'.val) i lt1 ▸ e) (getElem!_pos (loads c.P r'.val) i'.val lt2 ▸ hn)
      obtain ⟨a, ha, ea⟩ := List.getElem_of_mem hi
      rw [List.getElem_take, ei, nd.getElem_inj_iff] at ea
      simp at ha; omega
    simp only [uncurry_apply_pair]
    obtain ⟨a, w2, e1, rfl⟩ | ⟨_, w2, e1, e2⟩ := then_some a2 <;> rw [ez] at e1 <;> cases e1 <;> cases x <;> simp only [Matches] at b1
    · subst b1
      simp only [branch_err, passed_on, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, rfl, b2, fun f hf n hn => b3 f hf n ⟨⟨hn.1, fun i hi e => by have := high i (List.mem_of_mem_take hi) n e; omega⟩,
        fun e => by have := high _ mem n e; omega⟩, b4.trans a4, fun q t => b5 q (a5 q t), nofun⟩
    · simp only [branch_ok, bind_tc_ok, spec_ok, Signers.take_snoc jl, ← ei, List.mem_append, List.mem_singleton]
      exact .inl ⟨_, rfl, w2, b2, e2, fun f hf n hn => b3 f hf n ⟨⟨hn.1, fun i hi => hn.2 i (.inl hi)⟩, hn.2 _ (.inr rfl)⟩, b4.trans a4, fun q t => b5 q (a5 q t),
        fun i hi q e t => hi.elim (fun hi => b5 q (a6 i hi q e t)) fun hi => b6 rfl q (hi ▸ e) t⟩
  · rintro it it' ⟨s1, d1, l1⟩ e' ⟨w1, a1, a2, a3, a4, a5, a6⟩
    have full : max (0#usize : Usize).val R.taken.len.val = l.length := by rw [← ht]; simp
    rw [full, List.drop_length] at a2
    rw [full, List.take_length] at a3 a6
    cases a2
    simp only [firm.account.sheet.Sheet.vectors_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, trivial, a1, fun f hf n hn => a3 f hf n ⟨hn.1, fun i hi e => by have := high i hi n e; omega⟩, a4, a5, fun _ => a6⟩
theorem commits_of (h : Online c.P) (hc : ∀ n ∈ c.check, n < (tallies c.P).length) : c.tests.length ≤ 4 ∧ ∀ t ∈ c.tests, Commits t.ring := by
  unfold Scene.tests
  rcases e : c.check with _ | n
  · simp
  have lt := hc n e
  have m : (tallies c.P)[n]! ∈ tallies c.P := by rw [getElem!_pos (tallies c.P) n lt]; exact List.getElem_mem lt
  obtain ⟨four, check⟩ := h.laid.tallies.2 _ m
  refine ⟨four, fun t ht => ?_⟩
  have := (h.facts.2.2.2.2.2.2 _ m).2.2.2.1.subset (List.mem_map_of_mem ht)
  have b := h.facts.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e
  exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e)), .inr (.inr (.inr ⟨_, e, by have := check t ht; simp [e, CheckRing] at this; exact this.1,
    by rw [Mirror.word_val (by scalar_tac)]; omega⟩))]
theorem ends_spec (W : Words64) (h : Staged c p st lines last) (T : Tells inst sent closed msg) (hm : ∀ r, c.msg r = msg r c.j) (C : IsCourse c lines last k)
    (H : Holding c p s left w) (r' first : Usize) (hf : first.val = (worded c.P r'.val).length) (d : Slice store.Data)
    (live : r'.val = c.commit → Live c r'.val d.val fun n => first.val ≤ n ∧ n < (asks c.P r'.val).length) (fresh : r'.val ≤ c.commit → w.ends = []) {y}
    (e : c.ends r'.val w = some y) : firm.account.sheet.Sheet.ends inst s k sent (r', first) d left ⦃ x _ left' => Matches (fun _ _ => True) x y.1 ∧
      Holding c p s left' y.2 ∧ y.2.rest = w.rest ∧ if c.check.isSome ∧ r'.val = c.commit then y.1 = .ok () → y.2.ends.length = c.tests.length else y.2.ends = w.ends ⦄ := by
  unfold firm.account.sheet.Sheet.ends
  unfold Scene.ends at e
  have O := h.plan
  have ht := O.laid.terms
  have hm' := (degree_of ht).1
  simp only [uncurry_apply_pair, C.plan.1]
  have ec := C.check.1
  rcases ek : k.check with _ | n <;> simp only [ek, Option.map_none, Option.map_some] at ec
  · rw [if_neg (by simp [← ec])] at e; cases e
    exact (spec_ok _).2 ⟨trivial, H, rfl, by simp [← ec]⟩
  dsimp only
  split
  swap
  · rename_i ne
    have : r'.val ≠ c.commit := fun k => ne (UScalar.eq_of_val_eq (k.trans C.check.2.1.symm))
    rw [if_neg (by simp [this])] at e; cases e
    exact (spec_ok _).2 ⟨trivial, H, rfl, by simp [this]⟩
  have now : r'.val = c.commit := by rw [← C.check.2.1, ‹r' = _›]
  have lt := h.check.1 _ ec.symm
  rw [if_pos ⟨by simp [← ec], now⟩] at e
  simp only [show c.check.isSome = true by simp [← ec], now, and_self, if_true]
  obtain ⟨four, cm⟩ := commits_of O h.check.1
  step with (loads_holds W c.P O.laid).1 n lt as ⟨rings, hr⟩
  have er : rings.val = c.tests.map (·.ring) := by rw [hr, Scene.tests, ← ec]; rfl
  have cr : ∀ x ∈ rings.val, Commits x := by rw [er]; simpa using cm
  have lr : rings.val.length = c.tests.length := by simp [er]
  obtain ⟨terms, ej, own⟩ : s.terms = c.P.terms ∧ s.j.val = c.j ∧ (s.owner.isSome ↔ c.word.isSome) :=
    ⟨H.sheet.fixed.1.trans h.sheet.1.symm, H.sheet.fixed.2.1.trans h.sheet.2.1.symm, by rw [h.sheet.2.2.2, ← show _ = p.owner from H.sheet.fixed.2.2.1]; simp⟩
  have m : (tallies c.P)[n.val]! ∈ tallies c.P := by rw [getElem!_pos (tallies c.P) _ lt]; exact List.getElem_mem lt
  have ecm : c.commit = (tallies c.P)[n.val]!.commit.val := by rw [Scene.commit, ← ec]; rfl
  obtain ⟨c1, c2, -⟩ := O.facts.2.2.2.2.2.2 _ m
  have pre : preparers c.P < 2 ^ c.P.terms.n.val := (O.asks W (Nat.zero_le _)).1
  have jn : s.j.val < c.P.terms.n.val := ej ▸ Finset.mem_range.1 (members_subset pre h.sheet.2.2.1)
  have U := umax W
  have done : ∀ (v : alloc.vec.Vec store.Data) (x : List Vec), x.length = rings.val.length → v.val.length = rings.val.length →
      (∀ i (hi : i < v.val.length), IsVec (deg c.P) 1 rings.val[i]! 1 v.val[i] x[i]! ∧ x[i]!.There) → Holding c p s { left with ends := v } { w with ends := x } :=
    fun v x l1 l2 a => ⟨H.sheet, H.rest, H.inner, List.forall₂_iff_get.2 ⟨by rw [← er, List.length_zip]; dsimp only; omega, fun i h1 h2 => by
      have := a i h1
      rw [getElem!_pos rings.val i (l2 ▸ h1), getElem!_pos x i (l1 ▸ l2 ▸ h1)] at this
      simpa [← er] using this⟩, by dsimp only; omega⟩
  rw [← er] at e
  rcases ew : c.word with _ | f <;> simp only [ew, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, iff_false, iff_true] at e own
  · rw [if_neg (by simpa using own)]
    have few := O.facts.2.2.1
    step as ⟨i, hi⟩
    step with ((loads_holds W c.P O.laid).2.2 i (by omega) (by omega)).1 as ⟨next, hn⟩
    step as ⟨i1, hi1⟩
    step with T.2 i1 s.j as ⟨b, hb⟩
    step as ⟨i2, hi2⟩
    obtain rfl : i2 = i := by scalar_tac
    obtain rfl : i2 = i1 := by scalar_tac
    rw [ej, ← hm] at hb
    have lb : b.val.length = (c.msg i2.val).length := by rw [← hb, bytes_length]
    unfold firm.account.record.within firm.account.record.end_of
    simp only [uncurry_apply_pair, bind_assoc]
    have j32 : s.j.val < 32 := ej ▸ (mem_members.1 h.sheet.2.2.1).1
    step with (((loads_holds W c.P O.laid).2.2 i2 (by omega) (by omega)).2 next.deref next.len (by simpa using hn) (by simp)).1 s.j j32 as ⟨a, ha'⟩
    step with ((counts_holds W c.P O.laid).2 i2 (by omega)).2 (by omega) s.j j32 as ⟨t, ht'⟩
    rw [ej, show next.len.val = (loads c.P i2.val).length from hn.length_eq] at ha'
    rw [ej] at ht'
    rw [← hi] at e
    obtain ⟨x, w1, e1, rfl⟩ | ⟨x, w1, e1, e2⟩ := then_some e <;> unfold Scene.bytesIn at e1 <;> split at e1 <;> cases e1
    · rw [if_pos (by scalar_tac)]
      simp only [bind_tc_ok, branch_err, passed_on]
      exact (spec_ok _).2 ⟨rfl, H, trivial, nofun⟩
    rw [if_neg (by scalar_tac), if_neg (by simp)]
    have : a.val ≤ b.val.length := by rw [lb, ‹(c.msg _).length = _›, sentFirm]; omega
    simp only [bind_tc_ok, branch_ok, uncurry_apply_pair]
    step as ⟨q, hq, _⟩
    step with Entries.elements_spec' W rings.deref (fun x hx => (check_of (cr x (by simpa using hx))).1) (by simp [cap]; omega) q as ⟨o, ho⟩
    rw [slice_bytes hq, hb, deref_val, ha', show b.len.val = (c.msg _).length from lb] at ho
    generalize eo : entryOf _ _ = g at ho e2
    cases g <;> cases e2 <;> cases o <;> simp only [Matches, orElse] at ho
    swap
    · rename_i v x
      obtain ⟨o1, o2, o3⟩ := ho
      simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift, uncurry_apply_pair]
      have there : ∀ i < v.length, v[i]!.There := fun i hi => by
        unfold entryOf at eo
        split at eo
        · rw [getElem!_pos v i hi]
          exact ((List.forall₂_iff_get.1 (Entries.has_of_each (fun x hx => (check_of (cr x hx)).1) eo)).2 i (o2 ▸ hi) hi).there
        · cases eo
      unfold firm.account.sides.negate firm.account.sides.negate_loop
      refine spec_bind (set_loop (fun s : Slice store.Data => s.val) _ (fun i d => IsVec (deg c.P) 1 rings.val[i]! 1 d v[i]!.neg ∧ v[i]!.neg.There) (fun _ => True)
        _ _ x.slice (by simp) (by rw [show x.slice.val = x.val from rfl, o1]; simp) trivial ?_ fun it it' s e => by simp [firm.account.sides.negate_loop.body, e])
        fun z ⟨z1, _, z2, _⟩ => (spec_ok _).2 ⟨trivial, done ⟨z⟩ _ (by simpa using o2) (z1.trans o1) fun i hi => ?_, trivial, fun _ => by simpa [lr] using o2⟩
      · intro i it it' z _ hi e hl _ same
        have i1 : i.val < rings.deref.val.length := by simpa using hi
        have i2 : i.val < z.val.length := by rw [hl, show x.slice.val = x.val from rfl, o1]; simpa using hi
        have i3 : i.val < rings.val.length := by simpa using hi
        have hv := o3 i.val (o1 ▸ i3)
        rw [← getElem!_pos x.val, ← show z.val[i.val]! = x.val[i.val]! from same, getElem!_pos z.val _ i2, getElem!_pos rings.val _ i3] at hv
        have cmi := cr _ (List.getElem_mem i3)
        obtain ⟨z0, e0, -⟩ := spec_imp_exists ((blanks_holds W).1 rings.val[i.val] 1#usize 1#usize (.inr rfl) (Entries.check_ok (check_of cmi).1) (check_of cmi).2
          (by simp) _ hm' (by simp))
        have neg := negated W hm' cmi 1#usize (by simp [cap]) (hv.other (by intro e; rw [e] at cmi; simp [Commits] at cmi) _ _ (by intro n e; rw [e] at cmi; simp [Commits] at cmi)) (there _ (o2 ▸ i3))
        simp only [firm.account.sides.negate_loop.body, e, bind_tc_ok]
        step as ⟨a, ea⟩
        step as ⟨a1, ea1⟩
        obtain ⟨rfl, rfl⟩ : a = rings.val[i.val] ∧ a1 = rings.val[i.val] := ⟨by simpa using ea, by simpa using ea1⟩
        rw [e0, bind_tc_ok] at neg ⊢
        step as ⟨d1, ed⟩
        subst ed
        step with neg as ⟨d2, g1, g2⟩
        step as ⟨d3, back, e3, eb⟩
        have : i.val < (back d3).val.length := by simp [eb]; omega
        step as ⟨z1, ez⟩
        exact ⟨_, d2, rfl, by simp [ez, eb], by rw [getElem!_pos rings.val _ i3]; exact ⟨g1, g2⟩⟩
      · have := z2 i (by simp) (by rw [vec_mk_val, z1, show x.slice.val = x.val from rfl, o1] at hi; simpa using hi)
        rw [vec_mk_val] at hi
        rwa [getElem!_pos z.val i hi, show v[i]!.neg = (v.map Vec.neg)[i]! by
          rw [getElem!_pos v i (by rw [z1, show x.slice.val = x.val from rfl] at hi; omega), getElem!_pos _ i (by rw [z1, show x.slice.val = x.val from rfl] at hi; simp; omega),
            List.getElem_map]] at this
    · subst ho
      simp only [branch_err, passed_on, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, H, trivial, nofun⟩
  · rw [if_pos (by simpa using own)]
    cases e
    have empty : left.ends.val = [] := by have := H.ends.1; rw [fresh now.le] at this; simpa using this
    have la : (asks c.P r'.val).length = first.val + rings.val.length ∧ ∀ i < rings.val.length,
        (asks c.P r'.val)[first.val + i]! = askFor rings.val[i]! (wordCount (deg c.P) rings.val[i]! 1) (0, 1) := by
      rw [asks, committed, now, ecm, O.commit lt, Option.elim_some, ← hr, ← ecm, ← now, hf]
      exact ⟨by simp, fun i hi => by rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), getElem!_pos rings.val i hi]; simp⟩
    unfold firm.account.sides.end_words firm.account.sides.end_words_loop
    simp only [uncurry_apply_pair, terms]
    refine spec_bind (push_loop (fun y : Slice store.Data × alloc.vec.Vec store.Data => y.2.val) _ (fun i d => IsVec (deg c.P) 1 rings.val[i]! 1 d (weighedWord
      c.P.terms rings.val[i]! 1 (preparers c.P) c.j (f r'.val (first.val + i))) ∧ (weighedWord c.P.terms rings.val[i]! 1 (preparers c.P) c.j (f r'.val (first.val + i))).There)
      (fun i y => Live c r'.val y.1.val fun n => first.val + i ≤ n ∧ n < (asks c.P r'.val).length) _ _ (d, left.ends) (by simp) (live now) ?_
      fun it it' y e => by simp [firm.account.sides.end_words_loop.body, e]) fun ⟨d', v⟩ ⟨_, z, z1, z2⟩ => (spec_ok _).2 ⟨trivial, ?_, trivial, fun _ => by simp [lr]⟩
    · rintro i it it' ⟨d1, v⟩ - hi e hl a
      have i1 : i.val < rings.deref.val.length := by simpa using hi
      have i3 : i.val < rings.val.length := by simpa using hi
      obtain ⟨b1, b2, b3, b4⟩ := a f ew (first.val + i.val) ⟨le_rfl, by omega⟩
      have cmi := cr _ (List.getElem_mem i3)
      have := d1.property
      simp only [firm.account.sides.end_words_loop.body, e, bind_tc_ok]
      dsimp only at b1 b2 hl
      step as ⟨i2, e2⟩
      step as ⟨x, back, ex, eb⟩
      step as ⟨a0, ea⟩
      step as ⟨a1, ea1⟩
      obtain ⟨rfl, rfl⟩ : a0 = rings.val[i.val] ∧ a1 = rings.val[i.val] := ⟨by simpa using ea, by simpa using ea1⟩
      rw [la.2 _ i3, getElem!_pos rings.val _ i3] at b2
      have same := (ask_whole ht cmi).1
      refine whole_weighed W wholes_holds ht cmi b3 b4 (by rw [← same, ex]; simp only [e2]; exact b2) _ s.j pre jn fun y y1 y2 => ?_
      have : v.val.length < Usize.max := by simp [empty] at hl; omega
      step as ⟨v1, ev⟩
      rw [ej, ← getElem!_pos rings.val _ i3] at y1 y2
      exact ⟨_, y, rfl, ev, y1, y2, by
        rw [eb, Slice.set_val_eq, e2]; exact fun g hg n hn => a.take _ g hg n ⟨⟨by omega, hn.2⟩, by omega⟩⟩
    · dsimp only at z1
      rw [empty, List.nil_append] at z1
      have lz : z.length = rings.val.length := by simpa using z2.length_eq
      refine done v _ (by simp) (z1 ▸ lz) fun i hi => ?_
      have := (List.forall₂_iff_get.1 z2).2 i (z1 ▸ hi) (by simp; rw [z1] at hi; omega)
      rw [getElem!_pos (List.mapIdx _ _) i (by simp; rw [z1] at hi; omega), List.getElem_mapIdx, ← getElem!_pos rings.val, ← hf]
      simpa [z1] using this

end Refine.SeedEngineFirm.Proof.Sheet.Run
