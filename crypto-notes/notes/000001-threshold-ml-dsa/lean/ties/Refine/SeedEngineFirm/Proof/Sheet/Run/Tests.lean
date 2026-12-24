import Refine.SeedEngineFirm.Proof.Sheet.Run.Checks
import Refine.SeedEngineFirm.Proof.Prove.Told
/-! # The rows of the tests of a check -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.program.firm (Test Tallied)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Record (AreReplies)
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}

/-- replies reads the replies to the places of Open of check n. -/
theorem replies_spec (W : Words64) {B : Plan} (h : Online B) (y : firm.account.record.Record) (hy : y.views.val ≠ []) (n : Usize) :
    firm.account.record.Record.replies y B n ⦃ x => Matches (fun d v => AreReplies 2 B ((opensBy B (logIn y).done).filter (·.1 = n.val)) d.val v) x
      (orElse .Malformed ((logIn y).replies B n.val)) ⦄ := Record.replies_spec W (by simp [Degree]) (h.opens W) y n hy

/-! ## One ring -/
section
variable {R T : Type} [CommRing R]
theorem longer_input {r : Rows R} {i k} (hi : i < r.lin.length) (hk : k < r.left.length) : Longer r (r.input i k) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, List.forall_mem_append.2 ⟨h.2.2.2, by simpa using ⟨hi, hk⟩⟩⟩, le_rfl, by simp [size, Rows.input]⟩
theorem lin_appended (l : List (List (R × R) × R)) (r : Rows R) : (l.foldl Rows.append r).lin.length = r.lin.length + l.length := by
  have one (y : List (R × R)) (r : Rows R) : (y.foldl (fun r p => r.product p.1 p.2) r).lin = r.lin := by
    induction y generalizing r with
    | nil => rfl
    | cons a y ih => exact ih _
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp [Rows.append, Rows.row, one]; omega
theorem longer_from {α : Type} {f : Rows R → α → Rows R} {m : ℕ} (h : ∀ r a, m ≤ r.lin.length → Longer r (f r a)) (l : List α) (r : Rows R)
    (hm : m ≤ r.lin.length) : Longer r (l.foldl f r) := by
  induction l generalizing r with
  | nil => exact .refl r
  | cons a l ih => exact (h r a hm).trans (ih _ (hm.trans (h r a hm).2.1))
theorem tally_longer {C : Field R T} {P t x j rest cs o b} (r : Rows R) : Longer r (Prove.tally C P t x j rest cs o b r) ∧
    (Fine r → (Prove.tally C P t x j rest cs o b r).Closed) := by
  unfold Prove.tally
  extract_lets lasts entry formed part r₁ r₂ r₃ r₄
  have l1 : Longer r r₁ := longer_fold longer_append _ _
  have l3 : Longer r₁ r₃ := (longer_fold longer_append _ _).trans (longer_fold (fun _ _ => longer_product ..) _ _)
  have l4 : Longer r₃ r₄ := longer_from (m := r.lin.length + formed.length) (fun u a hu => by
    obtain ⟨_ | a, k⟩ := a
    · exact .refl u
    · dsimp only [Option.elim]
      split
      · rename_i n e
        have := (List.findIdx?_eq_some_iff_findIdx_eq.1 e).1
        exact (longer_product ..).trans (longer_input (by simp [Rows.product]; omega) (by simp [Rows.product]))
      · exact longer_product ..) _ _ (le_trans (by simp [r₁, lin_appended]) l3.2.1)
  have all := (l1.trans l3).trans l4
  exact ⟨all.trans (longer_row ..), fun f => closed_row (all.1 f) _⟩
theorem toldIn_cases {C : Field R T} {t n rest o y z} (e : c.toldIn C t n rest o y = some z) :
    let len := t.levels.val.length
    let coin (l : ℕ) := (C.draw (Slots.coins t c.views n (l + 1)) 1 0).map (·.1.getD 0 0)
    ∃ σ : ℕ → Slots.Claims R, ∃ stop ≤ len, (∀ k ≤ stop, Slots.after C c.P t c.x c.views n true k = some (σ k)) ∧
      (∀ k < stop, ∀ a ∈ coin k, ¬ SeedEngine.Meets C.nodes a) ∧
      let levels (k : ℕ) := Prove.levels C c.P t c.x c.j σ (fun l => C.values rest[l]!) k y
      if stop < len then (∃ a ∈ coin stop, SeedEngine.Meets C.nodes a) ∧ z = (false, levels (stop + 1)) else
        z = (true, Prove.tally C c.P t c.x c.j (fun l => C.values rest[l]!) ((σ len).map (· c.x.points)) (fun i => (C.values o[i]!).getD 0 0)
          c.word.isNone (levels len)) := by
  unfold Scene.toldIn at e
  extract_lets len Node stop at e
  obtain ⟨σ, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  have le : stop ≤ len := List.findIdx_le_length.trans (by simp)
  refine ⟨(σ.getD · []), stop, le, fun k hk => ?_, fun k hk a m c => ?_, ?_⟩
  · have := congrArg (·[k]?) (Codes.mapM_some.1 e1)
    simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hk), Option.map_some] at this
    cases ek : σ[k]? <;> simp_all
  · obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 m
    simpa using (show ¬ Node _ by simpa using List.not_of_lt_findIdx hk) ⟨z, by simpa using ez, c⟩
  · dsimp only at e2 ⊢
    split <;> rename_i k
    · rw [if_pos k] at e2
      obtain ⟨z, ez, m⟩ : Node stop := by simpa using List.findIdx_getElem (w := show stop < (List.range len).length by simpa using k)
      exact ⟨⟨_, Option.map_eq_some_iff.2 ⟨z, ez, rfl⟩, m⟩, (Option.some.inj e2).symm⟩
    · rw [if_neg k] at e2; exact (Option.some.inj e2).symm
theorem toldIn_longer {C : Field R T} {t n rest o y z} (e : c.toldIn C t n rest o y = some z) :
    Longer y z.2 ∧ (Fine y → y.Closed → z.2.Closed) := by
  obtain ⟨σ, stop, -, -, -, e⟩ := toldIn_cases e
  dsimp only at e
  split at e
  · rw [e.2]; exact ⟨longer_fold longer_append _ _, closed_fold longer_append (fun _ a h => closed_append h a) _⟩
  · rw [e]
    dsimp only
    generalize eu : Prove.levels C _ _ _ _ _ _ _ y = u
    have l : Longer y u := eu ▸ longer_fold longer_append _ _
    exact ⟨l.trans (tally_longer u).1, fun f _ => (tally_longer u).2 (l.1 f)⟩
theorem told_in {C : ℕ → Field R T} {get set see put} (told : Prove.ToldOn C get set) (S : Shelf (C (deg c.P)) get set see put)
    (K : Account.Carries (C (deg c.P))) (h : Staged c p st lines last) (ready : c.Ready) {k t} (ht : t ∈ c.tests) (F : Fits c.P k t)
    (hk : k.commit.val = c.commit) (ok : Slots.TestOk (C (deg c.P)) c.P t) {y} (hs : IsSheet s { p with book := y }) (n : Usize)
    (these opened : Slice store.Data) {rest o : List Vec} (h1 : ∀ i ≤ t.levels.val.length + t.lasts.val.length, ∃ d k, these.val[i]? = some d ∧
      IsVec (deg c.P) 1 t.ring k d rest[i]! ∧ rest[i]!.There ∧ 0 < k ∧ (i < t.levels.val.length → k = 2 * Slots.blocks t i - 2))
    (h2 : ∀ i < t.lasts.val.length, ∃ d, opened.val[i]? = some d ∧ IsVec 2 1 t.ring 1 d o[i]! ∧ o[i]!.There) {z}
    (e : c.toldIn (C (deg c.P)) t n.val rest o (see y) = some z) (b : entries (put y z.2) < 2 ^ 30) :
    check.prove.Book.told s.book ⟨c.P, st, t, n, s.j, c.views, opened, c.word.isNone, these, s.without⟩ ⦃ r b' =>
      r = (if z.1 then .Ok () else .Err .Test) ∧ IsSheet { s with book := b' } { p with book := put y z.2 } ⦄ := by
  obtain ⟨long, shut⟩ := toldIn_longer e
  obtain ⟨σ, stop, le, claims, pass, e⟩ := toldIn_cases e
  obtain ⟨r1, r2, r3, r4⟩ := ready t ht
  have j : s.j.val = c.j := hs.fixed.2.1.trans h.sheet.2.1.symm
  have good := S.ok hs.book.2.1
  have done {u} (hu : IsRows (C (deg c.P)) u z.2) := S.sheet (p := { p with book := y }) hs hu long (shut (fine good) (S.closed hs.book.2.2.1)) b
  have := told s.book ⟨c.P, st, t, n, s.j, c.views, opened, c.word.isNone, these, s.without⟩ c.x (see y) σ
    (fun l => (C (deg c.P)).values rest[l]!) (fun i => ((C (deg c.P)).values o[i]!).getD 0 0) (S.read hs.book.1) good (S.closed hs.book.2.2.1)
    (long.2.2.trans_lt (S.fits b)) ok h.store r1 (by
      have := Nat.ge_two_pow_of_testBit (Finset.mem_filter.1 h.sheet.2.2.1).2
      exact j ▸ (Nat.pow_lt_pow_iff_right one_lt_two).1 (this.trans_lt ok.plan.2.1))
    (by have := F.weighed.1; have := h.check; dsimp only; omega) (fun l hl => ?_) r3 r4 (fun i hi => ?_) (fun i hi => ?_)
    fun k hk => claims k (by omega)
  · rw [if_neg fun ⟨_, i, m, c⟩ => c (F.plain _ (line_eq (ok.small i m).1 ▸ List.getElem_mem _)), j] at this
    dsimp only at e
    split at e
    · refine spec_mono (this.1 stop ‹_› claims pass e.1) ?_
      rintro ⟨r, b'⟩ ⟨rfl, u, rfl, hu⟩
      exact ⟨by rw [e.2]; rfl, done (e.2 ▸ hu)⟩
    · obtain rfl : stop = t.levels.val.length := by omega
      refine spec_mono (this.2 claims pass) ?_
      rintro ⟨r, b'⟩ ⟨rfl, u, rfl, hu⟩
      exact ⟨by rw [e]; rfl, done (e ▸ hu)⟩
  · obtain ⟨⟨q1, q2, q3, q4⟩, -⟩ := F.levels l hl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mask, -, -, -, -, -, kind⟩ := h.plan.laid.toFramed.steps _ q1
    rw [q2] at kind
    obtain ⟨⟨a, -, -, ea, -⟩, -⟩ := kind
    obtain ⟨d, k, -, v, t, -, ek⟩ := h1 l (le_add_right hl.le)
    exact ⟨(r2 l hl).1, ⟨a, ea, ok.ring ▸ q3 ▸ q4 ▸ (mask a ea).1, (r2 l hl).2 a ea⟩, ek hl ▸ (K.read (.inl ok.ring) v t).2.1⟩
  · obtain ⟨d, k, ed, v, t, pos, -⟩ := h1 i hi
    obtain ⟨a, len, -⟩ := K.read (.inl ok.ring) v t
    exact ⟨d, ed, a, List.length_pos_iff.1 (len ▸ pos)⟩
  · obtain ⟨d, ed, v, t⟩ := h2 i hi
    obtain ⟨a, len, -⟩ := K.read (.inl ok.ring) v t
    obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 len
    exact ⟨d, ed, by rwa [ex] at a ⊢⟩
end

/-! ## All tests -/
theorem then_some {α β : Type} {m : Rowing α} {f : α → Rowing β} {y} (e : (m >>= f) w = some y) :
    (∃ a w', m w = some (.error a, w') ∧ y = (.error a, w')) ∨ ∃ a w', m w = some (.ok a, w') ∧ f a w' = some y := by
  obtain ⟨⟨a | a, w'⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  exacts [.inl ⟨a, w', e1, (Option.some.inj e2).symm⟩, .inr ⟨a, w', e1, e2⟩]
theorem lift_some {α : Type} {o : Option α} {y} (e : (liftM o : Rowing α) w = some y) : ∃ a, o = some a ∧ y = (.ok a, w) := by
  cases o <;> cases e
  exact ⟨_, rfl, rfl⟩
/-- The rows of one test in the book. -/
def inBook (c : Scene) (t : Test) (n : ℕ) (rest o : List Vec) (y : Book) : Option (Bool × Book) := match t.ring with
  | .K => (c.toldIn fieldK t n rest o y.k).map fun z => (z.1, { y with k := z.2 })
  | .F => (c.toldIn fieldF t n rest o y.f).map fun z => (z.1, { y with f := z.2 })
  | .P26 => (c.toldIn fieldP t n rest o y.p).map fun z => (z.1, { y with p := z.2 })
  | _ => (c.toldIn (fieldL (deg c.P) 17) t n rest o y.a).map fun z => (z.1, { y with a := z.2 })
theorem told_cases {n v y} (e : c.told n v i w = some y) : let t := c.tests[i]!
    if t.ring ∈ [program.Ring.K, .F, .P26, .L 17#usize] then ∃ z, inBook c t n ((placesOf t).map w.rest ++ [w.ends[i]!])
      (v.drop ((c.tests.take i).map (·.lasts.val.length)).sum) w.book = some z ∧ y = (if z.1 then .ok () else .error .Test, { w with book := z.2 })
    else y = (.error .Order, w) := by
  unfold Scene.told at e
  obtain ⟨_, _, k, -⟩ | ⟨_, _, k, e⟩ := then_some e <;> cases k
  dsimp only at e ⊢
  split <;> rename_i m
  · rw [if_neg (not_not.2 m)] at e
    obtain ⟨_, _, k, -⟩ | ⟨z, w', k, e⟩ := then_some e <;> obtain ⟨z, k1, k2⟩ := lift_some k <;> cases k2
    refine ⟨_, k1, ?_⟩
    obtain ⟨_, _, k, -⟩ | ⟨_, _, k, e⟩ := then_some e <;> cases k
    split at e <;> cases e <;> simp [*]
  · rw [if_pos m] at e
    obtain ⟨_, _, k, rfl⟩ | ⟨_, _, k, -⟩ := then_some e <;> cases k
    rfl
theorem told_grows (c : Scene) (n : ℕ) (v : List Vec) (i : ℕ) : Grows (c.told n v i) := fun w y e => by
  have e := told_cases e
  dsimp only at e
  split at e
  · obtain ⟨z, e1, rfl⟩ := e
    unfold inBook at e1
    split at e1 <;> obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    exacts [shelfK.grows (toldIn_longer e2).1, shelfF.grows (toldIn_longer e2).1, shelfP.grows (toldIn_longer e2).1,
      (shelfA 2).grows (toldIn_longer e2).1]
  · rw [e]
theorem tolds_grow (c : Scene) (n : ℕ) (v : List Vec) (l : List ℕ) : Grows (l.forM (c.told n v)) := by
  induction l with
  | nil => rintro w _ ⟨⟩; rfl
  | cons i l ih =>
    intro w y e
    obtain ⟨a, w', e1, rfl⟩ | ⟨a, w', e1, e2⟩ := then_some e
    exacts [told_grows c n v i w _ e1, (told_grows c n v i w _ e1).trans (ih w' y e2)]
theorem book_spec (W : Words64) (h : Staged c p st lines last) (ready : c.Ready) {k t} (ht : t ∈ c.tests) (F : Fits c.P k t)
    (hk : k.commit.val = c.commit) (hr : t.ring ∈ [program.Ring.K, .F, .P26, .L 17#usize]) {y} (hs : IsSheet s { p with book := y }) (n : Usize)
    (these opened : Slice store.Data) {rest o : List Vec} (h1 : ∀ i ≤ t.levels.val.length + t.lasts.val.length, ∃ d k, these.val[i]? = some d ∧
      IsVec (deg c.P) 1 t.ring k d rest[i]! ∧ rest[i]!.There ∧ 0 < k ∧ (i < t.levels.val.length → k = 2 * Slots.blocks t i - 2))
    (h2 : ∀ i < t.lasts.val.length, ∃ d, opened.val[i]? = some d ∧ IsVec 2 1 t.ring 1 d o[i]! ∧ o[i]!.There) {z}
    (e : inBook c t n.val rest o y = some z) (b : entries z.2 < 2 ^ 30) :
    check.prove.Book.told s.book ⟨c.P, st, t, n, s.j, c.views, opened, c.word.isNone, these, s.without⟩ ⦃ r b' =>
      r = (if z.1 then .Ok () else .Err .Test) ∧ IsSheet { s with book := b' } { p with book := z.2 } ⦄ := by
  obtain ⟨tk, tf, tp, tl, -⟩ := tolds_holds W
  unfold inBook at e
  rcases F.rules with ok | ok | ok | ⟨m, hm, ok⟩ <;> rw [ok.ring] at e <;> obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact told_in tk shelfK (Account.carriesK W) h ready ht F hk ok hs n these opened h1 h2 e' b
  · exact told_in tf shelfF (Account.carriesF W) h ready ht F hk ok hs n these opened h1 h2 e' b
  · exact told_in tp shelfP (Account.carriesP W) h ready ht F hk ok hs n these opened h1 h2 e' b
  · obtain rfl : m = 17 := by
      have := umax W
      have r := ok.ring ▸ hr
      simp only [fieldL, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false, program.Ring.L.injEq] at r
      exact (usize_mk_val m (by omega)).symm.trans (congrArg UScalar.val r)
    exact told_in tl (shelfA _) (Account.carriesL W _ 17#usize (by decide) (by decide)) h ready ht F hk ok hs n these opened h1 h2 e' b
/-- tests adds the rows of all tests, once the vectors of their places and the ends are there. -/
theorem tests_spec (W : Words64) (h : Staged c p st lines last) (ready : c.Ready) (n : Usize) (hn : c.check = some n.val) {left} (hw : Holding c p s left w)
    (full : (∀ q ∈ c.whole, (w.rest q).There) ∧ w.ends.length = c.tests.length) {done : ℕ} (hd : last ≤ done) (opened : Slice store.Data) {v}
    (ho : AreReplies 2 c.P ((opensBy c.P done).filter (·.1 = n.val)) opened.val v) {y}
    (e : (List.range c.tests.length).forM (c.told n.val v) w = some y) (b : entries y.2.book < 2 ^ 30) :
    firm.account.sheet.Sheet.tests s (c.P, st) n (c.views, opened) left ⦃ x s' _ => Matches (fun _ _ => True) x y.1 ∧ IsSheet s' { p with book := y.2.book } ⦄ := by
  have lt := h.check.1 _ hn
  obtain ⟨all, ea, ha⟩ := spec_imp_exists (Mirror.tallies_spec c.P)
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Slice.index_usize_spec all n (by rw [Slice.length, ha]; exact lt))
  have hk : k = (tallies c.P)[n.val] := by simp only [hk, ha]
  have tests : c.tests = k.tests.val := by simp [Scene.tests, hn, hk, lt]
  have commit : k.commit.val = c.commit := by simp [Scene.commit, hn, hk, lt]
  obtain ⟨rings, F⟩ := h.plan.fits (hk ▸ List.getElem_mem lt : k ∈ _)
  have whole : c.whole = k.tests.val.flatMap placesOf := by rw [Scene.whole, tests]; rfl
  rw [opens_of h.plan lt (by have := h.check; rw [← hk]; omega), ← hk] at ho
  have lo : opened.val.length = (k.tests.val.map (·.lasts.val.length)).sum ∧ v.length = opened.val.length := by
    have := ho.2.length_eq; have := ho.1; simp only [List.length_zip, List.length_flatMap, List.length_map] at *; omega
  have ends : left.ends.val.length = k.tests.val.length := by have := hw.ends.1.length_eq; simp [tests, full.2] at this; simpa [tests] using this
  simp only [firm.account.sheet.Sheet.tests, ea, ek, bind_tc_ok, uncurry_apply_pair, firm.account.sheet.Sheet.tests_loop]
  refine span_loop stepsSize _ (fun i (x : Sheet × Left × Usize) => ∃ u, (List.range' i (k.tests.val.length - i)).forM (c.told n.val v) u = some y ∧
    IsSheet x.1 { p with book := u.book } ∧ u.rest = w.rest ∧ u.ends = w.ends ∧ x.2.1.rest.val.length = c.P.steps.val.length ∧
    (∀ t ∈ k.tests.val.drop i, ∀ q ∈ placesOf t, x.2.1.rest.val[q]! = left.rest.val[q]!) ∧ x.2.1.ends.val.length = k.tests.val.length ∧
    (∀ j, i ≤ j → x.2.1.ends.val[j]! = left.ends.val[j]!) ∧ x.2.2.val = ((k.tests.val.take i).map (·.lasts.val.length)).sum) _ _ _ _
    ⟨w, by simpa [tests, List.range_eq_range'] using e, hw.sheet, rfl, rfl, hw.rest.1, fun _ _ _ _ => rfl, ends, fun _ _ => rfl, rfl⟩ ?_ ?_
  swap
  · rintro it it' ⟨s1, l1, a⟩ e ⟨u, k1, k2, -⟩
    simp only [firm.account.sheet.Sheet.tests_loop.body, e, bind_tc_ok]
    rw [show k.tests.val.length - max (0#usize).val k.tests.len.val = 0 by simp] at k1
    cases k1
    exact (spec_ok _).2 ⟨_, rfl, trivial, k2⟩
  rintro i it it' ⟨s1, l1, a⟩ - hi e ⟨u, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
  have hi : i.val < k.tests.val.length := by simpa using hi
  obtain ⟨t, et, ht⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec k.tests i hi)
  have mem : t ∈ k.tests.val := ht ▸ List.getElem_mem hi
  have Ft := F t mem
  have split : k.tests.val = k.tests.val.take i.val ++ t :: k.tests.val.drop (i.val + 1) := by
    rw [ht, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have sum := congrArg (fun l => (l.map (·.lasts.val.length)).sum) split
  have here : c.tests[i.val]! = t := by rw [tests, getElem!_pos k.tests.val _ hi, ht]
  have few : t.lasts.val.length ≤ 32 := (((h.plan.opens W).2 k (hk ▸ List.getElem_mem lt)).2 t mem).1
  have := Ft.weighed.2
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at sum
  dsimp only at k2 k5 k6 k7 k8 k9
  rw [show k.tests.val.length - i.val = k.tests.val.length - (i.val + 1) + 1 by omega, List.range'_succ] at k1
  rw [List.drop_eq_getElem_cons hi, ← ht, List.forall_mem_cons] at k6
  simp only [firm.account.sheet.Sheet.tests_loop.body, firm.account.sheet.Sheet.test, e, ea, ek, alloc.vec.Vec.index_slice_index, et, bind_tc_ok,
    uncurry_apply_pair, bind_assoc]
  step as ⟨o1, h1⟩
  refine spec_bind (of_spec W l1 i Ft.nodup (fun q m => k5 ▸ (Ft.place m).1) (by simp [placesOf]; omega) (k7 ▸ hi)) ?_
  rintro ⟨these, l2⟩ ⟨a1, a2, a3, a4⟩
  have : t.lasts.len.val ≤ o1.val.length := by simp [h1]; omega
  simp only [uncurry_apply_pair, bind_assoc]
  step as ⟨o2, h2⟩
  rw [show s1.owner.isNone = c.word.isNone by
    have := h.sheet.2.2.2; rw [← show _ = p.owner from k2.fixed.2.2.1] at this
    revert this; cases s1.owner <;> cases c.word <;> simp]
  have told : ∀ z, c.told n.val v i.val u = some z → entries z.2.book < 2 ^ 30 → check.prove.Book.told s1.book
      ⟨c.P, st, t, n, s1.j, c.views, o2, c.word.isNone, these.deref, s1.without⟩ ⦃ r b' => Matches (fun _ _ => True) r z.1 ∧
        IsSheet { s1 with book := b' } { p with book := z.2.book } ∧ z.2.rest = u.rest ∧ z.2.ends = u.ends ⦄ := fun z ez bz => by
    have ez := told_cases ez
    rw [here] at ez
    dsimp only at ez
    split at ez
    swap
    · rw [(tolds_holds W).2.2.2.2 _ _ ‹_›, ez]; exact (spec_ok _).2 ⟨rfl, k2, rfl, rfl⟩
    obtain ⟨z, ez', rfl⟩ := ez
    refine spec_mono (book_spec W h ready (tests ▸ mem) Ft commit ‹_› k2 n these.deref o2 (fun j hj => ?_) (fun j hj => ?_) ez' bz) ?_
    · have len : (placesOf t).length = t.levels.val.length + t.lasts.val.length := by simp [placesOf]
      rw [deref_val, a1]
      rcases hj.lt_or_eq with hj | rfl
      · have m := List.getElem_mem (len ▸ hj : j < (placesOf t).length)
        obtain ⟨q1, q2⟩ := Ft.place m
        have q3 := hw.rest.2 _ (hw.rest.1 ▸ q1)
        have r : ((placesOf t).map u.rest ++ [u.ends[i.val]!])[j]! = w.rest (placesOf t)[j] := by
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_map, k3]
        refine ⟨_, _, ?_, r ▸ q2 ▸ q3, r ▸ full.1 _ (whole ▸ List.mem_flatMap.2 ⟨t, mem, m⟩), (h.plan.laid.toFramed.steps _ q1).2.1, fun c => ?_⟩
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem (len ▸ hj), Option.map_some, k6.1 _ m,
            getElem!_pos left.rest.val]
        · have := (Ft.levels j c).1.2.2.2
          rwa [getElem!_pos (nats t.levels.val) _ (by simpa using c), ← List.getElem_append_left (bs := t.lasts.val.map (·.place.val))] at this
      · have q := (List.forall₂_iff_get.1 hw.ends.1).2 i.val (ends ▸ hi) (by simp [tests, full.2, hi])
        have r : ((placesOf t).map u.rest ++ [u.ends[i.val]!])[t.levels.val.length + t.lasts.val.length]! = w.ends[i.val]! := by
          rw [← len, ← List.length_map (f := u.rest), k4]; simp
        simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map, tests, ← ht, ← getElem!_pos w.ends] at q
        refine ⟨_, 1, ?_, r ▸ q.1, r ▸ q.2, one_pos, by omega⟩
        rw [← len, ← List.length_map (f := (l1.rest.val[·]!)), List.getElem?_concat_length, k8 _ le_rfl, getElem!_pos left.ends.val]
    · have q := (List.forall₂_iff_get.1 ho.2).2 (a.val + j) (by omega) (ho.2.length_eq ▸ by omega)
      have r : (k.tests.val.flatMap fun t => t.lasts.val.map fun a => (n.val, a.place.val))[a.val + j]? = some (n.val, t.lasts.val[j].place.val) := by
        have la : ((k.tests.val.take i.val).flatMap fun t => t.lasts.val.map fun a => (n.val, a.place.val)).length = a.val := by
          simp only [k9, List.length_flatMap, List.length_map]
        rw [split, List.flatMap_append, List.getElem?_append_right (by omega), la, List.flatMap_cons, List.getElem?_append_left (by simp; omega)]
        simp [hj]
      simp only [List.get_eq_getElem, List.getElem_zip, (List.getElem_eq_iff _).2 r, (Ft.lasts.2 _ (List.getElem_mem hj)).1.2.2.1] at q
      refine ⟨opened.val[a.val + j]'(by omega), by simp [h2, h1, hj, List.slice], ?_⟩
      rw [tests, ← k9, getElem!_pos (v.drop a.val) _ (by simp; omega), List.getElem_drop]; exact q
    · rintro ⟨r, b'⟩ ⟨rfl, k⟩
      exact ⟨by cases z.1 <;> simp [Matches], k, rfl, rfl⟩
  obtain ⟨x, u', e1, rfl⟩ | ⟨_, u', e1, e2⟩ := then_some k1
  · refine spec_bind (told _ e1 b) ?_
    rintro ⟨_ | _, b'⟩ ⟨m, k, -⟩
    · exact m.elim
    · simp only [uncurry_apply_pair, branch_err, passed_on, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, m, k⟩)
  · refine spec_bind (told _ e1 ((tolds_grow c _ v _ u' y e2).trans_lt b)) ?_
    rintro ⟨_ | _, b'⟩ ⟨m, k, r1, r2⟩
    swap
    · exact m.elim
    have := opened.property
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨a', ha'⟩
    refine .inl ⟨_, rfl, u', e2, k, r1.trans k3, r2.trans k4, a2.trans k5, fun t' m q mq => (a3 q fun c => ?_).trans (k6.2 t' m q mq),
      by simp [a4, k7], fun j hj => by rw [a4, set_other (by omega), k8 j (by omega)], by
        rw [List.take_succ_eq_append_getElem hi, ← ht]; simp [ha', k9]⟩
    rw [split, List.map_append, List.map_cons] at rings
    exact (List.nodup_cons.1 (List.nodup_append.1 rings).2.1).1
      (List.mem_map.2 ⟨t', m, ((F t' (List.mem_of_mem_drop m)).place mq).2.symm.trans (Ft.place c).2⟩)

end Refine.SeedEngineFirm.Proof.Sheet.Run
