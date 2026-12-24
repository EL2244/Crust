import NistP.Small.Check.Expect
import NistP.SmallBase.Trace.Tie
import NistP.SmallBase.Check.ChainsMap
import NistP.Small.Extra.LiftMap
import NistP.Small.Extra.BatchMap
/-! # The expected trees commute with homomorphisms -/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ g} (H : SigHom S T φ g) (K : Consts)
include H

theorem f_map (n l) : g (f S n l) = f T n (l.map g) := H.call ..
theorem set_map (d) : φ (set S d) = set T (g d) := by simp [set, H.cast, f_map H]
theorem load_map (h) : g (load S K h) = load T K h := by simp [load, f_map H, H.call, H.inp, Function.comp_def]
theorem check_map (a b) : g (check S K a b) = check T K (g a) (g b) := by simp [check, f_map H, H.num]
theorem all_map : g (all S) = all T := H.num _
theorem wmul_map (a b) : g (wmul S K a b) = wmul T K (g a) (g b) := by simp [wmul, f_map H, H.num]
theorem reduce_map (a) : g (reduce S K a) = reduce T K (g a) := by simp [reduce, f_map H, H.num]
theorem bytes_map (a b) : (bytes S K a b).map g = bytes T K (g a) (g b) := by simp [bytes, H.call, H.num, Function.comp_def]
theorem digit_map (s u m j) : g (digit S s u m j) = digit T s (g u) m j := by simp [digit, H.call, H.num]
theorem signs_map (i k) : g (signs S K i k) = signs T K i (g k) := by simp [signs, f_map H, H.num]
theorem inverse_map (z) : g (inverse S K z) = inverse T K (φ z) := by simp [inverse, f_map H, H.num, H.get]
theorem opening_map : (opening S).map (fun x => (x.1, x.2.map g)) = opening T := by simp [opening, H.num]
theorem fine_map : (fine S).map (fun x => (x.1, x.2.map g)) = fine T := by simp [fine, all_map H]
theorem factor_map : factor T = both φ (factor S) := by simp [factor, both, H.toHom.mul, set_map H, H.inp]
theorem factorNeeds_map (b) : (factorNeeds S b).map (fun x => (x.1, x.2.map g)) = factorNeeds T b := by cases b <;> simp [factorNeeds, H.inp]
theorem nought_map : g (nought S) = nought T := by simp [nought, H.call, H.num]
theorem picks_map (i u) : picks T K i (g u) = (picks S K i u).map fun x => (x.1, g x.2) := by unfold picks; split <;> simp [digit_map H, H.call, H.num]
theorem starts_map (i) : starts T K i = (starts S K i).map fun x => (x.1, g x.2) := by unfold starts; split <;> simp [nought_map H]
theorem points_map (l : List (ℕ × δ)) : points T K (l.map fun x => (x.1, g x.2)) = (points S K l).map (both φ) := by
  simp only [points, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases K.apart <;> simp [both, H.cast, f_map H, H.inp, H.get, H.toHom.mul]
theorem looked_map (i k) : (looked S K i k).map (fun x => (x.1, x.2.map g)) = looked T K i (g k) := by
  simp only [looked, ← signs_map H, picks_map H, starts_map H, ← List.map_append]
  simp [found, List.map_flatMap, List.flatMap_map, H.inp]
theorem head_map (l) : head T (l.map (both φ)) = both φ (head S l) := by cases l <;> simp [head, both, H.toHom.zero]
theorem pair_map (h) : pair T h = both φ (pair S h) := by simp [pair, both, H.cast, H.inp]
theorem given_map (n) : given T K n = (given S K n).map (both φ) := by simp [given, both, H.cast, H.inp]
theorem sum_map (i k) : sum T K i (g k) = two φ (sum S K i k) := by
  simp only [sum, ← signs_map H, picks_map H, starts_map H, points_map H, head_map H, pair_map H, factor_map H, ← apply_ite (both φ), H.toHom.rowsSum, show ∀ p, (both φ p).1 = φ p.1 from fun _ => rfl, H.toHom.ladder, H.toHom.topSum, H.toHom.twoSums, ← apply_ite (two φ)]
  split_ifs <;> simp only [two, H.toHom.raise]
theorem under_map (i k y) : under T K i (g k) y = φ (under S K i k y) := by cases y <;> simp [under, sum_map H, two, both, H.toHom.dbl]
theorem multiple_map (i k y) : multiple T K i (g k) y = both g (multiple S K i k y) := by
  cases y <;> simp [multiple, sum_map H, under_map H, two, both, head, Ops.affine, Ops.raise, H.get, H.toHom.mul, H.toHom.dbl, set_map H, inverse_map H, H.num]
theorem multiple1 (i k y) : g (multiple S K i k y).1 = (multiple T K i (g k) y).1 := by rw [multiple_map H]; rfl
theorem multiple2 (i k y) : g (multiple S K i k y).2 = (multiple T K i (g k) y).2 := by rw [multiple_map H]; rfl
theorem guard_map (o i k y) : g (guard S K o i k y) = guard T K (g o) i (g k) y := by simp [guard, under_map H, f_map H, H.num, H.get]
theorem multipleNeeds_map (i k y) : (multipleNeeds S K i k y).map (fun x => (x.1, x.2.map g)) = multipleNeeds T K i (g k) y := by
  simp [multipleNeeds, under_map H, looked_map H, H.num, H.get, inverse_map H, factorNeeds_map H]
theorem digits_map (h o) : (digits S K h o).map g = digits T K h o := by simp [digits, digit_map H, f_map H, H.inp, H.num]

theorem coordinates_map (l) : (coordinates S l).map g = coordinates T (l.map (both φ)) := by simp [coordinates, List.map_flatMap, List.flatMap_map, both, H.get]
theorem entered_map : entered T = ((entered S).1.map φ, φ (entered S).2) := by simp only [entered, ← H.inp, ← set_map H, ← H.toHom.add, H.toHom.entry6]
theorem off_map : φ (off S) = off T := by simp [off, entered_map H, H.toHom.sub, set_map H, H.inp]
theorem offNeeds_map : (offNeeds S).map (fun x => (x.1, x.2.map g)) = offNeeds T := by simp [offNeeds, opening_map H, fine_map H, H.inp]
theorem state_map (l) : state T (l.map φ) = (state S l).map φ := by simp [state, ← H.toHom.zero, H.toHom.plane]
theorem left_map : left T K = (left S K).map φ := by unfold left; split <;> simp [entered_map H, set_map H, H.inp, H.toHom.add, H.toHom.mul]
theorem once_map (l) : once T K (l.map φ) = (once S K l).map g := by
  have e : ((l.map φ).getD 0 T.zero, (l.map φ).getD 1 T.zero) = both φ (l.getD 0 S.zero, l.getD 1 S.zero) := by simp [both, ← H.toHom.zero]
  unfold once
  split <;> simp only [state_map H, e, ← H.inp, ← set_map H, H.toHom.onceComb, H.toHom.windowComb, coordinates_map H, two, List.map_append, List.map_cons, List.map_nil]

omit H in
theorem onCurve_natural : Expected.Natural onCurve := fun H => by simp [onCurve, RTree.map, offNeeds_map H, H.get, off_map H]

omit H in
theorem writer_natural (i : ℕ) : Expected.Natural (writer · K i) := fun {_ _ _ _ S T φ g} H => by
  have e (r : _ × _ × _) : (SmallBase.state φ r).2.2 = φ r.2.2 := rfl
  simp only [writer, entered_map H, left_map H, state_map H, once_map H, H.toHom.keptComb, List.flatMap_map, e, ← inverse_map H, ← set_map H, H.toHom.affine, factor_map H, H.toHom.raised,
    ← apply_ite (List.map (both φ))]
  split <;> simp [RTree.map, List.map_flatMap, coordinates_map H, offNeeds_map H, factorNeeds_map H, off_map H, H.get, H.num]

theorem item_map (h i) : g (item S K h i) = item T K h i := by simp [item, f_map H, H.call, H.inp, Function.comp_def]
theorem held_map (d) : g (held S d) = held T (g d) := by simp [held, H.get, set_map H]
theorem checks_map (l : List δ) (o) : g (checks S K o l) = checks T K (g o) (l.map g) := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => simp only [checks, List.foldl_cons, List.map_cons] at ih ⊢; rw [ih, check_map H]
theorem halfOf_map (h i) : g (halfOf S K h i) = halfOf T K h i := by simp [halfOf, wmul_map H, item_map H, H.num]
theorem sums8_map (h) : sums8 T K h = (sums8 S K h).map (two φ) := by simp [sums8, ← halfOf_map H, sum_map H]
theorem unders_map (l y) : unders T (l.map (two φ)) y = ((unders S l y).1.map φ, φ (unders S l y).2) := by
  rw [unders, unders, ← H.toHom.cofactors]; cases y <;> simp [two, both, Function.comp_def]
theorem inverses_map (u : List α × α) : inverses T K (u.1.map φ, φ u.2) = (inverses S K u).map φ := by simp [inverses, H.toHom.mul, set_map H, inverse_map H]
theorem guard8_map (h z) : g (guard8 S K h z) = guard8 T K h (φ z) := by simp [guard8, f_map H, checks_map H, all_map H, item_map H, H.get, H.num, Function.comp_def]
theorem needs8_map (h z) : (needs8 S K h z).map (fun x => (x.1, x.2.map g)) = needs8 T K h (φ z) := by
  simp [needs8, H.get, H.num, inverse_map H, opening_map H, List.map_flatMap, item_map H, looked_map H, halfOf_map H]
theorem stored_map (o l) : (stored S K o l).map (fun x => (x.1, x.2.map g)) = stored T K (g o) (l.map g) := by simp [stored, H.num]
theorem stores_map (o) (l : List δ) : (l.flatMap (bytes S K o)).map g = (l.map g).flatMap (bytes T K (g o)) := by simp [List.map_flatMap, List.flatMap_map, bytes_map H]
theorem points8_map (l w) : (points8 S K l w).map g = points8 T K (l.map (two φ)) (w.map φ) := by
  simp [points8, List.map_flatten, List.map_zipWith, List.zipWith_map, two, both, H.get, H.toHom.mul, set_map H, H.num]
theorem nonce_map (i) : g (nonce S K i) = nonce T K i := by rw [nonce, nonce, held_map H, item_map H]
theorem product_map : ∀ i, g (product S K i) = product T K i
  | 0 => nonce_map H ..
  | i + 1 => by rw [product, product, wmul_map H, product_map i, nonce_map H]
theorem halfInverse_map : g (halfInverse S K) = halfInverse T K := by simp [halfInverse, allNonces, f_map H, H.num, product_map H]
theorem rest_map : ∀ i, g (rest S K i) = rest T K i
  | 0 => by simp [rest, reduce_map H, f_map H, halfInverse_map H]
  | i + 1 => by rw [rest, rest, wmul_map H, rest_map i, nonce_map H]
theorem xs8_map (l w) : (xs8 S l w).map g = xs8 T (l.map (two φ)) (w.map φ) := by simp [xs8, List.map_zipWith, List.zipWith_map, two, both, H.get, H.toHom.mul]
theorem dr8_map (i) : g (dr8 S K i) = dr8 T K i := by rw [dr8, dr8, wmul_map H, item_map H, H.num]
theorem a8_map (x i) : g (a8 S K x i) = a8 T K (g x) i := by simp [a8, f_map H, wmul_map H, dr8_map H, reduce_map H, H.get, H.cast, H.inp]
theorem b8_map (x i) : g (b8 S K x i) = b8 T K (g x) i := by unfold b8; split <;> simp [wmul_map H, reduce_map H, a8_map H, held_map H, product_map H]
theorem s8_map (x i) : g (s8 S K x i) = s8 T K (g x) i := by rw [s8, s8, wmul_map H, b8_map H, rest_map H]
theorem signing_map (xs o N) : (signing S K xs o N).map g = signing T K (xs.map g) (g o) (N.map fun x => (x.1, x.2.map g)) := by
  have e (i : ℕ) : (xs.map g).getD i (T.num 0) = g (xs.getD i (S.num 0)) := by rw [← H.num]; simp [List.getD_eq_getElem?_getD]
  unfold signing signNeeds
  simp only [e]
  simp [RTree.map, stored_map H, stores_map H, f_map H, H.num, checks_map H, List.map_flatMap, product_map H, halfInverse_map H, allNonces, bytes_map H, List.flatMap_assoc,
    item_map H, nonce_map H, s8_map H, dr8_map H, a8_map H, b8_map H, rest_map H, reduce_map H, held_map H, -List.flatMap_reverse, -List.getD_eq_getElem?_getD]
omit H in
theorem keys8_natural : Expected.Natural (keys8 · K) := fun H => by
  simp only [keys8, sums8_map H, unders_map H, inverses_map H, ← points8_map H, ← guard8_map H, ← needs8_map H]
  simp [RTree.map, stored_map H, stores_map H, f_map H, H.num]
omit H in
theorem signs8_natural : Expected.Natural (signs8 · K) := fun H => by
  simp only [signs8, sums8_map H, unders_map H, inverses_map H, ← xs8_map H, ← guard8_map H, ← needs8_map H, signing_map H]
omit H in
theorem digests8_natural (n) : Expected.Natural (digests8 · K n) := fun H => by
  simp [digests8, digestAt, RTree.map, fine_map H, f_map H, all_map H, List.map_flatMap, reduce_map H, held_map H, H.num, H.call, H.inp, Function.comp_def]

omit H in
theorem onceFrom_map {α β} {A : Ops α} {B : Ops β} {f} (H : Hom A B f) (ps x) : B.onceFrom (ps.map (·.map f)) (f x) = ((A.onceFrom ps x).1.map (both f), two f (A.onceFrom ps x).2) := by
  have z : [((B.zero, B.zero), f x)] = [((A.zero, A.zero), x)].map (over f) := by simp [over, both, H.zero]
  have m (a b) : [both f a, both f b] = [a, b].map (both f) := rfl
  simp only [Ops.onceFrom, H.exits, z, ← List.map_append, H.common3, SmallBase.state, ← List.map_take, H.nth, m, H.made]
  cases A.made _ _ _
  · simp [two, Ops.nth, both, H.zero]
  · simp [lists, H.nth, two]
omit H in
theorem share_map {α β} {A : Ops α} {B : Ops β} {f} (H : Hom A B f) (c n b p) : B.share c n b (p.map f) = (A.share c n b p).map (·.map f) := by
  cases b <;> simp [Ops.share, H.chain, H.double, H.doubles]
omit H in
open Whole in
theorem whole_map (r : Whole) (div) {U : Sig α δ} (H : SigHom U T φ g) : (r.key U K div).map g = r.key T K div ∧ (r.shared U K div).map g = r.shared T K div ∧ (r.sign U K div).map g = r.sign T K div := by
  have c (a j) : g (r.coordinate U K a j) = r.coordinate T K (a.map g) j := by simp [coordinate, f_map H, H.num, H.call]
  have o (a) : (r.inverted U K a).1 = (r.inverted T K (a.map g)).1 ∧ (r.inverted U K a).2.map g = (r.inverted T K (a.map g)).2 := by simp [inverted, H.num, c]
  have q (k a) : g (r.guard U K k a) = r.guard T K (g k) (a.map g) := by simp [Whole.guard, f_map H, H.num, c]
  have d (a) : g (r.divisor U K a) = r.divisor T K (a.map g) := by unfold divisor; split <;> simp [H.get, H.toHom.mul, set_map H, c]
  have a (a) : g (r.affine U K div a).1 = (r.affine T K div (a.map g)).1 ∧ g (r.affine U K div a).2 = (r.affine T K div (a.map g)).2 := by
    unfold affine; split_ifs <;> simp [H.get, H.toHom.mul, set_map H, f_map H, c, o]
  have x (b) : g (r.abscissa U K div b) = r.abscissa T K div (b.map g) := by unfold abscissa; split <;> simp [f_map H, c, d, a]
  have n (a) : (r.needs U K div a).map (fun x => (x.1, x.2.map g)) = r.needs T K div (a.map g) := by simp [Whole.needs, H.num, H.call, f_map H, c, o, d, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩ <;> cases div <;>
    simp [key, shared, Whole.sign, RTree.map, f_map H, set_map H, load_map H, check_map H, all_map H, bytes_map H, opening_map H, wmul_map H, reduce_map H, factor_map H, both, H.num, H.inp, H.get, H.call, H.toHom.mul, q, a, x, n, c, d]

theorem lies_map : g (lies S) = lies T := by simp [lies, away, f_map H, all_map H, H.num, H.get, H.toHom.sub, H.toHom.add, H.toHom.mul, H.toHom.one, set_map H, H.inp]
theorem pointCheck_map : (pointCheck S).map g = pointCheck T := by simp [pointCheck, RTree.map, f_map H, lies_map H, opening_map H, liesNeeds, H.inp]
theorem idle_map : (idle S).map g = idle T := by simp [idle, RTree.map, f_map H, all_map H, fine_map H]
theorem routineSum_map : (routineSum S K).map g = routineSum T K := by
  have r (n h a) : raisedBy T K n h (a.map g) = two φ (raisedBy S K n h a) := by cases h <;> simp [raisedBy, two, both, H.toHom.mul, H.toHom.add, set_map H, f_map H, H.num, H.call]
  have q (n a) : (raisedNeeds S K n a).map (fun x => (x.1, x.2.map g)) = raisedNeeds T K n (a.map g) := by simp [raisedNeeds, List.map_flatMap, f_map H, H.num, H.call]
  have l (a b z) : T.adds false [(both φ a, both φ b)] [both φ z] = _ := H.toHom.adds false [(a, b)] [z]
  have a1 : [all T, reduce T K (f T "add" [T.inp 12, T.inp 12])] = [all S, reduce S K (f S "add" [S.inp 12, S.inp 12])].map g := by simp [all_map H, reduce_map H, f_map H, H.inp]
  have a2 : [all T, reduce T K (f T "add" [T.inp 11, T.inp 11]), T.inp 16, T.inp 17, T.inp 18] = [all S, reduce S K (f S "add" [S.inp 11, S.inp 11]), S.inp 16, S.inp 17, S.inp 18].map g := by
    simp [all_map H, reduce_map H, f_map H, H.inp]
  simp only [routineSum, a1, a2, r, ← q, two, H.toHom.raise, l, head_map H]
  simp [RTree.map, f_map H, all_map H, H.get, both, H.num, H.inp]

theorem times_map (i y) : (times S K i y).map g = times T K i y := by
  cases y <;> simp [times, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, bytes_map H, H.num, opening_map H, guard_map H, multipleNeeds_map H, multiple1 H, multiple2 H]

theorem digitIn_map (u a b) : g (digitIn S u a b) = digitIn T (g u) a b := by simp [digitIn, H.call, H.num, f_map H]
theorem windowPicks_map (k) : windowPicks T K (g k) = (windowPicks S K k).map fun x => (x.1, g x.2) := by simp [windowPicks, digitIn_map H, f_map H, H.inp]
theorem squared_map (k) : g (squared S K k) = squared T K (g k) := by simp [squared, wmul_map H, f_map H, H.num, H.inp]
theorem choice_map (k) : choice T K (g k) = (choice S K k).map fun x => (x.1, g x.2) := by
  unfold choice; split <;> simp [digitIn_map H, f_map H, H.num, H.call, H.inp, reduce_map H, squared_map H]
theorem windowed_map (k) : windowed T K (g k) = both φ (windowed S K k) := by
  simp only [windowed, windowPicks_map H, choice_map H, points_map H, pair_map H, H.toHom.nth, show ∀ p, (both φ p).2 = φ p.2 from fun _ => rfl, H.toHom.windowSum]
theorem byMethod_map : (byMethod S K).map g = byMethod T K := by
  have n (k) : found T K (windowPicks T K (g k) ++ choice T K (g k)) = (found S K (windowPicks S K k ++ choice S K k)).map fun x => (x.1, x.2.map g) := by
    simp only [windowPicks_map H, choice_map H, ← List.map_append]
    simp [found, List.map_flatMap, List.flatMap_map, H.inp]
  simp only [byMethod, ← H.num K.half, ← load_map H, ← wmul_map H, windowed_map H, n, ← squared_map H]
  cases K.chain.selected <;> simp [RTree.map, both, f_map H, check_map H, all_map H, bytes_map H, H.num, opening_map H, H.get, inverse_map H, set_map H, H.toHom.mul]
theorem windowTables_map : (windowTables S K).map g = windowTables T K := by
  have e : ([40, 41, 42, 43].map fun h => T.cast (T.inp h)) = ([40, 41, 42, 43].map fun h => S.cast (S.inp h)).map φ := by simp [H.cast, H.inp]
  have t (l) : tablesOf T K (l.map φ) = SmallBase.state φ (tablesOf S K l) := by
    have e : ((l.map φ).getD 0 T.zero, (l.map φ).getD 1 T.zero) = both φ (l.getD 0 S.zero, l.getD 1 S.zero) := by simp [both, ← H.toHom.zero]
    have n : (T.entry6 ((l.map φ).getD 0 T.zero) ((l.map φ).getD 1 T.zero)).1 = (S.entry6 (l.getD 0 S.zero) (l.getD 1 S.zero)).1.map φ := by
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, H.toHom.entry6]
    simp only [tablesOf, e, n, ← H.inp, ← set_map H, ← apply_ite (List.map φ), state_map H, H.toHom.windowTables, H.toHom.onceComb, H.toHom.windowComb]
    split_ifs <;> rfl
  simp only [windowTables, e, t]
  simp [RTree.map, SmallBase.state, fine_map H, f_map H, all_map H, H.inp, coordinates_map H]
theorem timesKey_map : (timesKey S K).map g = timesKey T K := by
  have r (n h a) : raisedBy T K n h (a.map g) = two φ (raisedBy S K n h a) := by cases h <;> simp [raisedBy, two, both, H.toHom.mul, H.toHom.add, set_map H, f_map H, H.num, H.call]
  have q (n a) : (raisedNeeds S K n a).map (fun x => (x.1, x.2.map g)) = raisedNeeds T K n (a.map g) := by simp [raisedNeeds, List.map_flatMap, f_map H, H.num, H.call]
  have a2 : [all T, reduce T K (f T "add" [T.inp 11, T.inp 11]), T.inp 16, T.inp 17, T.inp 18] = [all S, reduce S K (f S "add" [S.inp 11, S.inp 11]), S.inp 16, S.inp 17, S.inp 18].map g := by
    simp [all_map H, reduce_map H, f_map H, H.inp]
  simp only [timesKey, a2, r, ← q, two]
  simp [RTree.map, f_map H, all_map H, fine_map H, H.get, both, H.num, H.inp]

namespace Batch
theorem bytes'_map (h n) : g (bytes' S h n) = bytes' T h n := by simp [bytes', f_map H, H.call, H.inp, Function.comp_def]
theorem done_map : g (done S) = done T := by simp [done, f_map H, all_map H]
theorem pairs_map (h n) : pairs T h n = (pairs S h n).map (both φ) := by simp [pairs, pair_map H]
theorem next_map (a) : g (next S a) = next T (g a) := by simp [next, f_map H, H.num]
theorem ranged_map : ∀ j, g (ranged S K j) = ranged T K j
  | 0 => all_map H
  | j + 1 => by simp [ranged, f_map H, ranged_map j, next_map H, load_map H, H.num]
theorem inverting_map (z) : (inverting S K z).map (fun x => (x.1, x.2.map g)) = inverting T K (φ z) := by simp [inverting, H.num, H.get, inverse_map H]
theorem affine_map (c i) : T.affine (SmallBase.state φ c) (φ i) = (S.affine c i).map (both φ) := by simp [Ops.affine, Ops.raise, SmallBase.state, both, H.toHom.mul]
theorem heads_map (n) : (heads S K n).map g = heads T K n := by
  have e : ((List.range (7 * n)).map fun j => (set T (load T K (100 + 2 * j)), set T (load T K (100 + (2 * j + 1))))) =
    ((List.range (7 * n)).map fun j => (set S (load S K (100 + 2 * j)), set S (load S K (100 + (2 * j + 1))))).map (both φ) := by simp [both, set_map H, load_map H]
  simp only [heads, e, H.toHom.twiceY, H.toHom.heads, show ∀ c, (SmallBase.state φ c).2.2 = φ c.2.2 from fun _ => rfl, ← inverse_map H, ← H.inp, ← set_map H, pair_map H,
    show ∀ p, (both φ p).1 = φ p.1 from fun _ => rfl, show ∀ p, (both φ p).2 = φ p.2 from fun _ => rfl, H.toHom.offAll, affine_map H]
  simp [RTree.map, fine_map H, inverting_map H, done_map H, coordinates_map H, load_map H, Function.comp_def, both, H.toHom.mul]
theorem sums_map (ps) : (sums S K ps).map g = sums T K (ps.map (two φ)) := by
  simp only [sums, H.toHom.gaps, H.toHom.ends, ← inverse_map H, ← set_map H, H.toHom.row]
  simp [RTree.map, fine_map H, inverting_map H, done_map H, coordinates_map H, H.get, H.toHom.mul, H.cast, H.inp]
theorem tree_map (i) : (tree S K i).map g = tree T K i := by
  unfold tree; dsimp only; split
  · simp [range', RTree.map, ranged_map H, f_map H, next_map H, load_map H]
  · simp [weigh, RTree.map, fine_map H, done_map H, bytes'_map H, load_map H, f_map H, wmul_map H, reduce_map H, H.num, H.inp]
  · simp [opens, RTree.map, fine_map H, opening_map H, done_map H, coordinates_map H, both, H.toHom.zero, H.toHom.one]
  · exact heads_map H ..
  · simp [signs, RTree.map, fine_map H, done_map H, H.call, H.num, H.inp, Function.comp_def]
  · rw [row, row, sums_map H, pairs_map H, pairs_map H, List.zip_map]; rfl
  · simp [join, pair_map H, pairs_map H, H.toHom.twiceY, H.toHom.chainUp, RTree.map, fine_map H, done_map H, coordinates_map H, two]
  · simp [closes, RTree.map, fine_map H, done_map H, coordinates_map H, pair_map H]
  · simp [stow, RTree.map, fine_map H, done_map H, bytes_map H, f_map H, all_map H, H.inp, H.num]
  · rw [entries, entries, sums_map H, pairs_map H, H.toHom.halves]
end Batch
theorem openPair_map : (openPair S K).map g = openPair T K := by
  simp [openPair, raisedNeeds, RTree.map, List.map_flatMap, f_map H, all_map H, fine_map H, reduce_map H, H.num, H.inp, H.call, Function.comp_def]
theorem openSum_map : (openSum S K).map g = openSum T K := by
  have r (h) : jacobian T h = two φ (jacobian S h) := by simp [jacobian, two, both, H.toHom.mul, H.toHom.add, set_map H, H.inp]
  have l (a b z) : T.adds false [(both φ a, both φ b)] [both φ z] = _ := H.toHom.adds false [(a, b)] [z]
  simp only [openSum, r, two, H.toHom.raise, l, head_map H]
  simp [RTree.map, f_map H, all_map H, H.get, both, H.num, H.inp]

omit H in
theorem natural (i : ℕ) : Expected.Natural (program · K i) := fun {_ _ _ _ S T φ g} H => by
  unfold program
  split
  iterate 2
    split_ifs <;> first | exact (whole_map K _ _ H).1 | exact (whole_map K _ _ H).2.1 | exact byMethod_map H K | skip
    simp [times, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, bytes_map H, H.num, opening_map H, guard_map H, multipleNeeds_map H, multiple1 H, multiple2 H]
  · split; · exact (whole_map K _ _ H).2.2
    simp [sign, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, reduce_map H, bytes_map H, H.num, H.inp, opening_map H, guard_map H, multipleNeeds_map H, multiple1 H]
  · simp [scalars, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, reduce_map H, H.num, H.inp, opening_map H, H.get, H.toHom.zero, H.toHom.one]
  · cases e : K.top <;> simp [e, prepared, RTree.map, f_map H, all_map H, fine_map H, digits_map H, nought_map H]
  · simp only [preparedSum, pair_map H, given_map H, H.toHom.rowsSum, H.toHom.topSum, ← apply_ite (two φ)]
    simp [RTree.map, f_map H, all_map H, fine_map H, H.get, both, two]
  · simp only [onceKey, ← H.inp 11, sum_map H, ← looked_map H]
    simp [RTree.map, f_map H, all_map H, fine_map H, H.get, both, two]
  · have l (a b z) : T.adds false [(both φ a, both φ b)] [both φ z] = _ := H.toHom.adds false [(a, b)] [z]
    simp only [onceG, pair_map H, given_map H, H.toHom.rowsSum, two, H.toHom.raise, l, head_map H]
    simp [RTree.map, f_map H, all_map H, H.get, both, H.num, H.toHom.sub]
  · simp [curveTest, RTree.map, f_map H, all_map H, offNeeds_map H, H.get, off_map H, left_map H, H.toHom.zero, H.toHom.one]
  · have e : ([40, 41, 42, 43].map fun h => T.cast (T.inp h)) = ([40, 41, 42, 43].map fun h => S.cast (S.inp h)).map φ := by simp [H.cast, H.inp]
    simp only [onceComb, e, once_map H]
    simp [RTree.map, fine_map H, f_map H, all_map H, H.inp]
  · simp [onceDigits, RTree.map, f_map H, all_map H, fine_map H, digits_map H, nought_map H]
  · simp [times, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, bytes_map H, H.num, opening_map H, guard_map H, multipleNeeds_map H, multiple1 H, multiple2 H]
  · unfold bothDigits; split <;> simp [halve, RTree.map, f_map H, all_map H, fine_map H, digits_map H, nought_map H, wmul_map H, H.num, H.inp]
  · simp only [bothSum, ← H.inp (if _ then _ else _), ← signs_map H, picks_map H, points_map H, pair_map H, given_map H, H.toHom.bothSum, H.toHom.bothWindows, ← apply_ite (two φ), ← looked_map H]
    simp [RTree.map, f_map H, all_map H, fine_map H, H.get, both, two]
  · split; · exact openSum_map H K
    split; exacts [routineSum_map H K, idle_map H]
  · split; exacts [pointCheck_map H, idle_map H]
  · split; exacts [idle_map H, windowTables_map H K]
  · split; · exact openPair_map H K
    split; exacts [timesKey_map H K, idle_map H]
  · simp [times, RTree.map, f_map H, load_map H, check_map H, all_map H, wmul_map H, bytes_map H, H.num, opening_map H, guard_map H, multipleNeeds_map H, multiple1 H, multiple2 H]
  · exact keys8_natural K H
  · exact signs8_natural K H
  · exact digests8_natural K _ H
  iterate 4 exact Lift.tree_map H ..
  iterate 12 exact Batch.tree_map H ..
  · have e : (List.range 7).map (stashed T) = ((List.range 7).map (stashed S)).map (·.map φ) := by
      simp only [List.map_map]; exact List.map_congr_left fun i _ => by simp only [stashed, Function.comp, ← state_map H, List.map_map]; simp [Function.comp_def, H.cast, H.inp]
    simp only [bases, e, ← H.inp, ← set_map H, onceFrom_map H.toHom, coordinates_map H, two, RTree.map, List.map_append, List.map_cons, List.map_nil, fine_map H, f_map H, all_map H]
  · simp [halves, RTree.map, f_map H, all_map H, fine_map H, digits_map H, nought_map H]
  · have e : spans T K = (spans S K).map fun x => (x.1, g x.2) := by simp [spans, digit_map H, f_map H, H.inp, H.num]
    simp only [halvesSum, e, points_map H, pair_map H, given_map H, H.toHom.bothSum]
    simp [RTree.map, f_map H, all_map H, fine_map H, H.get, both, two, found, List.map_flatMap, List.flatMap_map, H.inp]
  · simp [equal, RTree.map, f_map H, all_map H, fine_map H, H.get, H.inp, H.cast, set_map H, H.toHom.mul, H.toHom.sub, H.toHom.add, H.toHom.dbl]
  · have l (a b z) : T.adds false [(both φ a, both φ b)] [both φ z] = _ := H.toHom.adds false [(a, b)] [z]
    simp only [onceAll, pair_map H, given_map H, H.toHom.rowsSum, two, H.toHom.raise, l, head_map H]
    simp [RTree.map, f_map H, all_map H, H.get, both, H.num, H.toHom.sub]
  · simp [compare, RTree.map, f_map H, all_map H, fine_map H, H.get, H.inp, H.cast, set_map H, H.toHom.mul, H.toHom.sub]
  · simp [curveTest, RTree.map, f_map H, all_map H, offNeeds_map H, H.get, off_map H, left_map H, H.toHom.zero, H.toHom.one]
  split
  · have e : ([40, 41, 42, 43].map fun h => T.cast (T.inp h)) = ([40, 41, 42, 43].map fun h => S.cast (S.inp h)).map φ := by simp [H.cast, H.inp]
    have z (l : List _) (i) : (l.map φ).getD i T.zero = φ (l.getD i S.zero) := by simp [← H.toHom.zero]
    simp only [piece, e, z, H.toHom.entry6, ← apply_ite (List.map φ), state_map H, share_map H.toHom]
    simp [RTree.map, f_map H, all_map H, fine_map H, H.get, List.map_flatMap, List.flatMap_map, Plane.map, H.toHom.add]
  · simp [compare, RTree.map, f_map H, all_map H, fine_map H, H.get, H.inp, H.cast, set_map H, H.toHom.mul, H.toHom.sub]

end NistP.Small.Expect
