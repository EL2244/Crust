import NistP.Small.Prep.Builds
import NistP.Small.Text.Kernel
import NistP.Small.Tables
import NistP.Small.Check.Pairs
/-! # prepare_key and prepare_peer over the assembly (statement and soundness of the check) -/
namespace NistP.Small.Prep
variable [Routines]
open Classical Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Inv
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The results o for the point (x, y): on the curve, status 0, a key or peer that counts as valid, the point kept in a key, and tables that meet the premises of
verify_prepared (i = 0) or ecdh_prepared (i = 3, with the seed kept); else status 1, one that does not count, and zeros where a peer keeps its seed. -/
def Prepared (C : Curve) (X : Format C.p) (D : Dump) (i : ℕ) (x y seed : Bytes) (o : List W) : Prop :=
  let n := Seam.words D i
  if ∃ P, Names C x y P then o.getD (n + 18) 0 = 0 ∧ o.getD (n + 17) 0 ≠ 0 ∧
    (i = 0 → ∀ j < 2 * C.bytes, (o.getD (n + j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 = (values (x ++ y)).getD j 0) ∧
    (i ≠ 0 → ∀ g ∈ Dump.bytesGiven n 5 32, g.Holds X (fun _ => values seed) o) ∧
    ∃ P ι, Names C x y P ∧ (if i = 0 then HasPublic C D.consts ι 400 P else HasComb D.consts 3 ι P ∧ ι 12 = [factorFor true seed]) ∧
      ∀ g ∈ tablesGiven D i, g.Holds (Seam.flat X D.form.limbs) ι o
  else o.getD (n + 18) 0 = 1 ∧ o.getD (n + 17) 0 = 0 ∧ (i ≠ 0 → ∀ j < 4, o.getD (n + j) 0 = 0)

/-- With the functions Y outside the text, the call ends for all points and all that the storage and the work area held. -/
def PreparesWith (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (i : ℕ) : Prop :=
  ∀ ι (x y seed : Bytes), ι 3 = values x → ι 4 = values y → ι 5 = values seed → x.length = C.bytes → y.length = C.bytes → seed.length = 32 →
    ∀ m args w, P.Loaded m → Sym.Ins m (entry D i).objs (entry D i).params args w → ((entry D i).params.zip args).Pairwise (PairOk (entry D i)) →
      (∀ g ∈ pointGiven D, g.Holds X ι w) → (∀ g ∈ Dump.bytesGiven (seedAt D i) 5 32, g.Holds X ι w) → ∃ o, Edge.Call P Y (entry D i).name args m ((entry D i).Gives m args o) ∧ Prepared C X D i x y seed o

/-- The same, where the functions outside do what the runs of the writer do. -/
def Prepares (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (i : ℕ) : Prop :=
  ∀ Y h control, Serving Y D i h control → Builds C X D i h → PreparesWith Y C X D P i

variable {F : Calls} {σ : ℕ → W}


theorem site_sat {parts l f} (S : ∀ i x, parts.get i = some x → Sats F σ x) (h : ((sitesAt parts l).lookup f).isSome) :
    ∀ j < 1 + memoryWords, σ ((site (sitesAt parts l) f).1 + j) = (F.fn f ((site (sitesAt parts l) f).2.map (·.eval σ))).getD j 0 := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
  rw [site, e]
  obtain ⟨x, -, q⟩ := List.mem_filterMap.1 (show (f, v) ∈ sitesAt parts l by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])
  have k : Sats F σ (((parts.get x.1).getD []).drop x.2) := Sats.drop (by cases q : parts.get x.1; exact nofun; exact S _ _ q) _
  split at q <;> [skip; cases q]
  rename_i i g a w _ z
  cases c : Nat.beq w (1 + memoryWords) <;> simp only [c, cond_true, cond_false, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at q
  obtain ⟨rfl, rfl⟩ := q
  cases Nat.eq_of_beq_eq_true c
  exact (z ▸ k) _ (.head _)

theorem linked_get {a b} (h : linked a b = true) : ∀ c ∈ cells, b.getD (1 + c) (.c 0) = .n (a + (1 + c)) := fun c hc => by
  simp only [linked, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨_, h1⟩, _, h2⟩ := h
  simp only [cells, List.mem_append, List.mem_range'_1] at hc
  generalize slot 17 = p, fieldAt = q, memoryWords = m at *
  rcases hc with hc | hc
  · have := (eat_some h1).2 (c - p) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, shifted, show 1 + p + (c - p) = 1 + c by omega] at this ⊢
    rw [this]; congr 1; omega
  · have := (eat_some h2).2 (c - q) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, shifted, show 1 + q + (c - q) = 1 + c by omega] at this ⊢
    rw [this]; congr 1; omega

theorem spread_eval (n) (hn : n ≤ 136) (x : List W) : ∀ j < n, (((spread n).eval F x).getD j 0).toNat = (x.getD (j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 := fun j hj => by
  have S := Seam.sat_map _ (fun _ => rfl) _ _ ((spread n).nodes_sat F x (Seam.wf_map (n := 17) _ _ _ le_rfl fun j hj => by
    have := List.mem_range.1 hj; simp [Stmt.atoms, Atom.lt]; omega)) j (by simpa using hj)
  simp only [List.getElem_range, Stmt.Sat] at S
  rw [show (spread n).eval F x = seg ((spread n).nodes F.fn x) 17 n from nodes_eval .., seg_getD hj]
  erw [S, ← Fn.nodes_in F (spread n) x (j / 8) (by show _ < 17; omega)]
  simp only [catEval, catNat, Atom.eval, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, mul_zero, add_zero]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))

theorem world {P T} {l : List Fn} {U : Table} {jobs i Y h control} (hU : T ++ l.map some = U) (c : Text.Units P T jobs) (w : wfTable 0 U = true) (out : ∀ u ∈ outsides D U.length i, (P.funcs.lookup u.name).isNone) (S : Serving Y D i h control) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ Gives F U ∧ Gives F T ∧ (∀ u ∈ jobs.map (·.sum) ++ outsides D U.length i, u.Holds P Y F) ∧ ∀ k, F.fn (U.length + 1 + k) = h k := by
  let B : Calls := ⟨fun i x => if i = U.length then [control] else h (i - (U.length + 1)) x, fun _ _ => True⟩
  have M := Sym.Means.of (close_implements B _ w)
  have op (j) (hj : U.length ≤ j) : (total (close B 0 U)).fn j = B.fn j := (close_open B _ j fun g k => by rw [List.getElem?_eq_none hj] at k; cases k).1
  generalize total _ = F at M op
  have hk (k) : F.fn (U.length + 1 + k) = h k := by rw [op _ (by omega)]; funext x; simp only [B]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have GT : Gives F T := fun j g e => M.2 j g (by
    have lt : j < T.length := by by_contra c; simp [fnAt, List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [← hU, fnAt, List.getElem?_append_left lt])
  refine ⟨F, M.1, M.2, GT, fun u hu => ?_, hk⟩
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu; exact c.2 F ⟨M.1, GT⟩ Y q hq
  have no := Option.isNone_iff_eq_none.1 (out u hu)
  rcases List.mem_cons.1 hu with rfl | hu
  · exact S.2.holds (fun x => by rw [op _ le_rfl]; exact if_pos rfl) no
  · obtain ⟨k, lt, rfl⟩ := List.mem_map.1 hu
    exact (S.1 k (List.mem_range.1 lt)).holds (fun x => by rw [hk]) no

theorem entries_set (k s t i) : entries { D with constants := k } s t i = entries D s t i := rfl
theorem sizes_set (k i) : sizes { D with constants := k } i = sizes D i := rfl
theorem dumpOk_set (k i) : dumpOk { D with constants := k } i = dumpOk D i := rfl

/-- The tables, from their entries. -/
theorem tables_hold {R : ℕ} (ok : D.Ok C R) {i split} (hi : i = 0 ∨ i = 1 ∨ i = 3) (c : dumpOk D i) (hv : Seam.Halves X D split) {P r f} (hf : f < C.p) (w : Spread C D.consts (if i = 3 then f else 1) i P r) {o : List W}
    (e : ∀ q ∈ Seam.places D i, X.rep 0 (Seam.entry D split i o q) ((r.getD (rank D i q) []).headD 0 : ℕ)) :
    ∃ ι, (if i = 0 then HasPublic C D.consts ι 400 P else HasComb D.consts i ι P ∧ ι 12 = [f]) ∧ ∀ g ∈ tablesGiven D i, g.Holds (Seam.flat X D.form.limbs) ι o := by
  simp only [dumpOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨-, c0, c2⟩, c1⟩, -⟩, -⟩, c⟩ := c
  have wr := ok.writable i (by omega)
  have len (m) (hm : m < (D.comb i).shape.count + (D.comb i).shape.starts) (h) : (halfOf (D.comb i).shape false r m h).length = if m = (D.comb i).shape.count then 1 else Seam.size D i m := by
    have := (c m hm).1.1; split at this <;> simp [halfOf, *]
  have mem (m) (hm : m < (D.comb i).shape.count + (D.comb i).shape.starts) (h) (hh : h < 2) (j) (hj : j < (halfOf (D.comb i).shape false r m h).length) : (m, j, h) ∈ Seam.places D i := by
    rw [len m hm] at hj
    split at hj <;> rename_i q
    · rw [q, show j = 0 by omega]; exact Seam.mem_start (by omega) (by unfold SmallBase.Shape.starts at hm; split at hm <;> omega) hh
    · exact Seam.mem_places (by unfold SmallBase.Shape.starts at hm; split at hm <;> omega) hj hh
  have ent (m) (hm : m < (D.comb i).shape.count + (D.comb i).shape.starts) (h) (hh : h < 2) (j) (hj : j < (halfOf (D.comb i).shape false r m h).length) :
      X.rep 0 (Seam.entry D split i o (m, j, h)) ((halfOf (D.comb i).shape false r m h).getD j 0 : ℕ) := by
    have := e _ (mem m hm h hh j hj)
    rw [List.getD_eq_getElem _ _ hj]
    simpa only [halfOf, List.getElem_map, List.getElem_range, rank] using this
  obtain rfl | hi := hi
  · refine ⟨fun a => halfOf (D.comb 0).shape false r ((a - 400) / 2) (a % 2),
      (if_pos rfl).mpr (Written.public (h := w) (a := 400) (ok.of false) wr (by decide) fun m _ => ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩), fun g hg => ?_⟩
    simp only [tablesGiven, if_true, Seam.publicGiven, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨⟨key, hk, j, hj, rfl⟩, hg⟩ := hg
    obtain rfl : key = 1 := by have : 400 ≤ 300 + 100 * key + j := of_decide_eq_true hg; omega
    have hm : j / 2 < (D.comb 0).shape.count + (D.comb 0).shape.starts := by rw [show (D.comb 0).shape.starts = 1 from if_pos (ok.of false).joins.1]; omega
    have k : 2 ^ (Seam.read D (j / 2)).log2 = Seam.read D (j / 2) := by
      have := (c _ hm).1.1; unfold Seam.read; split at this <;> simp [*, show Nat.log2 1 = 0 from rfl]
    have h2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [Given.Holds, Format.has, Seam.flat, Nat.le_add_right, if_true, if_neg (show 1000 + Seam.read D (j / 2) ≠ 0 by omega), Nat.add_sub_cancel_left,
      show (300 + 100 * 1 + j - 400) / 2 = j / 2 by omega, show (300 + 100 * 1 + j) % 2 = j % 2 by omega]
    refine ⟨(len _ hm _).le, fun e he => ?_⟩
    have := ent _ hm _ h2 e he
    rw [len _ hm, ← Seam.read, ← k] at he
    simp only [Seam.halfAt, List.map_flatMap, List.map_add_range', Seam.chunk_words _ _ _ _ e he]
    simpa only [Seam.entry, Seam.cells, ne_eq, not_true, and_false, if_false, if_true, c1, Nat.zero_add, Nat.add_assoc] using this
  · have i0 : i ≠ 0 := by omega
    have e (m) : (fun a => if a = 12 then [f] else halfOf (D.comb i).shape false r ((a - 100) / 2) (a % 2)) (100 + 2 * m) = halfOf (D.comb i).shape false r m 0 ∧
        (fun a => if a = 12 then [f] else halfOf (D.comb i).shape false r ((a - 100) / 2) (a % 2)) (101 + 2 * m) = halfOf (D.comb i).shape false r m 1 := by
      simp only [if_neg (show 100 + 2 * m ≠ 12 by omega), if_neg (show 101 + 2 * m ≠ 12 by omega)]; exact ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩
    refine ⟨fun a => if a = 12 then [f] else halfOf (D.comb i).shape false r ((a - 100) / 2) (a % 2), (if_neg i0).mpr ⟨?_, rfl⟩, ?_⟩
    · obtain rfl | rfl := hi
      · exact w.comb (ok.of false) (by simp) wr (fun m _ => e m) rfl
      · exact w.comb (ok.of false) (by simp) wr (fun m _ => e m) (congrArg ([·]) (ZMod.val_cast_of_lt hf).symm)
    rw [tablesGiven, if_neg i0]
    refine tablesGiven_holds fun m hm j hj => ?_
    rw [c2] at hm
    have k := c m hm
    have pos : 0 < Seam.size D i m := by have := k.1.1; split at this; exacts [this, this ▸ Nat.two_pow_pos _]
    simp only [k.2, Nat.zero_add, Format.has, Seam.flat, if_neg pos.ne', if_neg (Nat.not_le.2 k.1.2), if_neg (show 100 + 2 * m + j ≠ 12 by omega),
      show (100 + 2 * m + j - 100) / 2 = m by omega, show (100 + 2 * m + j) % 2 = j by omega]
    exact hv i (by simp; omega) m j _ _ (mem m hm j hj) (by rw [len m hm]; split <;> omega) (ent m hm j hj)

theorem atom_at (a : List Atom) (j : ℕ) : (a.getD j (.c 0)).eval σ = (a.map (·.eval σ)).getD j 0 := (sees_nodesOf a j).symm

theorem wide_means {I lanes} {f : Fn} (c : f.body.all fun | .app g _ k => ((lanes : List (ℕ × ℕ × List Lane)).lookup g).all (·.1 == k) | _ => true)
    (hb : ∀ e ∈ lanes, Small.Means X I (F.fn e.1) e.2.1 e.2.2) : ∀ g args k, .app g args k ∈ f.body → Small.Means X I (F.fn g) k (((lanes.lookup g).map (·.2)).getD []) := fun g args k hg => by
  have := List.all_eq_true.1 c _ hg
  cases e : lanes.lookup g with
  | none => exact fun _ _ => nofun
  | some l =>
    simp only [e, Option.all_some, beq_iff_eq] at this
    exact this ▸ hb (g, l) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])

theorem fits_shows {R : C.S} {lanes given f want} {E : SmallBase.Trace.Expected} (N : E.Natural) (c : fits {} lanes X.le given f want E = true) (hb : ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    {ι x} (G : ∀ g ∈ given, g.Holds X ι x) {r} (h : ∀ ι', (∀ i < rawBase, ι' i = ι i) → (E (SmallBase.Trace.real C.p (ideal C R) ι')).Holds (ideal C R) r) : Shows X (f.eval F x) want r := by
  simp only [fits, Bool.and_eq_true] at c
  obtain ⟨_, s, rfl⟩ := fn_takes rfl rfl N expects_plainly c.2 (wide_means c.1 hb) x ι G (· = r) fun ι' e => ⟨_, h ι' e, rfl⟩
  exact s

def Lawful (U : Table) (inl : Isa.Sym.Trie Fn) (laws : Isa.Sym.Trie Pair) : Prop := pickTable (fun _ => true) U 0 = inl ∧ ∃ l, numbered l = laws ∧ ∀ L ∈ l, L.ok inl 8 = true
theorem Lawful.holds {U inl laws more} (h : Lawful U inl laws) (G : Gives F U) (m : more.all (·.ok inl 8) = true) : ∀ k L, (adding laws 1000 more).get k = some L → L.Holds F := by
  obtain ⟨rfl, l, rfl, h⟩ := h
  exact fun _ L e => Pair.holds ((adding_get e).elim (fun e => h L (numbered_mem e)) (List.all_eq_true.1 m L)) (G.inlines _)

theorem front_real {R : C.S} (o : D.consts.Of C R) {ι} {x y : Bytes} (ex : ι 3 = values x) (ey : ι 4 = values y) (lx : x.length = C.bytes) (ly : y.length = C.bytes) :
    (frontTree D.consts (SmallBase.Trace.real C.p (ideal C R) ι)).Holds (ideal C R) ((values (x ++ y)).map ([·]) ++
      [[beNat x], [beNat y], [(4 * C.b : C.F).val], [if beNat x < C.p then 1 else 0], [if beNat y < C.p then 1 else 0]]) := by
  have it {h} {b : Bytes} (e : ι h = values b) (l : b.length = C.bytes) : (List.range D.consts.size).map ((SmallBase.Trace.real C.p (ideal C R) ι).call "items" · [(SmallBase.Trace.real C.p (ideal C R) ι).inp h]) = (values b).map ([·]) := by
    apply List.ext_getElem (by simp [values, l, o.size])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    show ((ι h).map ([·])).getD i [] = _
    rw [e, List.getD_eq_getElem _ _ h2, List.getElem_map]
  refine ⟨by simp, ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, it ex lx, it ey ly, List.map_cons, List.map_nil, load_real ex (lx.trans o.size.symm), load_real ey (ly.trans o.size.symm), num_real, o.p, o.b]
  simp only [values, List.map_append, List.append_nil, List.append_assoc]
  rfl

theorem eqz_eval (a : W) : Fn.eval F ⟨1, [.op .eqz (.n 0) (.c 0) (.c 0)], [.n 1]⟩ [a] = [if a = 0 then 1 else 0] := by
  by_cases c : a = 0 <;> simp [Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Isa.Op.eval, List.range, List.range.loop, c, W.ofBool]

theorem Shows.at {y want r} (h : Shows X y want r) {j a} (e : want[j]? = some a) : ∃ v, a.Holds X y v ∧ r.getD j [] = v.2 := by
  obtain ⟨vs, h, rfl⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have lv : j < vs.length := h.length_eq ▸ lt
  exact ⟨vs[j], h.get lt lv, by simp [lv]⟩

/-- STATUS: what the check accepts meets `Prepares`, over units that mean their lanes. -/
theorem prep_sound {R : ℕ} (ok : D.Ok C R) {P split T canon jobs lanes le load below zero mark i U inl laws z tab t r} (dk : dumpOk D i = true) (c : fieldOk D T canon lanes le load below zero mark i = true) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (hc : ∀ F e v, e.length = D.form.limbs → X.rep D.form.entryClass e v → X.rep 0 (canon.eval F e) v) (hv : Seam.Halves X D split)
    (hU : table D T canon load below zero mark = U) (L : Lawful U inl laws) (hz : sizes D i = z) (ht : T.length = t) (htab : entries D split t i = tab) (hr : U.length = r)
    (un : Text.Units P T jobs) (out : (outsides D r i).all (fun u => (P.funcs.lookup u.name).isNone) = true)
    (cw : Walks P Text.rules (jobs.map (·.sum) ++ outsides D r i) (entry D i) (waysOk z tab inl laws t (r + 1) i)) : Prepares C X D P i := by
  subst hl hU hz ht htab hr
  simp only [fieldOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at c
  obtain ⟨⟨⟨⟨⟨hi, lc⟩, wf⟩, n1⟩, n2⟩, n3⟩ := c
  obtain ⟨ws, ⟨⟨flip, hints⟩, more⟩, walked, c⟩ := cw
  obtain ⟨mo, c⟩ := Bool.and_eq_true_iff.1 c
  intro Y h control S Bd ι x y sd ex ey es lx ly ls m args w ld I pw giv gs
  obtain ⟨F, pre, G, GT, hs, hk⟩ := world (U := table D T canon load below zero mark) rfl un wf (List.all_eq_true.1 out) S
  have K := ok.of false
  have B : Text.Part F T.length (canon :: Seam.refs D.form.limbs (T.length + 1) 0 ++ extra D load below zero mark) := fun j g e => G _ g (by
    rw [table, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  have BR : Text.Part F (T.length + 1) (Seam.refs D.form.limbs (T.length + 1) 0) := Text.Part.right (l := [canon]) B.left
  have M := hb F GT
  have sz : D.form.size = C.bytes := K.size
  have fr := fits_shows (E := frontTree D.consts) (fun H => by
      simp [frontTree, SmallBase.Trace.RTree.map, Expect.f_map H, Expect.load_map H, H.call, H.inp, H.num, Function.comp_def]) n1 M giv
    fun ι' s => front_real K ((s 3 (by decide)).trans ex) ((s 4 (by decide)).trans ey) lx ly
  have zr (v : List W) (l : v.length = 9) : (F.fn (T.length + 18) v).getD 0 0 = if number v = 0 then 1 else 0 := by
    have e : words v (number9 0) = v := by rw [number9, ← List.range_eq_range']; exact Cert.Inv.range_map_getD l
    obtain ⟨u, a, b⟩ := Shows.at (fits_shows (E := zeroTree) (ι := fun _ => [number v]) (x := v) (fun H => by simp [zeroTree, Expect.isZero, SmallBase.Trace.RTree.map, Expect.f_map H, H.inp])
      n2 M (by simp [Given.Holds, Format.has, e]) (r := [[if number v = 0 then 1 else 0]]) fun ι' s => ⟨by simp, by
        show [Expect.isZero _ (ι' 0)] = _; rw [s 0 (by decide)]; rfl⟩) (j := 0) rfl
    rw [B 18 _ rfl]
    simp only [Arg.Holds, Format.has, if_true, ← b, words, List.map, number, List.getD_cons_zero, List.cons.injEq, and_true, mul_zero, add_zero] at a
    apply BitVec.eq_of_toNat_eq; rw [← a]; split <;> rfl
  have shift {a b} {u v : List W} {κ} (e : ∀ j < 4, u.getD (a + j) 0 = v.getD (b + j) 0) (k : ∀ g ∈ Dump.bytesGiven b 5 32, g.Holds X κ v) : ∀ g ∈ Dump.bytesGiven a 5 32, g.Holds X κ u := by
    simp only [Dump.bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds] at k ⊢
    exact fun j hj => e j hj ▸ k j hj
  have sr := fun ι' (e : ι' 5 = values sd) => seeded_real (R := R) (ι := ι') (on := true) K fun _ => ⟨e, ls.ge⟩
  have fs : number ((seedFn load mark).eval F (words w (List.range' (seedAt D i) 4))) = factorFor true sd := by
    obtain ⟨u, a, b⟩ := Shows.at (fits_shows (E := seedTree) (ι := ι) (x := words w (List.range' (seedAt D i) 4))
      (fun H => by simp [seedTree, SmallBase.Trace.RTree.map, Expect.seeded_map H]) n3 M
      (shift (fun j hj => by simp [words, hj]) gs) (r := [[factorFor true sd]]) fun ι' s => ⟨by simp, congrArg ([·]) (sr ι' ((s 5 (by decide)).trans es)).1⟩) (j := 0) rfl
    simp only [Arg.Holds, Format.has, if_true, ← b, List.getD_cons_zero, List.cons.injEq, and_true] at a
    rw [a, number9, ← List.range_eq_range']; exact congrArg number (Cert.Inv.range_map_getD (by simp [Fn.eval, seedFn, Inv.nodes])).symm
  generalize ef : (front D load below).eval F w = fv at fr
  have lv : ((values (x ++ y)).map ([·])).length = 2 * D.form.size := by simp [values, lx, ly, sz, two_mul]
  have fat (j a) (e : ([0, 9, 18].map (fun k => Arg.data 0 (number9 (2 * D.form.size + k))) ++ [.data 0 [2 * D.form.size + 27], .data 0 [2 * D.form.size + 28]])[j]? = some (.data 0 a)) :
      ([[beNat x], [beNat y], [(4 * C.b : C.F).val], [if beNat x < C.p then 1 else 0], [if beNat y < C.p then 1 else 0]] : List (List ℕ)).getD j [] = [number (words fv a)] := by
    obtain ⟨u, p, q⟩ := Shows.at fr (j := 2 * D.form.size + j) (a := .data 0 a) (by rw [frontWant, List.append_assoc, List.getElem?_append_right (by simp)]; simpa using e)
    rw [List.getD_append_right _ _ _ _ (by omega), lv, Nat.add_sub_cancel_left] at q
    exact q.trans p
  have f0 := fat 0 _ rfl; have f1 := fat 1 _ rfl; have f2 := fat 2 _ rfl; have f3 := fat 3 _ rfl; have f4 := fat 4 _ rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, Nat.add_zero] at f0 f1 f2 f3 f4
  have fb (j) (hj : j < 2 * D.form.size) : (fv.getD j 0).toNat % 2 ^ 8 = (values (x ++ y)).getD j 0 := by
    obtain ⟨u, p, q⟩ := Shows.at fr (j := j) (a := .bits j 0 8) (by rw [frontWant, List.append_assoc, List.getElem?_append_left (by simpa using hj)]; simp [hj])
    have lj : j < (values (x ++ y)).length := by rw [← lv, List.length_map] at hj; exact hj
    rw [List.getD_append _ _ _ _ (lv ▸ hj), show u.2 = _ from p, List.getD_eq_getElem _ _ (lv ▸ hj), List.getElem_map] at q
    simpa [lj] using q.symm
  let on : Prop := ((beNat y : ℕ) : C.F) ^ 2 = (beNat x : ℕ) ^ 3 + -3 * (beNat x : ℕ) + C.b
  have path (π) (hπ : π ∈ paths) : ∃ ev : List W, ((∀ z ∈ ev.zip (flipped flip π), (z.1 ≠ 0 ↔ z.2 = true)) → Edge.Call P Y (entry D i).name args m ((entry D i).Gives m args (ev.drop π.length))) ∧
      (ev.getD 0 0 ≠ 0 ↔ beNat x < C.p) ∧ (2 ≤ π.length → (ev.getD 1 0 ≠ 0 ↔ beNat y < C.p)) ∧ (3 ≤ π.length → beNat x < C.p → beNat y < C.p → (ev.getD 2 0 ≠ 0 ↔ (on ↔ flip = false))) ∧
      ev.getD (π.length + (Seam.words D i + 18)) 0 = (if π.all id then 0 else 1) ∧ (ev.getD (π.length + (Seam.words D i + 17)) 0 ≠ 0 ↔ π.all id) ∧ π.length ≤ ev.length ∧
      (π.all id = false → i ≠ 0 → ∀ j < 4, (ev.drop π.length).getD (Seam.words D i + j) 0 = 0) ∧
      (π = [true, true, true] → beNat x < C.p → beNat y < C.p → ∀ Q : C.Point, IsAff Q (beNat x : C.F) (beNat y) →
        (i = 0 → ∀ j < 2 * C.bytes, ((ev.drop 3).getD (Seam.words D i + j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 = (values (x ++ y)).getD j 0) ∧
        (i ≠ 0 → ∀ g ∈ Dump.bytesGiven (Seam.words D i) 5 32, g.Holds X (fun _ => values sd) (ev.drop 3)) ∧
        ∃ ι, (if i = 0 then HasPublic C D.consts ι 400 Q else HasComb D.consts 3 ι Q ∧ ι 12 = [factorFor true sd]) ∧ ∀ g ∈ tablesGiven D i, g.Holds (Seam.flat X D.form.limbs) ι (ev.drop 3)) := by
    obtain ⟨⟨way, hint⟩, hm, c⟩ := List.any_eq_true.1 (List.all_eq_true.1 c π hπ)
    have good := (walked way (List.of_mem_zip hm).1).good (Y := Y) pre Text.rules_ok hs
    simp only [wayOk, Prep.chain, sizes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨eπ, c1, c0⟩, c2⟩, c4⟩, c5, c6⟩, c7⟩, c8, c8'⟩, c10⟩ := c
    rw [funext (Rope.over_eq c2)] at c7 c8 c8' c10
    beta_reduce at c7 c8 c8'
    replace c0 := of_decide_eq_true c0
    have St := every_sats (k := 255) (c := 0) (j := 0) (t := .nil) (good.sats w) (by simp)
    have same := uses_sound (L.holds G mo) St c10
    have call := eπ ▸ good.follows m args w ld I pw
    replace c6 := fun k hk => linked_get (c6 k hk)
    replace St := fun f => site_sat (l := hint.sites) (f := f) St
    generalize sitesAt _ hint.sites = s at *
    obtain ⟨g, eg⟩ : ∃ g, g = way.fn := ⟨_, rfl⟩
    rw [show way.outs = g.outs from eg ▸ rfl] at *
    rw [show way.base = g.nIn from eg ▸ rfl] at c1 c0
    rw [Way.at, ← eg] at St same
    rw [← eg] at call
    clear good eg c2 c10
    have xy : (nodes 0 18).map (·.eval (g.nodes F.fn w)) = words w (List.range 18) := (nodes_eval ..).trans (Seam.seg_in g w c1)
    have sw : (nodes (seedAt D i) 4).map (·.eval (g.nodes F.fn w)) = words w (List.range' (seedAt D i) 4) := (nodes_eval ..).trans (by
      simp only [seg, words, List.range'_eq_map_range, List.map_map]; exact List.map_congr_left fun j hj => Fn.nodes_in F g w _ (by have := List.mem_range.1 hj; omega))
    have ee : g.eval F w = g.outs.map (·.eval (g.nodes F.fn w)) := rfl
    have le : (g.eval F w).length = π.length + Seam.words D i + 17 + 2 := by simpa [Fn.eval] using c4
    have oa (j) : (g.outs.getD j (.c 0)).eval (g.nodes F.fn w) = (g.eval F w).getD j 0 := atom_at ..
    have ob (j) : (g.outs.getD j (.c 0)).eval (g.nodes F.fn w) = (g.eval F w).getD j 0 := atom_at ..
    have valid : (g.eval F w).getD (π.length + (Seam.words D i + 17)) 0 ≠ 0 ↔ π.all id := by
      rw [← oa, ← Nat.add_assoc, List.getD_eq_getElem _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ (by omega)] at c8
      split at c8
      · rename_i v e; rw [e, evC, ← beq_iff_eq.1 c8]; simp
      · cases c8
    have gone (a : π.all id = false) (b : i ≠ 0) (j) (hj : j < 4) : ((g.eval F w).drop π.length).getD (Seam.words D i + j) 0 = 0 := by
      simp only [a, Bool.false_or, Bool.or_eq_true, beq_iff_eq, b, false_or, List.all_eq_true, List.mem_range] at c8'
      have : ((g.eval F w).drop π.length).getD (Seam.words D i + j) 0 = (g.eval F w).getD (π.length + (Seam.words D i + j)) 0 := by simp
      rw [this, ← oa, c8' j hj]; rfl
    have status : (g.eval F w).getD (π.length + (Seam.words D i + 18)) 0 = if π.all id then 0 else 1 := by
      rw [← oa, show π.length + (Seam.words D i + 18) = π.length + Seam.words D i + 17 + 1 by omega, c7]; simp [evC]
    generalize g.eval F w = ev at *
    generalize g.nodes F.fn w = σ at *
    set r := (table D T canon load below zero mark).length + 1
    have pk (j l) (e : (canon :: Seam.refs D.form.limbs (T.length + 1) 0 ++ extra D load below zero mark)[j]? = some ((front D load below).pick l)) {k} (hk : l.length = k) :
        Ask.value F σ ⟨T.length + j, nodes 0 18, k⟩ = words fv l := by
      rw [Ask.value, xy, B j _ e, pick_eval, show 18 = (front D load below).nIn from rfl, ← eval_cut, ef]
      exact Cert.Inv.range_map_getD (by simpa using hk)
    have one (j) : Ask.value F σ ⟨T.length + 16, [g.outs.getD j (.c 0)], 1⟩ = [ev.getD j 0] := by
      rw [Ask.value, B 16 _ rfl, Seam.id_eval (n := 1) rfl]; exact congrArg ([·]) (ob j)
    have bit {a j} {p : Prop} [Decidable p] (e : [a] = words fv [j]) (f : (if p then 1 else 0) = number (words fv [j])) : a ≠ 0 ↔ p := by
      rw [← e] at f
      simp only [number, mul_zero, add_zero] at f
      split at f
      · exact iff_of_true (by rintro rfl; cases f) ‹_›
      · exact iff_of_false (not_not.2 (BitVec.eq_of_toNat_eq f.symm)) ‹_›
    let z (k : ℕ) := (site s (r + k)).2.map (·.eval σ)
    have node (k) (hk' : (s.lookup (r + k)).isSome) (c) (hc : c < memoryWords) : σ ((site s (r + k)).1 + 1 + c) = (h k (z k)).tail.getD c 0 := by
      rw [Nat.add_assoc, St _ hk' _ (by omega), hk, tail_getD]
    have given (k) : Ask.value F σ ⟨T.length + 17, (number9 (1 + slot k)).map ((site s r).2.getD · (.c 0)), 9⟩ = words (z 0).tail (number9 (slot k)) := by
      rw [Ask.value, B 17 _ rfl, Seam.id_eval (by simp [number9]), Cert.Inv.range_map_getD (by simp [number9])]
      simp only [number9, words, List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun j _ => by simp only [Function.comp, atom_at, tail_getD, Nat.add_assoc]; rfl
    have built (l : 3 ≤ π.length) (hx : beNat x < C.p) (hy : beNat y < C.p) := Bd (beNat x) (beNat y) z hx hy
      (by rw [← given, f0, ← pk 21 _ rfl (k := 9) rfl]; exact congrArg number (same (_, _) (by simp [pairs, l])))
      (by rw [← given, f1, ← pk 22 _ rfl (k := 9) rfl]; exact congrArg number (same (_, _) (by simp [pairs, l])))
      (by rw [← given, f2, ← pk 23 _ rfl (k := 9) rfl]; exact congrArg number (same (_, _) (by simp [pairs, l])))
    refine ⟨ev, fun q => by have := call q; rwa [show (flipped flip π).length = π.length by unfold flipped; split <;> rfl] at this,
      bit ((one 0).symm.trans ((same (_, _) (by simp [pairs])).trans (pk 24 _ rfl rfl))) f3,
      fun l => bit ((one 1).symm.trans ((same (_, _) (by simp [pairs, l])).trans (pk 25 _ rfl rfl))) f4, fun l hx hy => ?_, status, valid, by omega, gone, ?_⟩
    · have pos : 0 < (D.pieces i).length := by simp only [dumpOk, Bool.and_eq_true, decide_eq_true_eq] at dk; exact dk.1.1.1.1.1
      have s0 := c5 0 (by split <;> omega)
      have e := same (if flip then ⟨T.length + 26, [g.outs.getD 2 (.c 0)], 1⟩ else ⟨T.length + 16, [g.outs.getD 2 (.c 0)], 1⟩,
        ⟨T.length + 18, nodes ((site s r).1 + 1 + slot 20) 9, 1⟩) (by simp [pairs, l])
      have t3 : (nodes ((site s r).1 + 1 + slot 20) 9).map (·.eval σ) = words (h 0 (z 0)).tail (number9 (slot 20)) := by
        simp only [nodes_eval, seg, number9, words, List.range'_eq_map_range, List.map_map]
        exact List.map_congr_left fun j hj => by
          have := List.mem_range.1 hj
          rw [Nat.add_assoc _ _ j]; exact node 0 s0 _ (by simp only [slot, memoryWords]; omega)
      have q := zr (words (h 0 (z 0)).tail (number9 (slot 20))) (by simp [words, number9])
      rw [(built l hx hy).1] at q
      simp only [ZMod.val_eq_zero, offBy_zero] at q
      dsimp only at e
      rw [show Ask.value F σ ⟨_, nodes _ 9, 1⟩ = [_] from by rw [Ask.value, t3]; exact congrArg ([·]) q] at e
      cases flip
      · rw [if_neg (by decide), one] at e
        rw [List.head_eq_of_cons_eq e]
        split <;> rename_i k <;> simp [show on = _ by first | exact eq_true k | exact eq_false k]
      · rw [if_pos rfl, Ask.value, B 26 _ rfl] at e
        simp only [List.map, ob, eqz_eval, List.range_one, List.getD_cons_zero, List.cons.injEq, and_true] at e
        split at e <;> split at e <;> cases e <;> rename_i j k <;> simp only [ne_eq, j, show on = _ by first | exact eq_true k | exact eq_false k] <;> simp
    · rintro rfl hx hy Q hQ
      have t2 (i0 : i ≠ 0) : number (words (z 0).tail (number9 (slot 19))) = factorFor true sd := by
        have e := same (⟨T.length + 17, (number9 (1 + slot 19)).map ((site s r).2.getD · (.c 0)), 9⟩, ⟨T.length + 27, nodes (seedAt D i) 4, 9⟩) (by simp [pairs, i0])
        dsimp only at e
        rw [← given, e, Ask.value, sw, B 27 _ rfl, Cert.Inv.range_map_getD (by simp [Fn.eval, seedFn, Inv.nodes]), fs]
      obtain ⟨rs, wr, sh⟩ := (built le_rfl hx hy).2 (fun k lt c hc => by
        have cm : c < memoryWords := by simp only [cells, List.mem_append, List.mem_range'_1, slot, fieldAt, memoryWords] at hc ⊢; omega
        rw [← atom_at, c6 k (by simp; omega) c hc, evN, ← Nat.add_assoc, node k (c5 k (by simp; omega)) c cm, tail_getD]) Q hQ fun t => by rw [t2 (by omega)]; exact (sr ι es).2
      replace wr : Spread C D.consts (if i = 3 then (factorFor true sd : ℕ) else 1) i Q rs := by
        by_cases t : i = 3
        · rwa [t2 (by omega)] at wr
        · rwa [if_neg t] at wr ⊢
      have od (j) : (g.outs.getD (3 + j) (.c 0)).eval σ = (ev.drop 3).getD j 0 := by rw [ob]; simp
      refine ⟨fun i0 j hj => ?_, fun i0 => shift (b := seedAt D i) (v := w) (fun j hj => ?_) fun q hq => ?_, (tables_hold ok (by omega) dk hv (sr ι es).2.2 wr fun q hq => ?_).imp fun _ => .imp_left fun t => by rcases hi with rfl | rfl <;> exact t⟩
      · have e := (same (⟨T.length + 19, (List.range' (3 + Seam.words D i) 17).map (g.outs.getD · (.c 0)), 2 * D.form.size⟩, ⟨T.length + 20, nodes 0 18, 2 * D.form.size⟩)
          (by simp [pairs, i0])).trans (pk 20 _ rfl (by simp))
        simp only [dumpOk, Bool.and_eq_true, decide_eq_true_eq] at dk
        rw [← sz] at hj
        have e := congrArg (fun l => (l.getD j 0).toNat % 2 ^ 8) e
        simp only [Ask.value, words, getD_range hj] at e
        rw [fb j hj, B 19 _ rfl, spread_eval _ dk.1.1.2 _ j hj, Nat.mod_mod] at e
        rw [← e, ← od, List.map_map, List.range'_eq_map_range, List.map_map, getD_range (by omega)]
        simp [Nat.add_assoc]
      · have e := same (⟨T.length + 28, (List.range' (3 + Seam.words D i) 4).map (g.outs.getD · (.c 0)), 4⟩, ⟨T.length + 28, nodes (seedAt D i) 4, 4⟩) (by simp [pairs, i0])
        simp only [Ask.value, sw, B 28 _ rfl] at e
        rw [Seam.id_eval (by simp), Seam.id_eval (by simp [words]), Cert.Inv.range_map_getD (by simp), Cert.Inv.range_map_getD (by simp [words])] at e
        have e := congrArg (·.getD j 0) e
        rw [← od, show w.getD (seedAt D i + j) 0 = _ from by simpa [words, hj] using e.symm]
        simp [hj, Nat.add_assoc]
      · have := gs q hq
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
        simpa only [Given.Holds, es] using this
      · simp only [dumpOk, Bool.and_eq_true, List.all_eq_true] at dk
        have k := dk.1.2 q hq
        split at k
        case h_2 => cases k
        rename_i cl l n e
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at k
        have e' : (wants D i)[rank D i q]? = some (.elem cl l, n) := by simpa using e
        have nl : n < (D.pieces i).length := by
          obtain ⟨a, ha, b⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e')
          obtain ⟨_, -, b⟩ := List.mem_map.1 b
          cases b; simpa using (List.mem_zipIdx' ha).1
        obtain ⟨v, hv, ev'⟩ := Shows.at (sh _ _ e') (j := 0) rfl
        have t := same (⟨(Seam.view D split (T.length + 1) i 0 q).base, (Seam.view D split (T.length + 1) i 0 q).args.map fun j => g.outs.getD (3 + j) (.c 0), D.form.limbs⟩,
          ⟨T.length, l.map fun c => .n ((site s (r + n)).1 + 1 + c), D.form.limbs⟩) (List.mem_append_right _ (by
            rw [if_pos (by rfl)]; exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map_of_mem hq, by simp [e', Arg.cells]⟩)))
        have vv := Seam.view_value (split := split) (i := i) (base := 0) (q := q) BR (ev.drop 3)
        rw [List.drop_zero] at vv
        have l1 : Ask.value F σ ⟨(Seam.view D split (T.length + 1) i 0 q).base, (Seam.view D split (T.length + 1) i 0 q).args.map fun j => g.outs.getD (3 + j) (.c 0), D.form.limbs⟩ =
            Seam.entry D split i (ev.drop 3) q := by rw [← vv, Ask.value, Seam.Part.value, List.map_map, words, Function.comp_def, List.map_congr_left fun j _ => od j]; rfl
        have l2 : (l.map fun c => Atom.n ((site s (r + n)).1 + 1 + c)).map (·.eval σ) = words (h n (z n)).tail l := by
          rw [List.map_map]; exact List.map_congr_left fun c hc => node n (c5 n (by simpa using nl)) c (k.2 c hc)
        dsimp only at t
        rw [l1, Ask.value, l2, show F.fn T.length _ = _ from B 0 _ rfl _, Cert.Inv.range_map_getD (by simpa [Fn.eval] using lc)] at t
        rw [t, show rs.getD (rank D i q) [] = [v.1.val] from ev'.trans hv.2]
        simpa using hc F _ _ (by simp [words, k.1.2]) (k.1.1 ▸ hv.1)
  have three {ev : List W} {a b c : Bool} (l : 3 ≤ ev.length) (h0 : ev.getD 0 0 ≠ 0 ↔ a) (h1 : ev.getD 1 0 ≠ 0 ↔ b) (h2 : ev.getD 2 0 ≠ 0 ↔ c) : ∀ z ∈ ev.zip [a, b, c], (z.1 ≠ 0 ↔ z.2 = true) := by
    match ev, l with
    | _ :: _ :: _ :: _, _ => simpa using ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  have dr (ev : List W) (a b) : (ev.drop a).getD b 0 = ev.getD (a + b) 0 := by simp
  by_cases hx : beNat x < C.p; swap
  · obtain ⟨ev, call, t0, -, -, s, v, l, z, -⟩ := path [false] (by decide)
    refine ⟨_, call ?_, by rw [Prepared, if_neg fun ⟨_, h⟩ => hx h.1, dr, dr]; exact ⟨s, by simpa using v, z rfl⟩⟩
    match ev, l with
    | _ :: _, _ => simpa [flipped, hx] using t0
  by_cases hy : beNat y < C.p; swap
  · obtain ⟨ev, call, t0, t1, -, s, v, l, z, -⟩ := path [true, false] (by decide)
    refine ⟨_, call ?_, by rw [Prepared, if_neg fun ⟨_, h⟩ => hy h.2.1, dr, dr]; exact ⟨s, by simpa using v, z rfl⟩⟩
    match ev, l with
    | _ :: _ :: _, _ => simpa [flipped] using ⟨by simpa [hx] using t0, by simpa [hy] using t1⟩
  by_cases k : on; swap
  · obtain ⟨ev, call, t0, t1, t2, s, v, l, z, -⟩ := path [true, true, false] (by decide)
    exact ⟨_, call (three l (by simpa [hx] using t0) (by simpa [hy] using t1) (by rw [t2 le_rfl hx hy]; cases flip <;> simp [k])),
      by rw [Prepared, if_neg fun ⟨_, h⟩ => k h.2.2.eqn, dr, dr]; exact ⟨s, by simpa using v, z rfl⟩⟩
  obtain ⟨ev, call, t0, t1, t2, s, v, l, -, fin⟩ := path [true, true, true] (by decide)
  obtain ⟨Q, hQ⟩ := Curve.exists_isAff_of_eqn k
  obtain ⟨a, a', ι', b⟩ := fin rfl hx hy Q hQ
  exact ⟨_, call (three l (by simpa [hx] using t0) (by simpa [hy] using t1) (by rw [t2 le_rfl hx hy]; cases flip <;> simp [k])),
    by rw [Prepared, if_pos ⟨Q, hx, hy, hQ⟩, dr, dr]; exact ⟨s, v.2 rfl, a, a', Q, ι', ⟨hx, hy, hQ⟩, b⟩⟩

theorem prep_run {R : ℕ} (ok : D.Ok C R) {P split T canon jobs lanes le load below zero mark i} (c : prepOk D P split T canon jobs lanes le load below zero mark i = true) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (hc : ∀ F e v, e.length = D.form.limbs → X.rep D.form.entryClass e v → X.rep 0 (canon.eval F e) v) (hv : Seam.Halves X D split) : Prepares C X D P i := by
  simp only [prepOk, Bool.and_eq_true] at c
  exact prep_sound ok c.1.1.1.1 c.1.1.1.2 hl hb hc hv rfl ⟨rfl, [], rfl, nofun⟩ rfl rfl rfl rfl (.of c.1.1.2) c.1.2 (.of c.2)

end NistP.Small.Prep
