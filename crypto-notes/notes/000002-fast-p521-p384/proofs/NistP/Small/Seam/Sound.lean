import NistP.Small.Check.Seam
import NistP.Small.Text.Parts
import NistP.Small.Judge
import NistP.Small.Chain
import NistP.Small.Words.Avx2
import NistP.SmallBase.Words.Spec
import NistP.Edge.Sym.CheckSound
import NistP.Edge.Sym.FormsSound
/-! # What table and pick do (statements), from the checks -/
namespace NistP.Small.Seam
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv
open NistP.Edge (Program)
open NistP.Edge.Sym (fnAt extract checkJob_sound smallRules_ok)
open NistP.SmallBase.Words (ActsOn Acts)
open NistP.SmallBase.Words.Modulus (Gives)
variable {p : ℕ} (X : Format p) (D : Dump)

/-- Words from the halves b of two words each. -/
def joined (L b : ℕ) (l : List W) : List W :=
  (List.range L).map fun j => .ofNat 64 ((l.getD j 0).toNat / 2 ^ (32 * b) % 2 ^ 32 + 2 ^ 32 * ((l.getD (L + j) 0).toNat / 2 ^ (32 * b) % 2 ^ 32))
/-- The words of a half of an entry in the tables t of comb i. -/
def entry (split : Bool) (i : ℕ) (t : List W) (x : ℕ × ℕ × ℕ) : List W :=
  if split ∧ i ≠ 0 then joined D.form.limbs (x.2.1 % 2) (Small.words t (cells D split i x)) else Small.words t (cells D split i x)

/-- The calls c write the residues of elements of class cin as entries of class 0, and leave the other entries alone. -/
def Writes (cin : ℕ) (split : Bool) (i : ℕ) (c : List (List ℕ)) (x y : List W) : Prop :=
  ∀ q ∈ places D i, match source D i c q with
    | some e => ∀ v, X.rep cin (Small.words x (D.form.element e)) v → X.rep 0 (entry D split i y q) v
    | none => entry D split i y q = entry D split i (x.drop memoryWords) q

def digit (x : List W) (j : ℕ) : ℕ := (x.getD (digitsAt + j / 4) 0).toNat / 2 ^ (16 * (j % 4)) % 2 ^ 16
/-- The call c gives x in class 0 and N in class 1: the entry that the digit names, with N negated if the digit is odd.  Other words of the memory stay. -/
def Picks (c : List ℕ) (x y : List W) : Prop :=
  (∀ q ∈ written c, let d := digit x (c.getD 4 0 + q.1)
    ∀ v, X.rep 0 (Small.words x (List.range' (memoryWords + D.form.entry * (d / 2 % c.getD 3 0) + q.2 * D.form.limbs) D.form.limbs)) v →
      X.rep q.2 (Small.words y (D.form.element (c.getD q.2 0 + q.1))) (if q.2 = 1 ∧ d % 2 = 1 then -v else v)) ∧
  ∀ a < memoryWords, (∀ q ∈ written c, a ∉ D.form.element (c.getD q.2 0 + q.1)) → y.getD a 0 = x.getD a 0

/-- All calls of table that the writers of the dump make, and all calls of pick, given these constants in memory. -/
def Joins (F : Field) (cin : ℕ) (fixed : List (ℕ × W)) (P : Program) : Prop :=
  F.named P ∧ (∀ i < 4, ∀ k < (pieces D i).length, Acts P (tablesSum D i k 0) (Writes X D cin F.split i ((pieces D i).getD k []))) ∧
    ∀ k < (picks D).length, ActsOn P (pickSum D k 0) (fun x => ∀ e ∈ fixed, x.getD e.1 0 = e.2) (Picks X D ((picks D).getD k []))

variable {X D} {F : Calls} {σ : ℕ → W}

def Part.value (F : Calls) (x : List W) (a : Part) : List W := (List.range a.width).map ((F.fn a.base (Small.words x a.args)).getD · 0)

theorem wrap_seg : ∀ (l : List Part) (i : ℕ), Sat F σ i (wrapBody l) → seg σ i (l.map (·.width)).sum = l.flatMap fun a => (List.range a.width).map ((F.fn a.base (a.args.map σ)).getD · 0)
  | [], _, _ => rfl
  | a :: l, i, s => by
    rw [List.map_cons, List.sum_cons, seg_add, wrap_seg l (i + a.width) s.2, List.flatMap_cons]
    congr 1
    exact List.map_congr_left fun j hj => by simpa [Atom.eval, Function.comp_def] using s.1 j (List.mem_range.1 hj)

theorem wrap_eval {n l} (h : l.all (·.args.all (· < n))) (x : List W) : (wrapFn n l).eval F x = l.flatMap (Part.value F x) := by
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have s := wrap_seg l n ((wrapFn n l).nodes_sat F x (wrap_wf n l n le_rfl h))
  refine Eq.trans (by simp [Fn.eval, wrapFn, seg, Atom.eval]) (s.trans (List.flatMap_congr fun a ha => ?_))
  rw [Part.value, Small.words, List.map_congr_left fun i hi => Fn.nodes_in F (wrapFn n l) x i (h a ha i hi)]

theorem chunks {α β} {f g : α → List β} : ∀ {l : List α}, (∀ a, (f a).length = (g a).length) → l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | b :: _, h, e, a, ha => by
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa using e) (h b)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact e1
    · exact chunks h (by simpa [List.flatMap] using e2) a ha

theorem seg_in (f : Fn) (x : List W) {n} (h : n ≤ f.nIn) : seg (f.nodes F.fn x) 0 n = Small.words x (List.range n) :=
  List.map_congr_left fun i hi => by rw [Nat.zero_add]; exact Fn.nodes_in F f x i ((List.mem_range.1 hi).trans_le h)

theorem comp_eval {n f k g l} {x : List W} (lf : ∀ y, (F.fn f y).length = k) (lg : ∀ y, (F.fn g y).length = l) :
    (compFn n f k g l).eval F x = F.fn g (F.fn f (Small.words x (List.range n))) := by
  have S := (compFn n f k g l).nodes_sat F x (by simp [compFn, wfBody, Stmt.atoms, Stmt.width, nodes, Atom.lt])
  have e := seg_in (F := F) (compFn n f k g l) x le_rfl
  simp only [compFn, Sat, Stmt.Sat, Stmt.width, nodes_eval] at S e
  rw [← e, seg_of S.1 (lf _), seg_of S.2.1 (lg _)]; exact nodes_eval ..

/-- The laws hold of the functions of T. -/
def Laws (T : Table) (laws : List Pair) : Prop := wfTable 0 T = true ∧ ∀ L ∈ laws, L.ok (pickTable (fun _ => true) T 0) 40 = true
theorem Laws.of {T laws T' laws' inl} (a : T = T') (b : laws = laws') (w : wfTable 0 T' = true) (c : pickTable (fun _ => true) T' 0 = inl) (h : ∀ L ∈ laws', L.ok inl 40 = true) : Laws T laws :=
  a ▸ b ▸ ⟨w, c ▸ h⟩
def Seen (P : Program) (laws : Trie Pair) (x : Sight) : Prop := Walks P rules [] x.u (x.ok laws)
theorem Seen.of {P laws x laws' x'} (a : laws = laws') (b : x = x') (h : Walks P rules [] x'.u (x'.ok laws')) : Seen P laws x := a ▸ b ▸ h

theorem unchanged_spec {l} : ∀ {r i}, unchanged l r i = true → ∀ j < r.length, i + j ∉ l → r.getD j (.c 0) = .n (i + j)
  | a :: r, i, h, j, hj, n => by
    simp only [unchanged, cond_eq_ite, Bool.or_eq_true, List.contains_iff_mem] at h
    split at h
    case isFalse => cases h
    cases j with
    | zero => exact same_eq ((‹_ ∨ _›).resolve_right n)
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using unchanged_spec h j (by simpa using hj) (by simpa [Nat.add_assoc, Nat.add_comm 1] using n)

theorem asks_mem {α o} {l r : α → Part} : ∀ {I : List α} {a}, a ∈ I → (⟨(l a).base, (l a).args.map o, (l a).width⟩, ⟨(r a).base, (r a).args.map .n, (r a).width⟩) ∈ beside o (I.map l) (I.map r)
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (asks_mem h)

theorem seen_sound {α} {P T laws u n k ch} {I : List α} {l r : α → Part} (L : Laws T laws) (c : Seen P (numbered laws) ⟨u, n, k, I.map l, I.map r, ch⟩) (ret : u.ret = false) {Q} {R : List W → List W → Prop}
    (h : ∀ F x y, Gives F T → y.length = k → (∀ l, ch = some l → k ≤ n → ∀ j < k, j ∉ l → y.getD j 0 = x.getD j 0) → (∀ a ∈ I, Part.value F y (l a) = Part.value F x (r a)) → R x y) :
    ActsOn P u Q R := by
  obtain ⟨wf, ok⟩ := L
  obtain ⟨ws, ⟨rope, uses⟩, walked, c⟩ := c
  simp only [Sight.ok, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff, List.all_eq_true, Nat.blt_eq] at c
  obtain ⟨w, hw, ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := c
  have M := Edge.Sym.Means.of (close_implements ⟨fun _ _ => [], fun _ _ => True⟩ _ wf)
  generalize Word.total _ = F at M
  have G : Gives F T := M.2
  intro Y m args x ld ins pw _
  have g := (walked w hw).good (Y := Y) M.1 (fun r h => (List.mem_append.1 h).elim (smallRules_ok r) fun h => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact smallRules_ok s hs) (by simp)
  refine (g.follows m args x ld ins pw (by simp [c1])).mono fun v m' ⟨s, f, y, e, t⟩ => ⟨s, f, y, ?_, t⟩
  rw [← e, c1, List.length_nil, List.drop_zero]
  have out (j) (hj : j < k) : (w.fn.eval F x).getD j 0 = (rope.get j).eval (w.at F x) := by
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 c4
    rw [(Rope.eats_some e).2 j (Nat.zero_le _) hj]
    simp [Fn.eval, Way.fn, Way.at, c3, hj]
  have inp (j) (hj : j < n) : w.at F x j = x.getD j 0 := w.fn.nodes_in F x j (show j < w.base from c2 ▸ hj)
  refine h F x _ G (by simp [Fn.eval, Way.fn, c3]) (fun l e kn j hj nl => ?_) fun a ha => ?_
  · subst e
    have := unchanged_spec c5 j (c3 ▸ hj) (by simpa using nl)
    rw [← inp j (by omega)]
    simp only [Fn.eval, Way.fn, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
    rw [List.getElem?_eq_getElem (c3 ▸ hj)] at this ⊢
    simp only [Option.getD_some, Option.map_some, Nat.zero_add] at this ⊢
    rw [this]; rfl
  · have := uses_sound (fun _ L e => Pair.holds (ok L (numbered_mem e)) (G.inlines _)) (every_sats (g.sats x) (by simp)) c8 _ (asks_mem ha)
    simp only [Ask.value, List.map_map] at this
    unfold Part.value Small.words
    rw [List.map_congr_left fun j hj => out j (c6 _ (List.mem_map_of_mem ha) j hj), List.map_congr_left fun j hj => (inp j (c7 _ (List.mem_map_of_mem ha) j hj)).symm]
    exact this

theorem sat_map {α} (f : α → Stmt) (w : ∀ a, (f a).width = 1) : ∀ (l : List α) (i : ℕ), Sat F σ i (l.map f) → ∀ j (h : j < l.length), (f l[j]).Sat F σ (i + j)
  | _ :: _, _, s, 0, _ => s.1
  | a :: l, i, s, j + 1, h => by have := sat_map f w l _ s.2 j (by simpa using h); rwa [w, Nat.add_assoc, Nat.add_comm 1] at this
theorem wf_map {α} (f : α → Stmt) {n} : ∀ (l : List α) (i : ℕ), n ≤ i → (∀ a ∈ l, (f a).atoms.all (·.lt n)) → wfBody i (l.map f) = true
  | [], _, _, _ => rfl
  | a :: l, i, h, k => by
    simp only [List.map_cons, wfBody, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun t ht => ?_, wf_map f l _ (by omega) fun b hb => k b (.tail _ hb)⟩
    have := List.all_eq_true.1 (k a (.head _)) t ht
    cases t <;> simp_all [Atom.lt]; omega

theorem id_eval {n} {x : List W} (l : x.length = n) : (idFn n).eval F x = x := by
  exact (nodes_eval ..).trans ((seg_in (idFn n) x le_rfl).trans (Cert.Inv.range_map_getD l))

theorem join_eval (L b) (x : List W) : (joinFn L b).eval F x = joined L b x := by
  have S := sat_map _ (fun _ => rfl) _ _ ((joinFn L b).nodes_sat F x (wf_map (n := 2 * L) _ _ _ le_rfl fun j hj => by
    have := List.mem_range.1 hj; simp [Stmt.atoms, Atom.lt]; omega))
  refine (nodes_eval ..).trans (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.1 hj
  have := S j (by simpa using hj)
  simp only [List.getElem_range, Stmt.Sat] at this
  erw [this, ← Fn.nodes_in F (joinFn L b) x j (by show j < 2 * L; omega), ← Fn.nodes_in F (joinFn L b) x (L + j) (by show _ < 2 * L; omega)]
  simp [catEval, catNat, Atom.eval, Nat.shiftRight_eq_div_pow]

theorem fetch_eval {L g h lo} (hh : h < 2) (hg : g ≤ 15) (x : List W) : (fetchFn L g h lo).eval F x =
    Small.words x (List.range' (2 * L * ((x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo % 2 ^ 16 / 2 % 2 ^ g) + h * L) L) := by
  have lt (e j) (he : e < 2 ^ g) (hj : j < L) : 2 * L * e + h * L + j < 2 * L * 2 ^ g := by
    have := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt he); have := Nat.mul_le_mul_right L (Nat.le_of_lt_succ hh); rw [Nat.mul_succ] at *; omega
  have S := (fetchFn L g h lo).nodes_sat F x (by
    simp only [fetchFn, wfBody, Bool.and_eq_true]
    refine ⟨by simp [Stmt.atoms, Atom.lt], wf_map (n := 2 * L * 2 ^ g + 2) _ _ _ le_rfl fun j hj => ?_⟩
    simp only [Stmt.atoms, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq] at hj ⊢
    exact ⟨by omega, fun e he => by have := lt e j he hj; omega⟩)
  have i := Fn.nodes_in F (fetchFn L g h lo) x
  have T := sat_map _ (fun _ => rfl) _ _ S.2
  have s := S.1
  refine (nodes_eval ..).trans ?_
  generalize Fn.nodes _ _ _ = σ at *
  simp only [fetchFn, Stmt.Sat, Stmt.width, Nat.add_sub_cancel, List.length_range, List.getElem_range] at i T s
  have v : (σ (2 * L * 2 ^ g + 1)).toNat = (x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo % 2 ^ 16 / 2 % 2 ^ g := by
    have a : 2 ^ g ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hg
    rw [s, ← i _ (by omega)]
    simp only [catEval, catNat, Atom.eval, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, mul_zero, add_zero]
    rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (by omega)), pow_succ, ← Nat.div_div_eq_div_mul, show 2 ^ 16 = 2 * 2 ^ 15 from rfl, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hg)]
  have e : (σ (2 * L * 2 ^ g + 1)).toNat < 2 ^ g := v ▸ Nat.mod_lt _ (by positivity)
  rw [← v, Small.words, List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [T j hj, evN, List.getD_eq_getElem _ _ (by simpa using e)]
  simpa [Atom.eval] using i _ ((lt _ j e hj).trans (Nat.lt_succ_self _))

theorem signed_eval {L g lo fetch flip} (x : List W) (l : x.length = 2 * L * 2 ^ g + 1) (lf : (F.fn fetch x).length = L) (lg : ∀ y, (F.fn flip y).length = L) :
    (signedFn L g lo fetch flip).eval F x = F.fn flip (F.fn fetch x ++ [.ofNat 64 ((x.getD (2 * L * 2 ^ g) 0).toNat / 2 ^ lo % 2 ^ 16)]) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (signedFn L g lo fetch flip) x (by
    simp only [signedFn, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]
    exact ⟨nodes_lt (by omega), by simp [Atom.lt]; omega, nodes_lt (by omega), trivial⟩) l
  rw [r]; clear r
  simp only [signedFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.add_sub_cancel] at s e ⊢
  rw [← e] at s
  rw [seg_of s.1 lf, show x.getD (2 * L * 2 ^ g) 0 = σ (2 * L * 2 ^ g) by rw [e, seg_getD (by omega), Nat.zero_add], ← seg_of s.2.2.1 (lg _), seg_add]
  simp [seg, s.2.1, catEval, catNat, Atom.eval, Nat.shiftRight_eq_div_pow]

theorem flip_sound {parts L} (c : flipOk parts L = true) (G : Gives F parts) (l : ∀ y, (F.fn 2 y).length = L) {e : List W} (le : e.length = L) (d : W) :
    (∀ y, (F.fn 1 y).length = L) ∧ F.fn 1 (e ++ [d]) = if d.toNat % 2 = 1 then F.fn 2 e else e := by
  simp only [flipOk, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨f, ef, ⟨-, g0, a0, b0⟩, g1, a1, b1⟩ := c
  have w : Small.words (e ++ [d]) (List.range L) = e := by
    exact (List.map_congr_left fun i hi => List.getD_append _ _ _ _ (le ▸ List.mem_range.1 hi)).trans (Cert.Inv.range_map_getD le)
  have one (y : List W) (h : (y.getD L 0).toNat % 2 = 1) : F.fn 1 y = F.fn 2 (Small.words y (List.range L)) := by
    rw [G 1 f ef, ← fix_sound a1 (by decide) (by simpa using h), sameFn_sound (G.inlines _) b1]; exact Text.wide_eval (Nat.le_succ _) l y
  have zero (y : List W) (h : ¬ (y.getD L 0).toNat % 2 = 1) : F.fn 1 y = Small.words y (List.range L) := by
    rw [G 1 f ef, ← fix_sound a0 (by decide) (by rw [Nat.shiftRight_zero]; omega), sameFn_sound (Inlines.nil F) b0]; exact (nodes_eval ..).trans (seg_in _ y (Nat.le_succ _))
  refine ⟨fun y => ?_, ?_⟩
  · by_cases h : (y.getD L 0).toNat % 2 = 1
    · rw [one y h, l]
    · rw [zero y h]; simp [Small.words]
  · have : (e ++ [d]).getD L 0 = d := by simp [← le]
    split
    · rw [one _ (by rwa [this]), w]
    · rw [zero _ (by rwa [this]), w]

/-- What is asked of canon and neg. -/
def Fit (X : Format p) (L cin : ℕ) (F : Calls) : Prop := (∀ y, (F.fn 0 y).length = L ∧ (F.fn 2 y).length = L) ∧
  ∀ e v, e.length = L → (X.rep cin e v → X.rep 0 (F.fn 0 e) v) ∧ (X.rep 0 e v → X.rep 1 (F.fn 2 e) (-v))

theorem refs_part {parts L g} (G : Gives F (parts ++ (refs L parts.length g).map some)) : Gives F parts ∧ Text.Part F parts.length (refs L parts.length g) :=
  ⟨fun i f e => G i f (by
    have lt : i < parts.length := by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at e
    rwa [List.getElem?_append_left lt]),
   fun i f e => G _ f (by rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)⟩

theorem element_length (e) : (D.form.element e).length = D.form.limbs := by simp [Form.element, Form.cells]

theorem view_value {b g split i base q} (B : Text.Part F b (refs D.form.limbs b g)) (x : List W) : Part.value F x (view D split b i base q) = entry D split i (x.drop base) q := by
  have w : Small.words x ((cells D split i q).map (base + ·)) = Small.words (x.drop base) (cells D split i q) := by simp [Small.words]
  simp only [Part.value, view, entry, w]
  split
  · rw [show F.fn (b + 1 + q.2.1 % 2) _ = joined D.form.limbs (q.2.1 % 2) _ from by
      rcases Nat.mod_two_eq_zero_or_one q.2.1 with h | h <;> rw [h]
      · exact (B 1 _ rfl _).trans (join_eval ..)
      · exact (B 2 _ rfl _).trans (join_eval ..)]
    exact Cert.Inv.range_map_getD (by simp [joined])
  · have l : (Small.words (x.drop base) (cells D split i q)).length = D.form.limbs := by
      simp only [Small.words, cells, List.length_map]; split_ifs <;> simp_all
    erw [B 0 _ rfl, id_eval l]; exact Cert.Inv.range_map_getD l

/-- STATUS: the checks give `Joins`, over parts that fit the format. -/
theorem joins_sound {K : Field} {P parts fixed cin b v} {laws : ℕ → List Pair} (c1 : K.named P = true) (c2 : flipOk parts D.form.limbs = true) (hb : parts.length = b) (hv : views D K.split b = v)
    (L : ∀ g ∈ 0 :: sizes D, Laws (withRefs D parts g) (laws g)) (c3 : ∀ x ∈ tablesCalls D, Seen P (numbered (laws 0)) (tablesSight D v x.1 x.2))
    (c4 : (pickCalls D).all (fun x => pickFits D x.1 x.2) = true) (c5 : ∀ x ∈ pickCalls D, Seen P (numbered (laws x.1)) (pickSight D b x.2))
    (le : X.le 0 1) (h : ∀ F, Gives F parts → Fit X D.form.limbs cin F) : Joins X D K cin fixed P := by
  subst hb hv
  refine ⟨c1, fun i hi k hk => ?_, fun k hk => ?_⟩
  · have c := c3 (i, k) (by simp [tablesCalls, hi, hk])
    have e : tablesSight D (views D K.split parts.length) i k = ⟨tablesSum D i k 0, memoryWords + words D i, words D i, (places D i).map (view D K.split parts.length i 0),
        (places D i).map (wanted D K.split parts.length i ((pieces D i).getD k [])), none⟩ := by
      simp only [tablesSight, views, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, List.map_map]
      congr 2; funext x; simp only [Function.comp, wanted]; split <;> simp [*, view]
    refine seen_sound (L 0 (.head _)) (e ▸ c) rfl fun F x y G _ _ s q hq => ?_
    obtain ⟨G, B⟩ := refs_part G
    have := s q hq
    rw [view_value B, List.drop_zero] at this
    unfold wanted at this
    split <;> rename_i e <;> simp only [e] at this
    · intro v r
      rw [this, Part.value, Cert.Inv.range_map_getD ((h F G).1 _).1]
      exact ((h F G).2 _ v (by simp [Small.words, element_length])).1 r
    · rw [this, view_value B]
  · have hg : (((picks D).getD k []).getD 3 0).log2 ∈ sizes D := by
      rw [sizes, List.mem_eraseDups]; exact List.mem_map.2 ⟨_, by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk, rfl⟩
    have m : (_, k) ∈ pickCalls D := List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    have c := List.all_eq_true.1 c4 _ m
    have c' := c5 _ m
    simp only [pickFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    obtain ⟨⟨e1, e2⟩, e3⟩ := c
    refine seen_sound (L _ (.tail _ hg)) c' rfl fun F x y G o more s => ⟨fun q hq => ?_, fun a ha na => ?_⟩
    · obtain ⟨G', B⟩ := refs_part G
      clear c' more G hg m
      generalize (picks D).getD k [] = c at *
      generalize (c.getD 3 0).log2 = g at *
      intro d v r
      have G := G'
      have := s q hq
      have q2 : q.2 < 2 := by simp only [written, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq; obtain ⟨_, _, rfl | rfl⟩ := hq <;> simp
      have l : (Small.words y (D.form.element (c.getD q.2 0 + q.1))).length = D.form.limbs := by simp [Small.words, element_length]
      simp only [Part.value] at this
      erw [B 0 _ rfl, id_eval l, Cert.Inv.range_map_getD l] at this
      rw [this]
      generalize ez : Small.words x (List.range' memoryWords (2 * D.form.limbs * 2 ^ g) ++ [digitsAt + (c.getD 4 0 + q.1) / 4]) = z
      have lz : z.length = 2 * D.form.limbs * 2 ^ g + 1 := by simp [← ez, Small.words]
      have dz : (z.getD (2 * D.form.limbs * 2 ^ g) 0).toNat / 2 ^ (16 * ((c.getD 4 0 + q.1) % 4)) % 2 ^ 16 = d := by simp [← ez, Small.words, d, digit]
      have lt : d / 2 % 2 ^ g < 2 ^ g := Nat.mod_lt _ (by positivity)
      have fe : (fetchFn D.form.limbs g q.2 (16 * ((c.getD 4 0 + q.1) % 4))).eval F z =
          Small.words x (List.range' (memoryWords + D.form.entry * (d / 2 % c.getD 3 0) + q.2 * D.form.limbs) D.form.limbs) := by
        rw [fetch_eval q2 e2, dz, e1, e3, ← ez]
        simp only [Small.words, List.range'_eq_map_range, List.map_map]
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 hj
        have : 2 * D.form.limbs * (d / 2 % 2 ^ g) + q.2 * D.form.limbs + j < 2 * D.form.limbs * 2 ^ g := by
          have := Nat.mul_le_mul_left (2 * D.form.limbs) (Nat.succ_le_of_lt lt); have := Nat.mul_le_mul_right D.form.limbs (Nat.le_of_lt_succ q2); rw [Nat.mul_succ] at *; omega
        simp only [Function.comp, List.map_append, List.map_map]
        rw [List.getD_append _ _ _ _ (by simpa using this), getD_range this]; simp [Nat.add_assoc]
      have m4 : (c.getD 4 0 + q.1) % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize (c.getD 4 0 + q.1) % 4 = u at *
      generalize Small.words x (List.range' (memoryWords + _ + _) _) = E at fe r
      have lE : E.length = D.form.limbs := by rw [← fe]; simp [Fn.eval, fetchFn, nodes]
      obtain ⟨j, hh⟩ := q
      obtain rfl | rfl : hh = 0 ∨ hh = 1 := by simp at q2; omega
      · rw [show F.fn (parts.length + 3 + 8 * 0 + u) z = E from by rw [← fe, Nat.add_assoc, Nat.add_assoc]; exact B _ _ (by interval_cases u <;> rfl) z, Cert.Inv.range_map_getD lE]
        simpa using r
      · have f1 : F.fn (parts.length + 7 + u) z = E := by rw [← fe, Nat.add_assoc]; exact B _ _ (by interval_cases u <;> rfl) z
        have fl := fun d => flip_sound c2 G (fun y => ((h F G).1 y).2) lE d
        rw [show F.fn (parts.length + 3 + 8 * 1 + u) z = _ from by
          rw [Nat.add_assoc, Nat.add_assoc, B _ (signedFn D.form.limbs g (16 * u) (parts.length + 7 + u) 1) (by interval_cases u <;> rfl) z, signed_eval z lz (f1 ▸ lE) (fl 0).1, f1, dz],
          Cert.Inv.range_map_getD ((fl 0).1 _), (fl _).2]
        have : (BitVec.ofNat 64 d).toNat % 2 = d % 2 := by rw [BitVec.toNat_ofNat]; omega
        simp only [this, true_and]
        split
        · exact ((h F G).2 E v lE).2 r
        · exact X.rep_mono le r
    · exact more _ rfl (Nat.le_add_right ..) a ha fun t => let ⟨q, hq, m⟩ := List.mem_flatMap.1 t; na q hq m

end NistP.Small.Seam
