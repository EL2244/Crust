import NistP.Small.Extra.Aims
import NistP.Small.Extra.Spare
/-! # fastp_group on storage of the caller (statement) -/
namespace NistP.Small.Extra
open Isa (W Fn Calls)
open Isa.Sym (Trie)
open NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Across
open NistP.SmallBase NistP.SmallBase.Trace Expect Expect.Batch
open NistP.SmallBase.Words.Modulus (Gives)

def claimCall : Code := .ret (calls "fastp_check_claim" [.get 1, .get 2, .narrow (.get 3) (.num (8 * workWords)), .get 4])
/-- turn0 asks for the size, claim checks one claim, stage n a group of n. -/
def staging (P : Program) (l : List Lay) (ns : List ℕ) : Program :=
  ⟨("turn0", ⟨5, 5, laying l P.data.length sizing⟩) :: ("claim", ⟨5, 5, laying l P.data.length claimCall⟩) ::
    (ns.map (fun n => (s!"stage{n}", ⟨6, 6, laying l P.data.length (groupCall n)⟩)) ++ P.funcs), P.data ++ l.map (·.datum)⟩

def groupRuns (D : Dump) : List ℕ := (group D default).runs
/-- The runs of groups and of single claims -/
def stageRuns (D : Dump) : List ℕ := groupRuns D ++ [97, 23, 25, 27, 28, 10, 6, 11, 24, 46]
def stageEntry (D : Dump) (n : ℕ) : Sum := stageSum s!"stage{n}" extraWords (6 * D.form.size * n) (16 * n)
def startAt (D : Dump) (front : ℕ) : ℕ := front + (D.comb 0).at'.getD (D.comb 0).shape.count 0
/-- The bytes of the claims and the random bytes, one to an input, and the start of G's public comb, whose tables begin at word front of the curve -/
def stageGiven (D : Dump) (front : ℕ) (c : Case) : List Given :=
  let (s, a) := (D.form.size, roomWords + curveWords + extraWords + workWords)
  (List.range (6 * c.count)).flatMap (fun k => (List.range s).map fun j => .bytes (a + (s * k + j)) (c.source (k / 6) (k % 6)) j 1) ++
    (List.range c.count).flatMap (fun i => (List.range 16).map fun j => .bytes (a + 6 * s * c.count + (16 * i + j)) (3000 + i) j 1) ++
    [0, 1].map fun h => .elem 0 (List.range' (roomWords + (startAt D front + h * D.form.limbs)) D.form.limbs) (30 + h)
/-- The numbers of the spare claims; of the first h, the 16 bytes that are read -/
def spelled (D : Dump) : List (List ℕ) := (List.range 48).map fun k => values (if k = 5 then (spareBytes D k).take 16 else spareBytes D k)
def stageTrees (K : Consts) (c : Case) (sp : List (List ℕ)) (x y : ℕ) : Trees where
  tree _ := fun S => Expect.Batch.group (with' S (sp.zipIdx.map fun e => (4000 + e.2, f S "table" (e.1.map S.num)))) K c x y
  natural _ := fun H => by
    rw [group_map (with_hom H _ H.inp)]
    simp only [Expect.pairs, List.map_map, Function.comp_def, f_map H, H.num]
  same := rfl
  tests _ _ := rfl

variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- Number q of claim i -/
def numberOf (C : Curve) (l : List (Bytes × Bytes)) (i q : ℕ) : Bytes := part C.bytes (l.getD i default).1 q
/-- The claims have the keys of the case. -/
structure Sorted (C : Curve) (c : Case) (l : List (Bytes × Bytes)) : Prop where
  count : c.count = l.length
  same : ∀ i < c.count, ∀ q < 2, numberOf C l (c.key.idxOf (c.keyOf i)) q = numberOf C l i q
  apart : ∀ i < c.count, ∀ j < c.keyOf i, j ≠ 0 → ¬ ∀ q < 2, beNat (numberOf C l (c.key.idxOf j) q) = beNat (numberOf C l (c.key.idxOf (c.keyOf i)) q)
def Holds (C : Curve) (x : Bytes) : Prop := Claim C (part C.bytes x 0) (part C.bytes x 1) (part C.bytes x 2) (part C.bytes x 3) (part C.bytes x 4) (part C.bytes x 5)
/-- The equation of the group, with the weights of its random bytes -/
def Passes (C : Curve) (K : Consts) (l : List (Bytes × Bytes)) : Prop :=
  ∃ c, Sorted C c l ∧ Batch.Equation C K c (fun h => beNat (numberOf C l ((h - 2000) / 6) ((h - 2000) % 6))) fun i => beNat (l.getD i default).2
/-- The words of the curve from front on have the start of G's public comb in its place. -/
def Started (C : Curve) (D : Dump) (X : Format C.p) (front : ℕ) (xc : List W) : Prop :=
  ∃ q : C.F × C.F, Over 1 (2 • C.G) q ∧ X.rep 0 (words xc (List.range' (startAt D front) D.form.limbs)) q.1 ∧ X.rep 0 (words xc (List.range' (startAt D front + D.form.limbs) D.form.limbs)) q.2

/-- The caller for groups of this case does its part, if the functions outside the text do what the assembly does. -/
def StageOk (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (runs : List ℕ) (lays : List Lay) (front : ℕ) (c : Case) : Prop := ∀ Y f J control, Obeying runs Y C D R X f J control →
  ∀ ι x z, Batch.Given C (laid ((spelled D).zipIdx.map fun e => (4000 + e.2, e.1)) ι) c x z → let u := stageEntry D c.count
    ∀ m args v, P.Loaded m → Sym.Ins m u.objs u.params args v → (u.params.zip args).Pairwise (PairOk u) → (∀ g ∈ stageGiven D front c, g.Holds (Seam.flat X D.form.limbs) ι v) →
      ∃ t o, Edge.Call P Y u.name args m (u.Gives m args t) ∧ Shows X (t.getLastD 0 :: t.dropLast) (byteWant 0) [[o]] ∧ Batch.Outcome C D.consts c x z o ∧
        ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (t.drop roomWords).take (curveWords + extraWords) = (overlaid roomWords extraWords lays).map (·.eval σ)

theorem stage_ok {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le r A} {K : Key} {means inl laws known late runs lays front c sp} {groups : List (List (List Bool))} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : (stageTrees (K.consts false) c sp C.gx C.gy).bt A false = late)
    (h : (ready D P K runs r && decide (c.count ≤ 100) && decide (C.gx < C.p) && decide (C.gy < C.p) && spelled D == sp) = true) (all : late.paths.all groups.flatten.contains = true)
    (w : ∀ l ∈ groups, Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D runs r)) (stageEntry D c.count) l (context A le means laws (keyed (infos D runs r)) known) (stageGiven D front c)
      (stageAims roomWords extraWords lays late)) : StageOk C D R X P runs lays front c := by
  intro Y f J control O ι x z g u m args v ld I pw giv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rd, few⟩, lx⟩, ly⟩, rfl⟩ := h
  have kk : D.consts = K.consts false := by
    have := rd; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  obtain ⟨a, b⟩ := g.base.2.2.unique C.G_isAff
  have a : x 4002 = C.gx := by simpa [Nat.mod_eq_of_lt g.base.1, Nat.mod_eq_of_lt lx] using congrArg ZMod.val a
  have b : x 4003 = C.gy := by simpa [Nat.mod_eq_of_lt (show x 4003 < C.p from g.base.2.1), Nat.mod_eq_of_lt ly] using congrArg ZMod.val b
  obtain ⟨t, out, j, b1, b2, ⟨o, rfl, q⟩, b4⟩ := turn_grouped (Q := fun out => ∃ o, out = [[o]] ∧ Batch.Outcome C D.consts c x z o) hl hb U hr wf L S e rd all w (fun ι' s => by
    have tb (l : List ℕ) : Expect.f (real C.p (ideal C R) ι') "table" (l.map (real C.p (ideal C R) ι').num) = l := by
      show (l.map ([·])).flatten = l
      induction l <;> simp_all
    simp only [stageTrees, tb, with_real, ← kk, ← a, ← b]
    exact Batch.group_real (ok.of false) (g.congr few fun i hi => by simp only [laid, inp_real, s i hi])) O ld I pw giv
  obtain rfl : j = 0 := by obtain ⟨_, a, e⟩ := b2; have := a.length_eq; have := congrArg List.length e; simp [byteWant] at *; omega
  exact ⟨t, o, b1, b2, q, b4⟩

omit rt in
theorem spare_facts (ok : spareOk C D = true) {x : ℕ → ℕ} (hx : ∀ k < 48, ∀ h, h = 4000 + k → x h = beNat (spareBytes D k)) : D.form.size = C.bytes ∧ (C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66) ∧
    Batch.At x 4002 C.G ∧ x 4005 = 0 ∧ ∀ v < 8, v ≠ 0 → x (4004 + 6 * v) < C.n ∧ x (4005 + 6 * v) = 0 ∧ Batch.At x (4002 + 6 * v) ((x (4004 + 6 * v) : C.S) • C.G) := by
  simp only [spareOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at ok
  obtain ⟨⟨⟨⟨⟨-, sz⟩, cv⟩, -⟩, ⟨⟨⟨gx, gy⟩, lx⟩, ly⟩, bl⟩, sp⟩ := ok
  refine ⟨sz, cv, ?_, (hx 5 (by decide) _ rfl).trans bl, fun v hv v0 => ?_⟩
  · simp only [Batch.At, hx 2 (by decide) _ rfl, hx 3 (by decide) (4002 + 1) rfl, gx, gy]; exact ⟨lx, ly, C.G_isAff⟩
  · obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := sp v (by omega)
    simp only [Batch.At, hx (6 * v + 4) (by omega) (4004 + 6 * v) (by omega), hx (6 * v + 5) (by omega) (4005 + 6 * v) (by omega), hx (6 * v + 2) (by omega) (4002 + 6 * v) (by omega),
      hx (6 * v + 3) (by omega) (4002 + 6 * v + 1) (by omega), Nat.cast_smul_eq_nsmul]
    exact ⟨a, b, c, d, isMul_sound (ZMod.natCast_self _) (by rw [Nat.cast_sub (by have := C.three_lt_n; have := C.n_lt_p; omega)]; simp) C.G_isAff e⟩

omit rt in
theorem spelled_at : ∀ (l : List (List ℕ)) (k h : ℕ), ((l.zipIdx k).map fun e => (4000 + e.2, e.1)).lookup h = if 4000 + k ≤ h then l[h - (4000 + k)]? else none
  | [], _, _ => by simp
  | a :: l, k, h => by
    rw [List.zipIdx_cons, List.map_cons, List.lookup_cons, spelled_at l]
    by_cases e : h = 4000 + k
    · simp [e]
    · rw [beq_false_of_ne e]
      show (if _ then _ else _) = _
      by_cases c : 4000 + (k + 1) ≤ h
      · rw [if_pos c, if_pos (by omega), show h - (4000 + k) = h - (4000 + (k + 1)) + 1 by omega]; rfl
      · rw [if_neg c, if_neg (by omega)]

def caseOk (c : Case) : Bool := c.count ≤ 100 && (List.range c.count).all (0 < c.keyOf ·) && (List.range c.keys).all fun j => j == 0 || c.key.contains j

/-- STATUS: what the caller that lays the words does for the listed cases, fastp_group does on any storage that holds these words. -/
theorem group_part {R P runs lays front g F} {cs : List Case} (ok : spareOk C D = true) (fit : layable extraWords lays = true) (room : startAt D front + 2 * D.form.limbs ≤ curveWords) (ef : P.funcs.lookup "fastp_group" = some F)
    (dat : ∀ i e, lays[i]? = some e → P.data[g + i]? = some e.datum)
    (t : ∀ c ∈ cs, caseOk c = true ∧ P.funcs.lookup s!"stage{c.count}" = some ⟨6, 6, laying lays g (groupCall c.count)⟩ ∧ StageOk C D R X P runs lays front c)
    {Y f J control} (O : Obeying runs Y C D R X f J control) {m c e w r a z xc xe l} (ls : ∃ k ∈ cs, Sorted C k l) (row : Rowed C.bytes l) (me : xe.length = extraWords) (L : Laid lays xc xe)
    (st : Started C D X front xc) (S : Stage P m c e w r a z xc xe (firsts l) (seconds l)) :
    Edge.Call P Y "fastp_group" [.ptr c, .ptr e, .ptr w, .ptr r, .ptr a, .ptr z, .int l.length] m (Left m w r fun o => o ≤ 2 ∧ (o = 0 → Passes C D.consts l) ∧ (o = 1 → ¬ ∀ x ∈ l, Holds C x.1)) := by
  obtain ⟨k, hk, so⟩ := ls
  obtain ⟨ck, eg, t⟩ := t k hk
  obtain ⟨q, oq, q1, q2⟩ := st
  simp only [caseOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ck
  obtain ⟨⟨few, k1⟩, k2⟩ := ck
  let ι (h : ℕ) : List ℕ := if h = 30 then [q.1.val] else if h = 31 then [q.2.val] else if h < 3000 then values (numberOf C l ((h - 2000) / 6) ((h - 2000) % 6)) else values (l.getD (h - 3000) default).2
  let y (h : ℕ) : ℕ := beNat (numberOf C l ((h - 2000) / 6) ((h - 2000) % 6))
  let x (h : ℕ) : ℕ := if h < 4000 then y h else beNat (spareBytes D (h - 4000))
  obtain ⟨sz, cv, base, blank, spare⟩ := spare_facts (x := x) ok fun k _ h e => by simp only [x, e]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have src (i q) (hi : i < k.count) (hq : q < 6) : 2000 ≤ k.source i q ∧ k.source i q + 1 < 3000 ∧ numberOf C l ((k.source i q - 2000) / 6) ((k.source i q - 2000) % 6) = numberOf C l i q := by
    have := List.idxOf_le_length (a := k.keyOf i) (l := k.key)
    rw [Case.source, if_pos hi]
    unfold Case.count at few hi
    split <;> rename_i h2 <;> refine ⟨by omega, by omega, ?_⟩
    · rw [← so.same i hi q h2]; exact congrArg₂ (numberOf C l) (by omega) (by omega)
    · exact congrArg₂ (numberOf C l) (by omega) (by omega)
  have mem (i) (hi : i < k.count) : l.getD i default ∈ l := by rw [List.getD_eq_getElem _ _ (so.count ▸ hi)]; exact List.getElem_mem _
  have ln (i q) (hi : i < k.count) (hq : q < 6) : (numberOf C l i q).length = C.bytes := by
    have := Nat.mul_le_mul_left C.bytes (Nat.succ_le_of_lt hq)
    simp only [numberOf, part, List.length_take, List.length_drop, (row _ (mem i hi)).1]; rw [Nat.mul_succ] at *; omega
  have xs (i q) (hi : i < k.count) (hq : q < 6) : x (k.source i q) = beNat (numberOf C l i q) := by have := src i q hi hq; simp only [x, y]; rw [if_pos (by omega), this.2.2]
  have is (i q) (hi : i < k.count) (hq : q < 6) : ι (k.source i q) = values (numberOf C l i q) := by
    have := src i q hi hq; simp only [ι]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), this.2.2]
  have ir (i) (hi : i < k.count) : ι (3000 + i) = values (l.getD i default).2 := by simp only [ι]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have low (h) (hh : h < 4000) : laid ((spelled D).zipIdx.map fun e => (4000 + e.2, e.1)) ι h = ι h := by rw [laid, spelled_at, if_neg (by omega)]; rfl
  have idx (j) (hj : j ∈ k.key) : k.key.idxOf j < k.count ∧ k.keyOf (k.key.idxOf j) = j := by
    have lt := List.idxOf_lt_length_of_mem hj
    exact ⟨lt, by rw [Case.keyOf, List.getD_eq_getElem _ _ lt, List.getElem_idxOf lt]⟩
  have G : Batch.Given C (laid ((spelled D).zipIdx.map fun e => (4000 + e.2, e.1)) ι) k x fun i => (l.getD i default).2 :=
    ⟨cv, ⟨k1, fun j hj j0 => (k2 j hj).resolve_left j0⟩, fun i hi q hq => ⟨_, (low _ (by have := src i q hi hq; omega)).trans (is i q hi hq), ln i q hi hq, (xs i q hi hq).symm⟩,
      fun i hi => ⟨(low _ (by omega)).trans (ir i hi), (row _ (mem i hi)).2⟩,
      fun i hi j hj j0 all => so.apart i hi j hj j0 fun q hq => by
        have a := idx j ((k2 j (hj.trans (Batch.keyOf_lt k i))).resolve_left j0)
        rw [so.same i hi q hq, ← xs i q hi (by omega), ← all q hq, xs _ q a.1 (by omega)],
      fun v hv q hq n5 => ⟨spareBytes D (6 * v + q), by
        rw [laid, spelled_at, if_pos (by omega), show 4000 + 6 * v + q - (4000 + 0) = 6 * v + q by omega]
        simp [spelled, n5, show 6 * v + q < 48 by omega], by simp [spareBytes, sz], by simp only [x]; rw [if_neg (by omega), show 4000 + 6 * v + q - 4000 = 6 * v + q by omega]⟩,
      base, ⟨(spareBytes D 5).take 16, by rw [laid, spelled_at, if_pos (by omega)]; simp [spelled], by rcases cv with h | h <;> simp [spareBytes, sz, h.2], by
        replace blank : beNat (spareBytes D 5) = 0 := blank
        rw [← List.take_append_drop 16 (spareBytes D 5), beNat_append] at blank; simpa [List.take_take] using (Nat.add_eq_zero_iff.1 blank).1⟩, spare, q, ⟨low 30 (by decide), low 31 (by decide)⟩, oq⟩
  have f1 := flatten_part (l.map (·.1)) (by simpa using fun a b h => (row _ h).1)
  have f2 := flatten_part (l.map (·.2)) (by simpa using fun a b h => (row _ h).2)
  have l1 : (firsts l).length = 6 * D.form.size * k.count := by rw [sz, so.count, firsts, (f1 0).1, List.length_map]
  have l2 : (seconds l).length = 16 * k.count := by rw [so.count, seconds, (f2 0).1, List.length_map]
  have nw : Is #[.ptr r, .ptr c, .ptr e, .ptr w, .ptr a, .ptr z] (.narrow (.get 3) (.num (8 * workWords))) (.ptr w) := fun _ _ _ _ _ q =>
    Wp.narrow (Is.get (z := .ptr w) 3 rfl nofun _ _ _ _ _ (Wp.num ⟨S.first.work.1.le, S.first.work.2.1.ge, by rwa [← S.first.work.2.1, show ({ w with lo := w.off, hi := w.hi } : Ptr) = w by have := S.first.work.1; cases w; cases this; rfl]⟩))
  rw [← so.count]
  refine staged (X := X) S (me ▸ fit) L eg ef dat
    (Is.args (.cons ⟨.get 1 rfl, nofun⟩ (.cons ⟨.get 2 rfl, nofun⟩ (.cons ⟨nw, nofun⟩ (.cons ⟨.get 0 rfl, nofun⟩ (.cons ⟨.get 4 rfl, nofun⟩ (.cons ⟨.get 5 rfl, nofun⟩ (.cons ⟨.num, nofun⟩ .nil))))))) ⟨rfl, rfl, rfl⟩) ?_
  intro u b xr xw lr lw v I pw
  have eu : u = stageEntry D k.count := by simp only [u, stageEntry, me, l1, l2]
  have lc := S.first.curve.2.1
  have byte (s : Bytes) (j) (hj : j < s.length) (h p) (e1 : v.getD p 0 = .ofNat 64 s[j].toNat) (e2 : ι h = values s) : Given.Holds (Seam.flat X D.form.limbs) ι v (.bytes p h j 1) := by
    have := s[j].toNat_lt
    simp only [Given.Holds, List.range_one, List.map, Fields, and_true, e1, e2, Nat.add_zero, values, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    congr 1; omega
  have tail (p) : v.getD (roomWords + curveWords + extraWords + workWords + p) 0 = (asWords (firsts l) ++ asWords (seconds l)).getD p 0 := by
    simp only [v, List.getD_eq_getElem?_getD, List.append_nil, ← List.getElem?_drop]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [lr, lc, me, lw, Nat.add_assoc])]
  have row' {n} {ls : List Bytes} (hl : ∀ x ∈ ls, x.length = n) (i) (hi : i < ls.length) (j) (hj : j < n) : ls.flatten[n * i + j]? = ls[i][j]? := by
    rw [← List.getElem?_drop, (flatten_part ls hl i).2.1, List.drop_eq_getElem_cons hi, List.flatten_cons, List.getElem?_append_left (hl _ (List.getElem_mem hi) ▸ hj)]
  obtain ⟨t', o, b1, b2, b3, b4⟩ := t Y f J control O ι x _ G m b v S.first.loaded (eu ▸ I) (eu ▸ pw) fun g hg => by
    simp only [stageGiven, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (⟨n, hn, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨h, hh, rfl⟩
    · have hi : n / 6 < k.count := by omega
      have hq : n % 6 < 6 := Nat.mod_lt _ (by decide)
      have b6 := Nat.mul_le_mul_left C.bytes (Nat.succ_le_of_lt hq)
      have bn := Nat.mul_le_mul_left C.bytes (Nat.succ_le_of_lt hn)
      rw [sz] at hj ⊢
      rw [Nat.mul_succ] at b6 bn
      refine byte _ j (by rwa [ln _ _ hi hq]) _ _ ?_ (is _ _ hi hq)
      have := row' (n := 6 * C.bytes) (ls := l.map (·.1)) (by simpa using fun a b h => (row _ h).1) (n / 6) (by simpa [← so.count] using hi) (C.bytes * (n % 6) + j) (by omega)
      rw [show 6 * C.bytes * (n / 6) + (C.bytes * (n % 6) + j) = C.bytes * n + j by rw [← Nat.add_assoc, Nat.mul_comm 6, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]] at this
      rw [tail, List.getD_append _ _ _ _ (by rw [asWords, List.length_map, l1, sz]; nlinarith), List.getD_eq_getElem?_getD, asWords, List.getElem?_map, firsts, this, List.getElem_map,
        ← List.getD_eq_getElem _ default, ← List.getElem?_drop, ← List.getElem?_take_of_lt hj]
      show (Option.map _ (numberOf C l (n / 6) (n % 6))[j]?).getD 0 = _
      rw [List.getElem?_eq_getElem (show j < (numberOf C l (n / 6) (n % 6)).length by rwa [ln _ _ hi hq])]
      rfl
    · refine byte _ j (by rwa [(row _ (mem i hi)).2]) _ _ ?_ (ir i hi)
      have := row' (n := 16) (ls := l.map (·.2)) (by simpa using fun a b h => (row _ h).2) i (by simpa [← so.count] using hi) j hj
      rw [Nat.add_assoc _ (6 * _ * _), tail, List.getD_append_right _ _ _ _ (by rw [asWords, List.length_map, l1]; omega), show (asWords (firsts l)).length = _ from (List.length_map ..).trans l1, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, asWords,
        List.getElem?_map, seconds, this, List.getElem_map, ← List.getD_eq_getElem _ default, List.getElem?_eq_getElem (show j < (l.getD i default).2.length by rwa [(row _ (mem i hi)).2])]
      rfl
    · have same (n) (hn : n + D.form.limbs ≤ curveWords) : words v (List.range' (roomWords + n) D.form.limbs) = words xc (List.range' n D.form.limbs) := by
        simp only [words, ← List.map_add_range', List.map_map]
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range'_1.1 hj
        simp only [v, Function.comp, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), lr, Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      rcases hh with rfl | rfl
      · simpa [Given.Holds, Seam.flat, ι, same _ (show startAt D front + D.form.limbs ≤ _ by omega)] using q1
      · simpa [Given.Holds, Seam.flat, ι, same _ (show startAt D front + D.form.limbs + D.form.limbs ≤ _ by omega)] using q2
  refine ⟨t', o, eu ▸ b1, b2, ⟨b3.1, fun z => ⟨k, so, ?_⟩, fun z all => ?_⟩, me ▸ b4⟩
  · obtain ⟨A, B, fm, sum⟩ := b3.2.1 z
    have e (i) (hi : i < k.count) (q) (hq : q < 6) : x (k.source i q) = y (k.source i q) ∧ x (k.source i q + 1) = y (k.source i q + 1) := by
      have := src i q hi hq; exact ⟨if_pos (by omega), if_pos (by omega)⟩
    refine ⟨A, B, fun i hi => ?_, sum ▸ Finset.sum_congr rfl fun i hi => ?_⟩
    · simpa only [Batch.Formed, Batch.At, e i hi 0 (by decide), e i hi 2 (by decide), e i hi 4 (by decide), e i hi 5 (by decide)] using fm i hi
    · simp only [Batch.defect, e i (Finset.mem_range.1 hi) 4 (by decide), e i (Finset.mem_range.1 hi) 5 (by decide), y]
  · obtain ⟨i, hi, bad⟩ := b3.2.2 z
    exact bad ((Batch.claim_iff (b := numberOf C l i) (by simp only [Case.source, if_pos hi]; exact ⟨rfl, rfl⟩) fun q hq => (xs i q hi hq).symm).1 (all _ (mem i hi)))

/-- Storage as fastp_init and fastp_extend leave it: the words of lays, the start of G's comb, and what T says of the curve -/
def Ready (C : Curve) (D : Dump) (X : Format C.p) (lays : List Lay) (front : ℕ) (T : List W → Prop) (xc xe : List W) : Prop := xe.length = extraWords ∧ Laid lays xc xe ∧ Started C D X front xc ∧ xc.length = curveWords ∧ T xc
/-- On such storage fastp_check_claim returns 0 exactly for a true claim. -/
def ChecksOne (C : Curve) (P : Program) (Y : Outside) (K : List W → List W → Prop) : Prop := ∀ m c e w o i xc xe x, x.length = 6 * C.bytes → K xc xe → Scene P m c e w o i xc xe 0 x →
  Edge.Call P Y "fastp_check_claim" [.ptr c, .ptr e, .ptr w, .ptr i] m (After m w o 0 fun out => ∃ v, out = [[v]] ∧ (v = 0 ↔ Holds C x))
def SizeOk (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (runs : List ℕ) (lays : List Lay) : Prop :=
  ∀ Y f J control, Obeying runs Y C D R X f J control → ∀ ι, Turned X D.form.limbs P Y extraWords lays C.bytes 0 ι (· = [[C.bytes]])

theorem size_ok {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le r A} {K : Key} {means inl laws known late runs lays} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : (sized (K.consts false)).bt A false = late) (h : ready D P K runs r = true)
    (w : Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D runs r)) (turnSum "turn0" 0 extraWords 0) late.paths (context A le means laws (keyed (infos D runs r)) known) [] (turnAims 0 extraWords lays late)) :
    SizeOk C D R X P runs lays := fun Y f J control O ι m args v ld I pw _ => by
  have k : K.consts false = D.consts := by
    have := h; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  exact turn_covered (u := turnSum "turn0" 0 extraWords 0) (ι := ι) hl hb U hr wf L S e h w (fun ι' _ => ⟨_, status_holds _, by rw [k, (ok.of false).size]⟩) O ld I pw nofun

/-- The texts of the loops, the callers, and the size among the words that are laid -/
def staged' (C : Curve) (D : Dump) (P : Program) (lays : List Lay) (front g : ℕ) (cs : List Case) : Bool :=
  P.funcs.lookup "fastp_check_claims" == some claimsText && P.funcs.lookup "curve.c:some" == some someText && (P.funcs.lookup "fastp_group").isSome && (P.funcs.lookup "curve.c:size_of").isSome &&
    P.funcs.lookup "turn0" == some ⟨5, 5, laying lays g sizing⟩ && layable extraWords lays && spareOk C D && decide (startAt D front + 2 * D.form.limbs ≤ curveWords) && (0 < C.bytes && C.bytes < 100) &&
    lays.any (fun e => e.x == 1 && e.at' ≤ 180 && 180 - e.at' < e.words.length && e.words.getD (180 - e.at') 0 % 2 ^ 32 == C.bytes) &&
    cs.all fun c => caseOk c && P.funcs.lookup s!"stage{c.count}" == some ⟨6, 6, laying lays g (groupCall c.count)⟩

/-- STATUS: fastp_check_claims on claims all of whose groups have the size and the keys of a listed case, if single claims are checked as they should be. -/
theorem all_claims {R P lays ns front runs T} {cs : List Case} (ok : staged' C D (staging P lays ns) lays front P.data.length cs = true) (size : SizeOk C D R X (staging P lays ns) runs lays)
    (t : ∀ c ∈ cs, StageOk C D R X (staging P lays ns) runs lays front c) {Y f J control} (O : Obeying runs Y C D R X f J control) (one : ChecksOne C (staging P lays ns) Y (Ready C D X lays front T)) :
    ChecksAll C.bytes (staging P lays ns) Y (Ready C D X lays front T) (Holds C) (Passes C D.consts) fun l => ∃ c ∈ cs, Sorted C c l := by
  simp only [staged', Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, F, a3⟩, G, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, e, he, ⟨⟨e1, e2⟩, e3⟩, e4⟩, a10⟩ := ok
  have dat (i) (e : Lay) (h : lays[i]? = .some e) : (staging P lays ns).data[P.data.length + i]? = .some e.datum := by simp [staging, List.getElem?_append_right, h]
  refine checks_all a1 a2 a9 ⟨fun xc xe k => ?_, fun m c e w o i xc xe k S => ?_, one, fun m c e w r a z xc xe l _ _ ls row k S =>
    group_part a7 a6 a8 a3 dat (fun c hc => ⟨(a10 c hc).1, (a10 c hc).2, t c hc⟩) O ls row k.1 k.2.1 k.2.2.1 S⟩
  · have := k.2.1 e he _ e3
    rw [e1, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.add_sub_cancel' e2, List.getD_append _ _ _ _ (by rw [k.2.2.2.1]; decide)] at this
    rw [this, BitVec.toNat_ofNat, ← e4]; omega
  · refine inverted (X := X) S (k.1 ▸ a6) k.2.1 a5 a4 dat (Is.args (.cons ⟨.get 1 rfl, nofun⟩ (.cons ⟨.get 2 rfl, nofun⟩ .nil)) ⟨rfl, rfl, rfl⟩) fun a v I pw _ => ?_
    rw [k.1] at I pw ⊢
    obtain ⟨r, out, j, b1, b2, b3, b4⟩ := size Y f J control O (fun _ => []) m a v S.loaded I pw nofun
    exact ⟨r, out, j, b1, b2, ⟨by obtain ⟨_, a, e⟩ := b2; have := a.length_eq; have := congrArg List.length (e.trans b3); simp [byteWant] at *; omega, b3⟩, b4⟩

omit rt in
def stageSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (r : ℕ) (D : Dump) (P : Program) (runs : List ℕ) (lays : List Lay) (front x y : ℕ) (c : Case) : Stocks :=
  let tree (look) (S : Sig (Option Poly) (Option DT)) := BT.of look ((stageTrees D.consts c (spelled D) x y).tree false (lift (cap S)))
  Text.survey [.mk hunt (context {} le means .nil (keyed (infos D runs r)) .nil) (·.ok inl 4 means) (stageGiven D front c) (pathEnv P rules (taken true (jobs.map (·.sum) ++ outsides D runs r)) (stageEntry D c.count)) (stageEntry D c.count)
    fun look S => let t := tree look S; (t.paths, turnAims roomWords extraWords lays t)]

end NistP.Small.Extra
