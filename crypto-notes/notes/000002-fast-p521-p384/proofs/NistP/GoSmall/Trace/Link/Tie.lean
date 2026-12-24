import NistP.GoSmall.Trace.Link.Plan
import NistP.GoSmall.Words.ElementsScans
import NistP.GoSmall.Words.ModulusMain
import NistP.GoSmall.Words.BitsMain
import NistP.GoSmall.Words.DerMain
import NistP.GoSmall.Words.PlanesMain
import NistP.GoSmall.Words.Woven
import NistP.GoSmall.Words.EntriesPlanes384
import NistP.GoSmall.Words.EntriesPlanes521
import NistP.GoSmall.Words.EntriesPairs384
import NistP.GoSmall.Words.EntriesPairs521
import NistP.GoSmall.Words.EntriesTrios384
import NistP.GoSmall.Words.EntriesTrios521
import NistP.GoSmall.Asm.Neon
/-! # The relations of the plans are those that are proved of the texts (part of the statements) -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.Edge.Sym
set_option exponentiation.threshold 600

theorem weaker {P u Q} {R R' : List W → List W → Prop} (h : ActsOn P u Q R) (k : ∀ x y, R x y → R' x y) : ActsOn P u Q R' :=
  ⟨h.1, fun X m args x l i w q => (h.2 X m args x l i w q).mono fun _ _ ⟨e, f, y, g, r⟩ => ⟨e, f, y, k _ _ g, r⟩⟩

theorem _root_.NistP.GoSmall.Words.ActsOn.as {P u u' Q R} (h : ActsOn P u Q R) (e : { u with id := 0, fault := none } = u') : ActsOn P u' Q R := e ▸ h

/-- A parameter: `n` elements of `e` bytes that are written, read, or both; object number `k` once more, to be read; an integer. -/
inductive Par where
  | o (n : ℕ) (e := 8) | i (n : ℕ) (e := 8) | x (n : ℕ) | on (k : ℕ) | w

/-- The call of a function.  A result that is an array comes first.  With `lies`, what is written may lie on what is read. -/
def fn (name : String) (ps : List Par) (lies := false) (ret := false) : Sum :=
  let (params, objs) := ps.foldl (fun ((a, b) : List Edge.Sym.Param × List Edge.Sym.Shape) p => match p with
    | .o n e => (a ++ [.arr b.length false true], b ++ [⟨e, e * n, true⟩]) | .i n e => (a ++ [.arr b.length true false], b ++ [⟨e, e * n, false⟩])
    | .x n => (a ++ [.arr b.length true true], b ++ [⟨8, 8 * n, true⟩]) | .on k => (a ++ [.arr k true false], b) | .w => (a ++ [.word], b)) ([], [])
  ⟨name, params, objs, lies, ret, 0, none⟩

inductive Text where | elements | modulus | bits
/-- `arm`: as arm64 has the text. -/
def Text.program (arm : Bool) : Text → Edge.Program | .elements => Elements.textOn arm | .modulus => Modulus.textOn arm | .bits => Bits.text

/-- The calls of Go functions of which a relation is proved, each with its condition.  `f@v` is the method `f` of the variable `v`; names without a dot are
wrappers in `Words/{driver,calls_elements,parts}.go`. -/
def texts (c : Params) (F : Forms) (r : Rel) : List (Text × Sum × (List W → Prop)) :=
  let (w, b, any) := (F.words, F.name, fun _ : List W => True)
  let el (m : String) (ps : List Par) (lies := false) := (Text.elements, fn ("element" ++ b ++ "." ++ m) ps lies, any)
  let when (n : ℕ) (l : List ℕ) (x : Text × Sum × (List W → Prop)) := if n ∈ l then [x] else []
  let own (m : ℕ) (f : String → List (Text × Sum × (List W → Prop))) := if m = c.p then f ("p" ++ b ++ "m") else if m = c.n then f ("n" ++ b ++ "m") else []
  match r with
  | .mul => [el "mul" [.o w, .i w, .i w] true]
  | .sub => [el "sub" [.o w, .i w, .i w] true]
  | .add => if F.heaviest = 1 then [el "add" [.o w, .i w, .i w] true] else [el "add" [.o w, .i w, .i w], el "add" [.o w, .on 0, .i w], el "add" [.o w, .i w, .on 0], el "add" [.o w, .on 0, .on 0]]
  | .sqr => if F.heaviest = 1 then [] else [el "sqr" [.o w, .i w] true]
  | .setWords => [el "setWords" [.o w, .i 9]]
  | .words => [el "words" [.o 9, .i w]]
  | .negate => [el "negate" [.x w, .w]]
  | .put k => when k [1, 4] (.elements, fn s!"put{b}_{k}" [.i w, .x (k * (w - 1) + 1)], any)
  | .scan n => when n (Elements.secretSizes b) (.elements, fn s!"scan{b}_{n}" [.o w, .i (n * w), .w], any)
  | .pick n => when n (Elements.publicSizes b) (.elements, fn s!"pick{b}_{n}" [.o w, .o w, .i (2 * n * w), .w], Digit w n)
  | .product => [(.modulus, fn ("modulus.mul@n" ++ b ++ "m") [.o 9, .i 9, .i 9], any)]
  | .inRange m => own m fun v => [(.modulus, fn ("modulus.inRange@" ++ v) [.i 9] false true, any)]
  | .reduce m => own m fun v => [(.modulus, fn ("modulus.reduce@" ++ v) [.o 9, .i 9], any)]
  | .inverse m scale false shown => own m fun v => if scale = if m = c.n then 2 ^ (64 * w - 1) else 1 then
      [(.modulus, fn ((if shown then "inversePublic_" else "inverse_") ++ v) [.o 9, .i 9] true, any)] else []
  | .isZero => [(.modulus, fn "words.isZero" [.i 9] false true, any)]
  | .sum => [(.modulus, fn "words.add" [.o 9, .i 9, .i 9], any), (.modulus, fn "words.add" [.o 9, .on 0, .i 9], any)]
  | .diff => [(.modulus, fn "words.sub" [.o 9, .i 9, .i 9] false true, any), (.modulus, fn "words.sub" [.o 9, .i 9, .on 0] false true, any)]
  | .half => [(.modulus, fn "words.halve" [.x 9, .i 9], any)]
  | .veil => [(.modulus, fn "limbs.setWords" [.o 9, .i 9], any)]
  | .unveil => [(.modulus, fn "setLimbs" [.o 9, .i 9], any)]
  | .setBytes n => when n [33, 48, 66] (.bits, fn s!"setBytes{n}" [.o 9, .i n 1], any)
  | .fillBytes n => when n [48, 66] (.bits, fn s!"fillBytes{n}" [.i 9, .o n 1], any)
  | .leftmost => (List.range 128).map fun n => (.bits, fn s!"leftmost{c.bits}_{n + 1}" [.o 9, .i (n + 1) 1], (·.length = n + 1))
  | .digits s m z => if m < s.count then (Bits.shapes.filter fun x => x.2 = s ∧ (Bits.secret x.1).toNat = z).map fun x => (.bits, fn s!"digits_{x.1}_{m}" [.o s.columns 2, .i 9], any) else []
  | _ => []

/-- The same for the fields for vector code, whose texts are those of one architecture. -/
def vectors (F : Forms) (r : Rel) : List (Sum × (List W → Prop)) :=
  let (V, b, any) := (F.vec, F.name, fun _ : List W => True)
  let (n, form, at') := if V.name = "planes" then (11, "Planes", "@planes") else if V.name = "pairs" then (10, "Pairs", "@pairs") else (9, "Trios", "@trio")
  match r with
  | .split k => if k = n then [(fn (V.format ++ ".split" ++ at' ++ b) [.x n, .i 9], any)] else []
  | .merge k => if k = n then [(fn (V.format ++ ".merge" ++ at' ++ b) [.o 9, if V.woven then .i n else .x n], any)] else []
  | .entry k len => let e := len / (2 * V.planes)
    if k = n ∧ len = 2 * V.planes * e ∧ e ∈ tableSizes (V.name ++ b) then [(fn s!"entry{form}{b}_{e}" [.x n, .x n, .i len, .w], Named V.planes n e)] else []
  | .weave x y o => if V.woven ∧ (V.planes, x, y, o) ∈ wovenCalls then [(wovenSum b (V.planes, x, y, o), any)] else []
  | _ => []
/-- What a text of these has to do: for woven, with the words behind the space. -/
def wanted (c : Params) (F : Forms) : Rel → List W → List W → Prop
  | .weave x y o => Weaves F.vec x y o
  | r => Rel.flat c F r

/-- The moduli and scales of the inversions by units (TieIfma, TieAvx2, TieNeon). -/
def inverted : List (ℕ × ℕ) := [(params384.p, 1), (params384.n, 2 ^ 383), (params521.p, 1), (params521.n, 2 ^ 575)]
/-- The relation has a text, or a theorem of its own below. -/
def texted (c : Params) (F : Forms) (P : Plan) : Bool :=
  P.rel matches .unit .. | .look .. | .six .. | .three _ | .touch .. | .readDER _ | .writeDER _ || !(texts c F P.rel).isEmpty || !(vectors F P.rel).isEmpty ||
    match P.rel with | .inverse m s true _ => inverted.contains (m, s) | _ => false
def tied (c : Params) (F : Forms) (lanes : Bool) (Z : Sizes) (k : Call) : Bool := (plan c F lanes Z k).all (texted c F)

set_option maxRecDepth 100000
macro "closed" : tactic => `(tactic| first | decide +kernel | (simp only [forms384, forms521]; decide +kernel))
theorem when {α} {n : ℕ} {l : List ℕ} {x j : α} (h : j ∈ if n ∈ l then [x] else []) : n ∈ l ∧ j = x := by split at h <;> simp_all
theorem own {α} {m p n : ℕ} {a b : List α} {j} (h : j ∈ if m = p then a else if m = n then b else []) : m = p ∧ j ∈ a ∨ m = n ∧ j ∈ b := by
  split at h; · exact .inl ⟨‹_›, h⟩
  split at h <;> simp_all
theorem pair {α} {c : Prop} [Decidable c] {x y j : α} (h : j ∈ if c then [x, y] else []) : c ∧ (j = x ∨ j = y) := by split at h <;> simp_all
theorem one {α} {c : Prop} [Decidable c] {x j : α} (h : j ∈ if c then [x] else []) : c ∧ j = x := by split at h <;> simp_all
theorem four {α} {a b c d j : α} (h : j ∈ [a, b, c, d]) : j = a ∨ j = b ∨ j = c ∨ j = d := by simpa using h

theorem common {c F arm} (hc : c ∈ [params384, params521]) (r : Rel) {j} (hj : j ∈ texts c F r)
    (hr : r matches .isZero | .sum | .diff | .half | .veil | .unveil | .setBytes _ | .fillBytes _ | .leftmost | .digits ..) : ActsOn (j.1.program arm) j.2.1 j.2.2 (Rel.flat c F r) := by
  cases r <;> simp only [Bool.false_eq_true] at hr <;> simp only [texts, List.mem_cons, List.not_mem_nil, or_false] at hj
  case isZero => exact hj ▸ Modulus.isZero.as (by closed)
  case sum => rcases hj with rfl | rfl; exacts [Modulus.add.as (by closed), Modulus.add_inPlace.as (by closed)]
  case diff => rcases hj with rfl | rfl; exacts [Modulus.sub.as (by closed), Modulus.sub_inPlace.as (by closed)]
  case half => exact hj ▸ Modulus.halve.as (by closed)
  case veil => exact hj ▸ Modulus.setWords.as (by closed)
  case unveil => exact hj ▸ Modulus.setLimbs.as (by closed)
  case setBytes n => obtain ⟨m, rfl⟩ := when (l := [33, 48, 66]) (by simpa using hj); exact Bits.setBytes n m
  case fillBytes n => obtain ⟨m, rfl⟩ := when (l := [48, 66]) (by simpa using hj); exact (Bits.fillBytes n m).as (by simp [Bits.filling, fn])
  case leftmost =>
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hj
    have := Bits.leftmost c hc (n + 1) (by omega) (List.mem_range.1 hn)
    exact ⟨this.1, fun X m args x l i w q => (this.2 X m args x l i w trivial).mono fun _ _ ⟨e, f, y, g, r⟩ => ⟨e, f, y, fun h hl => g h (hl.trans q), r⟩⟩
  case digits s m z =>
    split at hj; swap; · cases hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hy, e⟩ := List.mem_filter.1 hx
    obtain ⟨rfl, rfl⟩ : x.2 = s ∧ (Bits.secret x.1).toNat = z := by simpa using e
    exact Bits.digits x hy m ‹_›

/-- STATUS: the texts have the relations of the plans. -/
theorem texts_act {C : Curve} {F arm} (h : Pair C F) (r : Rel) : ∀ j ∈ texts C.toParams F r, ActsOn (j.1.program arm) j.2.1 j.2.2 (Rel.flat C.toParams F r) := by
  intro j hj
  rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
  · cases r
    case mul => cases List.mem_singleton.1 hj; exact Elements.mul384_acts.as (by closed)
    case sub => cases List.mem_singleton.1 hj; exact Elements.sub384_acts.as (by closed)
    case setWords => cases List.mem_singleton.1 hj; exact Elements.setWords384_acts.as (by closed)
    case words => cases List.mem_singleton.1 hj; exact Elements.words384_acts.as (by closed)
    case negate => cases List.mem_singleton.1 hj; exact Elements.negate384_acts.as (by closed)
    case add => cases List.mem_singleton.1 hj; exact Elements.add384_acts.as (by closed)
    case put => obtain ⟨m, rfl⟩ := when (l := [1, 4]) hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl; exacts [Elements.put384_1_acts.as (by closed), Elements.put384_4_acts.as (by closed)]
    case scan => obtain ⟨m, rfl⟩ := when hj; replace m : _ ∈ Elements.secretSizes "384" := m; simp only [Elements.secretSizes, List.mem_cons, List.not_mem_nil, or_false] at m; casesm* _ ∨ _ <;> subst_vars <;> first | exact Elements.scan384_4_acts.as (by closed) | exact Elements.scan384_8_acts.as (by closed) | exact Elements.scan384_16_acts.as (by closed) | exact Elements.scan384_32_acts.as (by closed) | exact Elements.scan384_64_acts.as (by closed) | exact Elements.scan384_128_acts.as (by closed) | exact Elements.scan384_256_acts.as (by closed) | exact Elements.scan384_512_acts.as (by closed)
    case pick => obtain ⟨m, rfl⟩ := when hj; replace m : _ ∈ Elements.publicSizes "384" := m; simp only [Elements.publicSizes, List.mem_cons, List.not_mem_nil, or_false] at m; casesm* _ ∨ _ <;> subst_vars <;> first | exact Elements.pick384_4_acts.as (by closed) | exact Elements.pick384_8_acts.as (by closed) | exact Elements.pick384_16_acts.as (by closed) | exact Elements.pick384_32_acts.as (by closed) | exact Elements.pick384_64_acts.as (by closed) | exact Elements.pick384_128_acts.as (by closed) | exact Elements.pick384_256_acts.as (by closed) | exact Elements.pick384_512_acts.as (by closed)
    case product => cases List.mem_singleton.1 hj; exact Modulus.mul_n384.as (by closed)
    case inRange => rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> cases List.mem_singleton.1 hj; exacts [Modulus.inRange_p384.as (by closed), Modulus.inRange_n384.as (by closed)]
    case reduce => rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> cases List.mem_singleton.1 hj; exacts [Modulus.reduce_p384.as (by closed), Modulus.reduce_n384.as (by closed)]
    case inverse u s =>
      cases u; swap; · cases hj
      rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> obtain ⟨e, rfl⟩ := one hj <;> (first | rw [if_neg (by decide +kernel)] at e | rw [if_pos rfl] at e) <;> subst e <;> cases s
      exacts [Modulus.inverse_p384.as (by closed), Modulus.inversePublic_p384.as (by closed), Modulus.inverse_n384.as (by closed), Modulus.inversePublic_n384.as (by closed)]
    all_goals first | exact common (.head _) _ hj rfl | cases hj
  · cases r
    case mul => cases List.mem_singleton.1 hj; exact Elements.mul521_acts.as (by closed)
    case sub => cases List.mem_singleton.1 hj; exact Elements.sub521_acts.as (by closed)
    case setWords => cases List.mem_singleton.1 hj; exact Elements.setWords521_acts.as (by closed)
    case words => cases List.mem_singleton.1 hj; exact Elements.words521_acts.as (by closed)
    case negate => cases List.mem_singleton.1 hj; exact Elements.negate521_acts.as (by closed)
    case add => rcases four hj with rfl | rfl | rfl | rfl; exacts [Elements.add521_acts.as (by closed), Elements.add521_0__acts.as (by closed), Elements.add521__0_acts.as (by closed), Elements.add521_00_acts.as (by closed)]
    case sqr => cases List.mem_singleton.1 hj; exact Elements.sqr521_acts.as (by closed)
    case put => obtain ⟨m, rfl⟩ := when (l := [1, 4]) hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl; exacts [Elements.put521_1_acts.as (by closed), Elements.put521_4_acts.as (by closed)]
    case scan => obtain ⟨m, rfl⟩ := when hj; replace m : _ ∈ Elements.secretSizes "521" := m; simp only [Elements.secretSizes, List.mem_cons, List.not_mem_nil, or_false] at m; casesm* _ ∨ _ <;> subst_vars <;> first | exact Elements.scan521_4_acts.as (by closed) | exact Elements.scan521_8_acts.as (by closed) | exact Elements.scan521_16_acts.as (by closed) | exact Elements.scan521_32_acts.as (by closed) | exact Elements.scan521_64_acts.as (by closed) | exact Elements.scan521_128_acts.as (by closed) | exact Elements.scan521_256_acts.as (by closed) | exact Elements.scan521_512_acts.as (by closed)
    case pick => obtain ⟨m, rfl⟩ := when hj; replace m : _ ∈ Elements.publicSizes "521" := m; simp only [Elements.publicSizes, List.mem_cons, List.not_mem_nil, or_false] at m; casesm* _ ∨ _ <;> subst_vars <;> first | exact Elements.pick521_4_acts.as (by closed) | exact Elements.pick521_8_acts.as (by closed) | exact Elements.pick521_16_acts.as (by closed) | exact Elements.pick521_32_acts.as (by closed) | exact Elements.pick521_64_acts.as (by closed) | exact Elements.pick521_128_acts.as (by closed) | exact Elements.pick521_256_acts.as (by closed) | exact Elements.pick521_512_acts.as (by closed)
    case product => cases List.mem_singleton.1 hj; exact Modulus.mul_n521.as (by closed)
    case inRange => rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> cases List.mem_singleton.1 hj; exacts [Modulus.inRange_p521.as (by closed), Modulus.inRange_n521.as (by closed)]
    case reduce => rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> cases List.mem_singleton.1 hj; exacts [Modulus.reduce_p521.as (by closed), Modulus.reduce_n521.as (by closed)]
    case inverse u s =>
      cases u; swap; · cases hj
      rcases own hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> obtain ⟨e, rfl⟩ := one hj <;> (first | rw [if_neg (by decide +kernel)] at e | rw [if_pos rfl] at e) <;> subst e <;> cases s
      exacts [Modulus.inverse_p521.as (by closed), Modulus.inversePublic_p521.as (by closed), Modulus.inverse_n521.as (by closed), Modulus.inversePublic_n521.as (by closed)]
    all_goals first | exact common (.tail _ (.head _)) _ hj rfl | cases hj

/-- STATUS: the relation of the plan is that of `scanThree`. -/
theorem scanThree {env} (hl : Isa.Core.Loaded env Asm.armv8) (c F) : ∃ entry, Asm.armv8.labels.lookup "Lgo_scanthree" = some entry ∧
    ∀ groups ∈ [1, 2, 4, 8, 16, 32, 64], ∀ limbs ∈ [6, 9], Asm.Meets env Asm.armv8 (Asm.threeCall Asm.armv8.data.length entry groups limbs) (Rel.flat c F (.three groups)) :=
  Asm.scanThree_ok hl

/-- The conditions of `touch` and `planes.pick` in the plans are those of their theorems. -/
theorem digits_pre {pre ds : List W} {n} (h : ∀ d ∈ ds, d.toNat < 2 * n) : Planes.Digits pre.length ds.length n (pre ++ ds) := fun j hj => by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  exact h _ (List.getElem_mem hj)

/-- STATUS: the relation of the plan is that of `touch`. -/
theorem touch : ∀ e k n, (e, k, n) ∈ Planes.touches → ActsOn Planes.text (Planes.touchSum e k n 0) (Planes.Digits (e * n) k n) fun _ _ => True := Planes.touch

/-- STATUS: the relations of the plans are those of `readDER` and `writeDER`. -/
theorem der {n} (h : n ≤ 66) (c F) (d : Bytes) :
    (d.length < 2 ^ 63 → ∃ y, Words.Der.Fills Words.Der.text "readDER" (2 * n) d y ∧ ∀ z, Rel.flat c F (.readDER n) (byteWords d) z ↔ z = filledWords (2 * n) y) ∧
    (d.length = 2 * n → ∃ y, Words.Der.Fills Words.Der.text "writeDER" (2 * n + 9) d y ∧ ∀ z, Rel.flat c F (.writeDER n) (byteWords d) z ↔ z = filledWords (2 * n + 9) y) := by
  have inj {a b : Bytes} (e : byteWords a = byteWords b) : a = b := List.map_injective_iff.2 (fun x y e => UInt8.toNat_inj.1 (by
    have := congrArg BitVec.toNat e; have := x.toNat_lt; have := y.toNat_lt; simp only [BitVec.toNat_ofNat] at *; omega)) e
  refine ⟨fun l => ⟨_, Words.Der.read h d l, fun z => ⟨(· d rfl), fun e _ x => inj x ▸ e⟩⟩, fun l => ⟨_, ?_, fun z => ⟨(· d l rfl), fun e _ _ x => inj x ▸ e⟩⟩⟩
  simpa using Words.Der.write h (d.take n) (d.drop n) (by simp; omega) (by simp; omega)

/-- STATUS: for P-384 in planes (IFMA), the texts have the relations of the plans. -/
theorem planes384_act (r : Rel) : ∀ j ∈ vectors (forms384 (planes false)) r, ActsOn Vamd64.text j.1 j.2 (wanted params384 (forms384 (planes false)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Vamd64.splitPlanes384.as (by closed)
  · subst m; exact Vamd64.mergePlanes384.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "planes384" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Vamd64.entryPlanes384_4.as (by closed) | exact Vamd64.entryPlanes384_8.as (by closed) | exact Vamd64.entryPlanes384_16.as (by closed) | exact Vamd64.entryPlanes384_32.as (by closed) | exact Vamd64.entryPlanes384_64.as (by closed) | exact Vamd64.entryPlanes384_128.as (by closed) | exact Vamd64.entryPlanes384_256.as (by closed) | exact Vamd64.entryPlanes384_512.as (by closed)
  · exact absurd m.1 (by decide)
/-- STATUS: for P-521 in planes (IFMA), the texts have the relations of the plans. -/
theorem planes521_act (r : Rel) : ∀ j ∈ vectors (forms521 (planes true)) r, ActsOn Vamd64.text j.1 j.2 (wanted params521 (forms521 (planes true)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Vamd64.splitPlanes521.as (by closed)
  · subst m; exact Vamd64.mergePlanes521.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "planes521" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Vamd64.entryPlanes521_4.as (by closed) | exact Vamd64.entryPlanes521_8.as (by closed) | exact Vamd64.entryPlanes521_16.as (by closed) | exact Vamd64.entryPlanes521_32.as (by closed) | exact Vamd64.entryPlanes521_64.as (by closed) | exact Vamd64.entryPlanes521_128.as (by closed) | exact Vamd64.entryPlanes521_256.as (by closed) | exact Vamd64.entryPlanes521_512.as (by closed)
  · exact absurd m.1 (by decide)
/-- STATUS: for P-384 in pairs (AVX2), the texts have the relations of the plans. -/
theorem pairs384_act (r : Rel) : ∀ j ∈ vectors (forms384 (Trace.pairs false)) r, ActsOn Vamd64.text j.1 j.2 (wanted params384 (forms384 (Trace.pairs false)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Vamd64.splitPairs384.as (by closed)
  · subst m; exact Vamd64.mergePairs384.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "pairs384" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Vamd64.entryPairs384_4.as (by closed) | exact Vamd64.entryPairs384_8.as (by closed) | exact Vamd64.entryPairs384_16.as (by closed) | exact Vamd64.entryPairs384_32.as (by closed) | exact Vamd64.entryPairs384_64.as (by closed) | exact Vamd64.entryPairs384_128.as (by closed) | exact Vamd64.entryPairs384_256.as (by closed) | exact Vamd64.entryPairs384_512.as (by closed)
  · exact (Vamd64.woven384 _ m.2 rfl).elim fun _ h => h.1.as h.2
/-- STATUS: for P-521 in pairs (AVX2), the texts have the relations of the plans. -/
theorem pairs521_act (r : Rel) : ∀ j ∈ vectors (forms521 (Trace.pairs true)) r, ActsOn Vamd64.text j.1 j.2 (wanted params521 (forms521 (Trace.pairs true)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Vamd64.splitPairs521.as (by closed)
  · subst m; exact Vamd64.mergePairs521.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "pairs521" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Vamd64.entryPairs521_4.as (by closed) | exact Vamd64.entryPairs521_8.as (by closed) | exact Vamd64.entryPairs521_16.as (by closed) | exact Vamd64.entryPairs521_32.as (by closed) | exact Vamd64.entryPairs521_64.as (by closed) | exact Vamd64.entryPairs521_128.as (by closed) | exact Vamd64.entryPairs521_256.as (by closed) | exact Vamd64.entryPairs521_512.as (by closed)
  · exact (Vamd64.woven521 _ m.2 rfl).elim fun _ h => h.1.as h.2
/-- STATUS: for P-384 in trios (NEON or SVE2), the texts have the relations of the plans. -/
theorem trios384_act (r : Rel) : ∀ j ∈ vectors (forms384 (trios384)) r, ActsOn Varm64.text j.1 j.2 (wanted params384 (forms384 (trios384)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Varm64.splitTrios384.as (by closed)
  · subst m; exact Varm64.mergeTrios384.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "trios384" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Varm64.entryTrios384_4.as (by closed) | exact Varm64.entryTrios384_8.as (by closed) | exact Varm64.entryTrios384_16.as (by closed) | exact Varm64.entryTrios384_32.as (by closed) | exact Varm64.entryTrios384_64.as (by closed) | exact Varm64.entryTrios384_128.as (by closed) | exact Varm64.entryTrios384_256.as (by closed) | exact Varm64.entryTrios384_512.as (by closed)
  · exact absurd m.1 (by decide)
/-- STATUS: for P-521 in trios (NEON or SVE2), the texts have the relations of the plans. -/
theorem trios521_act (r : Rel) : ∀ j ∈ vectors (forms521 (trios521)) r, ActsOn Varm64.text j.1 j.2 (wanted params521 (forms521 (trios521)) r) := fun j hj => by
  cases r <;> simp only [vectors] at hj <;> first | (obtain ⟨m, e⟩ := one hj; subst e) | cases hj
  · subst m; exact Varm64.splitTrios521.as (by closed)
  · subst m; exact Varm64.mergeTrios521.as (by closed)
  · obtain ⟨rfl, e, m⟩ := m
    generalize (_ / _ : ℕ) = k at e m ⊢; subst e
    replace m : k ∈ tableSizes "trios521" := m
    simp only [tableSizes, List.mem_cons, List.not_mem_nil, or_false] at m
    casesm* _ ∨ _ <;> subst_vars <;> first | exact Varm64.entryTrios521_4.as (by closed) | exact Varm64.entryTrios521_8.as (by closed) | exact Varm64.entryTrios521_16.as (by closed) | exact Varm64.entryTrios521_32.as (by closed) | exact Varm64.entryTrios521_64.as (by closed) | exact Varm64.entryTrios521_128.as (by closed) | exact Varm64.entryTrios521_256.as (by closed) | exact Varm64.entryTrios521_512.as (by closed)
  · exact absurd m.1 (by decide)

end NistP.GoSmall.Trace.Link.Tie
