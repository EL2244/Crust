import Cost.Proof.Flurry.SimLaws
import Cost.Proof.Flurry.Shares
import Cost.Proof.Flurry.Queries
import Cost.Proof.Range.Own
import Cost.Proof.Control.Size
/-! # What the simulator keeps, on the machine -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Acted
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of sized_num nums nums_zero ev_load ev_store ev_get ev_update ev_code ev_left ev_and ev_not ev_same loadNums storeNums field_made ex_two)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure code_pair code_some sized_of_code code_of_sized rotMod size_nat dig_size writes_mono table_after)
open Cost.Nilas.Core (ev_ite ev_in ev_eq code_fst code_snd code_maybe)
open Cost.Short (ev_both)
open Circuit Shape
open Common.Ladder (Written)
variable {F : Form} {G : Setting} {α β υ : Type} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' k : ℕ}

/-! ## Vectors -/
abbrev tops : Rep (Vec 6 (ZMod (2 ^ 23))) := table (sized (wd (2 ^ 23)))
def cov : Rep Cover := fun x w => vec 6 (plain x) w.fst ∧ tops (upper x) w.snd
/-- A pair of integer vectors, held modulo `q`. -/
def modded : Rep Pair := fun x w => vec 5 (modq x.1) w.fst ∧ vec 6 (modq x.2) w.snd
theorem wd_top : wd (2 ^ 23) ≤ 25 := by decide +kernel
theorem tops_zero : tops 0 (num 0) := fun _ => by rw [get_zero]; exact ⟨rfl, by rw [wd_eq]; exact Nat.le_add_left _ _⟩
theorem cov_zero : cov 0 (num 0) := ⟨nums_zero _, tops_zero⟩
theorem modded_zero : modded 0 (num 0) := ⟨fun i => (congrArg (sized _ · _) Int.cast_zero).mpr (nums_zero _ i), fun i => (congrArg (sized _ · _) Int.cast_zero).mpr (nums_zero _ i)⟩
theorem table_zero [Data α] {r : Rep β} {f : α → β} (h : ∀ a, r (f a) (num 0)) : table r f (num 0) := fun a => by rw [get_zero]; exact h a
theorem ev_cov {x : Cover} (h : Ev E v (plain x) (vec 6) c m) (h' : Ev E v (upper x) tops c' m') : Ev E v x cov (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
theorem cov_plain {x : Cover} (h : Ev E v x cov c m) : Ev E v (plain x) (vec 6) (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem cov_top {x : Cover} (h : Ev E v x cov c m) : Ev E v (upper x) tops (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
theorem covLoad : Made 300 fun c => ∀ E (x : Cover), Ev E (code x) x cov c 300000 :=
  ⟨_, fun E x => Ev.le (ev_cov (evAfter (v := code x) (c' := .fst) (k := 1) ((loadNums (6 * 256) 1536 le_rfl (by decide)).spec E (plain x)) rfl)
    ((ev_load (N := 1536) le_rfl (rd (v := code x) (x := upper x) (r := asCode) .snd 1 rfl)).as fun _ p i => ⟨p i, p i ▸ Small.out (α := ZMod (2 ^ 23)) _⟩))
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem covStore : Made 400 fun c => ∀ E (x : Cover) w, cov x w → Ev E w x asCode c 400000 :=
  ⟨_, fun E x w p => Ev.le (Ev.as (code_pair ((ev_in .fst 1 rfl p.1).store (N := 6 * 256)) ((ev_in .snd 1 rfl p.2).store (N := 6 * 256))) fun _ u => u) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem coverDraw : Made 1500 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif Cover)) asCode c 1200000 := by
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of (le_refl (2 ^ 23)) lib
    have a : Ex lib 0 P u (sample (unif (Vec 6 (Fq × ZMod (2 ^ 23))))) (table (both (sized _) (sized _))) _ _ := inferInstance
    exact (a.recode fun z => (ev_cov (evTable (N := 6 * 256) (s := fun _ => sized (wd q)) (f := fun i => (z.a i).1) (h := fun i => inferInstance))
      (evTable (N := 6 * 256) (s := fun _ => sized (wd (2 ^ 23))) (f := fun i => (z.a i).2) (h := fun i => inferInstance) (e₀ := ⟨rfl⟩))).comp (covStore.spec lib z.a)).mono
      (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem sentDraw : Made 2200 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Dig × Cover))) asCode c 1300000 :=
  ⟨_, fun Q R P u => (ex_two (fun u => ((bytes_fixed 64).spec lib 0 Q R P u).mono (fun _ _ p => p.1) le_rfl) (coverDraw.spec Q R P)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_modded {x : Pair} (h : Ev E v (modq x.1) (vec 5) c m) (h' : Ev E v (modq x.2) (vec 6) c' m') : Ev E v x modded (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
theorem modPair : Made 600 fun c => ∀ E b (x : Pair) w, b ≤ 140 → pairOf b x w → Ev E w x modded c 12000000 :=
  ⟨_, fun E b x w hb p => (ev_modded ((ev_in .fst 1 rfl p.1).comp (modq5.spec b E x.1)) ((ev_in .snd 1 rfl p.2).comp (modq6.spec b E x.2))).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem imageMod : Made 4500 fun c => ∀ E (A : Mat) (x : Pair) u w, mat A u → modded x w → Ev E (pair u w) (image A x) (vec 6) c 306000000 :=
  ⟨_, fun E A x u w p p' => by
    have : Has _ A u := ⟨p⟩
    have : Var (pair u w) (modq x.1) (vec 5) (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p'.1, le_rfl⟩⟩
    have : Var (pair u w) (modq x.2) (vec 6) (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p'.2, le_rfl⟩⟩
    exact Ev.le (e := A.app (modq x.1) + modq x.2) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The state -/
/-- The parts that queries do not read, beside the matrix, the vector and the state below. -/
structure Fields (U : Rep υ) (A : Mat) (t : Vec 6 Fq) (M : Mem G) (s : Kept G × υ) (r : Val) : Prop where
  mat : mat A (at' 0 r)
  vector : vec 6 t (at' 1 r)
  low : U s.2 (at' 2 r)
  log : asSet s.1.log (at' 3 r)
  digests : table asCode (fun d : Dig => ∃ x, (x, d) ∈ s.1.log) (at' 4 r)
  inputs : table asCode (fun x : GIn G ⊕ Bytes => ∃ d, (x, d) ∈ s.1.log) (at' 5 r)
  fresh : asSet s.1.fresh (at' 6 r)
  good : sized 2 s.1.Good (at' 7 r)
  points : table (table (vec 5)) s.1.points (at' 8 r)
  base : table (vec 5) s.1.base (at' 9 r)
  kept : asSet s.1.kept (at' 10 r)
  pieces : table (fun (y : (Party G → Share) × Pair) w => table (vec 5) y.1 w.fst ∧ modded y.2 w.snd) (fun y : Dig × Party G => s.1.pieces y.1 y.2) (at' 11 r)
  opens : table cov (fun y : Dig × Party G => s.1.opens y.1 y.2) (at' 12 r)
  chal : table (maybe ball) s.1.chal (at' 13 r)
  plant : table (maybe (both (sized 67) (vec 6))) s.1.plant (at' 14 r)
  pads : table cov (fun y : Request G × Party G => s.1.pads y.1 y.2) (at' 15 r)
  early : table (vec 6) s.1.early (at' 16 r)
  z : table (vec 5) s.1.z (at' 17 r)
  debt : table (vec 5) s.1.debt (at' 18 r)
  count : at' 19 r = num s.1.count ∧ s.1.count ≤ M.opened.length
  secret : table modded s.1.secret (at' 20 r)
  off : table asCode s.1.off (at' 21 r) ∧ Counted' M s.1
/-- The fixed parts of a run: how the state below is held, the matrix, the vector, and the value and step from which writes are counted. -/
structure Frame (υ : Type) where (U : Rep υ) (A : Mat) (t : Vec 6 Fq) (w₀ : Val) (n₀ : ℕ)
/-- After `a` writes to the table of `H` and `b` to the cells. -/
def Stores (X : Frame υ) (a b : ℕ) (M : Mem F.G) : Rep (Kept F.G × υ) := fun s w => ∃ tbl x t rest T, w = pair (pair tbl x) (pair t rest) ∧
  (Tbl a T tbl ∧ (∀ y, s.1.set y = (T.lookup y).map (·.1)) ∧ X.n₀ ≤ a ∧ (Shape.table (num 0) slot).Writes keyBits X.w₀.fst.fst tbl ((a - X.n₀) * 2 ^ 17)) ∧
  (table asCode s.1.cells t ∧ (∀ key : Val, (Range.padded 23).Holds (t.get key.path)) ∧ (∀ y, s.1.cells y ≠ none → (Label.name y.1).nat < 2 ^ 513) ∧
    cellTable.Writes keyBits (num 0) t (b * 2 ^ 18) ∧ X.n₀ ≤ b ∧ cellTable.Writes keyBits X.w₀.snd.fst t ((b - X.n₀) * 2 ^ 18)) ∧ Fields X.U X.A X.t M s rest
variable {X : Frame υ} {a b a' b' : ℕ} {M M' : Mem F.G} {s s' : Kept F.G × υ} {w : Val}
theorem Stores.mono (h : Stores X a b M s w) (e : a ≤ a') (e' : b ≤ b') (g : Grown M M') : Stores X a' b' M' s w := by
  obtain ⟨tbl, x, t, rest, T, rfl, ⟨p₁, p₂, p₃, p₄⟩, ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩, f⟩ := h
  exact ⟨tbl, x, t, rest, T, rfl, ⟨p₁.mono e, p₂, by omega, writes_mono p₄ (Nat.mul_le_mul_right _ (by omega))⟩,
    ⟨q₁, q₂, q₃, writes_mono q₄ (Nat.mul_le_mul_right _ e'), by omega, writes_mono q₆ (Nat.mul_le_mul_right _ (by omega))⟩,
    { f with count := ⟨f.count.1, f.count.2.trans g.1.length_le⟩, off := ⟨f.off.1, f.off.2.mono g.2⟩ }⟩
theorem grown_refl (M : Mem G) : Grown M M := ⟨List.suffix_rfl, List.suffix_rfl⟩
theorem Stores.tabled (h : Stores X a a M s w) : Tabled a s.1 w :=
  let ⟨tbl, x, t, rest, T, e, p, q, _⟩ := h; ⟨tbl, x, t, rest, T, e, p.1, p.2.1, q.1, q.2.1, q.2.2.1, q.2.2.2.1⟩
theorem Stores.fields (h : Stores X a b M s w) : Fields X.U X.A X.t M s w.snd.snd := let ⟨_, _, _, _, _, e, _, _, f⟩ := h; e ▸ f
abbrev getAt (k : ℕ) (c : Code) : Code := .comp (nth k) (.comp (.comp .snd .snd) c)
theorem ev_field {x : α} {r : Rep α} (k : ℕ) (h : Ev E v s (Stores X a b M) c m) (e : ∀ u, Fields X.U X.A X.t M s u → r x (at' k u)) :
    Ev E v x r (getAt k c) (m + 2 * k + 6) :=
  (ev_nth k (h.comp (r' := Fields X.U X.A X.t M) (e' := s) (m' := 3) fun _ u => ⟨_, _, rfl, u.fields, le_rfl⟩) e).le (by omega)
def setField (k : ℕ) : Code := .pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.comp (setAt k) (.pair (.comp .snd (.comp .snd .fst)) .snd)))
instance : Sized (setField k) (10 * k + 30) := ⟨by have := Sized.out (c := setAt k); simp only [setField, Code.size]; omega⟩
theorem set_field {x : α} {r : Rep α} (k : ℕ) (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v x r c' m') (same : s'.1.cells = s.1.cells ∧ s'.1.set = s.1.set)
    (e : ∀ u y, Fields X.U X.A X.t M s u → r x y → Fields X.U X.A X.t M' s' (setVal k u y)) :
    Ev E v s' (Stores X a b M') (.comp (setField k) (.pair c c')) (m + m' + 10 * k + 40) :=
  ((h.two h').comp (m' := 10 * k + 30) fun _ ⟨_, y, e₀, ⟨tbl, x, t, rest, T, e₁, p, q, f⟩, p'⟩ => by
    subst e₀ e₁
    refine ⟨pair (pair tbl x) (pair t (setVal k rest y)), 3 + (5 + (7 + (10 * k + 5) + 1) + 1) + 1, ?_,
      ⟨tbl, x, t, _, T, rfl, same.2 ▸ p, same.1 ▸ q, e _ _ f p'⟩, by omega⟩
    change Prog.bind (Prog.bind (Prog.bind (run E (setAt k) (pair rest y)) _) _) _ = _
    rw [run_setAt]; rfl).le (by omega)

/-! ## Notes and writes -/
def noted (x : GIn G ⊕ Bytes) (d : Dig) (K : Kept G) : Kept G := { K with log := (x, d) :: K.log }
theorem good_noted (x : GIn G ⊕ Bytes) (d : Dig) (K : Kept G) : (noted x d K).Good ↔ K.Good ∧ ¬ ((∃ y, (y, d) ∈ K.log) ∧ ¬ (x, d) ∈ K.log) := by
  simp only [Kept.Good, noted, List.forall_mem_cons]
  refine ⟨fun ⟨⟨⟨_, a⟩, b⟩, c⟩ => ⟨⟨fun p hp r hr => (b p hp).2 r hr, c⟩, fun ⟨⟨y, hy⟩, n⟩ => n ((a _ hy rfl : x = y) ▸ hy)⟩, fun ⟨⟨a, c⟩, n⟩ => ?_⟩
  have one (p) (hp : p ∈ K.log) (e : d = p.2) : x = p.1 := by
    have : (x, d) ∈ K.log := by by_contra u; exact n ⟨⟨p.1, e ▸ hp⟩, u⟩
    exact a _ this _ hp e
  exact ⟨⟨⟨fun _ => trivial, one⟩, fun p hp => ⟨fun e => (one p hp e.symm).symm, a p hp⟩⟩, c⟩
theorem code_iff {p p' : Prop} (h : p ↔ p') : code p = code p' := by rw [propext h]
theorem run_setField (E : Library) (k : ℕ) (p t r y : Val) : run E (setField k) (pair (pair p (pair t r)) y) = pure (pair p (pair t (setVal k r y)), 10 * k + 23) := by
  change Prog.bind (Prog.bind (Prog.bind (run E (setAt k) (pair r y)) _) _) _ = _
  rw [run_setAt]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
theorem run_four (E : Library) (p t r l d i g : Val) : run E (.comp (setField 3) (.pair (.comp (setField 4) (.pair (.comp (setField 5) (.pair (.comp (setField 7)
    (.pair .snd (.comp .snd .fst))) (.comp .snd (.comp .fst .fst)))) (.comp .snd (.comp .fst (.comp .fst .fst))))) (.comp .fst (.comp .fst (.comp .fst .fst)))))
    (pair (pair (pair (pair l d) i) g) (pair p (pair t r))) = pure (pair p (pair t (setVal 3 (setVal 4 (setVal 5 (setVal 7 r g) i) d) l)), 313) := by
  simp only [run, pure_bind, Val.fst, Val.snd, run_setField]
theorem fields_noted {U : Rep υ} {A t} {M : Mem G} {s : Kept G × υ} {r l d i g : Val} {x y} (f : Fields U A t M s r) (p₁ : asSet (noted x y s.1).log l)
    (p₂ : table asCode (update (fun d : Dig => ∃ x, (x, d) ∈ s.1.log) y True) d) (p₃ : table asCode (update (fun x : GIn G ⊕ Bytes => ∃ d, (x, d) ∈ s.1.log) x True) i)
    (p₄ : sized 2 (s.1.Good ∧ ¬ ((∃ z, (z, y) ∈ s.1.log) ∧ ¬ (x, y) ∈ s.1.log)) g) :
    Fields U A t M (noted x y s.1, s.2) (setVal 3 (setVal 4 (setVal 5 (setVal 7 r g) i) d) l) := by
  refine ⟨f.mat, f.vector, f.low, p₁, fun d' => (p₂ d').trans (code_iff ?_), fun x' => (p₃ x').trans (code_iff ?_), f.fresh, ⟨p₄.1.trans (code_iff (good_noted x y s.1).symm), p₄.2⟩,
    f.points, f.base, f.kept, f.pieces, f.opens, f.chal, f.plant, f.pads, f.early, f.z, f.debt, f.count, f.secret, f.off⟩
  · by_cases u : d' = y <;> simp [noted, u, update]
  · by_cases u : x' = x <;> simp [noted, u, update]
/-- On (the code of an input and a digest, the state). -/
theorem noteMade : Made 900 fun c => ∀ (F : Form) υ (X : Frame υ) a b (M : Mem F.G) s w x d, Stores X a b M s w →
    Ev lib (pair (code (x, d)) w) (noted x d s.1, s.2) (Stores X a b M) c (8 * (code (x, d)).size + 1000) := by
  apply Exists.intro
  refine ⟨fun F υ X a b M s w x d h => ?_, ?_⟩
  · let v := pair (code (x, d)) w; let n := (code (x, d)).size
    have e : n = (code x).size + (code d).size + 1 := rfl
    have S : Ev lib v s (Stores X a b M) .snd 1 := ev_snd h
    have y : Ev lib v (x, d) (sized n) .fst 1 := rd .fst 1 ⟨rfl, le_rfl⟩
    have y₁ : Ev lib v x (sized (code x).size) (.comp .fst .fst) 3 := rd _ 3 ⟨rfl, le_rfl⟩
    have y₂ : Ev lib v d (sized (code d).size) (.comp .snd .fst) 3 := rd _ 3 ⟨rfl, le_rfl⟩
    have lg := ev_field 3 S fun _ u => u.log
    have dg := ev_field 4 S fun _ u => u.digests
    have ok := ev_and (ev_field 7 S fun _ u => u.good) (ev_not (ev_and (sized_of_code (ev_get dg y₂) (Small.out _)) (ev_not (evMem (h := lg) (h' := y)))))
    let s' : Kept F.G × υ := (noted x d s.1, s.2)
    have yes {p : Prop} (hp : p) : Ev lib v p asCode (.num 1) 2 := code_of_sized (ev_true hp)
    refine ((((((lg.insert (s' := s'.1.log) y (by simp [s', noted])).two (ev_update dg y₂ (yes trivial))).two (ev_update (ev_field 5 S fun _ u => u.inputs) y₁ (yes trivial))).two ok).two S).comp
      (c' := .comp (setField 3) (.pair (.comp (setField 4) (.pair (.comp (setField 5) (.pair (.comp (setField 7) (.pair .snd (.comp .snd .fst))) (.comp .snd (.comp .fst .fst))))
        (.comp .snd (.comp .fst (.comp .fst .fst))))) (.comp .fst (.comp .fst (.comp .fst .fst))))) (m' := 500) ?_).le (by omega)
    rintro _ ⟨_, _, rfl, ⟨_, g, rfl, ⟨_, i, rfl, ⟨l, t, rfl, p₁, p₂⟩, p₃⟩, p₄⟩, ⟨tbl, x', ct, rest, T, rfl, p, q, f⟩⟩
    exact ⟨pair (pair tbl x') (pair ct (setVal 3 (setVal 4 (setVal 5 (setVal 7 rest g) i) t) l)), _, run_four .., ⟨tbl, x', ct, _, T, rfl, p, q, fields_noted f p₁ p₂ p₃ p₄⟩, by decide⟩
  · exact Sized.out.trans (by decide +kernel)
theorem kill {p : Prop} {K' : Kept F.G} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v p (sized k) c' m') (e : K' = { s.1 with dead := s.1.dead ∨ p }) :
    Ev E v (K', s.2) (Stores X a b M) (.comp (setField 7) (.pair c (.ite (getAt 7 c) (.ite c' (.num 0) (.num 1)) (.num 0)))) (2 * m + m' + 140) := by
  subst e
  exact (set_field (s' := ({ s.1 with dead := s.1.dead ∨ p }, s.2)) 7 h (ev_and (ev_field 7 h fun _ u => u.good) (ev_not h')) ⟨rfl, rfl⟩ fun u y f g =>
    { f with good := ⟨g.1.trans (code_iff (by simp only [Kept.Good]; tauto)), g.2⟩ }).le (by omega)
/-- A new digest of an offer or token. -/
theorem freshen {d : Dig} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v d (sized 514) c' m') :
    Ev E v ({ s.1 with fresh := d :: s.1.fresh }, s.2) (Stores X a b M) (.comp (setField 6) (.pair (.comp (setField 7) (.pair c
      (.ite (getAt 7 c) (.ite (ap .get (getAt 6 c) c') (.num 0) (.num 1)) (.num 0)))) (ap .put (getAt 6 c) (.pair c' (.num 1))))) (4 * m + 2 * m' + 2400) := by
  have fr := ev_field 6 h fun _ u => u.fresh
  have one := set_field (s' := ({ s.1 with dead := s.1.dead ∨ d ∈ s.1.fresh }, s.2)) (M' := M) 7 h (ev_and (ev_field 7 h fun _ u => u.good) (ev_not (evMem (h := fr) (h' := h'))))
    ⟨rfl, rfl⟩ fun u y f g => { f with good := ⟨g.1.trans (code_iff (by simp only [Kept.Good]; tauto)), g.2⟩ }
  exact (set_field (s' := ({ s.1 with fresh := d :: s.1.fresh }, s.2)) 6 one (fr.insert (s' := d :: s.1.fresh) h' (by simp)) ⟨rfl, rfl⟩ fun u y f g =>
    { f with fresh := g, good := ⟨f.good.1.trans (code_iff (by simp only [Kept.Good, List.nodup_cons]; tauto)), f.good.2⟩ }).le (by omega)
theorem cell_holds (x : Dig × Cover) : (Range.padded 23).Holds (code (some x)) := by
  have := Nilas.entries_holds (t := bits 23) (fun y : ZMod (2 ^ 23) => Nilas.bits_holds (Nat.size_le.2 (ZMod.val_lt y))) (List.ofFn (upper x.2))
  rw [List.length_ofFn] at this
  exact ⟨rfl, Nat.le_of_succ_le_succ (dig_size x.1), Nilas.Entries.holds (k := 23) (plain x.2), this⟩
theorem grew_put {t₀ t : Val} {m : ℕ} (hg : cellTable.Writes keyBits t₀ t m) (y : Val) (hy : y.size ≤ 1000) (x : Dig × Cover) :
    cellTable.Writes keyBits t₀ (t.put y.path (code (some x))) (m + 2 ^ 18) := by
  obtain ⟨K, h4, h5⟩ := hg
  refine ⟨insert y K, fun key hk e => ?_, ?_⟩
  · rw [get_put, if_neg fun u : key = y => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 key (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k' ∈ insert y K, (2 * k'.size + (Range.padded 23).whole) ≤ 2 * y.size + (Range.padded 23).whole + ∑ k' ∈ K, (2 * k'.size + (Range.padded 23).whole) := by
      by_cases e : y ∈ K
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have a := apart_from (code (some x)) y.path t₀ t
    have b := Nilas.apart_le (code (some x)) (t₀.get y.path)
    have c : (code (some x)).size ≤ 77400 := by
      have := dig_size x.1; have := cover_size x.2
      change (Nat.size 1 + 1) + ((code x.1).size + (code x.2).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    have := length_path y
    have : (Range.padded 23).whole ≤ 93000 := by
      have a' := Nilas.whole_entries (bits 23) 1536
      have c : (bits 513).whole = 518 := by decide +kernel
      have c' : (bits 23).whole = 28 := by decide +kernel
      simp only [Range.padded, Range.cover, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_one] at *
      omega
    omega
theorem label_size [h : Fine F] (st : Label F.G) (e : (Label.name st).nat < 2 ^ 513) : (code st).size ≤ 530 := by
  have := Nat.size_le.2 e
  cases st with
  | piece g i => have := size_member h.out.2.2.1 i; change 1 + ((Label.name (.piece g i)).nat.size + 1 + (code i).size + 1) + 1 ≤ _; omega
  | token g i => have := size_member h.out.2.2.1 i; change Nat.size 1 + 1 + ((Label.name (.token g i)).nat.size + 1 + (code i).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
/-- On ((the code of a context and an opening, the code of a digest and a pad), the state): `Kept.write`. -/
theorem writeMade : Made 1200 fun c => ∀ (F : Form) [Fine F] υ (X : Frame υ) a b (M : Mem F.G) s w st sd y, Stores X a b M s w → (Label.name st).nat < 2 ^ 513 →
    Ev lib (pair (pair (code (st, sd)) (code y)) w) (s.1.write st sd y, s.2) (Stores X a (b + 1) M) c 20000 := by
  apply Exists.intro
  refine ⟨fun F _ υ X a b M s w st sd y h hs => ?_, ?_⟩
  · let v := pair (pair (code (st, sd)) (code y)) w
    let x : GIn F.G ⊕ Bytes := .inl (.commit st sd)
    have l := label_size st hs; have : (code sd).size ≤ 386 := Small.out sd; have := dig_size y.1
    have e₀ : (code (st, sd)).size = (code st).size + (code sd).size + 1 := rfl
    have e₁ : (code x).size = 1 + (1 + (code (st, sd)).size + 1) + 1 := rfl
    have e₂ : (code (x, y.1)).size = (code x).size + (code y.1).size + 1 := rfl
    have S : Ev lib v s (Stores X a b M) .snd 1 := ev_snd h
    have cx : Ev lib v x (sized 930) (.pair (.num 0) (.pair (.num 0) (.comp .fst .fst))) 7 := rd _ 7 ⟨rfl, by omega⟩
    have one := kill S (sized_of_code (ev_get (ev_field 5 S fun _ u => u.inputs) cx) (Small.out _)) rfl
    have two := ((code_pair (code_of_sized cx) (rd (x := y.1) (r := asCode) (.comp .fst (.comp .snd .fst)) 5 rfl)).two one).comp (m' := 13000)
      fun _ ⟨_, _, e, p, p'⟩ => by subst e; rw [show _ = code (x, y.1) from p]; exact (noteMade.spec F υ X a b M _ _ x y.1 p').le (by omega)
    refine ((two.two (rd (x := ()) (r := fun _ u => u = pair (code (st, sd)) (code y)) .fst 1 rfl)).comp
      (c' := .pair (.comp .fst .fst) (.pair (ap .put (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd)))) (.comp .snd (.comp .snd .fst))))
      (m' := 2000) ?_).le (by omega)
    rintro _ ⟨_, _, rfl, ⟨tbl, x', t, rest, T, rfl, p, ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩, f⟩, rfl⟩
    refine ⟨pair (pair tbl x') (pair (t.put (code (st, sd)).path (code (some y))) rest), 3 + (5 + (3 + (Nat.size 1 + 1 + 3 + 1) + 1) + 1 + 2 * (code (st, sd)).size + 1 + 5 + 1) + 1, rfl,
      ⟨tbl, x', _, rest, T, rfl, p, ⟨fun z => ?_, fun key => ?_, fun z u => ?_, Nat.succ_mul b _ ▸ grew_put q₄ _ (by omega) y, by omega,
        writes_mono (grew_put q₆ _ (by omega) y) (by rw [show b + 1 - X.n₀ = b - X.n₀ + 1 by omega, Nat.succ_mul])⟩, { f with }⟩, by rw [Nat.size_one]; omega⟩
    · rw [get_put]
      by_cases u : z = (st, sd)
      · subst u; rw [if_pos rfl]; simp [Kept.write, asCode]
      · rw [if_neg fun e => u (code_inj e)]; simpa [Kept.write, update_of_ne u, noted] using q₁ z
    · rw [get_put]; split_ifs; exacts [cell_holds y, q₂ key]
    · by_cases u' : z = (st, sd)
      · subst u'; exact hs
      · exact q₃ z (by simpa [Kept.write, update_of_ne u', noted] using u)
  · exact Sized.out.trans (by decide +kernel)
/-- A point of `H` is set. -/
theorem set_point {y : Bytes} {o : Out} (h : Ev E v s (Stores X a b M) c m) (h' : Ev E v (y, o) asCode c' m') (hy : y.length = 832) :
    Ev E v ({ s.1 with set := update s.1.set y (some o) }, s.2) (Stores X (a + 1) b M) (.comp (.pair (.pair (ap .put (.comp .fst (.comp .fst .fst))
      (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd)))) (.num 0)) (.comp .snd .fst)) (.pair c c')) (m + m' + 14000) :=
  ((h.two h').comp (m' := 13500) (e' := (({ s.1 with set := update s.1.set y (some o) } : Kept F.G), s.2)) (r' := Stores X (a + 1) b M) fun _ ⟨_, _, e, ⟨tbl, x', t, rest, T, e₁, ⟨p₁, p₂, p₃, p₄⟩, q, f⟩, e₂⟩ => by
    subst e e₁; obtain rfl : _ = code (y, o) := e₂
    have := point_size hy
    refine ⟨pair (pair (written tbl y o) (num 0)) (pair t rest), 5 + (3 + (Nat.size 1 + 1 + 3 + 1) + 1) + 1 + 2 * (code y).size + 1 + 1 + 1 + 3 + 1, rfl,
      ⟨_, _, t, rest, (y, o, ⟨[], 0, fun _ => false⟩) :: T, rfl, ⟨p₁.put hy o _, fun z => ?_, by omega,
        writes_mono (table_after p₄ (writes_one hy o)).1 (by rw [show a + 1 - X.n₀ = a - X.n₀ + 1 by omega, Nat.succ_mul]; omega)⟩, q, { f with }⟩, by rw [Nat.size_one]; omega⟩
    rw [lookup_cons]
    by_cases u : z = y
    · subst u; simp
    · simpa [update_of_ne u, u] using p₂ z).le (by omega)
end Cost.Flurry.Acted
