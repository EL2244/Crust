-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireTab`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteFieldPlan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireCall
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireRep
import MoulinMajority.Adaptive.OnBytes.Proof.ByteApart
import MoulinMajority.Counted.Proof.Programs.ByteLeanCut
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (evSort entries mostly sparse task_f)
export MoulinMajority.Counted.Programs (depth encodeFew_made evEnd form hefty joinFew_made le_depth sides strings)
namespace Byte
export MoulinMajority.Byte (pack_len)
end Byte
namespace Byte
export MoulinMajority.Counted.Programs.Byte (heft heft_one heft_size lots_spec)
end Byte
namespace Ev
export MoulinMajority.Counted.Programs.Ev (encodeFew join)
end Ev
namespace Form
export MoulinMajority.Counted.Programs.Form (Ok)
end Form
end MoulinMajority.Adaptive.OnBytes.Code
open Cost MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' q : Code} {a b j k m m' m'' n s B B' D β π : ℕ}

theorem put_size {t x y : Val} (hx : x.size ≤ b) : (t.put x.path y).size ≤ t.size + 4 * b + y.size := by
  have := size_put y x.path t; have := length_path x; omega
def onList [Data X] (L : List X) (r : Cost.Rep Y) (D : ℕ) : Cost.Rep (X → Y) := fun f w =>
  w.size ≤ D ∧ ∀ j, (j ∈ L → r (f j) (w.get (code j).path)) ∧ (j ∉ L → w.get (code j).path = num 0)
abbrev onCode (c c' : Code) : Code := walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c')))
theorem evOnList [Data X] [i : Inj X] {L : List X} {f : X → Y} {r : Cost.Rep Y} [t : Narrow' r s] (h : Ev E v L (many (sized b) k) c m)
    (h' : ∀ z : Held (sized b), z.a ∈ L → Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v f (onList L r (k * (4 * b + s) + 1)) (onCode c c') (m + 17 + k * (m' + 2 * b + k.size + 40)) := by
  refine (h.walk (fun d u => onList d r (d.length * (4 * b + s) + 1) f u) (x := ()) (m'' := m' + 2 * b + 17) evEnd
    (fun _ g => g ▸ ⟨by simp [Val.size], fun _ => ⟨nofun, fun _ => get_zero _⟩⟩) (fun d y l e u t' g g' => ?_)
    fun _ g => ⟨g.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long)), g.2⟩).le (by ring_nf; omega)
  refine ((Ev.soFar g').op .put (k := 2 * b) ((ev_snd g).two (h' ⟨y, u, g⟩ (by simp [e])).atCell) ?_).le (by omega)
  rintro o _ p ⟨_, x, rfl, ⟨rfl, hy⟩, p'⟩
  dsimp only at hy
  refine ⟨⟨?_, fun j => ?_⟩, by simp only [Op.run, Val.fst]; omega⟩
  · have := put_size (t := o) (y := x) hy; have := p.1; have := t.out _ _ p'
    simp only [Op.run, Val.fst, Val.snd, List.length_append, List.length_singleton, Nat.add_mul]; omega
  · simp only [Op.run, Val.fst, Val.snd, get_put, i.out.eq_iff, List.mem_append, List.mem_singleton]
    split_ifs with e
    · subst e; exact ⟨fun _ => p', fun g => (g (.inr rfl)).elim⟩
    · exact ⟨fun g => (p.2 j).1 (g.resolve_right e), fun g => (p.2 j).2 fun g' => g (.inl g')⟩
theorem evSparse [Fair G] {S : Finset (Party G)} {f : Party G → Y} {x : Y} {r : Cost.Rep Y} [t : Narrow' r s] [z : Blank r x] (h : Ev E v S seatSet c m)
    (h' : ∀ z : Held seat, Ev E (pair v z.w) (f z.a) r c' m') (off : ∀ j ∉ S, f j = x) (e : s ≤ 2 ^ 30 := by decide) :
    Ev E v f (sparse x r) (.pair c (onCode c c')) (2 * m + 256 * m' + 2 ^ 18) := by
  refine ((h.two (evOnList (evSort (h := h)) fun z _ => h' z)).as ?_).le (by simp only [show Nat.size 256 = 9 by decide]; omega)
  rintro _ ⟨u, u', rfl, g, g'⟩
  refine ⟨?_, S, g, fun j => ?_, off⟩
  · have : u.size ≤ 2 ^ 17 := Narrow'.out _ _ g
    have := g'.1; simp only [Val.size]; omega
  · by_cases p : j ∈ S
    · exact (g'.2 j).1 (by simpa using p)
    · rw [Val.snd, (g'.2 j).2 (by simpa using p), off j p]; exact z.out
theorem evOver [Data X] [i : Inj X] {d : BEq X} [LawfulBEq X] {L : List (X × Y)} {g : X → Y} {r ρ : Cost.Rep Y} [t : Narrow' ρ s]
    (h : Ev E v L (many (Cost.both (sized b) r) k) c m) (h' : Ev E v g (fits D (table ρ)) c' m') (hq : ∀ y u, r y u → Ev E u y ρ q n) :
    Ev E v (fun j => (L.lookup j).getD (g j)) (fits (D + k * (4 * b + s)) (table ρ))
      (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) c' (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.comp q (.comp .snd .snd)))))
      (m + m' + 33 + k * (n + 2 * b + 2 * k.size + 70)) := by
  have R : Ev E v L.reverse _ _ _ := inferInstance
  refine (R.walk (fun d u => fits (D + d.length * (4 * b + s)) (table ρ) (fun j => (d.reverse.lookup j).getD (g j)) u)
    (m'' := n + 2 * b + 14) h' (fun _ p => by simpa using p) (fun d y l e u t' p p' => ?_) fun _ p => ?_).le (by ring_nf; omega)
  · have A : Ev E (pair (pair v t') u) y.1 (sized b) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have B : Ev E (pair (pair v t') u) y.2 r (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    refine ((Ev.soFar p').op .put (k := 2 * b) (A.two (B.comp (hq _))) ?_).le (by omega)
    rintro o _ z ⟨_, x, rfl, ⟨rfl, hy⟩, z'⟩
    dsimp only at hy
    refine ⟨⟨fun j => ?_, ?_⟩, by simp only [Op.run, Val.fst]; omega⟩
    · simp only [Op.run, Val.fst, Val.snd, get_put, i.out.eq_iff, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [show y = (y.1, y.2) from rfl, List.lookup_cons]
      split_ifs with e
      · simpa [e] using z'
      · simpa [beq_false_of_ne e] using z.1 j
    · have := put_size (t := o) (y := x) hy; have := z.2; have := t.out _ _ z'
      simp only [Op.run, Val.fst, Val.snd, List.length_append, List.length_singleton, Nat.add_mul]; omega
  · rw [List.reverse_reverse, List.length_reverse] at p
    exact ⟨p.1, p.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.long) _)⟩
theorem some_fits {x : X} {r : Cost.Rep X} (h : Ev E v x r c m) : ∃ D, Ev E v x (fits D r) c m :=
  let ⟨w, j, h1, h2, h3⟩ := h.out; ⟨w.size, w, j, h1, ⟨h2, le_rfl⟩, h3⟩
instance {d : Y} {r : Cost.Rep Y} [h : Narrow' (maybe r) s] : Narrow' (withDefault d r) s := ⟨fun _ _ ⟨_, u, _⟩ => h.out _ _ u⟩
theorem evZero {r : Cost.Rep X} {x : X} [Blank r x] : Ev E v x (fits 1 r) (.num 0) 1 := ⟨_, _, rfl, ⟨Blank.out, le_rfl⟩, le_rfl⟩
instance {L : List X} {r} [h : Ev E v (L.zip (List.range L.length)) r c m] : Ev E v L.zipIdx r c m := by
  rwa [List.zipIdx_eq_zip_range', ← List.range_eq_range']

instance (priority := 700) : Ev E v ([] : List Bytes) (strings 1 0) (.num 0) 1 := ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, le_rfl⟩, le_rfl⟩
instance (priority := 700) {y : Bytes} {l : List Bytes} [h : Ev E v y (sized a) c m] [h' : Ev E v l (strings B k) c' m'] :
    Ev E v (y :: l) (strings (a + B + 1) (k + 1)) (.pair c c') (m + m' + 1) := (h.two h').as <| by
  rintro _ ⟨_, _, rfl, ⟨rfl, g⟩, ⟨rfl, g'⟩, e⟩
  exact ⟨⟨rfl, by simp only [Val.size] at *; omega⟩, Nat.succ_le_succ e⟩
theorem size_append : ∀ l l' : List Bytes, (code (l ++ l')).size ≤ (code l).size + (code l').size
  | [], _ => Nat.le_add_left ..
  | y :: l, l' => by
    have := size_append l l'
    change (code y).size + (code (l ++ l')).size + 1 ≤ (code y).size + (code l).size + 1 + _; omega
theorem Ev.held {x : X} {r : Cost.Rep X} (h : Ev E v x r c m) : ∃ w, r x w := let ⟨w, _, _, u, _⟩ := h.out; ⟨w, u⟩
instance (priority := 700) {l l' : List Bytes} [h : Ev E v l (strings B k) c m] [h' : Ev E v l' (strings B' j) c' m'] :
    Ev E v (l ++ l') (strings (B + B') (k + j)) (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) c' (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + k.size + 23) + 16 + m' + k * (5 + k.size + 23) + 16) := by
  obtain ⟨_, u⟩ := Ev.held h; obtain ⟨_, u'⟩ := Ev.held h'
  have := (inferInstance : Ev E v (l ++ l') (many (sized (max B B')) (k + j)) _ _)
  exact this.as fun _ g => ⟨⟨(code_of_many g).1, (code_of_many g).1 ▸ (size_append l l').trans
    (Nat.add_le_add (u.1.1 ▸ u.1.2) (u'.1.1 ▸ u'.1.2))⟩, g.1⟩
theorem evStrings {l : List Bytes} (h : Ev E v l (many (sized b) k) c m) : Ev E v l (strings (k * (b + 1) + 1) k) c m :=
  h.coded.as fun _ g => ⟨g, h.long⟩
class Texts (E : Library) (v : Val) (l : List Bytes) (B k : outParam ℕ) (c : outParam Code) (m : outParam ℕ) : Prop where
  out : Ev E v l (strings B k) c m
instance {l : List Bytes} [h : Ev E v l (strings B k) c m] : Texts E v l B k c m := ⟨h⟩
theorem evParts {l : List Bytes} [h : Texts E v l B k c m] (e : B ≤ big β) (e' : k ≤ 8 := by decide) : Ev E v l (parts β) c m :=
  h.out.as fun _ g => ⟨sized_le e g.1, g.2.trans e'⟩
theorem evShort {y : Bytes} (h : Ev E v y (sized a) c m) (e : 8 * y.length + 2 ≤ b) : Ev E v y (sized b) c m :=
  h.as fun _ g => sized_pack.2 ⟨(sized_pack.1 g).1, e⟩
theorem pack_bits {f : Form} (h : Form.Ok f) (x : Vals) : 8 * (pack f x).length + 2 ≤ 3 * 2 ^ 26 := by
  have := h.size_lt; rw [Byte.pack_len]; omega
instance (priority := 1100) {l : List Bytes} [h : Ev E v l (many (sized b) k) c m] : Ev E v l.flatten (sized (k * b + 2))
    (.comp (joinFew_made (depth k)).code c) (m + ((3 * depth k + 1) * (k * b + 2) + 2 ^ depth k * (4 * wd (k * b + 2) + 100 + depth k)) + 1) :=
  Ev.join h
theorem evKnown {r : Cost.Rep X} {r' : Cost.Rep Y} {o : Option Y} {p : X} {f : Y → X} (h : Ev E v o (maybe r') c m) (h' : Ev E v p r c' m')
    (h'' : ∀ z : Held r', o = some z.a → Ev E (pair v z.w) (f z.a) r c'' m'') : Ev E v (o.elim p f) r (onSome c c' c'') (m + max m' m'' + 11) :=
  Ev.caseOption (r := fun y u => r' y u ∧ o = some y) (fun o => o.elim p f) (h.as fun _ u => by cases o; exacts [u, ⟨u.1, u.2, rfl⟩]) h'
    fun z => h'' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
theorem evHefty {f : Form} (h : Ev E v f form c m) (e : Byte.heft f ≤ n) : Ev E v f (hefty n) c m := h.as fun _ u => ⟨u, e⟩
theorem heft_entry {t : Task G} {f : Field G} {i : Party G} (h : Neat t f) (e : Form.Ok (f.entry t i)) : Byte.heft (f.entry t i) ≤ 10 := by
  have := Byte.heft_size (f.entry t i); have := entry_le (j := i) h; have := e.1; omega
theorem width_pos [Fair G] {t : Task G} (h : t.Ok) : t.f + 1 ≤ t.width := by
  have := task_f h; rw [Task.width, Adaptive.Code.dealers_eq]; split_ifs <;> simp [Task.partyList] <;> omega
theorem heft_deal [Fair G] {t : Task G} (h : t.Ok) (d : Bool) : Byte.heft (dealForm t d) ≤ 74 := by
  have := Byte.count_tight h d; have w : 2 ≤ t.width := by have := width_pos h; have := task_f h; omega
  have p (x : ℕ) : 2 * ceilDiv x t.width ≤ x + 1 := by
    unfold ceilDiv
    have := Nat.mul_div_le (x + t.width - 1) t.width
    generalize (x + t.width - 1) / t.width = y at *
    rcases y with _ | y
    · omega
    · have := Nat.mul_le_mul_right y w; rw [Nat.mul_succ] at *; omega
  have := p (t.plan.count t d).1; have := p (t.plan.count t d).2
  have := Byte.lots_spec (ceilDiv (t.plan.count t d).1 t.width)
  have := Byte.lots_spec (ceilDiv (t.plan.count t d).2 t.width)
  simp only [Byte.heft, dealForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem heft_spread {t : Task G} {f : Field G} (h : Neat t f) (e : (fieldParts f).1 = 6) : Byte.heft (f.piece t).1 ≤ 4 := by
  cases f <;> simp only [fieldParts] at e <;> try omega
  rename_i x; have := Byte.lots_spec (t.groups x.2); have := groups_le (t := t) x.2; simp only [Neat] at h
  simp only [Field.piece, Byte.heft_one]; omega
theorem wHashes {δ φ} {S : Cost.Rep (Wires G)} {s : String} {l : List Bytes} [h : Texts E v (label s :: l) B k c m]
    (e : B + k * (wd B + 16) + 1 ≤ big β) : Wt E δ β φ v S (Hash s l) dig S (secCode 8 (.pair (.num 10) (.comp (encodeFew_made (depth k)).code c)))
      (m + ((3 * depth k + 3) * (B + k * (wd B + 16) + 1) + 2 ^ depth k * (2 * (wd (B + k * (wd B + 16) + 1) * wd (B + k * (wd B + 16) + 1)) +
        2 ^ 12 + depth k)) + 1 + big β + φ.ora + 50) :=
  wHash (Ev.within (Ev.encodeFew _ h.out (le_depth k) le_rfl) e)

section
variable {x : Message G} [h : Ev E v x body c m]
instance : Ev E v x.sum vals (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.1
instance : Ev E v x.toCoordinator vals (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.1
theorem mostly_made : Made 100 fun g => ∀ (G : Setup) E (r : Cost.Rep Vals) b (f : Party G → Vals) j u w, mostly r f u → sized b j w →
    Ev E (pair u w) (f j) r g (2 * b + 40) :=
  ⟨.comp (.ite .snd (.comp .snd .snd) (.comp .fst (.comp .fst .fst))) (.pair .id (ap .get (.comp .snd .fst) .snd)),
    fun G E r b f j u w h h' => by
    have := h.2 j
    have A : Ev E (pair u w) () (fun _ t => t = u.snd.get (code j).path) (ap .get (.comp .snd .fst) .snd) (2 * b + 6) :=
      ⟨_, _, rfl, by rw [h'.1]; rfl, by have := h'.2; simp only [Op.run, Val.snd, Val.fst]; omega⟩
    refine (A.keep (m' := 10) fun t e => ?_).le (by omega)
    subst e; simp only at this; split_ifs at this with e
    · exact ⟨_, _, run_else (by rw [e]; rfl) rfl, this, by decide⟩
    · exact ⟨_, _, run_then rfl e rfl, this, by decide⟩, by decide⟩
instance {i : Party G} [h' : Ev E v i (sized b) c' m'] : Ev E v (x.entry i) vals
    (.comp mostly_made.code (.pair (.comp (placeCode 2) c) c')) (m + 6 + m' + 1 + (2 * b + 40) + 1) :=
  ((h.place 2 (y := x.entry) (r' := mostly vals) fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1).two h').comp
    fun _ ⟨u, w, e, g, g'⟩ => e ▸ mostly_made.spec G E vals b x.entry i u w g g'
instance {i : Bool} [h' : Ev E v i (sized b) c' m'] : Ev E v (x.deal i) (table vals)
    (.ite c' (.comp .snd (.comp (placeCode 3) c)) (.comp .fst (.comp (placeCode 3) c))) (m' + (m + 10) + 1) := by
  have A := h.place 3 (y := x.deal) (r' := sides entries) fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
  refine (h'.branch (p := i = true) (m' := m + 10) (m'' := m + 10) (fun _ => test_bool) (fun e => ?_) fun e => ?_).le (by simp)
  · exact (A.comp (m' := 1) fun _ u => ⟨_, _, rfl, e ▸ u.2.1.1, le_rfl⟩).le (by omega)
  · exact (A.comp (m' := 1) fun _ u => ⟨_, _, rfl, Bool.eq_false_iff.2 e ▸ u.1.1, le_rfl⟩).le (by omega)
end
instance : Ev E v ({} : Message G) body (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.pair (.num 0) (.num 0)) (.pair (.num 0) (.pair (.num 0) (.num 0))))))) 15 :=
  ⟨_, _, rfl, ⟨_, _, _, _, _, _, rfl, Blank.out, Blank.out, ⟨by decide, fun j => by simp only [Val.snd, get_zero, if_true]; exact Blank.out (r := vals) (x := 0)⟩,
    ⟨⟨fun _ => by rw [Val.fst, get_zero]; exact Blank.out (r := vals) (x := 0), by decide⟩, ⟨fun _ => by rw [Val.snd, get_zero]; exact Blank.out (r := vals) (x := 0), by decide⟩, rfl⟩,
    ⟨fun _ => by rw [get_zero]; rfl, by decide⟩, Blank.out⟩, le_rfl⟩
end MoulinMajority.Adaptive.OnBytes.Code.Wire
