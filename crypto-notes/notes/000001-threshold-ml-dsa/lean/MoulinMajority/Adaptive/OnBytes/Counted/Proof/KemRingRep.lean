import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerAim
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.SafeBase
import MoulinMajority.Counted.Proof.Programs.SafeParts
import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # How the solver holds its encapsulations and its log -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open Counted.Kem (Asked)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open MoulinMajority.Adaptive.Code (table.put table.get)
open Query (earlier find_or)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {c c' : Code} {b j m m' : ℕ} {l : List (Capsule G)} {x : Capsule G} {sh : List ℕ} {r : Ring G}

def listOf (r : Rep α) : Rep (List α) := fun l => many r l.length l
abbrev Cap (G : Setup) := Party G × Party G × Bytes × Bytes
abbrev capR : Rep (Cap G) := Cost.both seat (Cost.both seat (Cost.both (sized (2 ^ 14)) (sized 258)))
def Ends (l : List (Capsule G)) (h : Party G) (n : ℕ) : Prop := ∃ c ∈ l[n]?, c.sender = h ∨ c.host = h
def endsOf (l : List (Capsule G)) (h : Party G) : List ℕ := (List.range l.length).filter (Ends l h ·)
def capAt (l : List (Capsule G)) (n : ℕ) : Option (Cap G) := l[n]?.map fun c => (c.sender, c.host, c.ct, c.key)
def coinsAt (l : List (Capsule G)) (n : ℕ) : Option (Party G × Bytes) := l[n]?.map fun c => (c.sender, c.coins)
def sentTo (l : List (Capsule G)) (p : Party G × Party G) : ℕ := l.countP fun c => c.sender = p.1 ∧ c.host = p.2
def gotBy (l : List (Capsule G)) (p : Party G × Bytes) : Option ℕ := l.findIdx? fun c => c.host = p.1 ∧ c.ct = p.2
def withCt (l : List (Capsule G)) (y : Bytes) : Option ℕ := l.findIdx? (·.ct = y)
/-- The encapsulations by number, by pair, by ciphertext and by host. -/
def madeAt : Rep (List (Capsule G)) := fun l w => cnt l.length (place 0 w) ∧ table (maybe capR) (capAt l) (place 1 w) ∧
  table (maybe (Cost.both seat (sized 258))) (coinsAt l) (place 2 w) ∧ table cnt (sentTo l) (place 3 w) ∧ table (maybe cnt) (gotBy l) (place 4 w) ∧
  table (maybe cnt) (withCt l) (place 5 w) ∧ sized 2 (¬ (l.map (·.ct)).Nodup) (place 6 w) ∧ table (listOf cnt) (fun h => (endsOf l h).reverse) (place 7 w)
/-- The first shown encapsulation with a given secret and ciphertext, and its place among those shown. -/
def firstAt (l : List (Capsule G)) (sh : List ℕ) (p : Bytes × Bytes) : Option (ℕ × ℕ) :=
  sh.zipIdx.find? fun c => ∃ x ∈ l[c.1]?, x.key = p.1 ∧ x.ct = p.2
def shownAt (l : List (Capsule G)) : Rep (List ℕ) := fun sh w => asSet sh (place 0 w) ∧ cnt sh.length (place 1 w) ∧
  table (maybe (Cost.both cnt cnt)) (firstAt l sh) (place 2 w)
abbrev Tails := Bytes × Bytes
def ends (y : Bytes) : Tails := (y.rtake 1568, (y.rdrop 1571).rtake 1568)
abbrev tailR : Rep Tails := Cost.both (sized 12546) (sized 12546)
/-- What the last step reads of a point: the number or the first 33 bytes of its key, and the two ciphertexts of its input. -/
def entry (x : PairPoint) : (Bytes ⊕ ℕ) × Tails := (x.1.map (·.take 33) id, ends x.2)
abbrev entryR : Rep ((Bytes ⊕ ℕ) × Tails) := Cost.both (either (sized 266) cnt) tailR
structure Good (j : ℕ) (r : Ring G) : Prop where
  few : r.made.length ≤ j
  shown : r.shown.Nodup ∧ ∀ n ∈ r.shown, n < r.made.length
  down : ∀ h ∈ r.down, ∀ n, Ends r.made h n → n ∈ r.shown
/-- The visits that later falls may make. -/
def owed (r : Ring G) : ℕ := r.made.countP (·.sender ∉ r.down) + r.made.countP (·.host ∉ r.down)
abbrev visit : ℕ := 2 ^ 17
abbrev final : ℕ := 2 ^ 16
def keys (j c : ℕ) : Rep (Keys G) := fun s w => (Good j s.1 ∧ owed s.1 * visit + s.2.2.1.length * final ≤ c) ∧
  Cost.both (table (sized 514)) (sized 32770) (s.1.seeds, s.2.1) (place 0 w) ∧ madeAt s.1.made (place 1 w) ∧ asSet s.1.down (place 2 w) ∧
  shownAt s.1.made s.1.shown (place 3 w) ∧ many entryR j (s.2.2.1.map entry) (place 4 w) ∧ sized 2 s.2.2.2 (place 5 w)

/-! ## Facts -/
theorem point_eq (key y : Bytes) : (r.point true key y).1 =
    (earlier (firstAt r.made r.shown (key, (ends y).1)) (firstAt r.made r.shown (key, (ends y).2))).elim (.inl key) .inr := by
  rw [Ring.point, find_or (fun c => ?_) r.shown 0]
  · unfold firstAt; cases earlier _ _ <;> rfl
  · rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    simp only [tails, ends, List.mem_cons, List.not_mem_nil, or_false, and_or_left, exists_or, true_and]
theorem firstAt_push (h : ∀ n ∈ sh, n < l.length) : firstAt (l ++ [x]) sh = firstAt l sh := funext fun p =>
  List.find?_congr fun c m => by rw [List.getElem?_append_left (h _ (List.fst_mem_of_mem_zipIdx m))]
theorem firstAt_show {n : ℕ} (e : l[n]? = some x) (p) : firstAt l (sh ++ [n]) p =
    if p = (x.key, x.ct) then some ((firstAt l sh p).getD (n, sh.length)) else firstAt l sh p := by
  have t : (∃ y ∈ l[n]?, y.key = p.1 ∧ y.ct = p.2) ↔ p = (x.key, x.ct) := by rw [e, Prod.ext_iff]; simp only [Option.mem_def, Option.some.injEq, exists_eq_left', eq_comm]
  rw [firstAt, List.zipIdx_append, List.find?_append, List.zipIdx_singleton, List.find?_singleton, Nat.zero_add, ← firstAt]
  simp only [decide_eq_true_eq, t]
  split_ifs <;> cases firstAt l sh p <;> rfl
theorem ends_push (h : Party G) : endsOf (l ++ [x]) h = endsOf l h ++ if x.sender = h ∨ x.host = h then [l.length] else [] := by
  rw [endsOf, List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · exact List.filter_congr fun n m => decide_eq_decide.2 (by simp only [Ends, List.getElem?_append_left (List.mem_range.1 m)])
  · split_ifs with g <;> simp [Ends, g]
theorem owed_fall {h : Party G} (e : h ∉ r.down) (d : List ℕ) :
    owed { r with down := r.down ++ [h], shown := d } + (endsOf r.made h).length ≤ owed r := by
  have key : ∀ l : List (Capsule G), (endsOf l h).length = l.countP fun c => c.sender = h ∨ c.host = h := fun l => by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x ih => rw [ends_push, List.length_append, ih, List.countP_append]; split_ifs with g <;> simp [g]
  rw [key, owed, owed]
  induction r.made with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> first | omega | (exfalso; simp only [List.mem_append, List.mem_singleton] at *; grind)
theorem Good.short (g : Good j r) : r.shown.length ≤ j :=
  ((List.subperm_of_subset g.shown.1 fun n m => List.mem_range.2 (g.shown.2 n m)).length_le.trans_eq List.length_range).trans g.few
theorem keys.mono {j' c₀ c₁} {s : Keys G} (h : keys j c₀ s w) (e : j ≤ j') (e' : c₀ ≤ c₁) : keys j' c₁ s w :=
  ⟨⟨{ h.1.1 with few := h.1.1.few.trans e }, h.1.2.trans e'⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.le (h.2.2.2.2.2.1.1.trans e), h.2.2.2.2.2.2⟩
/-- A party that the code holds as a constant. -/
theorem seat_made (h : Party G) : Made 258 fun c => ∀ E v [Fair G], Ev E v h seat c 258 :=
  ⟨.num (h.val % 2 ^ 256), fun E v f => by
    rw [Nat.mod_eq_of_lt (h.isLt.trans f.seats)]; exact ⟨_, _, rfl, ⟨rfl, Adaptive.Code.seat_size h⟩, (Adaptive.Code.seat_size h).trans (by decide)⟩,
    Nat.succ_le_succ (Nat.size_le.2 ((Nat.mod_lt _ (by positivity)).trans (by norm_num)))⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver
