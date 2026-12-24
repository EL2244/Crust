import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Choose.Basic
/-! Rule C6, which lists tiles, as a relation between the states before and after a block. -/
namespace TileListing

structure Node where
  a : Nat
  b : Nat
  id : Nat
deriving DecidableEq, Repr

/-- Tile (v, J) with J = [lo, b_v): every tile the listing rule can list ends at the end of its node. -/
structure Tile where
  v : Node
  lo : Nat
deriving DecidableEq, Repr
abbrev Tile.hi (T : Tile) : Nat := T.v.b
abbrev Lane := List Tile

structure Sched where
  A : Nat → List Node      -- admissible nodes containing epoch x (era, inner, unit)
  cl : Nat → Node
  unit : Nat → Node
  canon : Lane → Bool      -- arbitrary except in the native theorem
  X : Nat
  k : Nat                  -- cover width

structure Sched.OK (S : Sched) : Prop where
  mem : ∀ x, ∀ v ∈ S.A x, v.a ≤ x ∧ x < v.b
  unit : ∀ y, S.unit y ∈ S.A y ∧ (S.unit y).b = y + 1
  kpos : 0 < S.k

/-- Per-block input: end of available units, and available whole tiles. -/
structure Blk where
  U : Nat
  avail : List Node
def Blk.OK (S : Sched) (B : Blk) : Prop := ∀ w ∈ B.avail, w ∈ S.A w.a ∧ w.b ≤ B.U

def fin : Nat → Lane → Nat
  | p, [] => p
  | _, T :: r => fin T.hi r
def F (l : Lane) : Nat := fin 0 l
def bdry (l : Lane) (x : Nat) : Prop := x = 0 ∨ ∃ T ∈ l, T.hi = x
instance (l x) : Decidable (bdry l x) := by unfold bdry; infer_instance
def under (l : Lane) (lo hi : Nat) : Prop := ∃ T ∈ l, T.lo ≤ lo ∧ hi ≤ T.hi
instance (l x y) : Decidable (under l x y) := by unfold under; infer_instance

def elig (S : Sched) (l : Lane) (w : Node) : Prop :=
  ¬ under l w.a w.b ∧ bdry l w.a ∧
    (bdry l w.b ∨ (F l < w.b ∧ w = S.cl (w.b - 1) ∧ (w.a + 1 < w.b ∨ S.canon l = true)))
instance (S l w) : Decidable (elig S l w) := by unfold elig; infer_instance

def place (l : Lane) (T : Tile) : Lane :=
  l.filter (fun t => t.hi ≤ T.lo) ++ T :: l.filter (fun t => T.hi ≤ t.lo)

/-- First best element; exact ties go to list order. -/
def pick (better : Node → Node → Bool) : List Node → Option Node
  | [] => none
  | x :: r => match pick better r with
    | none => some x
    | some y => if better y x then some y else some x
def leastB (x y : Node) : Bool := x.b < y.b || (x.b == y.b && x.a < y.a)
def mostB (x y : Node) : Bool := y.b < x.b || (x.b == y.b && y.a < x.a)

/-- The tile admitted next: an available whole tile, else a fragment. -/
def next (S : Sched) (B : Blk) (l : Lane) : Option Tile :=
  match pick leastB (B.avail.filter (fun w => elig S l w)) with
  | some w => some ⟨w, w.a⟩
  | none => if F l + S.X < B.U then
      (pick mostB ((S.A (F l)).filter (fun v => v.b ≤ B.U))).map (fun v => ⟨v, F l⟩) else none

/-- Admit tiles until none is due. The number counts admissions. -/
inductive Settle (S : Sched) (B : Blk) : Lane × Nat → Lane × Nat → Prop
  | stop {s} : next S B s.1 = none → Settle S B s s
  | step {s T r} : next S B s.1 = some T → Settle S B (place s.1 T, s.2 + 1) r → Settle S B s r

def win (k : Nat) (l : Lane) (i : Nat) : Lane := (l.drop i).take k
/-- Full windows by start; one short window (the whole lane) if the lane is shorter than k. -/
def wins (k : Nat) (l : Lane) : List Lane := (List.range (l.length - k + 1)).map (win k l)
def winU (S : Sched) (U : Nat) : Lane :=
  (List.range' (U - S.k) (min S.k U)).map (fun y => ⟨S.unit y, y⟩)
def addAll (c : List Lane) : List Lane → List Lane
  | [] => c
  | w :: r => addAll (if w ∈ c then c else c ++ [w]) r

structure St where
  U : Nat
  lane : Lane
  n : Nat                -- ghost: number of admissions
  covers : List Lane
deriving DecidableEq, Repr
def St.init : St := ⟨0, [], 0, []⟩
/-- One block: settle the lane, then list its windows and the last units. -/
def Block (S : Sched) (s : St) (B : Blk) (s' : St) : Prop :=
  ∃ r, Settle S B (s.lane, s.n) r ∧ s' = ⟨B.U, r.1, r.2, addAll s.covers (wins S.k r.1 ++ [winU S B.U])⟩

/-! Tilings. -/
def tiles : Nat → Lane → Nat → Prop
  | p, [], e => p = e
  | p, T :: r, e => T.lo = p ∧ p < T.hi ∧ tiles T.hi r e

theorem tiles_fin : ∀ l p e, tiles p l e → fin p l = e
  | [], _, _, h => h
  | _ :: r, _, e, h => tiles_fin r _ e h.2.2
theorem tiles_len : ∀ l p e, tiles p l e → p + l.length ≤ e
  | [], _, _, h => by simp only [tiles] at h; simp [h]
  | _ :: r, _, e, h => by
      have := tiles_len r _ e h.2.2; have := h.2.1; simp only [List.length_cons]; omega
theorem tiles_mem : ∀ l p e, tiles p l e → ∀ T ∈ l, p ≤ T.lo ∧ T.lo < T.hi ∧ T.hi ≤ e
  | t :: r, p, e, h, T, hT => by
      obtain ⟨a, b, c⟩ := h
      rcases List.mem_cons.1 hT with rfl | hT
      · have := tiles_len r _ e c; omega
      · have := tiles_mem r _ e c T hT; omega
theorem tiles_append : ∀ l r p e, tiles p (l ++ r) e ↔ tiles p l (fin p l) ∧ tiles (fin p l) r e
  | [], r, p, e => by simp [tiles, fin]
  | t :: l, r, p, e => by
      simp only [List.cons_append, tiles, fin, tiles_append l r, and_assoc]
theorem tiles_app {l r p q e} (a : tiles p l q) (b : tiles q r e) : tiles p (l ++ r) e := by
  rw [tiles_append, tiles_fin _ _ _ a]; exact ⟨a, b⟩
/-- Every epoch of [p,e) lies in a tile. -/
theorem tiles_cover : ∀ l p e, tiles p l e → ∀ x, p ≤ x → x < e → ∃ T ∈ l, T.lo ≤ x ∧ x < T.hi
  | [], p, e, h, x, h1, h2 => by simp only [tiles] at h; omega
  | t :: r, p, e, h, x, h1, h2 => by
      by_cases hx : x < t.hi
      · exact ⟨t, List.mem_cons_self, by have := h.1; omega, hx⟩
      · obtain ⟨T, hT, b⟩ := tiles_cover r _ e h.2.2 x (by omega) h2
        exact ⟨T, List.mem_cons_of_mem _ hT, b⟩
theorem tiles_split : ∀ l p e, tiles p l e → ∀ x, (x = p ∨ ∃ T ∈ l, T.hi = x) →
    ∃ A C, l = A ++ C ∧ tiles p A x ∧ tiles x C e
  | l, p, e, h, x, .inl hx => ⟨[], l, rfl, hx.symm, hx ▸ h⟩
  | t :: r, p, e, h, x, .inr ⟨T, hT, hx⟩ => by
      have : x = t.hi ∨ ∃ T ∈ r, T.hi = x := by
        rcases List.mem_cons.1 hT with rfl | hT
        · exact .inl hx.symm
        · exact .inr ⟨T, hT, hx⟩
      obtain ⟨A, C, rfl, a, c⟩ := tiles_split r _ e h.2.2 x this
      exact ⟨t :: A, C, rfl, ⟨h.1, h.2.1, a⟩, c⟩
theorem tiles_inside : ∀ l p e, tiles p l e → ∀ x, p ≤ x → x ≤ e →
    (x = p ∨ ∃ T ∈ l, T.hi = x) ∨ ∃ T ∈ l, T.lo < x ∧ x < T.hi := by
  intro l p e h x h1 h2
  by_cases hp : x = p
  · exact .inl (.inl hp)
  · obtain ⟨T, hT, a, b⟩ := tiles_cover l p e h (x - 1) (by omega) (by omega)
    by_cases hx : T.hi = x
    · exact .inl (.inr ⟨T, hT, hx⟩)
    · exact .inr ⟨T, hT, by omega, by omega⟩

theorem place_eq {A M C : Lane} {T : Tile} {q e} (a : tiles 0 A T.lo) (m : tiles T.lo M q)
    (c : tiles q C e) (h : T.lo < T.hi) (hq : q = T.hi ∨ (q < T.hi ∧ C = [])) :
    place (A ++ (M ++ C)) T = A ++ T :: C := by
  have ha := tiles_mem _ _ _ a
  have hm := tiles_mem _ _ _ m
  have hc := tiles_mem _ _ _ c
  have hl := tiles_len _ _ _ m
  have hc' : ∀ t ∈ C, T.hi ≤ t.lo := fun t ht => by
    rcases hq with rfl | ⟨-, rfl⟩
    · exact (hc t ht).1
    · cases ht
  simp only [place, List.filter_append]
  rw [List.filter_eq_self.2 (fun t ht => by have := ha t ht; simp only [decide_eq_true_eq]; omega),
    List.filter_eq_nil_iff.2 (fun t ht => by have := hm t ht; simp only [decide_eq_true_eq]; omega),
    List.filter_eq_nil_iff.2 (fun t ht => by have := hc t ht; simp only [decide_eq_true_eq]; omega),
    (List.filter_eq_nil_iff (l := A)).2 (fun t ht => by have := ha t ht; simp only [decide_eq_true_eq]; omega),
    (List.filter_eq_nil_iff (l := M)).2 (fun t ht => by have := hm t ht; simp only [decide_eq_true_eq]; omega),
    (List.filter_eq_self (l := C)).2 (fun t ht => by have := hc' t ht; simp only [decide_eq_true_eq]; omega)]
  simp

theorem pick_mem (f) : ∀ l x, pick f l = some x → x ∈ l
  | y :: r, x, h => by
      simp only [pick] at h
      split at h
      · cases h; exact List.mem_cons_self
      · rename_i z hz
        split_ifs at h <;> cases h
        · exact List.mem_cons_of_mem _ (pick_mem f r _ hz)
        · exact List.mem_cons_self
theorem pick_none (f) : ∀ l, pick f l = none → l = []
  | [], _ => rfl
  | y :: r, h => by
      simp only [pick] at h
      split at h
      · cases h
      · split_ifs at h

/-- What an admission is: T replaces the run M it covers; either a merge or an extension. -/
structure Adm (S : Sched) (U : Nat) (l : Lane) (T : Tile) : Prop where
  node : T.v ∈ S.A T.lo
  closed : T.hi ≤ U
  new : ¬ under l T.lo T.hi
  shape : ∃ A M C q, l = A ++ (M ++ C) ∧ place l T = A ++ T :: C ∧ tiles 0 A T.lo ∧
    tiles T.lo M q ∧ tiles q C (F l) ∧ (q = T.hi ∨ (q < T.hi ∧ C = []))

theorem next_cases {S B l T} (h : next S B l = some T) :
    (T.v ∈ B.avail ∧ elig S l T.v ∧ T.lo = T.v.a) ∨
    ((∀ w ∈ B.avail, ¬ elig S l w) ∧ F l + S.X < B.U ∧ T.lo = F l ∧ T.v ∈ S.A (F l) ∧ T.hi ≤ B.U) := by
  unfold next at h
  split at h
  · rename_i w hw
    cases h
    have := List.mem_filter.1 (pick_mem _ _ _ hw)
    exact .inl ⟨this.1, by simpa using this.2, rfl⟩
  · rename_i hw
    split_ifs at h with hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.mem_filter.1 (pick_mem _ _ _ hv)
    refine .inr ⟨fun w hm => ?_, hx, rfl, this.1, by simpa using this.2⟩
    simpa using List.filter_eq_nil_iff.1 (pick_none _ _ hw) w hm

/-- Stable means: nothing eligible and U - F ≤ X (the fragment always exists). -/
theorem next_none {S B l} (ok : S.OK) (h : next S B l = none) :
    (∀ w ∈ B.avail, ¬ elig S l w) ∧ B.U ≤ F l + S.X := by
  unfold next at h
  split at h
  · cases h
  · rename_i hw
    refine ⟨fun w hm => by simpa using List.filter_eq_nil_iff.1 (pick_none _ _ hw) w hm, ?_⟩
    split_ifs at h with hx
    · have := List.filter_eq_nil_iff.1 (pick_none _ _ (Option.map_eq_none_iff.1 h)) _ (ok.unit _).1
      rw [(ok.unit _).2] at this
      simp only [decide_eq_true_eq] at this; omega
    · omega

theorem next_adm {S B l T} (ok : S.OK) (hb : B.OK S) (hl : tiles 0 l (F l))
    (h : next S B l = some T) : Adm S B.U l T := by
  have hm := tiles_mem _ _ _ hl
  rcases next_cases h with ⟨h1, ⟨e1, e2, e3⟩, h3⟩ | ⟨-, -, h3, h4, h5⟩
  · have hv := hb _ h1
    have hab := (ok.mem _ _ hv.1).2
    refine ⟨h3 ▸ hv.1, hv.2, h3 ▸ e1, ?_⟩
    obtain ⟨A, R, rfl, a, r⟩ := tiles_split _ _ _ hl _ e2
    rw [← h3] at a r hab
    rcases e3 with e3 | ⟨e3, -⟩
    · have : T.v.b = T.lo ∨ ∃ t ∈ R, t.hi = T.v.b := by
        rcases e3 with e3 | ⟨t, ht, e3⟩
        · omega
        · rcases List.mem_append.1 ht with ht | ht
          · have := tiles_mem _ _ _ a t ht; omega
          · exact .inr ⟨t, ht, e3⟩
      obtain ⟨M, C, rfl, m, c⟩ := tiles_split _ _ _ r _ this
      exact ⟨A, M, C, _, rfl, place_eq a m c hab (.inl rfl), a, m, c, .inl rfl⟩
    · have := place_eq (C := []) (e := F (A ++ R)) a r rfl hab (.inr ⟨e3, rfl⟩)
      refine ⟨A, R, [], _, by simp, by simpa using this, a, r, rfl, .inr ⟨e3, rfl⟩⟩
  · have hab := (ok.mem _ _ h4).2
    refine ⟨h3 ▸ h4, h5, ?_, l, [], [], F l, by simp, ?_, h3 ▸ hl, h3, rfl, .inr ⟨hab, rfl⟩⟩
    · rintro ⟨t, ht, -, b⟩
      have := hm t ht; simp only [Tile.hi] at *; omega
    · have := place_eq (A := l) (M := []) (C := []) (T := T) (q := F l) (e := F l) (h3 ▸ hl) h3 rfl
        (h3 ▸ hab) (.inr ⟨hab, rfl⟩)
      simpa using this

theorem adm_facts {S U l T} (ok : S.OK) (h : Adm S U l T) :
    tiles 0 (place l T) (F (place l T)) ∧ F (place l T) = max (F l) T.hi ∧
    2 * F l + (place l T).length + 1 ≤ 2 * F (place l T) + l.length ∧
    (∀ t ∈ place l T, t = T ∨ t ∈ l) ∧
    (∀ x y, under l x y → under (place l T) x y) ∧
    (∀ t ∈ l, t ∈ place l T ∨ (T.lo ≤ t.lo ∧ t.hi ≤ T.hi)) := by
  obtain ⟨A, M, C, q, e1, e2, a, m, c, hq⟩ := h.shape
  have hab : T.lo < T.hi := (ok.mem _ _ h.node).2
  have hn := h.new
  have lc := tiles_len _ _ _ c
  have ht : tiles 0 (A ++ T :: C) (max (F l) T.hi) := by
    refine tiles_app a ⟨rfl, hab, ?_⟩
    rcases hq with rfl | ⟨hq, rfl⟩
    · rw [Nat.max_eq_left (by omega)]; exact c
    · simp only [tiles] at c ⊢; omega
  have hF : F (A ++ T :: C) = max (F l) T.hi := tiles_fin _ _ _ ht
  have last : ∀ t ∈ l, t ∈ A ++ T :: C ∨ (T.lo ≤ t.lo ∧ t.hi ≤ T.hi) := by
    intro t htm
    rw [e1] at htm
    simp only [List.mem_append, List.mem_cons] at htm ⊢
    rcases htm with h1 | h1 | h1
    · exact .inl (.inl h1)
    · have := tiles_mem _ _ _ m t h1; right; omega
    · exact .inl (.inr (.inr h1))
  rw [e2, hF]
  refine ⟨ht, rfl, ?_, ?_, ?_, last⟩
  · have hl : l.length = A.length + (M.length + C.length) := by rw [e1]; simp
    simp only [List.length_append, List.length_cons, hl]
    rcases hq with rfl | ⟨hq, rfl⟩
    · have : 2 ≤ M.length := by
        match M, m, e1 with
        | [], m, _ => simp only [tiles] at m; omega
        | [t], m, e1 =>
          exfalso; simp only [tiles] at m
          exact hn ⟨t, by rw [e1]; simp, by omega, by omega⟩
        | _ :: _ :: _, _, _ => simp
      omega
    · simp only [tiles] at c; omega
  · intro t htm
    rw [e1]
    simp only [List.mem_append, List.mem_cons] at htm ⊢
    tauto
  · rintro x y ⟨t, htm, b⟩
    rcases last t htm with h1 | h1
    · exact ⟨t, h1, b⟩
    · exact ⟨T, by simp, by omega, by omega⟩

/-- One admission creates at most k new windows. -/
theorem wins_new (k : Nat) (hk : 0 < k) (A M C : Lane) (T : Tile) :
    ∀ w ∈ wins k (A ++ T :: C), w ∈ wins k (A ++ (M ++ C)) ∨
      w ∈ (List.range k).map (fun j => win k (A ++ T :: C) (A.length - j)) := by
  intro w hw
  simp only [wins, List.mem_map, List.mem_range, List.length_append, List.length_cons] at hw ⊢
  obtain ⟨i, hi, rfl⟩ := hw
  by_cases h1 : i + k ≤ A.length
  · refine .inl ⟨i, by omega, ?_⟩
    simp only [win]
    rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  · by_cases h2 : i ≤ A.length
    · exact .inr ⟨A.length - i, by omega, by congr 1; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = A.length + (j + 1) := ⟨i - A.length - 1, by omega⟩
      refine .inl ⟨A.length + (M.length + j), by omega, ?_⟩
      simp [win, List.drop_append, List.drop_eq_nil_of_le]

/-! An evaluator for Block, used in proofs and examples only: Block.eq shows that it computes the relation. -/
def loop (S : Sched) (B : Blk) : Nat → Lane × Nat → Lane × Nat
  | 0, s => s
  | f+1, s => match next S B s.1 with
    | none => s
    | some T => loop S B f (place s.1 T, s.2 + 1)

def block (S : Sched) (s : St) (B : Blk) : St :=
  let r := loop S B (2 * B.U + 1) (s.lane, s.n)
  ⟨B.U, r.1, r.2, addAll s.covers (wins S.k r.1 ++ [winU S B.U])⟩

theorem Settle.det {S B s r r'} (h : Settle S B s r) (h' : Settle S B s r') : r = r' := by
  induction h with
  | stop a => cases h' with
    | stop => rfl
    | step b => rw [a] at b; cases b
  | step a _ ih => cases h' with
    | stop b => rw [a] at b; cases b
    | step b c => rw [a] at b; cases b; exact ih c
theorem loop_settle {S B} : ∀ f s, next S B (loop S B f s).1 = none → Settle S B s (loop S B f s)
  | 0, _, h => .stop h
  | f+1, s, h => by
      simp only [loop] at h ⊢
      split
      · rename_i e; exact .stop e
      · rename_i T e; rw [e] at h; exact .step e (loop_settle f _ h)

structure LInv (S : Sched) (U : Nat) (s : Lane × Nat) : Prop where
  tl : tiles 0 s.1 (F s.1)
  node : ∀ t ∈ s.1, t.v ∈ S.A t.lo ∧ t.hi ≤ U
  le : F s.1 ≤ U
  cnt : s.2 + s.1.length ≤ 2 * F s.1

/-- How a later lane relates to an earlier one. -/
structure Later (k : Nat) (s s' : Lane × Nat) : Prop where
  mono : F s.1 ≤ F s'.1
  und : ∀ x y, under s.1 x y → under s'.1 x y
  fresh : ∀ t ∈ s'.1, t ∈ s.1 ∨ ¬ under s.1 t.lo t.hi
  w : ∃ N : List Lane, N.length + k * s.2 ≤ k * s'.2 ∧ ∀ w ∈ wins k s'.1, w ∈ wins k s.1 ∨ w ∈ N
  old : ∀ w ∈ wins k s'.1, w ∈ wins k s.1 ∨ ∃ t ∈ w, ¬ under s.1 t.lo t.hi

theorem Later.refl (k s) : Later k s s :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => .inl h, ⟨[], by simp, fun _ h => .inl h⟩,
    fun _ h => .inl h⟩
theorem Later.trans {k a b c} (x : Later k a b) (y : Later k b c) : Later k a c := by
  refine ⟨Nat.le_trans x.mono y.mono, fun _ _ h => y.und _ _ (x.und _ _ h), fun t ht => ?_, ?_,
    fun w hw => (y.old w hw).elim (x.old w) fun ⟨t, ht, h⟩ => .inr ⟨t, ht, fun u => h (x.und _ _ u)⟩⟩
  · rcases y.fresh t ht with h | h
    · exact x.fresh t h
    · exact .inr fun u => h (x.und _ _ u)
  · obtain ⟨N, n1, n2⟩ := x.w
    obtain ⟨M, m1, m2⟩ := y.w
    refine ⟨N ++ M, by simp only [List.length_append]; omega, fun w hw => ?_⟩
    simp only [List.mem_append]
    rcases m2 w hw with h | h
    · rcases n2 w h with h | h <;> simp [h]
    · simp [h]

theorem adm_step {S U s T} (ok : S.OK) (I : LInv S U s) (h : Adm S U s.1 T) :
    LInv S U (place s.1 T, s.2 + 1) ∧ Later S.k s (place s.1 T, s.2 + 1) := by
  obtain ⟨a, b, c, d, e, -⟩ := adm_facts ok h
  have := I.le; have := I.cnt; have := h.closed
  refine ⟨⟨a, fun t ht => ?_, by simp only; omega, by simp only; omega⟩,
    by simp only; omega, e, fun t ht => ?_, ?_, fun w hw => ?_⟩
  · rcases d t ht with rfl | ht
    · exact ⟨h.node, h.closed⟩
    · exact I.node t ht
  · rcases d t ht with rfl | ht
    · exact .inr h.new
    · exact .inl ht
  · obtain ⟨A, M, C, q, e1, e2, -⟩ := h.shape
    refine ⟨(List.range S.k).map (fun j => win S.k (A ++ T :: C) (A.length - j)), ?_, fun w hw => ?_⟩
    rotate_left
    · simp only [e2] at hw
      have := wins_new S.k ok.kpos A M C T w hw
      rw [← e1] at this
      exact this
    · simp only [List.length_map, List.length_range, Nat.mul_add]; omega
  · obtain ⟨A, M, C, q, e1, e2, -⟩ := h.shape
    simp only [e2] at hw
    have := wins_new S.k ok.kpos A M C T w hw
    rw [← e1] at this
    refine this.imp id fun hm => ⟨T, ?_, h.new⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    have hj := List.mem_range.1 hj
    simp only [win]
    rw [List.drop_append_of_le_length (by omega), List.take_append]
    obtain ⟨n, hn⟩ : ∃ n, S.k - (A.drop (A.length - j)).length = n + 1 :=
      ⟨S.k - (A.drop (A.length - j)).length - 1, by simp only [List.length_drop]; omega⟩
    rw [hn]; simp

theorem loop_spec {S B} (ok : S.OK) (hb : B.OK S) : ∀ f s, LInv S B.U s →
    LInv S B.U (loop S B f s) ∧ Later S.k s (loop S B f s) ∧
    (2 * B.U + s.1.length < f + 2 * F s.1 → next S B (loop S B f s).1 = none)
  | 0, s, I => ⟨I, .refl _ _, fun h => by have := I.le; omega⟩
  | f+1, s, I => by
      simp only [loop]
      split
      · rename_i h; exact ⟨I, .refl _ _, fun _ => h⟩
      · rename_i T h
        have ad := next_adm ok hb I.tl h
        obtain ⟨I', L⟩ := adm_step ok I ad
        obtain ⟨a, b, c⟩ := loop_spec ok hb f _ I'
        have := (adm_facts ok ad).2.2.1
        exact ⟨a, L.trans b, fun h => c (by simp only; omega)⟩

theorem addAll_spec : ∀ (r c : List Lane), c.Nodup →
    (addAll c r).Nodup ∧ c <+: addAll c r ∧ ∀ w, w ∈ addAll c r ↔ w ∈ c ∨ w ∈ r
  | [], c, h => ⟨h, List.prefix_refl _, by simp [addAll]⟩
  | x :: r, c, h => by
      simp only [addAll]
      split_ifs with hx
      · obtain ⟨a, b, d⟩ := addAll_spec r c h
        refine ⟨a, b, fun w => ?_⟩
        rw [d, List.mem_cons]
        constructor
        · tauto
        · rintro (h | rfl | h) <;> tauto
      · obtain ⟨a, b, d⟩ := addAll_spec r (c ++ [x])
          (List.nodup_append.2 ⟨h, by simp, by
            intro y hy z hz; rw [List.mem_singleton.1 hz]; rintro rfl; exact hx hy⟩)
        refine ⟨a, (List.prefix_append _ _).trans b, fun w => ?_⟩
        rw [d]; simp only [List.mem_append, List.mem_cons]; tauto

/-! Chains of blocks. U is monotone; avail is arbitrary (it may even shrink). -/
inductive Run (S : Sched) : St → St → Prop
  | refl (s) : Run S s s
  | step {s s' s'' B} : Run S s s' → B.OK S → s'.U ≤ B.U → Block S s' B s'' → Run S s s''

structure Inv (S : Sched) (s : St) : Prop where
  l : LInv S s.U (s.lane, s.n)
  lag : s.U ≤ F s.lane + S.X
  nd : s.covers.Nodup
  cov : ∀ w ∈ s.covers, ∀ t ∈ w, t.v ∈ S.A t.lo ∧ t.hi ≤ s.U
  g : ∃ G : List Lane, G.length ≤ S.k * s.n + s.U + 1 ∧ (∀ w ∈ s.covers, w ∈ G) ∧
    (∀ w ∈ wins S.k s.lane, w ∈ G) ∧ winU S s.U ∈ G

theorem inv_init (S) : Inv S .init := by
  refine ⟨⟨rfl, by simp [St.init], Nat.le_refl _, Nat.le_refl _⟩, Nat.zero_le _, List.nodup_nil,
    by simp [St.init], [[]], by simp, by simp [St.init], ?_, ?_⟩ <;> simp [St.init, wins, win, winU]

theorem block_spec {S s B} (ok : S.OK) (I : Inv S s) (hb : B.OK S) (hU : s.U ≤ B.U) :
    Inv S (block S s B) ∧ Later S.k (s.lane, s.n) ((block S s B).lane, (block S s B).n) ∧
    next S B (block S s B).lane = none ∧ s.covers <+: (block S s B).covers ∧
    (∀ w ∈ wins S.k (block S s B).lane, w ∈ (block S s B).covers) ∧
    winU S B.U ∈ (block S s B).covers := by
  have I0 : LInv S B.U (s.lane, s.n) := ⟨I.l.tl,
    fun t ht => ⟨(I.l.node t ht).1, Nat.le_trans (I.l.node t ht).2 hU⟩, Nat.le_trans I.l.le hU, I.l.cnt⟩
  obtain ⟨a, b, c⟩ := loop_spec ok hb (2 * B.U + 1) _ I0
  have c := c (by have := I.l.cnt; omega)
  simp only [block]
  generalize loop S B (2 * B.U + 1) (s.lane, s.n) = r at *
  obtain ⟨d1, d2, d3⟩ := addAll_spec (wins S.k r.1 ++ [winU S B.U]) _ I.nd
  refine ⟨⟨a, (next_none ok c).2, d1, fun w hw t ht => ?_, ?_⟩, b, c, d2,
    fun w hw => (d3 w).2 (.inr (by simp [hw])), (d3 _).2 (.inr (by simp))⟩
  · rcases (d3 w).1 hw with h | h
    · exact ⟨(I.cov w h t ht).1, Nat.le_trans (I.cov w h t ht).2 hU⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        exact a.node t (List.mem_of_mem_drop (List.mem_of_mem_take ht))
      · rw [List.mem_singleton.1 h] at ht
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_range'_1] at hy
        refine ⟨(ok.unit y).1, ?_⟩
        simp only [Tile.hi, (ok.unit y).2]; omega
  · obtain ⟨G, g1, g2, g3, g4⟩ := I.g
    obtain ⟨N, n1, n2⟩ := b.w
    simp only at n1 n2
    have key : ∀ G' : List Lane, (∀ w ∈ G, w ∈ G') → (∀ w ∈ N, w ∈ G') → winU S B.U ∈ G' →
        (∀ w ∈ addAll s.covers (wins S.k r.1 ++ [winU S B.U]), w ∈ G') ∧
        (∀ w ∈ wins S.k r.1, w ∈ G') ∧ winU S B.U ∈ G' := by
      intro G' x y z
      have q : ∀ w ∈ wins S.k r.1, w ∈ G' := fun w hw =>
        (n2 w hw).elim (fun h => x _ (g3 _ h)) (y _)
      refine ⟨fun w hw => ?_, q, z⟩
      rcases (d3 w).1 hw with h | h
      · exact x _ (g2 _ h)
      · rcases List.mem_append.1 h with h | h
        · exact q _ h
        · exact List.mem_singleton.1 h ▸ z
    by_cases e : s.U = B.U
    · exact ⟨G ++ N, by simp only [List.length_append]; omega,
        key _ (by simp +contextual) (by simp +contextual) (by simp [← e, g4])⟩
    · exact ⟨winU S B.U :: (G ++ N), by simp only [List.length_cons, List.length_append]; omega,
        key _ (by simp +contextual) (by simp +contextual) (by simp)⟩

theorem Block.eq {S s B s'} (ok : S.OK) (I : Inv S s) (hb : B.OK S) (hU : s.U ≤ B.U) :
    Block S s B s' ↔ s' = block S s B := by
  have e := loop_settle _ _ (block_spec ok I hb hU).2.2.1
  exact ⟨fun ⟨r, a, b⟩ => by rw [b, a.det e]; rfl, fun h => ⟨_, e, h⟩⟩

theorem run_spec {S s s'} (ok : S.OK) (I : Inv S s) (h : Run S s s') :
    Inv S s' ∧ Later S.k (s.lane, s.n) (s'.lane, s'.n) ∧ s.covers <+: s'.covers := by
  induction h with
  | refl => exact ⟨I, .refl _ _, List.prefix_refl _⟩
  | step _ hb hU bl ih =>
    obtain rfl := (Block.eq ok ih.1 hb hU).1 bl
    obtain ⟨a, b, -, c, -⟩ := block_spec ok ih.1 hb hU
    exact ⟨a, ih.2.1.trans b, ih.2.2.trans c⟩

/-- State invariants after any number of blocks. -/
theorem invariants {S s} (ok : S.OK) (h : Run S .init s) :
    tiles 0 s.lane (F s.lane) ∧ F s.lane ≤ s.U ∧ s.U ≤ F s.lane + S.X ∧
    (∀ t, (t ∈ s.lane ∨ ∃ w ∈ s.covers, t ∈ w) →
      t.v ∈ S.A t.lo ∧ t.v.a ≤ t.lo ∧ t.lo < t.v.b ∧ t.v.b ≤ s.U) ∧
    s.n + s.lane.length ≤ 2 * F s.lane ∧
    s.covers.Nodup ∧ s.covers.length ≤ S.k * s.n + s.U + 1 ∧
    s.covers.length ≤ (2 * S.k + 1) * s.U + 1 := by
  have I := (run_spec ok (inv_init S) h).1
  obtain ⟨G, g1, g2, -⟩ := I.g
  have hl := (I.nd.subperm g2).length_le
  have h1 := I.l.cnt; have h2 := I.l.le
  refine ⟨I.l.tl, I.l.le, I.lag, fun t ht => ?_, I.l.cnt, I.nd, by omega, ?_⟩
  · have : t.v ∈ S.A t.lo ∧ t.hi ≤ s.U := by
      rcases ht with ht | ⟨w, hw, ht⟩
      · exact I.l.node t ht
      · exact I.cov w hw t ht
    exact ⟨this.1, (ok.mem _ _ this.1).1, (ok.mem _ _ this.1).2, this.2⟩
  · have : S.k * s.n ≤ S.k * (2 * s.U) := Nat.mul_le_mul_left _ (by simp only at h1 h2; omega)
    have e : (2 * S.k + 1) * s.U = S.k * (2 * s.U) + s.U := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 S.k, Nat.mul_assoc]
    omega

/-- With convex A (false for nodes that cross an era's end), every epoch of every
listed J writes the tile's node: the hypothesis of the no-double-spend theorem. -/
theorem written {S s} (ok : S.OK) (h : Run S .init s)
    (conv : ∀ x, ∀ v ∈ S.A x, ∀ y, x ≤ y → y < v.b → v ∈ S.A y) :
    ∀ w ∈ s.covers, ∀ t ∈ w, ∀ y, t.lo ≤ y → y < t.hi → t.v ∈ S.A y ∧ y < s.U := by
  intro w hw t ht y h1 h2
  have := (invariants ok h).2.2.2.1 t (.inr ⟨w, hw, ht⟩)
  exact ⟨conv _ _ this.1 y h1 h2, Nat.lt_of_lt_of_le h2 this.2.2.2⟩

theorem Run.trans {S a b c} (x : Run S a b) (y : Run S b c) : Run S a c := by
  induction y with
  | refl => exact x
  | step _ hb hU bl ih => exact .step ih hb hU bl

/-- F is monotone and the cover list is append-only. -/
theorem monotone {S s s'} (ok : S.OK) (h : Run S .init s) (h' : Run S s s') :
    F s.lane ≤ F s'.lane ∧ s.covers <+: s'.covers :=
  let r := run_spec ok (run_spec ok (inv_init S) h).1 h'
  ⟨r.2.1.mono, r.2.2⟩

/-- The rule stops, in one state. -/
theorem terminates {S s B} (ok : S.OK) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U) : ∃! s', Block S s B s' :=
  have I := (run_spec ok (inv_init S) h).1
  ⟨_, (Block.eq ok I hb hU).2 rfl, fun _ => (Block.eq ok I hb hU).1⟩

/-! Reachability under the pointer rule. -/
def ptr : Nat → Lane → Nat
  | z, [] => z
  | z, T :: r => if T.lo ≤ z ∧ z < T.hi then ptr T.hi r else ptr z r

theorem ptr_tiles : ∀ l p e z, tiles p l e → p ≤ z → e ≤ ptr z l
  | [], _, _, _, h, hz => by simp only [tiles] at h; simp only [ptr]; omega
  | T :: r, p, e, z, h, hz => by
      simp only [ptr]; split_ifs with c
      · exact ptr_tiles r _ e _ h.2.2 (Nat.le_refl _)
      · exact ptr_tiles r _ e _ h.2.2 (by have := h.1; omega)

theorem win_tiles {l e} (h : tiles 0 l e) (i k : Nat) :
    tiles (F (l.take i)) (win k l i) (F (l.take (i + k))) := by
  have h1 := h
  rw [← List.take_append_drop (i + k) l, tiles_append] at h1
  have h2 := h1.1
  rw [List.take_add] at h2
  rw [List.take_add]
  exact ((tiles_append _ _ _ _).1 h2).2

/-- If the first i tiles end by z and at most m*k remain, m chained slots on windows reach F. -/
theorem reach {l k} (h : tiles 0 l (F l)) : ∀ m i z, F (l.take i) ≤ z → l.length ≤ i + m * k →
    ∃ ws : List Lane, ws.length = m ∧ (∀ w ∈ ws, w ∈ wins k l) ∧ F l ≤ ws.foldl ptr z
  | 0, i, z, h1, h2 => ⟨[], rfl, by simp, by
      rw [List.take_of_length_le (by omega)] at h1; exact h1⟩
  | m+1, i, z, h1, h2 => by
      let j := min i (l.length - k)
      have hj : F (l.take j) ≤ F (l.take i) := by
        have := tiles_len _ _ _ (win_tiles h j (i - j))
        rw [show j + (i - j) = i by omega] at this; omega
      have a := ptr_tiles _ _ _ z (win_tiles h j k) (by omega)
      obtain ⟨ws, b1, b2, b3⟩ := reach (k := k) h m (j + k) _ a (by rw [Nat.add_mul] at h2; omega)
      refine ⟨win k l j :: ws, by simp [b1], fun w hw => ?_, b3⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩
      · exact b2 w hw

theorem wins_nodup {l k e} (hk : 0 < k) (h : tiles 0 l e) : (wins k l).Nodup := by
  have key : ∀ i j, i < j → j ≤ l.length - k → win k l i ≠ win k l j := by
    intro i j hij hj heq
    have a := win_tiles h i k
    have b := win_tiles h j k
    have c := tiles_len _ _ _ (win_tiles h i (j - i))
    rw [show i + (j - i) = j by omega] at c
    simp only [win, List.length_take, List.length_drop] at c
    have hl : (win k l j).length = k := by simp only [win, List.length_take, List.length_drop]; omega
    rw [heq] at a
    match hw : win k l j with
    | [] => rw [hw] at hl; simp at hl; omega
    | t :: r => rw [hw] at a b; have := a.1; have := b.1; omega
  refine List.Nodup.map_on (fun i hi j hj heq => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact absurd heq (key i j c (by omega))
  · exact c
  · exact absurd heq.symm (key j i c (by omega))

/-- The lookup-free append rule (windows holding a tile new in this block) misses no window,
and appends at most k per admission. -/
theorem fresh_tile_rule {S s B s'} (ok : S.OK) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U)
    (bl : Block S s B s') :
    (∀ w ∈ wins S.k s'.lane, w ∈ wins S.k s.lane ∨ ∃ t ∈ w, t ∉ s.lane) ∧
    ((wins S.k s'.lane).filter (fun w => ∃ t ∈ w, t ∉ s.lane)).length + S.k * s.n
      ≤ S.k * s'.n := by
  obtain rfl := (Block.eq ok (run_spec ok (inv_init S) h).1 hb hU).1 bl
  obtain ⟨I, L, -⟩ := block_spec ok (run_spec ok (inv_init S) h).1 hb hU
  refine ⟨fun w hw => (L.old w hw).imp id fun ⟨t, ht, u⟩ =>
    ⟨t, ht, fun m => u ⟨t, m, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_⟩
  obtain ⟨N, n1, n2⟩ := L.w
  have := (((wins_nodup ok.kpos I.l.tl).filter (fun w => ∃ t ∈ w, t ∉ s.lane)).subperm
    (l₂ := N) (fun w hw => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
      simp only [decide_eq_true_eq] at h2
      obtain ⟨t, ht, h2⟩ := h2
      refine (n2 w h1).resolve_left fun hm => h2 ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
      exact List.mem_of_mem_drop (List.mem_of_mem_take ht))).length_le
  simp only at n1 this ⊢
  omega

theorem winU_tiles {S : Sched} (ok : S.OK) : ∀ n p,
    tiles p ((List.range' p n).map (fun y => (⟨S.unit y, y⟩ : Tile))) (p + n)
  | 0, _ => rfl
  | n+1, p => by
      have := winU_tiles ok n (p + 1)
      simp only [List.range'_succ, List.map_cons, tiles, Tile.hi, (ok.unit p).2]
      exact ⟨trivial, by omega, by rwa [show p + (n + 1) = p + 1 + n by omega]⟩

/-- No stuck note: after any block, m listed covers take any pointer to F; if X ≤ k one more
takes it to U. Covers stay listed (monotone), so this holds at every later anchor. -/
theorem not_stuck {S s B s'} (ok : S.OK) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U)
    (bl : Block S s B s')
    (m i z) (h1 : F (s'.lane.take i) ≤ z)
    (h2 : s'.lane.length ≤ i + m * S.k) :
    ∃ ws : List Lane, ws.length = m ∧ (∀ w ∈ ws, w ∈ s'.covers) ∧
      F s'.lane ≤ ws.foldl ptr z ∧
      (S.X ≤ S.k → ∃ u ∈ s'.covers, B.U ≤ ptr (ws.foldl ptr z) u) := by
  obtain rfl := (Block.eq ok (run_spec ok (inv_init S) h).1 hb hU).1 bl
  obtain ⟨I, -, -, -, a, b⟩ := block_spec ok (run_spec ok (inv_init S) h).1 hb hU
  obtain ⟨ws, c1, c2, c3⟩ := reach I.l.tl m i z h1 h2
  refine ⟨ws, c1, fun w hw => a w (c2 w hw), c3, fun hx => ⟨_, b, ?_⟩⟩
  have lag : B.U ≤ F (block S s B).lane + S.X := I.lag
  have := ptr_tiles _ _ _ (ws.foldl ptr z) (winU_tiles ok (min S.k B.U) (B.U - S.k))
    (by simp only at c3; omega)
  unfold winU; omega

/-- Lane U alone: each block lists a unit cover taking any z ≥ U - k to U. -/
theorem lane_U {S s B s'} (ok : S.OK) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U)
    (bl : Block S s B s') :
    winU S B.U ∈ s'.covers ∧ ∀ z, B.U - S.k ≤ z → B.U ≤ ptr z (winU S B.U) := by
  obtain rfl := (Block.eq ok (run_spec ok (inv_init S) h).1 hb hU).1 bl
  refine ⟨(block_spec ok (run_spec ok (inv_init S) h).1 hb hU).2.2.2.2.2, fun z hz => ?_⟩
  have := ptr_tiles _ _ _ z (winU_tiles ok (min S.k B.U) (B.U - S.k)) hz
  unfold winU; omega

theorem mem_wins {k} (hk : 0 < k) {l : Lane} {T} (h : T ∈ l) : ∃ w ∈ wins k l, T ∈ w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨win k l (min i (l.length - k)), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  refine List.mem_iff_getElem?.2 ⟨i - min i (l.length - k), ?_⟩
  rw [win, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_some_iff]
  exact ⟨by omega, by congr 1; omega⟩

/-- After a block every tile of the lane is in a listed cover. -/
theorem lane_listed {S s B s'} (ok : S.OK) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U)
    (bl : Block S s B s') : ∀ T ∈ s'.lane, ∃ w ∈ s'.covers, T ∈ w := by
  obtain rfl := (Block.eq ok (run_spec ok (inv_init S) h).1 hb hU).1 bl
  intro T hT
  obtain ⟨w, a, b⟩ := mem_wins ok.kpos hT
  exact ⟨w, (block_spec ok (run_spec ok (inv_init S) h).1 hb hU).2.2.2.2.1 w a, b⟩

/-! All-native case. -/
def canonL (cl : Nat → Node) (l : Lane) : Bool := l.all (fun t => t.lo = (cl (t.hi - 1)).a)

structure Sched.Lam (S : Sched) : Prop where
  canon : S.canon = canonL S.cl
  b : ∀ y, (S.cl y).b = y + 1 ∧ (S.cl y).a ≤ y
  longest : ∀ x, ∀ v ∈ S.A x, (S.cl (v.b - 1)).a ≤ v.a
  lam : ∀ x y, x < y → (S.cl y).a ≤ (S.cl x).a ∨ x + 1 ≤ (S.cl y).a

theorem cl_elig {S : Sched} {l} (L : S.Lam) (hl : tiles 0 l (F l)) (c : canonL S.cl l = true) :
    elig S l (S.cl (F l)) := by
  have hm := tiles_mem _ _ _ hl
  have hb := L.b (F l)
  refine ⟨?_, ?_, .inr ⟨by omega, by rw [hb.1]; rfl, .inr (L.canon ▸ c)⟩⟩
  · rintro ⟨t, ht, -, b⟩
    have := hm t ht; omega
  · rcases tiles_inside _ _ _ hl _ (Nat.zero_le _) hb.2 with h | ⟨t, ht, x, y⟩
    · exact h
    · have q := List.all_eq_true.1 c t ht
      simp only [decide_eq_true_eq] at q
      have := hm t ht
      have := L.lam (t.hi - 1) (F l) (by omega)
      omega

theorem loop_canon {S B} (ok : S.OK) (L : S.Lam) (hb : B.OK S) (all : ∀ y < B.U, S.cl y ∈ B.avail) :
    ∀ f s, LInv S B.U s → canonL S.cl s.1 = true → canonL S.cl (loop S B f s).1 = true
  | 0, _, _, c => c
  | f+1, s, I, c => by
      simp only [loop]
      split
      · exact c
      · rename_i T h
        have ad := next_adm ok hb I.tl h
        refine loop_canon ok L hb all f _ (adm_step ok I ad).1 (List.all_eq_true.2 fun t ht => ?_)
        rcases (adm_facts ok ad).2.2.2.1 t ht with rfl | ht
        · simp only [decide_eq_true_eq]
          rcases next_cases h with ⟨h1, ⟨e1, -, e3⟩, h3⟩ | ⟨h1, h2, -⟩
          · have hv := (hb _ h1).1
            rcases e3 with (e3 | ⟨u, hu, e3⟩) | e3
            · have := ok.mem _ _ hv; omega
            · have q := List.all_eq_true.1 c u hu
              simp only [decide_eq_true_eq] at q
              have := L.longest _ _ hv
              rw [← e3, ← q] at this
              exact absurd ⟨u, hu, by omega, by omega⟩ e1
            · exact h3.trans (congrArg Node.a e3.2.1)
          · exact absurd (cl_elig L I.tl c) (h1 _ (all _ (by omega)))
        · exact List.all_eq_true.1 c t ht

/-- If the lane is canonical and every closing node up to U is available,
then after the block F = U and the lane is canonical again. -/
theorem native {S s B s'} (ok : S.OK) (L : S.Lam) (h : Run S .init s) (hb : B.OK S) (hU : s.U ≤ B.U)
    (bl : Block S s B s')
    (all : ∀ y < B.U, S.cl y ∈ B.avail) (c : canonL S.cl s.lane = true) :
    F s'.lane = B.U ∧ canonL S.cl s'.lane = true := by
  obtain rfl := (Block.eq ok (run_spec ok (inv_init S) h).1 hb hU).1 bl
  have I := (run_spec ok (inv_init S) h).1
  have I0 : LInv S B.U (s.lane, s.n) := ⟨I.l.tl,
    fun t ht => ⟨(I.l.node t ht).1, Nat.le_trans (I.l.node t ht).2 hU⟩, Nat.le_trans I.l.le hU, I.l.cnt⟩
  have c' : canonL S.cl (block S s B).lane = true := loop_canon ok L hb all _ _ I0 c
  obtain ⟨J, -, n, -⟩ := block_spec ok I hb hU
  refine ⟨?_, c'⟩
  have le : F (block S s B).lane ≤ B.U := J.l.le
  by_contra hne
  exact (next_none ok n).1 _ (all _ (by omega)) (cl_elig L J.l.tl c')

/-! Design constants: E_b = 4096, G_a = 512, fin + lag = 1024, D_s = 2048, X = 2, B = 3. -/
def Uof (t : Nat) : Nat := (t - 1536) / 4096
theorem Uof_spec (t y : Nat) : y < Uof t ↔ (y + 1) * 4096 + 512 + 128 + 896 ≤ t := by
  unfold Uof; omega
theorem Uof_step (t : Nat) : Uof t ≤ Uof (t + 1) ∧ Uof (t + 1) ≤ Uof t + 1 := by unfold Uof; omega
/-! Instance: a schedule given by ca y = start of cl(y); then blocks over an era table. -/
def clOf (ca : Nat → Nat) (y : Nat) : Node := ⟨ca y, y + 1, 0⟩
def ofCa (ca : Nat → Nat) (Q X k : Nat) : Sched where
  cl := clOf ca
  unit := fun y => ⟨y, y + 1, if ca y = y then 0 else 1⟩
  A := fun x => ⟨x, x + 1, if ca x = x then 0 else 1⟩ ::
    ((List.range' x Q).filter (fun y => ca y ≤ x)).map (clOf ca)
  canon := canonL (clOf ca)
  X := X
  k := k

theorem ofCa_ok {ca Q X k} (hk : 0 < k) (le : ∀ y, ca y ≤ y)
    (lam : ∀ x y, x < y → ca y ≤ ca x ∨ x + 1 ≤ ca y) :
    (ofCa ca Q X k).OK ∧ (ofCa ca Q X k).Lam ∧
    (∀ x, ∀ v ∈ (ofCa ca Q X k).A x, ∀ y, x ≤ y → y < v.b → v ∈ (ofCa ca Q X k).A y) ∧
    (∀ y, y < ca y + Q → clOf ca y ∈ (ofCa ca Q X k).A (clOf ca y).a) := by
  refine ⟨⟨fun x v hv => ?_, fun y => ⟨List.mem_cons_self, rfl⟩, hk⟩,
    ⟨rfl, fun y => ⟨rfl, le y⟩, fun x v hv => ?_, lam⟩, fun x v hv y h1 h2 => ?_, fun y hy => ?_⟩
  all_goals simp only [ofCa, clOf, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range'_1,
    decide_eq_true_eq] at *
  · rcases hv with rfl | ⟨y, h, rfl⟩ <;> simp only <;> omega
  · rcases hv with rfl | ⟨y, h, rfl⟩
    · exact le x
    · exact Nat.le_refl _
  · rcases hv with rfl | ⟨z, h, rfl⟩
    · have : y = x := by simp only at h2; omega
      subst this; exact .inl rfl
    · exact .inr ⟨z, by simp only at h2; omega, rfl⟩
  · exact .inr ⟨y, by have := le y; omega, rfl⟩

def len (W K : Nat) : Nat := (W + K).choose K
theorem len_succ (W K : Nat) : len (W+1) (K+1) = len W (K+1) + len (W+1) K := by
  unfold len
  rw [show W + 1 + (K + 1) = (W + 1 + K) + 1 by omega, Nat.choose_succ_succ',
    show W + (K + 1) = W + 1 + K by omega]; omega
/-- Start of the node closing after y in block B(a,w,k); top = start of the enclosing node that
ends with the block (the era node at the root). g is the same function for w - 1. -/
def cbK (g : Nat → Nat → Nat → Nat → Nat) (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, top, _ => top
  | k+1, a, top, y => if y < a + len w (k+1) then g (k+1) a a y else cbK g w k (a + len w (k+1)) top y
def cb : Nat → Nat → Nat → Nat → Nat → Nat
  | 0 => fun _ _ top _ => top
  | w+1 => cbK (cb w) w
theorem cb_succ (w k a top y) : cb (w+1) (k+1) a top y =
    if y < a + len w (k+1) then cb w (k+1) a a y else cb (w+1) k (a + len w (k+1)) top y := rfl

theorem cb_range : ∀ w k a top y, a ≤ y →
    cb w k a top y = top ∨ (a ≤ cb w k a top y ∧ cb w k a top y ≤ y)
  | 0, _, _, _, _, _ => .inl rfl
  | _+1, 0, _, _, _, _ => .inl rfl
  | w+1, k+1, a, top, y, h => by
      rw [cb_succ]; split_ifs with c
      · have := cb_range w (k+1) a a y h; omega
      · have := cb_range (w+1) k (a + len w (k+1)) top y (by omega); omega

theorem cb_lam : ∀ w k a top x y, top ≤ a → a ≤ x → x < y →
    cb w k a top y ≤ cb w k a top x ∨ x + 1 ≤ cb w k a top y
  | 0, _, _, _, _, _, _, _, _ => .inl (Nat.le_refl _)
  | _+1, 0, _, _, _, _, _, _, _ => .inl (Nat.le_refl _)
  | w+1, k+1, a, top, x, y, h0, h1, h2 => by
      rw [cb_succ, cb_succ]; split_ifs with c d d
      · exact cb_lam w (k+1) a a x y (Nat.le_refl _) h1 h2
      · omega
      · have := cb_range w (k+1) a a x h1
        have := cb_range (w+1) k (a + len w (k+1)) top y (by omega)
        omega
      · exact cb_lam (w+1) k _ top x y (by omega) (by omega) h2

theorem len_pos (w k) : 0 < len w k := Nat.choose_pos (Nat.le_add_left _ _)
/-- The node that closes with the block's last epoch is the enclosing one. -/
theorem cb_last : ∀ w k a top y, y + 1 = a + len w k → cb w k a top y = top
  | 0, _, _, _, _, _ => rfl
  | _+1, 0, _, _, _, _ => rfl
  | w+1, k+1, a, top, y, h => by
      have := len_succ w k
      have := len_pos (w+1) k
      rw [cb_succ, if_neg (by omega)]
      exact cb_last (w+1) k _ top y (by omega)

theorem cb_shift (d) : ∀ w k a top y, cb w k (a + d) (top + d) (y + d) = cb w k a top y + d
  | 0, _, _, _, _ => rfl
  | _+1, 0, _, _, _ => rfl
  | w+1, k+1, a, top, y => by
      rw [cb_succ, cb_succ, Nat.add_right_comm a d]
      simp only [Nat.add_lt_add_iff_right]
      split_ifs
      · exact cb_shift d w (k+1) a a y
      · exact cb_shift d (w+1) k _ top y

/-- Any era table: row y = (start, w, k) of the era holding epoch y. -/
def eraCa (row : Nat → Nat × Nat × Nat) (y : Nat) : Nat :=
  cb (row y).2.1 (row y).2.2 (row y).1 (row y).1 y

theorem era_instance (row : Nat → Nat × Nat × Nat) (Q X k : Nat) (hk : 0 < k)
    (h1 : ∀ y, (row y).1 ≤ y) (h2 : ∀ x y, x < y → row x = row y ∨ x < (row y).1) :
    (ofCa (eraCa row) Q X k).OK ∧ (ofCa (eraCa row) Q X k).Lam ∧
    (∀ y, (row y).1 ≤ eraCa row y) ∧
    ∀ x, ∀ v ∈ (ofCa (eraCa row) Q X k).A x, ∀ y, x ≤ y → y < v.b → v ∈ (ofCa (eraCa row) Q X k).A y := by
  have r : ∀ y, (row y).1 ≤ eraCa row y ∧ eraCa row y ≤ y := fun y => by
    have := cb_range (row y).2.1 (row y).2.2 _ (row y).1 y (h1 y)
    have := h1 y
    unfold eraCa; omega
  have := ofCa_ok (ca := eraCa row) (Q := Q) (X := X) hk (fun y => (r y).2) (fun x y h => by
    rcases h2 x y h with e | e
    · unfold eraCa; rw [← e]; exact cb_lam _ _ _ _ _ _ (Nat.le_refl _) (h1 x) h
    · have := (r y).1; omega)
  exact ⟨this.1, this.2.1, fun y => (r y).1, this.2.2.1⟩

/-! Examples: eras (2,2) then (1,2) then (2,2): lengths 6, 3, 6. X = 1, width 2. -/
def exRow (y : Nat) : Nat × Nat × Nat := if y < 6 then (0,2,2) else if y < 9 then (6,1,2) else (9,2,2)
def exS : Sched := ofCa (eraCa exRow) 6 1 2
def exRun (rdy : Nat → Nat → Bool) (n : Nat) : St := (List.range n).foldl (fun s u =>
  block exS s ⟨u + 1, ((List.range (u + 1)).filter (rdy u)).map exS.cl⟩) .init
def iv (l : Lane) := l.map (fun t => (t.lo, t.hi))
example : (List.range 10).map (eraCa exRow) = [0,1,0,3,3,0,6,7,6,9] := by decide
example : iv (exRun (fun _ _ => true) 11).lane = [(0,6),(6,9),(9,10),(10,11)] := by decide +kernel
-- no certificates at all: units and true fragments, F trails by X
example : iv (exRun (fun _ y => eraCa exRow y = y) 10).lane
    = [(0,1),(1,2),(2,3),(3,5),(5,6),(6,7),(7,9)] := by decide +kernel
-- all certificates arrive at once, late: the canonical lane is restored
example : iv (exRun (fun u y => eraCa exRow y = y || u = 10) 11).lane
    = [(0,6),(6,9),(9,10),(10,11)] := by decide +kernel
-- without the "not under" test a listed tile is re-admitted for ever
example : let l : Lane := [⟨exS.cl 0, 0⟩]; place l ⟨exS.cl 0, 0⟩ = l := by decide
-- B = X fails: at h = 3 E_b the frontier may still be 0 while e(h) - 2 = 1
example : Uof (3 * 4096 - 2048) = 0 + 2 := by decide

-- era (4,5): the era node closes at 126, and a canonical tiling has at most 5 inner tiles
def back (f : Nat) : Nat := if f = 0 then 0 else cb 4 5 0 0 (f - 1)
example : len 4 5 = 126 ∧ back 126 = 0 ∧ ∀ f < 126, back (back (back (back (back f)))) = 0 := by
  decide +kernel

#print axioms lane_U
#print axioms invariants
#print axioms written
#print axioms monotone
#print axioms terminates
#print axioms not_stuck
#print axioms fresh_tile_rule
#print axioms native
#print axioms ofCa_ok
#print axioms era_instance
end TileListing
