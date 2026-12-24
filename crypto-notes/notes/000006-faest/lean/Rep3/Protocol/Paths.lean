import Rep3.Protocol.Defs
/-! Where a step lies in its branch and in its check. `Shape` has the facts that mention only steps. -/
namespace Faest.Rep3.Three
open List (range)
namespace Paths

theorem follow_branch (L : Listing) (o : Bits) : L.Branch (follow L o) := by
  induction L generalizing o with
  | done => exact .done
  | step i next ih => exact .step (fit i.opens.length o) (by simp [fit]) (ih _ _)

theorem snoc_induction {α : Type} {Q : List α → Prop} (nil : Q []) (snoc : ∀ l a, Q l → Q (l ++ [a])) (l) : Q l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-! ## `opAt` -/
section
variable {path a b : List Op} {r : Nat}

theorem opAt_ge (h : path.length ≤ r) : opAt path r = .load [] := by simp [opAt, h]
theorem getElem?_opAt (h : r < path.length) : path[r]? = some (opAt path r) := by simp [opAt, h]
theorem opAt_mem (h : r < path.length) : opAt path r ∈ path := List.mem_of_getElem? (getElem?_opAt h)
theorem lt_of_opAt {op} (h : opAt path r = op) (hn : op ≠ .load [] := by exact nofun) : r < path.length :=
  Nat.lt_of_not_le fun l => hn (h ▸ opAt_ge l)
theorem opAt_left (h : r < a.length) : opAt (a ++ b) r = opAt a r := by simp [opAt, List.getElem?_append_left h]
theorem opAt_right : opAt (a ++ b) (a.length + r) = opAt b r := by simp [opAt, List.getElem?_append_right]
theorem take_succ (h : r < path.length) : path.take (r + 1) = path.take r ++ [opAt path r] := by
  rw [List.take_add_one, getElem?_opAt h]; rfl
theorem of_mem_take {op} (h : op ∈ path.take r) : ∃ s, s < r ∧ opAt path s = op := by
  obtain ⟨s, hs, e⟩ := List.mem_take_iff_getElem.1 h
  exact ⟨s, by omega, by simp [opAt, show s < path.length by omega, e]⟩
end

/-! ## The steps of a check -/

/-- Step `k` of a check. -/
def checkOp (p : Plan) (ps : List Product) (k : Nat) : Op :=
  if k = 0 then .load ps
  else if k < 2 * p.folds.length + 2 then (if k % 2 = 1 then .toss p (k / 2) else .reshare p (k / 2 - 1))
  else if k = 2 * p.folds.length + 2 then .parts p
  else if k = 2 * p.folds.length + 3 then .reshare p p.folds.length
  else if k = 2 * p.folds.length + 4 then .toss p (p.folds.length + 1) else .verify p

def tossAt (p : Plan) (s : Nat) : Nat := if s ≤ p.folds.length then 2 * s + 1 else 2 * s + 2
def reshareAt (p : Plan) (s : Nat) : Nat := if s < p.folds.length then 2 * s + 2 else 2 * s + 3

theorem ops_eq (p : Plan) (ps) : p.ops ps = (range (2 * p.folds.length + 6)).map (checkOp p ps) := by
  have key (n) (hn : n ≤ p.folds.length) : [Op.load ps, .toss p 0] ++ ((range n).flatMap fun s => [Op.reshare p s, .toss p (s + 1)]) =
      (range (2 * n + 2)).map (checkOp p ps) := by
    induction n with
    | zero => simp [List.range_succ, checkOp]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ih (by omega), show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by omega,
        List.range_succ (n := 2 * n + 2 + 1), List.range_succ (n := 2 * n + 2)]
      have h1 : checkOp p ps (2 * n + 2) = .reshare p n := by unfold checkOp; grind
      have h2 : checkOp p ps (2 * n + 2 + 1) = .toss p (n + 1) := by unfold checkOp; grind
      simp [h1, h2]
  unfold Plan.ops
  dsimp only
  rw [key _ (Nat.le_refl _), show 2 * p.folds.length + 6 = 2 * p.folds.length + 2 + 4 from rfl, List.range_add (m := 4), List.map_append]
  congr 1
  simp [List.range_succ, checkOp, Nat.add_assoc]

theorem length_ops (p : Plan) (ps) : (p.ops ps).length = 2 * p.folds.length + 6 := by simp [ops_eq]
theorem opAt_ops (p : Plan) (ps) {k} (h : k < 2 * p.folds.length + 6) : opAt (p.ops ps) k = checkOp p ps k := by simp [ops_eq, opAt, h]

/-- A check of `ps` takes the steps `b` to `b + 2 f + 5`. -/
structure CheckAt (path : List Op) (b : Nat) (p : Plan) (ps : List Product) : Prop where
  lt : b + 2 * p.folds.length + 5 < path.length
  op : ∀ k, k ≤ 2 * p.folds.length + 5 → opAt path (b + k) = checkOp p ps k

namespace CheckAt
variable {path : List Op} {b : Nat} {p : Plan} {ps : List Product} (h : CheckAt path b p ps)
include h

theorem load : opAt path b = .load ps := h.op 0 (by omega)
theorem toss {s} (hs : s ≤ p.folds.length + 1) : opAt path (b + tossAt p s) = .toss p s := by
  rw [h.op _ (by unfold tossAt; grind)]; unfold checkOp tossAt; grind
theorem reshare {s} (hs : s ≤ p.folds.length) : opAt path (b + reshareAt p s) = .reshare p s := by
  rw [h.op _ (by unfold reshareAt; grind)]; unfold checkOp reshareAt; grind
theorem parts : opAt path (b + 2 * p.folds.length + 2) = .parts p := by rw [Nat.add_assoc, h.op _ (by omega)]; unfold checkOp; grind
theorem verify : opAt path (b + 2 * p.folds.length + 5) = .verify p := by rw [Nat.add_assoc, h.op _ (by omega)]; unfold checkOp; grind
theorem firstToss : opAt path (b + 1) = .toss p 0 := h.toss (s := 0) (by omega)
theorem lastToss : opAt path (b + 2 * p.folds.length + 4) = .toss p (p.folds.length + 1) := by
  rw [Nat.add_assoc, h.op _ (by omega)]; unfold checkOp; grind

/-- Every step of the check. -/
theorem cases {r} (h1 : b ≤ r) (h2 : r ≤ b + 2 * p.folds.length + 5) :
    (r = b ∧ opAt path r = .load ps) ∨ (∃ s, s ≤ p.folds.length + 1 ∧ r = b + tossAt p s ∧ opAt path r = .toss p s) ∨
    (∃ s, s ≤ p.folds.length ∧ r = b + reshareAt p s ∧ opAt path r = .reshare p s) ∨
    (r = b + 2 * p.folds.length + 2 ∧ opAt path r = .parts p) ∨ (r = b + 2 * p.folds.length + 5 ∧ opAt path r = .verify p) := by
  have : r = b ∨ ((r - b - 1) / 2 ≤ p.folds.length + 1 ∧ r = b + tossAt p ((r - b - 1) / 2)) ∨
      ((r - b - 2) / 2 ≤ p.folds.length ∧ r = b + reshareAt p ((r - b - 2) / 2)) ∨ r = b + 2 * p.folds.length + 2 ∨
      r = b + 2 * p.folds.length + 5 := by unfold tossAt reshareAt; split <;> split <;> omega
  rcases this with e | ⟨l, e⟩ | ⟨l, e⟩ | e | e
  · exact .inl ⟨e, e ▸ h.load⟩
  · exact .inr (.inl ⟨_, l, e, (congrArg _ e).trans (h.toss l)⟩)
  · exact .inr (.inr (.inl ⟨_, l, e, (congrArg _ e).trans (h.reshare l)⟩))
  · exact .inr (.inr (.inr (.inl ⟨e, e ▸ h.parts⟩)))
  · exact .inr (.inr (.inr (.inr ⟨e, e ▸ h.verify⟩)))

end CheckAt

/-! ## Steps and instructions -/
variable (S : Settings) (inputs : Party → Nat)

theorem opsFrom_append (before a b) : S.opsFrom before (a ++ b) = S.opsFrom before a ++ S.opsFrom (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [Settings.opsFrom]
  | cons i a ih => simp [Settings.opsFrom, ih]

theorem path_append (a b) : S.path inputs (a ++ b) = S.path inputs a ++ S.opsFrom a b := by simp [Settings.path, opsFrom_append]
theorem path_snoc (a i) : S.path inputs (a ++ [i]) = S.path inputs a ++ S.ops a i := by simp [path_append, Settings.opsFrom]

/-- The number of steps up to the end of the instructions `before`. -/
def pos (before : List Instr) : Nat := (S.path inputs before).length

theorem pos_pos (a) : 0 < pos S inputs a := Nat.succ_pos _
theorem pos_snoc (a i) : pos S inputs (a ++ [i]) = pos S inputs a + (S.ops a i).length := by simp [pos, path_snoc]
theorem pos_le (a i b) : pos S inputs a + (S.ops a i).length ≤ (S.path inputs (a ++ i :: b)).length := by
  simp [pos, path_append, Settings.opsFrom]
theorem take_pos (a b) : (S.path inputs (a ++ b)).take (pos S inputs a) = S.path inputs a := by rw [path_append]; exact List.take_left

theorem opAt_pos (a i b) {k} (h : k < (S.ops a i).length) : opAt (S.path inputs (a ++ i :: b)) (pos S inputs a + k) = opAt (S.ops a i) k := by
  rw [path_append, pos, opAt_right]; exact opAt_left h

theorem locate (branch) {r} (h0 : 0 < r) (h : r < (S.path inputs branch).length) :
    ∃ a i b k, branch = a ++ i :: b ∧ r = pos S inputs a + k ∧ k < (S.ops a i).length := by
  induction branch using snoc_induction with
  | nil => have : r < 1 := h; omega
  | snoc l i ih =>
    by_cases c : r < pos S inputs l
    · obtain ⟨a, j, b, k, e, x⟩ := ih c
      exact ⟨a, j, b ++ [i], k, by simp [e], x⟩
    · have := Nat.lt_of_lt_of_eq h (pos_snoc S inputs l i)
      exact ⟨l, i, [], r - pos S inputs l, rfl, by omega, by omega⟩

theorem checkAt (a b) : CheckAt (S.path inputs (a ++ .check :: b)) (pos S inputs a) (S.plan a) (unchecked a) := by
  have l : (S.ops a .check).length = _ := length_ops ..
  exact ⟨by have := pos_le S inputs a .check b; omega, fun k hk => by rw [opAt_pos _ _ _ _ _ (by omega)]; exact opAt_ops _ _ (by omega)⟩

theorem syncOps_cases (a) : syncOps a = [] ∨ syncOps a = [.sync] := by unfold syncOps; split <;> simp

/-- The instruction that step `r` belongs to. -/
def Place (branch : List Instr) (r : Nat) : Op → Prop
  | .input sizes => r = 0 ∧ sizes = inputs
  | .random w G => ∃ a i b, branch = a ++ i :: b ∧ r = pos S inputs a ∧
    ((∃ j, i = .coin j ∧ w = .coin j ∧ G = .F2) ∨ ∃ n, i = .mask n G ∧ w = .mask n)
  | .layer ps sh => ∃ a b, branch = a ++ .layer ps :: b ∧ r = pos S inputs a ∧ sh = S.manner a
  | .load ps => ∃ a b, branch = a ++ .check :: b ∧ r = pos S inputs a ∧ ps = unchecked a
  | .toss p s => ∃ a b, branch = a ++ .check :: b ∧ p = S.plan a ∧ s ≤ p.folds.length + 1 ∧ r = pos S inputs a + tossAt p s
  | .reshare p s => ∃ a b, branch = a ++ .check :: b ∧ p = S.plan a ∧ s ≤ p.folds.length ∧ r = pos S inputs a + reshareAt p s
  | .parts p => ∃ a b, branch = a ++ .check :: b ∧ p = S.plan a ∧ r = pos S inputs a + 2 * p.folds.length + 2
  | .verify p => ∃ a b, branch = a ++ .check :: b ∧ p = S.plan a ∧ r = pos S inputs a + 2 * p.folds.length + 5
  | .sync => ∃ a i b, branch = a ++ i :: b ∧ r = pos S inputs a ∧ i.isOpening = true
  | .opening all x => ∃ a i b, branch = a ++ i :: b ∧ r = pos S inputs a + (syncOps a).length ∧
    ((∃ y, i = .opening y ∧ all = true ∧ x = fun _ => some y) ∨ (i = .give x ∧ all = false))

theorem place (branch) {r} (h : r < (S.path inputs branch).length) : Place S inputs branch r (opAt (S.path inputs branch) r) := by
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · exact ⟨rfl, rfl⟩
  obtain ⟨a, i, b, k, rfl, rfl, hk⟩ := locate S inputs branch h0 h
  have sy (op) (hk : k < (syncOps a ++ [op]).length) :
      (k = 0 ∧ opAt (syncOps a ++ [op]) k = .sync) ∨ (k = (syncOps a).length ∧ opAt (syncOps a ++ [op]) k = op) := by
    rcases syncOps_cases a with e | e <;> rw [e] at hk ⊢
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      exact .inr ⟨rfl, rfl⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by have : k < 2 := hk; omega
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
  cases i with
  | check =>
    have l : (S.ops a .check).length = _ := length_ops ..
    rcases (checkAt S inputs a b).cases (r := pos S inputs a + k) (by omega) (by omega) with
      ⟨x, e⟩ | ⟨s, y, x, e⟩ | ⟨s, y, x, e⟩ | ⟨x, e⟩ | ⟨x, e⟩ <;> rw [e]
    · exact ⟨a, b, rfl, x, rfl⟩
    · exact ⟨a, b, rfl, rfl, y, x⟩
    · exact ⟨a, b, rfl, rfl, y, x⟩
    · exact ⟨a, b, rfl, rfl, x⟩
    · exact ⟨a, b, rfl, rfl, x⟩
  | coin j => rw [opAt_pos _ _ _ _ _ hk]; cases Nat.lt_one_iff.1 hk; exact ⟨a, _, b, rfl, rfl, .inl ⟨j, rfl, rfl, rfl⟩⟩
  | mask n G => rw [opAt_pos _ _ _ _ _ hk]; cases Nat.lt_one_iff.1 hk; exact ⟨a, _, b, rfl, rfl, .inr ⟨n, rfl, rfl⟩⟩
  | layer ps => rw [opAt_pos _ _ _ _ _ hk]; cases Nat.lt_one_iff.1 hk; exact ⟨a, b, rfl, rfl, rfl⟩
  | opening x =>
    rw [opAt_pos _ _ _ _ _ hk, Settings.ops]
    rcases sy _ hk with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · exact ⟨a, _, b, rfl, rfl, rfl⟩
    · exact ⟨a, _, b, rfl, rfl, .inl ⟨x, rfl, rfl, rfl⟩⟩
  | give x =>
    rw [opAt_pos _ _ _ _ _ hk, Settings.ops]
    rcases sy _ hk with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · exact ⟨a, _, b, rfl, rfl, rfl⟩
    · exact ⟨a, _, b, rfl, rfl, .inr ⟨rfl, rfl⟩⟩

/-! ## Products -/

def productsOf : Op → List Product | .layer ps _ => ps | _ => []
/-- The products of these steps. -/
def made (l : List Op) : List Product := l.flatMap productsOf
def pendingStep (ps : List Product) : Op → List Product | .verify _ => [] | op => ps ++ productsOf op
/-- Those after the last step V5. -/
def pending (l : List Op) : List Product := l.foldl pendingStep []

theorem made_succ (path : List Op) (r) : made (path.take (r + 1)) = made (path.take r) ++ productsOf (opAt path r) := by
  by_cases h : r < path.length
  · simp [take_succ h, made]
  · rw [opAt_ge (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; simp [productsOf]

theorem pending_succ (path : List Op) (r) : pending (path.take (r + 1)) = pendingStep (pending (path.take r)) (opAt path r) := by
  by_cases h : r < path.length
  · simp [take_succ h, pending]
  · rw [opAt_ge (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; simp [productsOf, pendingStep]

theorem mem_pending {path : List Op} {r q} : q ∈ pending (path.take r) ↔
    ∃ s, s < r ∧ q ∈ productsOf (opAt path s) ∧ ∀ t p, s < t → t < r → opAt path t ≠ .verify p := by
  induction r with
  | zero => simp [pending]
  | succ r ih =>
    rw [pending_succ]
    by_cases v : ∃ p, opAt path r = .verify p
    · obtain ⟨p, e⟩ := v
      rw [e]
      refine ⟨nofun, fun ⟨s, l, m, n⟩ => ?_⟩
      by_cases c : s = r
      · rw [c, e] at m; exact m
      · exact absurd e (n r p (by omega) (by omega))
    · rw [pendingStep.eq_2 _ _ fun p e => v ⟨p, e⟩, List.mem_append, ih]
      constructor
      · rintro (⟨s, l, m, n⟩ | m)
        · exact ⟨s, by omega, m, fun t p x y e => if c : t = r then v ⟨p, c ▸ e⟩ else n t p x (by omega) e⟩
        · exact ⟨r, by omega, m, by omega⟩
      · rintro ⟨s, l, m, n⟩
        exact if c : s = r then .inr (c ▸ m) else .inl ⟨s, by omega, m, fun t p x y => n t p x (by omega)⟩

theorem made_path (a) : made (S.path inputs a) = products a := by
  induction a using snoc_induction with
  | nil => rfl
  | snoc l i ih =>
    unfold made products at *
    rw [path_snoc, List.flatMap_append, List.flatMap_append, ih]
    congr 1
    rcases syncOps_cases l with e | e <;> cases i <;> simp [Settings.ops, e, productsOf, Instr.products, Plan.ops, List.flatMap_assoc]

theorem pending_path (a) : pending (S.path inputs a) = unchecked a := by
  induction a using snoc_induction with
  | nil => rfl
  | snoc l i ih =>
    unfold pending unchecked at *
    rw [path_snoc, List.foldl_append, List.foldl_append, ih]
    rcases syncOps_cases l with e | e <;> cases i <;> simp [Settings.ops, e, productsOf, Instr.products, Plan.ops, pendingStep]

theorem synced (a) : ∃ op ∈ S.path inputs a ++ syncOps a, op = .sync ∨ ∃ p, op = .verify p := by
  induction a using snoc_induction with
  | nil => exact ⟨.sync, by simp [syncOps], .inl rfl⟩
  | snoc l i ih =>
    obtain ⟨op, m, h⟩ := ih
    rw [path_snoc]
    cases i
    case check => exact ⟨.verify (S.plan l), by simp [Settings.ops, Plan.ops], .inr ⟨_, rfl⟩⟩
    case opening | give => exact ⟨op, by simp only [Settings.ops, List.mem_append] at m ⊢; grind, h⟩
    all_goals
      rw [show syncOps (l ++ [_]) = syncOps l by simp [syncOps, Instr.isOpening]]
      exact ⟨op, by simp only [List.mem_append] at m ⊢; grind, h⟩

/-! ## The shape of a valid path -/

/-- A valid check of the pending products starts at `b`. -/
structure Checks (path : List Op) (b : Nat) (p : Plan) : Prop extends CheckAt path b p (pending (path.take b)) where
  valid : p.Valid (pending (path.take b))
  pos : 0 < b

structure Shape (path : List Op) (inputs : Party → Nat) : Prop where
  first : opAt path 0 = .input inputs
  input : ∀ {r sizes}, opAt path r = .input sizes → r = 0
  load : ∀ {r ps}, r < path.length → opAt path r = .load ps → ∃ p, Checks path r p
  toss : ∀ {r p s}, opAt path r = .toss p s → ∃ b, Checks path b p ∧ s ≤ p.folds.length + 1 ∧ r = b + tossAt p s
  reshare : ∀ {r p s}, opAt path r = .reshare p s → ∃ b, Checks path b p ∧ s ≤ p.folds.length ∧ r = b + reshareAt p s
  parts : ∀ {r p}, opAt path r = .parts p → ∃ b, Checks path b p ∧ r = b + 2 * p.folds.length + 2
  verify : ∀ {r p}, opAt path r = .verify p → ∃ b, Checks path b p ∧ r = b + 2 * p.folds.length + 5
  opening : ∀ {r all x}, opAt path r = .opening all x →
    pending (path.take r) = [] ∧ ∃ s, s < r ∧ (opAt path s = .sync ∨ ∃ p, opAt path s = .verify p)
  last : ∃ all x, opAt path (path.length - 1) = .opening all x
  names : ((made path).map (·.name)).Nodup

theorem shape {C : Choice} {P B} (hv : C.Valid P B) {branch} (hb : C.listing.Branch branch) :
    Shape (C.settings.path P.inputs branch) P.inputs := by
  have wf := hv.listing.wellFormed _ hb
  have pl {r op} (e : opAt (C.settings.path P.inputs branch) r = op) (n : op ≠ .load []) : Place C.settings P.inputs branch r op :=
    e ▸ place _ _ _ (lt_of_opAt e n)
  have ck {a b} (e : branch = a ++ .check :: b) : Checks (C.settings.path P.inputs branch) (pos C.settings P.inputs a) (C.settings.plan a) := by
    subst e
    refine ⟨?_, ?_, pos_pos ..⟩ <;> rw [take_pos, pending_path]
    · exact checkAt ..
    · exact hv.plans a b hb
  refine ⟨rfl, fun e => (pl e nofun).1, fun l e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun {r all x} e => ?_, ?_,
    made_path .. ▸ wf.names⟩
  · have := place _ _ _ l
    rw [e] at this
    obtain ⟨a, b, x, rfl, -⟩ := this; exact ⟨_, ck x⟩
  iterate 4 · obtain ⟨a, b, x, rfl, y⟩ := pl e nofun; exact ⟨_, ck x, y⟩
  · obtain ⟨a, i, b, rfl, hr, hi⟩ := pl e nofun
    have al := wf.allowed a i b rfl
    have ⟨u, t⟩ : unchecked a = [] ∧ (C.settings.path P.inputs (a ++ i :: b)).take r = C.settings.path P.inputs a ++ syncOps a := by
      rw [hr, path_append, pos, List.take_length_add_append]
      rcases hi with ⟨y, rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨al.1, by simp [Settings.opsFrom, Settings.ops]⟩
    constructor
    · rw [t, pending, List.foldl_append, ← pending, pending_path, u]
      rcases syncOps_cases a with e | e <;> rw [e] <;> rfl
    · obtain ⟨op, m, h⟩ := synced C.settings P.inputs a
      obtain ⟨s, l, rfl⟩ := of_mem_take (t ▸ m)
      exact ⟨s, l, h⟩
  · obtain ⟨i, e, o⟩ := wf.ends
    obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 e
    have k (l : List Op) (op) : opAt (l ++ [op]) ((l ++ [op]).length - 1) = op := by simp [opAt]
    rw [path_snoc]
    cases i <;> first | (rw [Settings.ops, ← List.append_assoc, k]; exact ⟨_, _, rfl⟩) | cases o

theorem Shape.namesUpTo {path inputs} (h : Shape path inputs) (r) : ((made (path.take r)).map (·.name)).Nodup := by
  have := h.names
  rw [← List.take_append_drop r path, made, List.flatMap_append, List.map_append] at this
  exact (List.nodup_append.1 this).1

theorem Shape.layerNames {path inputs} (h : Shape path inputs) {r ps sh} (e : opAt path r = .layer ps sh) : (ps.map (·.name)).Nodup := by
  have := h.namesUpTo (r + 1)
  rw [made_succ, e, List.map_append] at this
  exact (List.nodup_append.1 this).2.1

end Paths
open Paths

theorem Choice.Valid.shape {C : Choice} {P B} (h : C.Valid P B) (o) : Shape (C.path P.inputs o) P.inputs := Paths.shape h (follow_branch ..)

theorem Full.Good.shape {F : Full} {C P B} (h : F.Good C P B) : Shape F.path P.inputs := h.path ▸ h.valid.shape _

theorem Full.Good.wellFormed {F : Full} {C P B} (h : F.Good C P B) : WellFormed P.inputs P.coins (follow C.listing F.out.1) :=
  h.valid.listing.wellFormed _ (follow_branch ..)

theorem Full.Good.place {F : Full} {C P B} (h : F.Good C P B) {r op} (e : F.op r = op) (l : r < F.path.length) :
    Place C.settings P.inputs (follow C.listing F.out.1) r op := by
  rw [← e, Full.op]; rw [h.path] at l ⊢; exact Paths.place _ _ _ l

theorem Inst.good (I : Inst) (σ input sent out) : (I.full σ input sent out).Good I.C I.P I.B :=
  ⟨I.valid, rfl, fun _ _ _ => (List.length_map _).trans List.length_range, fun _ _ => (List.length_map _).trans List.length_range⟩

theorem Inst.path_reads (I : Inst) (out j) : bitsRead (I.path out) j ≤ I.B := I.valid.reads _ j (follow_branch ..)

end Faest.Rep3.Three
