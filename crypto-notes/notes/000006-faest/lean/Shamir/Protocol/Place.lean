import Shamir.Protocol.Defs
import Rep3.Protocol.Paths
import Rep3.Protocol.ValueListing
/-! Where each step of a path comes from. -/
namespace Faest.Shamir.Paths
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan)
open List (finRange range)
variable {n : Nat} {path a b : List (Op n)} {r : Nat}

theorem opAt_ge (h : path.length ≤ r) : opAt path r = .take [] := by simp [opAt, h]
theorem getElem?_opAt (h : r < path.length) : path[r]? = some (opAt path r) := by simp [opAt, h]
theorem opAt_mem (h : r < path.length) : opAt path r ∈ path := List.mem_of_getElem? (getElem?_opAt h)
theorem lt_of_opAt {op} (h : opAt path r = op) (hn : op ≠ .take [] := by exact nofun) : r < path.length :=
  Nat.lt_of_not_le fun l => hn (h ▸ opAt_ge l)
theorem opAt_left (h : r < a.length) : opAt (a ++ b) r = opAt a r := by simp [opAt, List.getElem?_append_left h]
theorem opAt_right : opAt (a ++ b) (a.length + r) = opAt b r := by simp [opAt, List.getElem?_append_right]
theorem take_succ (h : r < path.length) : path.take (r + 1) = path.take r ++ [opAt path r] := by
  rw [List.take_add_one, getElem?_opAt h]; rfl
theorem opAt_of_take {path' : List (Op n)} {k} (h : path'.take k = path.take k) (l : r < k) : opAt path' r = opAt path r := by
  have := congrArg (·[r]?) h
  simp only [List.getElem?_take, l, ite_true] at this
  simp [opAt, this]

section
variable (S : Settings n) (inputs : Party → Nat)

theorem opsFrom_append (before a b) : S.opsFrom inputs before (a ++ b) = S.opsFrom inputs before a ++ S.opsFrom inputs (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [Settings.opsFrom]
  | cons i a ih => simp [Settings.opsFrom, ih]

theorem path_append (a b) : S.path inputs (a ++ b) = S.path inputs a ++ S.opsFrom inputs a b := by simp [Settings.path, opsFrom_append]
theorem path_snoc (a i) : S.path inputs (a ++ [i]) = S.path inputs a ++ S.ops inputs a i := by simp [path_append, Settings.opsFrom]

/-- The first step of the instruction that follows before. -/
def pos (before : List Instr) : Nat := (S.path inputs before).length

theorem pos_pos (a) : 0 < pos S inputs a := Nat.succ_pos _
theorem pos_snoc (a i) : pos S inputs (a ++ [i]) = pos S inputs a + (S.ops inputs a i).length := by simp [pos, path_snoc]
theorem pos_append (a b) : pos S inputs a ≤ pos S inputs (a ++ b) := by simp [pos, path_append]
theorem pos_le (a i b) : pos S inputs a + (S.ops inputs a i).length ≤ (S.path inputs (a ++ i :: b)).length := by
  rw [← pos_snoc, show a ++ i :: b = a ++ [i] ++ b by simp]; exact pos_append ..
theorem take_pos (a b) : (S.path inputs (a ++ b)).take (pos S inputs a) = S.path inputs a := by rw [path_append]; exact List.take_left
theorem opAt_pos (a i b) {k} (h : k < (S.ops inputs a i).length) :
    opAt (S.path inputs (a ++ i :: b)) (pos S inputs a + k) = opAt (S.ops inputs a i) k := by
  rw [path_append, pos, opAt_right, Settings.opsFrom, opAt_left h]
theorem ops_pos (a i) : 0 < (S.ops inputs a i).length := by
  cases i <;> simp only [Settings.ops, reveal, List.length_append, List.length_cons] <;> first | omega | (split <;> split <;> simp)

theorem locate (branch) {r} (h0 : 0 < r) (h : r < (S.path inputs branch).length) :
    ∃ a i b k, branch = a ++ i :: b ∧ r = pos S inputs a + k ∧ k < (S.ops inputs a i).length ∧
      opAt (S.path inputs branch) r = opAt (S.ops inputs a i) k := by
  induction branch using Three.Paths.snoc_induction with
  | nil => exact absurd h (by simp [Settings.path, Settings.opsFrom]; omega)
  | snoc l i ih =>
    by_cases c : r < (S.path inputs l).length
    · obtain ⟨a, j, b, k, e, x, y, -⟩ := ih c
      exact ⟨a, j, b ++ [i], k, by simp [e], x, y, by rw [e, x, List.append_assoc]; exact opAt_pos S inputs a j _ y⟩
    · have y : r - pos S inputs l < (S.ops inputs l i).length := by rw [path_snoc, List.length_append] at h; unfold pos; omega
      have x : r = pos S inputs l + (r - pos S inputs l) := by unfold pos; omega
      exact ⟨l, i, [], _, rfl, x, y, by rw [x]; simpa using opAt_pos S inputs l i [] y⟩

end

/-- The number of an instruction identifies it. -/
theorem split_unique {α : Type} {a a' b b' : List α} {i i'} (e : a ++ i :: b = a' ++ i' :: b') (l : a.length = a'.length) :
    a = a' ∧ i = i' ∧ b = b' := by
  obtain ⟨x, y⟩ := List.append_inj e l
  exact ⟨x, (List.cons.inj y).1, (List.cons.inj y).2⟩

/-- Of two instructions of a branch, one comes first. -/
theorem split_cases {α : Type} {a a' b b' : List α} {i i'} (e : a ++ i :: b = a' ++ i' :: b') :
    (a = a' ∧ i = i' ∧ b = b') ∨ (∃ c, a' = a ++ i :: c ∧ b = c ++ i' :: b') ∨ ∃ c, a = a' ++ i' :: c ∧ b' = c ++ i :: b := by
  rcases List.append_eq_append_iff.1 e with ⟨c, x, y⟩ | ⟨c, x, y⟩
  · cases c with
    | nil => exact .inl ⟨by simpa using x.symm, (List.cons.inj y).1, (List.cons.inj y).2⟩
    | cons j c => obtain ⟨rfl, rfl⟩ := List.cons.inj y; exact .inr (.inl ⟨c, x, rfl⟩)
  · cases c with
    | nil => exact .inl ⟨by simpa using x, (List.cons.inj y).1.symm, (List.cons.inj y).2.symm⟩
    | cons j c => obtain ⟨rfl, rfl⟩ := List.cons.inj y; exact .inr (.inr ⟨c, x, rfl⟩)

theorem pos_lt (S : Settings n) (inputs) (a i c) : pos S inputs a + (S.ops inputs a i).length ≤ pos S inputs (a ++ i :: c) := pos_le ..

/-- A step belongs to one instruction. -/
theorem pos_unique (S : Settings n) (inputs) {a a' b b' : List Instr} {i i' k k'} (e : a ++ i :: b = a' ++ i' :: b')
    (h : k < (S.ops inputs a i).length) (h' : k' < (S.ops inputs a' i').length) (x : pos S inputs a + k = pos S inputs a' + k') :
    a = a' ∧ i = i' ∧ b = b' ∧ k = k' := by
  rcases split_cases e with ⟨rfl, rfl, rfl⟩ | ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
  · exact ⟨rfl, rfl, rfl, by omega⟩
  · have := pos_lt S inputs a i c; omega
  · have := pos_lt S inputs a' i' c; omega

theorem opAt_flatMap (g : Nat → List (Op n)) (rest) {N m k} (h : m < N) (l : k < (g m).length) :
    opAt ((range N).flatMap g ++ rest) (((range m).flatMap g).length + k) = opAt (g m) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + d + 1 = m + (1 + d) by omega, List.range_add, List.flatMap_append, List.append_assoc, opAt_right, List.range_add]
  simp only [List.map_append, List.flatMap_append, List.append_assoc]
  simpa using opAt_left (a := g m) l

theorem locate_flatMap (g : Nat → List (Op n)) {N k} (h : k < ((range N).flatMap g).length) :
    ∃ m k', m < N ∧ k' < (g m).length ∧ k = ((range m).flatMap g).length + k' := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    by_cases c : k < ((range N).flatMap g).length
    · obtain ⟨m, k', x, y⟩ := ih c; exact ⟨m, k', by omega, y⟩
    · rw [List.range_succ, List.flatMap_append, List.length_append] at h
      exact ⟨N, k - ((range N).flatMap g).length, by omega, by simp at h c ⊢; omega, by omega⟩

/-- The double sharings that a certification draws. -/
def certDraw (c : Tag) (s : Nat) (extra : Items) : Items := extra ++ (Item.pad c :: (range s).map (Item.gamma c)).map (·, .big)

/-- A certification starts at step b. -/
structure CertAt (path : List (Op n)) (b : Nat) (c : Tag) (s : Nat) (mono : Weights) (u : Supply n) (fresh extra : Items) : Prop where
  draw : opAt path b = .draw (certDraw c s extra) u
  compare : opAt path (b + 1) = .compare
  gamma : opAt path (b + 2) = .gamma c s
  certify : opAt path (b + 3) = .certify c s mono (fresh ++ extra)

def two (b : Bool) : Nat := if b then 1 else 0
theorem two_le (b) : two b ≤ 1 := by cases b <;> simp [two]
theorem length_reveal (b) (op : Op n) : (reveal b op).length = two b + 1 := by cases b <;> rfl
theorem opAt_reveal (b) (op : Op n) : opAt (reveal b op) (two b) = op := by cases b <;> rfl

section
variable (S : Settings n) (inputs : Party → Nat)

/-- The number of places of the check after a. -/
def last (a : List Instr) : Nat := 2 * (S.plan a).folds.length + 3
def stocked (a : List Instr) (m : Nat) : Items := (S.refill a m).map fun id => (.stock id, .big)
def freshAt (a : List Instr) (m : Nat) : Items := if m = 0 then freshWires inputs a else []
def takenAt (a : List Instr) (m : Nat) : List (Item × Nat) := (needs a.length (S.plan a) m).map fun it => (it, S.taken a it)
def certLen (a : List Instr) (m : Nat) : Nat := if m = 0 ∨ S.refill a m ≠ [] then 4 else 0
def off (a : List Instr) (m : Nat) : Nat := ((range m).flatMap (S.stage a (freshWires inputs a))).length
/-- The first step of place m of the check after a. For m = last it is the final comparison. -/
def start (a : List Instr) (m : Nat) : Nat := pos S inputs a + off S inputs a m
def takeAt (a : List Instr) (m : Nat) : Nat := start S inputs a m + certLen S a m
/-- The toss (its second round, if it has two) or the reshare of place m. -/
def mainAt (a : List Instr) (m : Nat) : Nat := takeAt S inputs a m + 1 + if m % 2 = 0 then two (S.parts a m) else 0
def verifyAt (a : List Instr) : Nat := start S inputs a (last S a) + 1 + two (S.parts a (last S a))

/-- The instruction i after a has a certification at place m, which also covers extra. -/
def Certifies (a : List Instr) (i : Instr) (m : Nat) (extra : Items) : Prop :=
  (i = .check ∧ m < last S a ∧ (m = 0 ∨ S.refill a m ≠ []) ∧ extra = stocked S a m) ∨
    (i.isOpening = true ∧ freshWires inputs a ≠ [] ∧ m = 0 ∧ extra = [])

/-- The number of steps before the reveal of an opening. -/
def lead (a : List Instr) : Nat := if (freshWires inputs a).isEmpty then 0 else 4

theorem stage_eq (a m) : S.stage a (freshWires inputs a) m =
    (if m = 0 ∨ S.refill a m ≠ [] then S.certify a m (freshAt inputs a m) (stocked S a m) else []) ++ .take (takenAt S a m) ::
      if m % 2 = 0 then reveal (S.parts a m) (.toss a.length (S.plan a) (m / 2) (S.parts a m))
      else [.reshare a.length (S.plan a) (unchecked a) (m / 2)] := by
  simp only [Settings.stage, freshAt, stocked, takenAt]
  by_cases z : m = 0
  · simp [z]
  · by_cases y : S.refill a m = [] <;> simp [z, y]

theorem length_cert (a m) : (if m = 0 ∨ S.refill a m ≠ [] then S.certify a m (freshAt inputs a m) (stocked S a m) else []).length =
    certLen S a m := by unfold certLen; split <;> rfl

theorem length_stage (a m) : (S.stage a (freshWires inputs a) m).length = certLen S a m + 2 + if m % 2 = 0 then two (S.parts a m) else 0 := by
  rw [stage_eq, List.length_append, length_cert, List.length_cons]
  split
  · rw [length_reveal]; omega
  · rfl

theorem off_succ (a m) : off S inputs a (m + 1) = off S inputs a m + (S.stage a (freshWires inputs a) m).length := by
  simp [off, List.range_succ]
theorem start_zero (a) : start S inputs a 0 = pos S inputs a := rfl
theorem start_succ (a m) : start S inputs a (m + 1) = mainAt S inputs a m + 1 := by
  simp only [start, mainAt, takeAt, off_succ, length_stage]; omega
theorem start_le_take (a m) : start S inputs a m ≤ takeAt S inputs a m := Nat.le_add_right ..
theorem take_lt_main (a m) : takeAt S inputs a m < mainAt S inputs a m := by unfold mainAt; omega
theorem main_odd (a) {m} (h : m % 2 = 1) : mainAt S inputs a m = takeAt S inputs a m + 1 := by unfold mainAt; rw [ite_eq_right (by omega)]
theorem main_even (a) {m} (h : m % 2 = 0) : mainAt S inputs a m = takeAt S inputs a m + 1 + two (S.parts a m) := by unfold mainAt; rw [ite_eq_left h]
theorem take_zero (a) : takeAt S inputs a 0 = pos S inputs a + 4 := rfl
theorem start_mono (a) {m m'} (h : m ≤ m') : start S inputs a m ≤ start S inputs a m' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start_succ]; have := start_le_take S inputs a ‹_›; have := take_lt_main S inputs a ‹_›; omega
theorem main_lt_start (a) {m m'} (h : m < m') : mainAt S inputs a m < start S inputs a m' := by
  have := start_mono S inputs a (show m + 1 ≤ m' from h); rw [start_succ] at this; omega
theorem pos_le_start (a m) : pos S inputs a ≤ start S inputs a m := Nat.le_add_right ..

theorem check_eq (a) : S.ops inputs a .check = (range (last S a)).flatMap (S.stage a (freshWires inputs a)) ++
    .compare :: reveal (S.parts a (last S a)) (.verify a.length (S.plan a) (unchecked a) (S.parts a (last S a))) := rfl

theorem length_check (a) : pos S inputs a + (S.ops inputs a .check).length = verifyAt S inputs a + 1 := by
  rw [check_eq, List.length_append, List.length_cons, length_reveal]; simp only [verifyAt, start, off]; omega
theorem length_lead (a) : (if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []).length = lead inputs a := by
  unfold lead; split <;> rfl
theorem length_opening (a x) : (S.ops inputs a (.opening x)).length = lead inputs a + two (S.parts a 0) + 1 := by
  simp only [Settings.ops, List.length_append, length_lead, length_reveal]; omega
theorem length_give (a x) : (S.ops inputs a (.give x)).length = lead inputs a + 1 := by
  simp only [Settings.ops, List.length_append, length_lead]; rfl
theorem lead_lt (a) {i : Instr} (h : i.isOpening = true) : lead inputs a < (S.ops inputs a i).length := by
  cases i <;> simp [Instr.isOpening] at h
  · rw [length_opening]; omega
  · rw [length_give]; omega
theorem main_lt_verify (a) {m} (h : m < last S a) : mainAt S inputs a m + 1 < verifyAt S inputs a := by
  have := main_lt_start S inputs a h; unfold verifyAt; omega

theorem opAt_stage (a b) {m k} (h : m < last S a) (l : k < (S.stage a (freshWires inputs a) m).length) :
    opAt (S.path inputs (a ++ .check :: b)) (start S inputs a m + k) = opAt (S.stage a (freshWires inputs a) m) k := by
  have := length_check S inputs a
  have := main_lt_verify S inputs a h
  have := start_succ S inputs a m
  have := off_succ S inputs a m
  rw [start, Nat.add_assoc, opAt_pos S inputs a _ b (by simp only [start] at *; omega), check_eq]
  exact opAt_flatMap _ _ h l

variable {S inputs}

theorem Certifies.certLen {a i m extra} (h : Certifies S inputs a i m extra) : certLen S a m = 4 := by
  rcases h with ⟨-, -, x, -⟩ | ⟨-, -, rfl, -⟩
  · exact ite_eq_left x
  · rfl

theorem Certifies.length {a i m extra} (h : Certifies S inputs a i m extra) :
    start S inputs a m + 4 < pos S inputs a + (S.ops inputs a i).length := by
  have c := h.certLen
  rcases h with ⟨rfl, l, -⟩ | ⟨o, f, rfl, -⟩
  · have := main_lt_verify S inputs a l
    have := take_lt_main S inputs a m
    rw [length_check]; unfold takeAt at this; omega
  · have := lead_lt S inputs a o
    rw [lead, ite_eq_right (by simpa using f)] at this
    rw [start_zero]; omega

theorem Certifies.stock {a i m extra e} (h : Certifies S inputs a i m extra) (x : e ∈ extra) : ∃ id ∈ S.refill a m, e = (.stock id, .big) := by
  rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · obtain ⟨id, y, z⟩ := List.mem_map.1 x; exact ⟨id, y, z.symm⟩
  · cases x

theorem Certifies.at {a i m extra} (h : Certifies S inputs a i m extra) (b) : CertAt (S.path inputs (a ++ i :: b)) (start S inputs a m)
    (a.length, m) (S.vars a m) (S.weights a m (freshAt inputs a m ++ extra)) (S.supply a m) (freshAt inputs a m) extra := by
  have key (k) (l : k < 4) : opAt (S.path inputs (a ++ i :: b)) (start S inputs a m + k) = opAt (S.certify a m (freshAt inputs a m) extra) k := by
    have c := h.certLen
    have d := h.length
    rcases h with ⟨rfl, x, y, rfl⟩ | ⟨o, f, rfl, rfl⟩
    · rw [opAt_stage S inputs a b x (by rw [length_stage]; omega), stage_eq, ite_eq_left y]; exact opAt_left l
    · rw [start_zero] at d ⊢
      rw [opAt_pos S inputs a i b (by omega)]
      cases i <;> simp [Instr.isOpening] at o <;> simp only [Settings.ops, List.isEmpty_iff, f, ite_false] <;> exact opAt_left l
  exact ⟨key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega)⟩

variable (S inputs)

/-- The steps of the check after a. -/
structure CheckAt (path : List (Op n)) (a : List Instr) : Prop where
  cert : ∀ m, m < last S a → m = 0 ∨ S.refill a m ≠ [] → CertAt path (start S inputs a m) (a.length, m) (S.vars a m)
    (S.weights a m (freshAt inputs a m ++ stocked S a m)) (S.supply a m) (freshAt inputs a m) (stocked S a m)
  take : ∀ m, m < last S a → opAt path (takeAt S inputs a m) = .take (takenAt S a m)
  spreadToss : ∀ s, s ≤ (S.plan a).folds.length + 1 → S.parts a (2 * s) = true →
    opAt path (takeAt S inputs a (2 * s) + 1) = .spread (.toss a.length (S.plan a) s true)
  toss : ∀ s, s ≤ (S.plan a).folds.length + 1 → opAt path (mainAt S inputs a (2 * s)) = .toss a.length (S.plan a) s (S.parts a (2 * s))
  reshare : ∀ s, s ≤ (S.plan a).folds.length → opAt path (mainAt S inputs a (2 * s + 1)) = .reshare a.length (S.plan a) (unchecked a) s
  compare : opAt path (start S inputs a (last S a)) = .compare
  spreadVerify : S.parts a (last S a) = true →
    opAt path (start S inputs a (last S a) + 1) = .spread (.verify a.length (S.plan a) (unchecked a) true)
  verify : opAt path (verifyAt S inputs a) = .verify a.length (S.plan a) (unchecked a) (S.parts a (last S a))

theorem checkAt (a b) : CheckAt S inputs (S.path inputs (a ++ .check :: b)) a := by
  have inner {m} (h : m < last S a) (k) (l : k < 2 + if m % 2 = 0 then two (S.parts a m) else 0) :
      opAt (S.path inputs (a ++ .check :: b)) (takeAt S inputs a m + k) = opAt (.take (takenAt S a m) ::
        if m % 2 = 0 then reveal (S.parts a m) (.toss a.length (S.plan a) (m / 2) (S.parts a m))
        else [.reshare a.length (S.plan a) (unchecked a) (m / 2)]) k := by
    rw [takeAt, Nat.add_assoc, opAt_stage S inputs a b h (by rw [length_stage]; omega), stage_eq, ← length_cert S inputs, opAt_right]
  have outer (k) (l : k < 2 + two (S.parts a (last S a))) : opAt (S.path inputs (a ++ .check :: b)) (start S inputs a (last S a) + k) =
      opAt (.compare :: reveal (S.parts a (last S a)) (.verify a.length (S.plan a) (unchecked a) (S.parts a (last S a)))) k := by
    have := length_check S inputs a
    rw [start, Nat.add_assoc, opAt_pos S inputs a _ b (by simp only [verifyAt, start] at this; omega), check_eq]
    exact opAt_right
  refine ⟨fun m x y => Certifies.at (.inl ⟨rfl, x, y, rfl⟩) b, fun m x => inner x 0 (by omega), fun s x y => ?_, fun s x => ?_, fun s x => ?_,
    outer 0 (by omega), fun y => ?_, ?_⟩
  · rw [inner (by unfold last; omega) 1 (by omega), ite_eq_left (by omega), y, show 2 * s / 2 = s by omega]; rfl
  · rw [main_even S inputs a (by omega), Nat.add_assoc, inner (by unfold last; omega) _ (by rw [ite_eq_left (by omega)]; omega), ite_eq_left (by omega),
      show 2 * s / 2 = s by omega, Nat.add_comm 1]
    exact opAt_reveal ..
  · rw [main_odd S inputs a (by omega), inner (by unfold last; omega) 1 (by omega), ite_eq_right (by omega), show (2 * s + 1) / 2 = s by omega]; rfl
  · rw [outer 1 (by omega), y]; rfl
  · rw [verifyAt, Nat.add_assoc, outer _ (by omega), Nat.add_comm 1]; exact opAt_reveal ..

/-- The steps of a check, case by case. -/
theorem check_cases (a) {r} (h1 : pos S inputs a ≤ r) (h2 : r ≤ verifyAt S inputs a) :
    (∃ m k, m < last S a ∧ (m = 0 ∨ S.refill a m ≠ []) ∧ k < 4 ∧ r = start S inputs a m + k) ∨ (∃ m, m < last S a ∧ r = takeAt S inputs a m) ∨
    (∃ s, s ≤ (S.plan a).folds.length + 1 ∧ S.parts a (2 * s) = true ∧ r = takeAt S inputs a (2 * s) + 1) ∨
    (∃ s, s ≤ (S.plan a).folds.length + 1 ∧ r = mainAt S inputs a (2 * s)) ∨
    (∃ s, s ≤ (S.plan a).folds.length ∧ r = mainAt S inputs a (2 * s + 1)) ∨ r = start S inputs a (last S a) ∨
    (S.parts a (last S a) = true ∧ r = start S inputs a (last S a) + 1) ∨ r = verifyAt S inputs a := by
  by_cases c : r < start S inputs a (last S a)
  · obtain ⟨m, k, x, y, z⟩ := locate_flatMap (S.stage a (freshWires inputs a)) (N := last S a) (k := r - pos S inputs a)
      (by simp only [start, off] at c; omega)
    have e : r = start S inputs a m + k := by simp only [start, off]; omega
    rw [length_stage] at y
    by_cases d : k < certLen S a m
    · have : m = 0 ∨ S.refill a m ≠ [] := Classical.byContradiction fun w => by rw [certLen, ite_eq_right w] at d; omega
      exact .inl ⟨m, k, x, this, by rw [certLen, ite_eq_left this] at d; exact d, e⟩
    by_cases d' : k = certLen S a m
    · exact .inr (.inl ⟨m, x, by rw [e, d']; rfl⟩)
    unfold last at x
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
      have := main_even S inputs a p
      rw [ite_eq_left p] at y
      unfold takeAt at this ⊢
      cases w : S.parts a (2 * s) <;> simp only [w, two, ite_true, Bool.false_eq_true, ite_false] at this y
      · exact .inr (.inr (.inr (.inl ⟨s, by omega, by omega⟩)))
      · by_cases v : k = certLen S a (2 * s) + 1
        · exact .inr (.inr (.inl ⟨s, by omega, w, by omega⟩))
        · exact .inr (.inr (.inr (.inl ⟨s, by omega, by omega⟩)))
    · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
      have := main_odd S inputs a p
      rw [ite_eq_right (by omega)] at y
      unfold takeAt at this
      exact .inr (.inr (.inr (.inr (.inl ⟨s, by omega, by omega⟩))))
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    unfold verifyAt at h2 ⊢
    cases w : S.parts a (last S a) <;> simp only [w, two, ite_true, Bool.false_eq_true, ite_false, true_and, false_and, false_or] at h2 ⊢ <;> omega

theorem coinAt (a j b) : opAt (S.path inputs (a ++ .coin j :: b)) (pos S inputs a) = .draw [(.wire (.coin j), .F2)] (S.supply a 0) :=
  opAt_pos S inputs a _ b (k := 0) (ops_pos ..)
theorem maskAt (a m F b) : opAt (S.path inputs (a ++ .mask m F :: b)) (pos S inputs a) = .draw [(.wire (.mask m), F)] (S.supply a 0) :=
  opAt_pos S inputs a _ b (k := 0) (ops_pos ..)
theorem layerAt (a ps b) : opAt (S.path inputs (a ++ .layer ps :: b)) (pos S inputs a) = .layer ps (S.king a) (S.via a) (S.supply a 0) :=
  opAt_pos S inputs a _ b (k := 0) (ops_pos ..)
theorem settleAt (a ps b) : opAt (S.path inputs (a ++ .layer ps :: b)) (pos S inputs a + 1) = .settle ps (S.king a) (S.via a) :=
  opAt_pos S inputs a _ b (k := 1) (Nat.lt_succ_self 1)
theorem openingAt (a x b) : opAt (S.path inputs (a ++ .opening x :: b)) (pos S inputs a + lead inputs a + two (S.parts a 0)) =
    .opening x (openedBefore a) (S.parts a 0) := by
  rw [Nat.add_assoc, opAt_pos S inputs a _ b (by rw [length_opening]; omega)]
  simp only [Settings.ops]; rw [← length_lead S, opAt_right]; exact opAt_reveal ..
theorem spreadOpeningAt (a x b) (h : S.parts a 0 = true) : opAt (S.path inputs (a ++ .opening x :: b)) (pos S inputs a + lead inputs a) =
    .spread (.opening x (openedBefore a) true) := by
  rw [opAt_pos S inputs a _ b (by rw [length_opening]; omega)]
  simp only [Settings.ops]; rw [← length_lead S, ← Nat.add_zero (List.length _), opAt_right, h]; rfl
theorem giveAt (a x b) : opAt (S.path inputs (a ++ .give x :: b)) (pos S inputs a + lead inputs a) =
    .give (Instr.give x).gives (givenBefore a) := by
  rw [opAt_pos S inputs a _ b (by rw [length_give]; omega)]
  simp only [Settings.ops, lead]; split <;> rfl

/-- Where the step r of the path of branch comes from. -/
def Place (branch : List Instr) (r : Nat) : Op n → Prop
  | .input bits u => r = 0 ∧ bits = inputBits inputs ∧ u = S.first
  | .draw l u => ∃ a i b m, branch = a ++ i :: b ∧ r = start S inputs a m ∧ u = S.supply a m ∧
      ((∃ j, i = .coin j ∧ m = 0 ∧ l = [(.wire (.coin j), .F2)]) ∨ (∃ x F, i = .mask x F ∧ m = 0 ∧ l = [(.wire (.mask x), F)]) ∨
        ∃ extra, Certifies S inputs a i m extra ∧ l = certDraw (a.length, m) (S.vars a m) extra)
  | .layer ps king via u => ∃ a b, branch = a ++ .layer ps :: b ∧ r = pos S inputs a ∧ king = S.king a ∧ via = S.via a ∧ u = S.supply a 0
  | .settle ps king via => ∃ a b, branch = a ++ .layer ps :: b ∧ r = pos S inputs a + 1 ∧ king = S.king a ∧ via = S.via a
  | .compare => ∃ a i b, branch = a ++ i :: b ∧
      ((∃ m extra, Certifies S inputs a i m extra ∧ r = start S inputs a m + 1) ∨ (i = .check ∧ r = start S inputs a (last S a)))
  | .gamma c s => ∃ a i b m extra, branch = a ++ i :: b ∧ Certifies S inputs a i m extra ∧ r = start S inputs a m + 2 ∧
      c = (a.length, m) ∧ s = S.vars a m
  | .certify c s mono fresh => ∃ a i b m extra, branch = a ++ i :: b ∧ Certifies S inputs a i m extra ∧ r = start S inputs a m + 3 ∧
      c = (a.length, m) ∧ s = S.vars a m ∧ mono = S.weights a m fresh ∧ fresh = freshAt inputs a m ++ extra
  | .take l => ∃ a b m, branch = a ++ .check :: b ∧ m < last S a ∧ r = takeAt S inputs a m ∧ l = takenAt S a m
  | .spread op => ∃ a i b, branch = a ++ i :: b ∧
      ((∃ s, i = .check ∧ s ≤ (S.plan a).folds.length + 1 ∧ S.parts a (2 * s) = true ∧ r = takeAt S inputs a (2 * s) + 1 ∧
          op = .toss a.length (S.plan a) s true) ∨
        (i = .check ∧ S.parts a (last S a) = true ∧ r = start S inputs a (last S a) + 1 ∧ op = .verify a.length (S.plan a) (unchecked a) true) ∨
        ∃ x, i = .opening x ∧ S.parts a 0 = true ∧ r = pos S inputs a + lead inputs a ∧ op = .opening x (openedBefore a) true)
  | .toss q p s parts => ∃ a b, branch = a ++ .check :: b ∧ r = mainAt S inputs a (2 * s) ∧ q = a.length ∧ p = S.plan a ∧
      s ≤ p.folds.length + 1 ∧ parts = S.parts a (2 * s)
  | .reshare q p ps s => ∃ a b, branch = a ++ .check :: b ∧ r = mainAt S inputs a (2 * s + 1) ∧ q = a.length ∧ p = S.plan a ∧
      ps = unchecked a ∧ s ≤ p.folds.length
  | .verify q p ps parts => ∃ a b, branch = a ++ .check :: b ∧ r = verifyAt S inputs a ∧ q = a.length ∧ p = S.plan a ∧
      ps = unchecked a ∧ parts = S.parts a (last S a)
  | .opening x before parts => ∃ a b, branch = a ++ .opening x :: b ∧ r = pos S inputs a + lead inputs a + two parts ∧
      before = openedBefore a ∧ parts = S.parts a 0
  | .give x before => ∃ a y b, branch = a ++ .give y :: b ∧ r = pos S inputs a + lead inputs a ∧ x = (Instr.give y).gives ∧ before = givenBefore a

theorem place_cert {a i b m extra} (h : Certifies S inputs a i m extra) {k} (l : k < 4) :
    Place S inputs (a ++ i :: b) (start S inputs a m + k) (opAt (S.path inputs (a ++ i :: b)) (start S inputs a m + k)) := by
  have c := h.at b
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero, c.draw]; exact ⟨a, i, b, m, rfl, rfl, rfl, .inr (.inr ⟨extra, h, rfl⟩)⟩
  · rw [c.compare]; exact ⟨a, i, b, rfl, .inl ⟨m, extra, h, rfl⟩⟩
  · rw [c.gamma]; exact ⟨a, i, b, m, extra, rfl, h, rfl, rfl, rfl⟩
  · rw [c.certify]; exact ⟨a, i, b, m, extra, rfl, h, rfl, rfl, rfl, rfl, rfl⟩

theorem lead_cases (a) : (freshWires inputs a = [] ∧ lead inputs a = 0) ∨ (freshWires inputs a ≠ [] ∧ lead inputs a = 4) := by
  unfold lead; split <;> simp_all

theorem place (branch) {r} (h : r < (S.path inputs branch).length) : Place S inputs branch r (opAt (S.path inputs branch) r) := by
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a, i, b, k, rfl, rfl, l, -⟩ := locate S inputs branch h0 h
  have opening (o : i.isOpening = true) : lead inputs a ≤ k ∨
      Place S inputs (a ++ i :: b) (pos S inputs a + k) (opAt (S.path inputs (a ++ i :: b)) (pos S inputs a + k)) := by
    rcases lead_cases inputs a with ⟨-, x⟩ | ⟨f, x⟩
    · exact .inl (by omega)
    · exact (Nat.lt_or_ge k 4).elim (fun y => .inr (place_cert S inputs (m := 0) (.inr ⟨o, f, rfl, rfl⟩) y)) fun y => .inl (by omega)
  cases i with
  | coin j => obtain rfl : k = 0 := by simpa [Settings.ops] using l
              rw [Nat.add_zero, coinAt]; exact ⟨a, _, b, 0, rfl, rfl, rfl, .inl ⟨j, rfl, rfl, rfl⟩⟩
  | mask m F => obtain rfl : k = 0 := by simpa [Settings.ops] using l
                rw [Nat.add_zero, maskAt]; exact ⟨a, _, b, 0, rfl, rfl, rfl, .inr (.inl ⟨m, F, rfl, rfl, rfl⟩)⟩
  | layer ps =>
    rcases (by simp [Settings.ops] at l; omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Nat.add_zero, layerAt]; exact ⟨a, b, rfl, rfl, rfl, rfl, rfl⟩
    · rw [settleAt]; exact ⟨a, b, rfl, rfl, rfl, rfl⟩
  | check =>
    have := length_check S inputs a
    have c := checkAt S inputs a b
    rcases check_cases S inputs a (r := pos S inputs a + k) (by omega) (by omega) with
      ⟨m, j, x, y, z, e⟩ | ⟨m, x, e⟩ | ⟨s, x, y, e⟩ | ⟨s, x, e⟩ | ⟨s, x, e⟩ | e | ⟨y, e⟩ | e <;> rw [e]
    · exact place_cert S inputs (.inl ⟨rfl, x, y, rfl⟩) z
    · rw [c.take m x]; exact ⟨a, b, m, rfl, x, rfl, rfl⟩
    · rw [c.spreadToss s x y]; exact ⟨a, _, b, rfl, .inl ⟨s, rfl, x, y, rfl, rfl⟩⟩
    · rw [c.toss s x]; exact ⟨a, b, rfl, rfl, rfl, rfl, x, rfl⟩
    · rw [c.reshare s x]; exact ⟨a, b, rfl, rfl, rfl, rfl, rfl, x⟩
    · rw [c.compare]; exact ⟨a, _, b, rfl, .inr ⟨rfl, rfl⟩⟩
    · rw [c.spreadVerify y]; exact ⟨a, _, b, rfl, .inr (.inl ⟨rfl, y, rfl, rfl⟩)⟩
    · rw [c.verify]; exact ⟨a, b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | opening x =>
    rcases opening rfl with y | y
    · rw [length_opening] at l
      by_cases z : k = lead inputs a + two (S.parts a 0)
      · rw [z, ← Nat.add_assoc, openingAt]; exact ⟨a, b, rfl, rfl, rfl, rfl⟩
      · have w : S.parts a 0 = true := by cases w : S.parts a 0 <;> simp [w, two] at l z ⊢; omega
        obtain rfl : k = lead inputs a := by have := two_le (S.parts a 0); omega
        rw [spreadOpeningAt S inputs a x b w]; exact ⟨a, _, b, rfl, .inr (.inr ⟨x, rfl, w, rfl, rfl⟩)⟩
    · exact y
  | give x =>
    rcases opening rfl with y | y
    · obtain rfl : k = lead inputs a := by rw [length_give] at l; omega
      rw [giveAt]; exact ⟨a, x, b, rfl, rfl, rfl, rfl⟩
    · exact y

end

/-! ## Branches -/

theorem take_instr (S : Settings n) (inputs) (a i b b') {r} (h : r ≤ pos S inputs a + (S.ops inputs a i).length) :
    (S.path inputs (a ++ i :: b')).take r = (S.path inputs (a ++ i :: b)).take r := by
  have (c : List Instr) : (S.path inputs (a ++ i :: c)).take r = (S.path inputs (a ++ [i])).take r := by
    rw [← take_pos S inputs (a ++ [i]) c, List.take_take, Nat.min_eq_left (by rw [pos_snoc]; exact h)]; simp
  rw [this b, this b']

end Paths

namespace Full
open Paths
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Rep3.Program} {D : Nat}

abbrev branch (F : Full G) (C : Choice n) : List Rep3.Instr := Rep3.Three.follow C.listing F.out.opened

theorem Good.path_eq (h : F.Good C P D) : F.path = C.settings.path P.inputs (F.branch C) := h.path
theorem Good.isBranch (_ : F.Good C P D) : C.listing.Branch (F.branch C) := Rep3.Three.Paths.follow_branch ..
theorem Good.wellFormed (h : F.Good C P D) : Rep3.WellFormed P.inputs P.coins (F.branch C) := h.valid.listing.wellFormed _ h.isBranch
theorem Good.op_zero (h : F.Good C P D) : F.op 0 = .input (inputBits P.inputs) C.settings.first := by rw [op, h.path_eq]; rfl
theorem Good.place (h : F.Good C P D) {r op} (e : F.op r = op) (hn : op ≠ .take [] := by exact nofun) :
    Place C.settings P.inputs (F.branch C) r op := by
  have l := lt_of_opAt e hn
  rw [← e, Full.op]; rw [h.path_eq] at l ⊢; exact Paths.place _ _ _ l
theorem Good.fits (h : F.Good C P D) : G.Fits D F.path := h.path_eq ▸ h.valid.fits _ h.isBranch
theorem Good.plan (h : F.Good C P D) {a b} (e : F.branch C = a ++ .check :: b) : (C.settings.plan a).Valid (Rep3.unchecked a) :=
  h.valid.plans a b (e ▸ h.isBranch)
theorem Good.checkAt (h : F.Good C P D) {a b} (e : F.branch C = a ++ .check :: b) : CheckAt C.settings P.inputs F.path a := by
  rw [h.path_eq, e]; exact Paths.checkAt ..
theorem Good.certAt (h : F.Good C P D) {a i b m extra} (e : F.branch C = a ++ i :: b) (c : Certifies C.settings P.inputs a i m extra) :
    CertAt F.path (start C.settings P.inputs a m) (a.length, m) (C.settings.vars a m) (C.settings.weights a m (freshAt P.inputs a m ++ extra))
      (C.settings.supply a m) (freshAt P.inputs a m) extra := by
  rw [h.path_eq, e]; exact c.at b
theorem Good.op_pos (h : F.Good C P D) {a i b k} (e : F.branch C = a ++ i :: b) (l : k < (C.settings.ops P.inputs a i).length) :
    F.op (pos C.settings P.inputs a + k) = opAt (C.settings.ops P.inputs a i) k := by
  rw [op, h.path_eq, e]; exact opAt_pos _ _ _ _ _ l

/-- The two rounds of a reveal are neighbours. -/
theorem Good.after_spread (h : F.Good C P D) {r op} (e : F.op r = .spread op) : F.op (r + 1) = op ∧ op.parts = true := by
  obtain ⟨a, i, b, y, ⟨s, rfl, x, w, rfl, rfl⟩ | ⟨rfl, w, rfl, rfl⟩ | ⟨x, rfl, w, rfl, rfl⟩⟩ := h.place e <;> refine ⟨?_, rfl⟩
  · have := (h.checkAt y).toss s x
    rwa [main_even _ _ _ (by omega), w] at this
  · have := (h.checkAt y).verify
    rwa [verifyAt, w] at this
  · have := openingAt C.settings P.inputs a x b
    rwa [w, ← y, ← h.path_eq] at this
theorem Good.before_parts (h : F.Good C P D) {r} (e : (F.op r).parts = true) : ∃ s, r = s + 1 ∧ F.op s = .spread (F.op r) := by
  generalize x : F.op r = op at e
  cases op <;> simp only [Op.parts, Bool.false_eq_true] at e <;> subst e
  · obtain ⟨a, b, y, rfl, rfl, rfl, l, w⟩ := h.place x
    exact ⟨_, by rw [main_even _ _ _ (by omega), ← w]; rfl, (h.checkAt y).spreadToss _ l w.symm⟩
  · obtain ⟨a, b, y, rfl, rfl, rfl, rfl, w⟩ := h.place x
    exact ⟨_, by rw [verifyAt, ← w]; rfl, (h.checkAt y).spreadVerify w.symm⟩
  · obtain ⟨a, b, y, rfl, rfl, w⟩ := h.place x
    exact ⟨_, rfl, by rw [op, h.path_eq, y]; exact spreadOpeningAt _ _ _ _ _ w.symm⟩

end Full
end Faest.Shamir
