import Shamir.Spec.Packed
import Shamir.Protocol.Settings
/-! The packed settings fit every path. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan)
open List (finRange range)
namespace Pack
open Set (Reading Idle Stocked reading_of digit digit_lt)
variable {n : Nat} {plan : List Product → Plan} {G : Committee n} {king : Fin n} {via parts : Bool} {inputs : Party → Nat} {T : Nat}
  {before : List Instr} {i : Instr}

local notation "S" => packedSettings plan G king via parts inputs T
local notation "used" => roomFrom plan []

theorem roomFrom_append (before a b) : roomFrom plan before (a ++ b) = roomFrom plan before a + roomFrom plan (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [roomFrom]
  | cons i a ih => simp [roomFrom, ih, Nat.add_assoc]

theorem used_snoc (a i) : used (a ++ [i]) = used a + room plan a i := by simp [roomFrom_append, roomFrom]
theorem used_le (a i b) : used a + room plan a i ≤ used (a ++ i :: b) := by simp [roomFrom_append, roomFrom]

theorem packed_at : ∀ {a before i b}, Packed plan inputs before (a ++ i :: b) → Packed plan inputs (before ++ a) [i]
  | [], _, _, _, h => by rw [List.append_nil]; exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  | _ :: a, _, _, _, h => by simpa using packed_at h.2.2.2

theorem stride_cases (a) : stride a = 1 ∨ stride a = 2 ∨ stride a = 4 ∨ stride a = 128 := by unfold stride; split <;> simp

/-! ## The steps of an instruction -/

def ids (plan : List Product → Plan) (before : List Instr) : List Nat := (range (checkNeeds plan before).length).map (roomFrom plan [] before + ·)
def extra (plan : List Product → Plan) (before : List Instr) : Items := (ids plan before).map fun id => (.stock id, .big)

/-- A place of a check without its certification. -/
def place (X : Settings n) (before : List Instr) (m : Nat) : List (Op n) :=
  .take ((needs before.length (X.plan before) m).map fun it => (it, X.taken before it)) ::
    if m % 2 = 0 then reveal (X.parts before m) (.toss before.length (X.plan before) (m / 2) (X.parts before m))
    else [.reshare before.length (X.plan before) (unchecked before) (m / 2)]

def tail (X : Settings n) (before : List Instr) : List (Op n) :=
  let last := 2 * (X.plan before).folds.length + 3
  (range last).flatMap (place X before) ++
    .compare :: reveal (X.parts before last) (.verify before.length (X.plan before) (unchecked before) (X.parts before last))

theorem ops_check_of (X : Settings n) (h : ∀ m, X.refill before (m + 1) = []) : X.ops inputs before .check =
    X.certify before 0 (freshWires inputs before) ((X.refill before 0).map fun id => (.stock id, .big)) ++ tail X before := by
  simp only [Settings.ops, tail, List.range_succ_eq_map (n := _ + 2), List.flatMap_cons, List.flatMap_map, Settings.stage, place, h]
  simp

theorem ops_check : (S).ops inputs before .check = (S).certify before 0 (freshWires inputs before) (extra plan before) ++ tail S before :=
  ops_check_of _ fun _ => rfl

theorem idle_tail (X : Settings n) : ∀ op ∈ tail X before, Idle op ∧ ¬ Reading op := by
  have r (b : Bool) (op : Op n) (h : Idle op ∧ ¬ Reading op) : ∀ o ∈ reveal b op, Idle o ∧ ¬ Reading o := by
    cases b <;> simp only [reveal] <;> simp [h] <;> simp [Idle, Reading, Op.draws, Op.products, Op.batches]
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun m _ => List.forall_mem_cons.2 ⟨?_, ?_⟩, List.forall_mem_cons.2 ⟨?_, r _ _ ?_⟩⟩
  rotate_left
  · split
    · exact r _ _ (by simp [Idle, Reading, Op.draws, Op.products, Op.batches])
    · simp [Idle, Reading, Op.draws, Op.products, Op.batches]
  all_goals simp [Idle, Reading, Op.draws, Op.products, Op.batches]

theorem needs_nodup : (checkNeeds plan before).Nodup :=
  nodup_flatMap_of List.nodup_range (Full.nodup_needs _ _) fun _ _ _ => Full.needs_unique

theorem taken_tail : (tail S before).flatMap Op.taken = ids plan before := by
  have e : (checkNeeds plan before).map ((S).taken before) = ids plan before := by
    refine List.ext_getElem (by simp [ids]) fun k h _ => ?_
    simp only [List.getElem_map, ids, List.getElem_range, packedSettings, needs_nodup.idxOf_getElem]
  have r (b : Bool) (op : Op n) (h : op.taken = []) : (reveal b op).flatMap Op.taken = [] := by cases b <;> simp [reveal, h] <;> rfl
  have p (m) : (place S before m).flatMap Op.taken = (needs before.length (plan (unchecked before)) m).map ((S).taken before) := by
    rw [place, List.flatMap_cons]
    split
    · rw [r _ _ rfl]; simp [Op.taken, Function.comp_def]; rfl
    · simp [Op.taken, Function.comp_def]; rfl
  rw [← e, tail, List.flatMap_append, List.flatMap_cons, r _ _ rfl, List.flatMap_assoc, checkNeeds, List.map_flatMap]
  simp only [p]
  simp [Op.taken]; rfl

theorem stocked_ops : ((S).ops inputs before i).flatMap Op.stocked = if i matches .check then ids plan before else [] := by
  have c {fresh} {l : List Nat} : ((S).certify before 0 fresh (l.map fun id => (.stock id, .big))).flatMap Op.stocked = l := by
    simp [Settings.certify, Op.stocked, Op.draws, List.filterMap_map, Function.comp_def]
  have c' {fresh} := c (fresh := fresh) (l := [])
  rw [List.map_nil] at c'
  cases i with
  | check =>
    have t : (tail S before).flatMap Op.stocked = [] := List.flatMap_eq_nil_iff.2 fun op h => by simp [Op.stocked, (idle_tail _ op h).1.1]
    rw [ops_check, List.flatMap_append, t, extra, c]; simp
  | layer ps => simp [Settings.ops, Op.stocked, Op.draws, results, List.filterMap_map, Function.comp_def]
  | opening x =>
    have r (b : Bool) (op : Op n) (h : op.draws = []) : (reveal b op).flatMap Op.stocked = [] := by
      cases b <;> simp [reveal, Op.stocked, h] <;> simp [Op.draws]
    simp only [Settings.ops, List.flatMap_append, r _ (.opening ..) rfl]; split <;> simp [c']
  | give x => simp only [Settings.ops, List.flatMap_append]; split <;> simp [c', Op.stocked, Op.draws]
  | _ => simp [Settings.ops, Op.stocked, Op.draws]

theorem taken_ops : ((S).ops inputs before i).flatMap Op.taken = if i matches .check then ids plan before else [] := by
  cases i with
  | check => rw [ops_check, List.flatMap_append, taken_tail]; simp [Settings.certify, Op.taken]
  | opening x => simp only [Settings.ops, List.flatMap_append]; split <;> cases parts <;> simp [Settings.certify, reveal, Op.taken, packedSettings]
  | give x => simp only [Settings.ops, List.flatMap_append]; split <;> simp [Settings.certify, Op.taken]
  | _ => simp [Settings.ops, Op.taken]

theorem cert_ops {c s mono fresh} (h : Op.certify c s mono fresh ∈ (S).ops inputs before i) :
    s = 32 ∧ mono = ⟨.plain (bitCount fresh), (· + 1)⟩ ∧ (fresh = freshWires inputs before ++ [] ∨ i = .check ∧ fresh = freshWires inputs before ++ extra plan before) ∧
      128 * 33 ≤ room plan before i := by
  cases i with
  | check =>
    rw [ops_check] at h
    rcases List.mem_append.1 h with h | h
    · simp only [Settings.certify, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false, Op.certify.injEq] at h
      exact ⟨h.2.1, h.2.2.2 ▸ h.2.2.1, .inr ⟨rfl, h.2.2.2⟩, by simp only [room]; omega⟩
    · exact absurd rfl ((idle_tail _ _ h).1.2.2.2.2 _ _ _ _)
  | opening x | give x =>
    simp only [Settings.ops] at h
    split at h <;> cases parts <;> simp [Settings.certify, reveal, packedSettings] at h <;>
      exact ⟨h.2.1, h.2.2.2 ▸ h.2.2.1, .inl (by simp [h.2.2.2]), Nat.le_refl _⟩
  | _ => simp [Settings.ops] at h

theorem stocked_of_ops : Stocked ((S).ops inputs before i) := fun a op b e id m => by
  have mem : id ∈ ((S).ops inputs before i).flatMap Op.taken := List.mem_flatMap.2 ⟨op, by simp [e], m⟩
  rw [taken_ops] at mem
  split at mem
  next =>
    rw [ops_check, Settings.certify] at e
    cases a with
    | nil => cases (List.cons.inj e).1; cases m
    | cons o a =>
      cases (List.cons.inj e).1
      rw [List.flatMap_cons]
      refine List.mem_append_left _ ?_
      simpa [Op.stocked, Op.draws, extra, List.filterMap_map, Function.comp_def] using mem
  next => cases mem

theorem stocked_from (rest : List Instr) : ∀ before, Stocked ((S).opsFrom inputs before rest) := by
  induction rest with
  | nil => exact fun _ a _ _ e => by cases a <;> cases e
  | cons i rest ih => exact fun before => stocked_of_ops.append (ih _)

theorem from_ids (f : Op n → List Nat) (hf : ∀ before i, ((S).ops inputs before i).flatMap f = if i matches .check then ids plan before else [])
    (rest : List Instr) : ∀ before, (((S).opsFrom inputs before rest).flatMap f).Nodup ∧
      ∀ x ∈ ((S).opsFrom inputs before rest).flatMap f, used before ≤ x := by
  induction rest with
  | nil => exact fun _ => ⟨.nil, nofun⟩
  | cons i rest ih =>
    intro before
    obtain ⟨a, b⟩ := ih (before ++ [i])
    rw [used_snoc] at b
    have nd : (ids plan before).Nodup := List.Pairwise.map _ (fun a b x y => x (by omega)) List.nodup_range
    rw [Settings.opsFrom, List.flatMap_append, hf]
    split
    · have m : ∀ x ∈ ids plan before, used before ≤ x ∧ x < used before + room plan before .check := fun x h => by
        simp only [ids, List.mem_map, List.mem_range, room] at h ⊢; omega
      refine ⟨List.nodup_append.2 ⟨nd, a, fun x h y k => by have := m x h; have := b y k; omega⟩, fun x h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact (m x h).1
      · have := b x h; omega
    · exact ⟨a, fun x h => by have := b x h; omega⟩

/-- The number of steps does not depend on the supplies. -/
theorem length_supply (X : Settings n) (u) (rest : List Instr) : ∀ before,
    ({ X with supply := u }.opsFrom inputs before rest).length = (X.opsFrom inputs before rest).length := by
  induction rest with
  | nil => exact fun _ => rfl
  | cons i rest ih =>
    intro before
    simp only [Settings.opsFrom, List.length_append, ih]
    congr 1
    cases i <;> simp only [Settings.ops, List.length_append, List.length_flatMap, Settings.stage, Settings.certify, apply_ite List.length,
      List.length_cons, List.length_nil]

theorem back_eq (a t) : ((((S).supply a 0).origin t 0).headD ⟨0, 0, 0, 0⟩).back + 1 = Paths.pos S inputs a := by
  rw [Paths.pos, Settings.path, List.length_cons]
  exact congrArg (· + 1) (length_supply _ _ a []).symm

/-- What a step that reads looks like. -/
structure First (X : Settings n) (plan : List Product → Plan) (a : List Instr) (i : Instr) (op : Op n) : Prop where
  supply : op.supply = X.supply a 0
  batches : op.batches = (X.supply a 0).batches
  input : ∀ b u, op ≠ .input b u
  king : ∀ ps k v u, op = .layer ps k v u → k = X.king a
  plain : ∀ p ∈ op.products, p.masked = false
  draws : ∀ t e, op.draws[t]? = some e → e.2.size ≤ stride a ∧ stride a * t + e.2.size ≤ room plan a i ∧
    (roomFrom plan [] a + stride a * t) % 128 + e.2.size ≤ 128

/-- At most one step of an instruction reads. It is the first one. -/
theorem ops_shape (h : Packed plan inputs before [i]) : ∃ op rest, (S).ops inputs before i = op :: rest ∧ (∀ o ∈ rest, ¬ Reading o) ∧
    (Reading op → First S plan before i op) := by
  obtain ⟨hp, ha, -⟩ := h
  have big {l : Items} {u : Supply n} {c} (hs : 128 ∣ used before ∧ stride before = 128) (hl : l.length ≤ c) :
      ∀ t e, (Op.draw l u).draws[t]? = some e → e.2.size ≤ stride before ∧ stride before * t + e.2.size ≤ 128 * c ∧
        (used before + stride before * t) % 128 + e.2.size ≤ 128 := fun t e x => by
    have := e.2.size_le
    have : t < l.length := (List.getElem?_eq_some_iff.1 x).1
    rw [hs.2]; omega
  cases i with
  | check =>
    rw [ops_check]
    refine ⟨_, _, rfl, fun o h => ?_, fun _ => ⟨rfl, rfl, nofun, nofun, nofun, big (by simpa using ha) (by simp [extra, ids, packedSettings])⟩⟩
    rcases List.mem_append.1 (show o ∈ [_, _, _] ++ tail S before from h) with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact id
    · exact (idle_tail _ o h).2
  | layer ps =>
    refine ⟨_, _, rfl, by simp [Reading], fun _ => ⟨rfl, rfl, nofun, fun _ _ _ _ e => by cases e; rfl, fun p m => (hp p m).1, fun t e x => ?_⟩⟩
    obtain ⟨l, x⟩ := List.getElem?_eq_some_iff.1 x
    have m : e ∈ results ps := x ▸ List.getElem_mem _
    obtain ⟨p, q, rfl⟩ := List.mem_map.1 m
    have : p.field.size ≤ stride before := (hp p (List.mem_filter.1 q).1).2
    have := List.length_filter_le (!·.masked) ps
    have : 128 ∣ used before := by simpa using ha
    simp only [Op.draws, results, ordinary, List.length_map] at l
    simp only [room]
    have sc := stride_cases before
    generalize stride before = z at *
    rcases sc with rfl | rfl | rfl | rfl <;> omega
  | coin j =>
    refine ⟨_, _, rfl, nofun, fun _ => ⟨rfl, rfl, nofun, nofun, nofun, fun t e x => ?_⟩⟩
    cases t with
    | zero => cases x; have := stride_cases before; simp only [Subfield.size, room]; omega
    | succ t => cases x
  | mask m F => exact ⟨_, _, rfl, nofun, fun _ => ⟨rfl, rfl, nofun, nofun, nofun, big (c := 33) (by simpa using ha) (by simp)⟩⟩
  | opening x | give x =>
    simp only [Settings.ops]
    split
    · cases parts <;> exact ⟨_, _, rfl, by simp [Reading], nofun⟩
    · cases parts <;> exact ⟨_, _, rfl, by simp [Reading, reveal, packedSettings], fun _ =>
        ⟨rfl, rfl, nofun, nofun, nofun, big (c := 33) (by simpa using ha) (by simp [packedSettings])⟩⟩

def lane (ν : Nat) : StreamId n → Nat | .group _ => 0 | _ => ν

theorem fits (laws : G.scheme.Laws) {j rest B} (hp : Packed plan inputs [] (.coin j :: rest)) (hT : used (.coin j :: rest) ≤ T)
    (h1 : G.seeded → T ≤ B) (h2 : G.ν * ((inputBits inputs).length + 128 * G.ν * G.batchesFor T) ≤ B) :
    G.Fits B ((S).path inputs (.coin j :: rest)) := by
  generalize hb : Instr.coin j :: rest = branch at hp hT
  generalize hp' : (S).path inputs branch = path
  have bp : 0 < G.scheme.batch := Nat.mul_pos laws.planes (Nat.succ_pos _)
  have np : 0 < G.ν := laws.planes
  have zero : opAt path 0 = .input (inputBits inputs) (S).first := by rw [← hp']; rfl
  have one : (opAt path 1).batches = G.batchesFor T := by rw [← hp', ← hb]; rfl
  have lt {r} (h : Reading (opAt path r)) : r < path.length := Nat.lt_of_not_le fun le => by rw [Paths.opAt_ge le] at h; exact h
  have info {r} (z : 0 < r) (h : Reading (opAt path r)) :
      ∃ a i b, branch = a ++ i :: b ∧ r = Paths.pos S inputs a ∧ First S plan a i (opAt path r) := by
    obtain ⟨a, i, b, k, e, x, y, w⟩ := Paths.locate S inputs branch z (hp' ▸ lt h)
    obtain ⟨op, l, u, no, yes⟩ := ops_shape (G := G) (king := king) (via := via) (parts := parts) (T := T) (packed_at (before := []) (e ▸ hp))
    rw [List.nil_append] at u yes
    rw [hp', u] at w
    rw [u] at y
    cases k with
    | zero => exact ⟨a, i, b, e, x, w ▸ yes (by rwa [w] at h)⟩
    | succ k => exact absurd (w ▸ h) (no _ (Paths.opAt_mem (path := l) (Nat.lt_of_succ_lt_succ y)))
  have drawing {r t : Nat} {e} (h : (opAt path r).draws[t]? = some e) :
      ∃ a i b, branch = a ++ i :: b ∧ r = Paths.pos S inputs a ∧ First S plan a i (opAt path r) := by
    cases r with
    | zero => rw [zero] at h; cases h
    | succ r => exact info (Nat.succ_pos _) (by generalize opAt path (r + 1) = op at h; cases op <;> first | trivial | cases h)
  -- two values lie apart on the line
  have line {r r' t t' : Nat} {e e' a a' i i' b b'} (h : (opAt path r).draws[t]? = some e) (h' : (opAt path r').draws[t']? = some e') (ne : (r, t) ≠ (r', t'))
      (x : branch = a ++ i :: b) (x' : branch = a' ++ i' :: b') (y : r = Paths.pos S inputs a) (y' : r' = Paths.pos S inputs a')
      (f : First S plan a i (opAt path r)) (f' : First S plan a' i' (opAt path r')) :
      Apart (used a + stride a * t) e.2.size (used a' + stride a' * t') e'.2.size := by
    have d := f.draws t e h
    have d' := f'.draws t' e' h'
    unfold Apart
    rcases Paths.split_cases (x.symm.trans x') with ⟨rfl, rfl, rfl⟩ | ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
    · have : t ≠ t' := fun e => ne (by rw [y, y', e])
      have sc := stride_cases a
      generalize stride a = z at *
      rcases sc with rfl | rfl | rfl | rfl <;> omega
    · have := used_le (plan := plan) a i c; omega
    · have := used_le (plan := plan) a' i' c; omega
  have inside {r t : Nat} {e a i b} (h : (opAt path r).draws[t]? = some e) (x : branch = a ++ i :: b) (f : First S plan a i (opAt path r)) :
      used a + stride a * t + e.2.size ≤ T := by
    have := f.draws t e h
    have := used_le (plan := plan) a i b
    rw [← x] at this; omega
  -- only the first instruction deals
  have dealing {r b} (h : b < (opAt path r).batches) : r = 1 ∧ G.seeded = false ∧ b < G.batchesFor T ∧
      (opAt path r).supply = packedSupply G.scheme (inputBits inputs).length (G.batchesFor T) 0 0 128 := by
    cases r with
    | zero => rw [zero] at h; cases h
    | succ r =>
      obtain ⟨a, i, c, -, y, f⟩ := info (r := r + 1) (Nat.succ_pos _) (by generalize opAt path (r + 1) = op at h; cases op <;> first | trivial | cases h)
      rw [f.batches] at h
      cases a with
      | cons => cases h
      | nil =>
        refine ⟨y, ?_, h, f.supply⟩
        cases s : G.seeded with
        | false => rfl
        | true => simp [packedSettings, packedSupply, Committee.batchesFor, s] at h
  have seeded (s : G.seeded = true) (a t k p) {id : StreamId n} (h : ∀ i j, id ≠ .share i j) :
      (((S).supply a 0).place id t k p 0).headD 0 = used a + stride a * t := by
    cases id <;> first | exact absurd rfl (h _ _) | simp [packedSettings, packedSupply, consecutive, Committee.batchesFor, s]
  have unmasked {r t : Nat} {p} (h : (opAt path r).products[t]? = some p) : p.masked = false := by
    cases r with
    | zero => rw [zero] at h; cases h
    | succ r =>
      obtain ⟨a, i, c, -, -, f⟩ := info (r := r + 1) (Nat.succ_pos _) (by generalize opAt path (r + 1) = op at h; cases op <;> first | trivial | cases h)
      exact f.plain p (List.mem_of_getElem? h)
  have input {r bits u} (h : opAt path r = .input bits u) : r = 0 ∧ bits = inputBits inputs ∧ u = (S).first := by
    cases r with
    | zero => rw [zero] at h; cases h; exact ⟨rfl, rfl, rfl⟩
    | succ r =>
      obtain ⟨a, i, c, -, -, f⟩ := info (r := r + 1) (Nat.succ_pos _) (by rw [h]; trivial)
      exact absurd h (f.input _ _)
  -- the three kinds of reads
  have kind {r s F t k p} (h : G.Reads (opAt path r) s F t k p) :
      let x := ((opAt path r).supply.place s t k p 0).headD 0
      (r = 0 ∧ F = .F2 ∧ p < G.ν ∧ (∃ i j, s = .share i j) ∧ ∃ a : Party, k = a.val ∧ (a, t) ∈ inputBits inputs ∧
        x = G.ν * (inputBits inputs).idxOf (a, t) + p) ∨
      (r = 1 ∧ G.seeded = false ∧ t < G.batchesFor T ∧ k < G.ν ∧ p < G.ν ∧
        (((∃ i j, s = .share i j) ∧ x = G.ν * (inputBits inputs).length + 128 * ((t * G.ν + k) * G.ν + p)) ∨
          ((∀ i j, s ≠ .share i j) ∧ p = 0 ∧ x = 128 * (t * G.ν + k)))) ∨
      (G.seeded = true ∧ p = 0 ∧ k = lane G.ν s ∧ (∀ i j, s ≠ .share i j) ∧ ∃ e a i b, (opAt path r).draws[t]? = some e ∧
        F = e.2 ∧ branch = a ++ i :: b ∧ r = Paths.pos S inputs a ∧ First S plan a i (opAt path r) ∧ x = used a + stride a * t) := by
    cases h with
    | input p e m =>
      obtain ⟨rfl, rfl, rfl⟩ := input e
      exact .inl ⟨rfl, rfl, p.isLt, ⟨_, _, rfl⟩, _, rfl, m, by rw [zero]; simp [Op.supply, packedSettings, consecutive]⟩
    | own i k x =>
      obtain ⟨a, b, c, d⟩ := dealing x
      exact .inr (.inl ⟨a, b, c, k.isLt, np, .inr ⟨nofun, rfl, by rw [d]; exact ite_eq_right (by omega)⟩⟩)
    | share i j k p x =>
      obtain ⟨a, b, c, d⟩ := dealing x
      exact .inr (.inl ⟨a, b, c, k.isLt, p.isLt, .inl ⟨⟨_, _, rfl⟩, by rw [d]; rfl⟩⟩)
    | pad i j k x =>
      obtain ⟨a, b, c, d⟩ := dealing x
      exact .inr (.inl ⟨a, b, c, k.isLt, np, .inr ⟨nofun, rfl, by rw [d]; exact ite_eq_right (by omega)⟩⟩)
    | group Q s x | additive i j s x =>
      obtain ⟨a, i, b, u, v, f⟩ := drawing x
      exact .inr (.inr ⟨s, rfl, rfl, nofun, _, a, i, b, x, rfl, u, v, f, by rw [f.supply]; exact seeded s _ _ _ _ nofun⟩)
    | zero i j x m => rw [unmasked x] at m; cases m
  have nd (f : Op n → List Nat) (z : f (.input (inputBits inputs) (S).first) = [])
      (hf : ∀ before i, ((S).ops inputs before i).flatMap f = if i matches .check then ids plan before else []) : (path.flatMap f).Nodup := by
    rw [← hp', Settings.path, List.flatMap_cons, z]
    exact (from_ids f hf branch []).1
  have idx {x} (m : x ∈ inputBits inputs) (p) (l : p < G.ν) : G.ν * (inputBits inputs).idxOf x + p < G.ν * (inputBits inputs).length := by
    have := digit_lt (List.idxOf_lt_length_of_mem m) l
    rwa [Nat.mul_comm, Nat.mul_comm _ G.ν] at this
  have origin {r t : Nat} {e a i} (h : (opAt path r).draws[t]? = some e) (y : r = Paths.pos S inputs a) (f : First S plan a i (opAt path r)) :
      let x := used a + stride a * t
      (opAt path r).supply.origin t = Origin.onwards ⟨r - 1, x / 128 / G.scheme.batch, x / 128 % G.scheme.batch, x % 128⟩ ∧ 1 ≤ r := by
    have := back_eq (plan := plan) (G := G) (king := king) (via := via) (parts := parts) (inputs := inputs) (T := T) a t
    rw [f.supply]
    exact ⟨by rw [y, ← this]; rfl, by omega⟩
  rw [Nat.mul_add] at h2
  have is (r s F t k p) (h : G.Reads (opAt path r) s F t k p) :
      (opAt path r).supply.place s t k p = consecutive (((opAt path r).supply.place s t k p 0).headD 0) := by
    cases r with
    | zero => rw [zero]; rfl
    | succ r =>
      obtain ⟨a, i, c, -, -, f⟩ := info (Nat.succ_pos r) (reading_of h)
      rw [f.supply]; cases s <;> rfl
  have layer {ps k v u} (m : Op.layer ps k v u ∈ path) : k = .each (fun _ _ => king) ∧ u.hashed = .plain 0 ∧ Three.maskedOf ps = [] := by
    obtain ⟨r, l, e⟩ := List.getElem_of_mem m
    have e' : opAt path r = .layer ps k v u := by simp [opAt, l, e]
    obtain ⟨a, i, c, -, -, f⟩ := info (r := r) (Nat.pos_of_ne_zero fun z => by rw [z, zero] at e'; cases e') (by rw [e']; trivial)
    rw [e'] at f
    exact ⟨f.king _ _ _ _ rfl, congrArg Supply.hashed f.supply, List.filter_eq_nil_iff.2 fun p hp => by simp [f.plain p hp]⟩
  refine ⟨fun r s F t k p h z hz m hm => ?_, apart_of_places _ is fun r r' s F F' t t' k k' p p' h h' ne => ?_, fun d r t e h z _ o ho => ?_,
    fun _ => once_of_origins (fun r t => ((opAt path r).supply.origin t 0).headD ⟨0, 0, 0, 0⟩) (fun r t e h => ?_) fun r r' t t' e e' h h' ne => ?_,
    fun ps k u m p _ w => (layer m).1 ▸ Kings.each_pieces ..,
    fun ps k v u m => by rw [(layer m).2.1, (layer m).2.2]; exact Layout.plain_keeps (Nat.le_refl _), nd _ rfl fun _ _ => stocked_ops, nd _ rfl fun _ _ => taken_ops, fun r id m => ?_, fun c s mono fresh m => ?_⟩
  · rw [is _ _ _ _ _ _ h] at hm
    obtain rfl := List.mem_singleton.1 hm
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hz _) ?_
    have := F.size_le
    have e : G.ν * (128 * G.ν * G.batchesFor T) = 128 * (G.batchesFor T * G.ν * G.ν) := by ac_rfl
    rcases kind h with ⟨-, rfl, a, -, b, -, c, x⟩ | ⟨-, -, a, b, c, ⟨-, x⟩ | ⟨-, -, x⟩⟩ | ⟨s, -, -, -, e, a, i, b, u, rfl, v, -, f, x⟩ <;> rw [x]
    · have := idx c p a; simp only [Subfield.size]; omega
    · have := digit_lt (digit_lt a b) c; omega
    · have := digit_lt a b
      have := Nat.le_mul_of_pos_right (G.batchesFor T * G.ν) np
      omega
    · exact Nat.le_trans (inside u v f) (h1 s)
  · have := F.size_le
    have := F'.size_le
    rcases kind h with ⟨rfl, rfl, a, ⟨_, _, w⟩, b, rfl, c, x⟩ | ⟨rfl, d, a, b, c, ⟨⟨_, _, w⟩, x⟩ | ⟨w, rfl, x⟩⟩ | ⟨d, rfl, g, w, e, a, i, b, u, rfl, v, y, f, x⟩ <;>
    rcases kind h' with ⟨rfl, rfl, a', ⟨_, _, w'⟩, b', rfl, c', x'⟩ | ⟨rfl, d', a', b', c', ⟨⟨_, _, w'⟩, x'⟩ | ⟨w', rfl, x'⟩⟩ |
      ⟨d', rfl, g', w', e', a', i', b', u', rfl, v', y', f', x'⟩ <;>
    first | exact absurd w (w' _ _) | exact absurd w' (w _ _) | exact Bool.noConfusion (d.symm.trans d') | rw [x, x']
    · have : G.ν * (inputBits inputs).idxOf (b, t) + p ≠ G.ν * (inputBits inputs).idxOf (b', t') + p' := fun e => by
        rw [Nat.mul_comm, Nat.mul_comm G.ν] at e
        obtain ⟨e1, rfl⟩ := digit a a' e
        have : (b, t) = (b', t') := by
          have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem c)
          simp only [e1] at x
          exact x.symm.trans (List.getElem_idxOf _)
        cases this; exact ne rfl
      simp only [Apart, Subfield.size]; omega
    · have := idx c p a; simp only [Apart, Subfield.size]; omega
    · have := idx c' p' a'; simp only [Apart, Subfield.size]; omega
    · have : (t * G.ν + k) * G.ν + p ≠ (t' * G.ν + k') * G.ν + p' := fun e => by
        obtain ⟨e1, rfl⟩ := digit c c' e
        obtain ⟨rfl, rfl⟩ := digit b b' e1
        exact ne rfl
      unfold Apart; omega
    · have : t * G.ν + k ≠ t' * G.ν + k' := fun e => by
        obtain ⟨rfl, rfl⟩ := digit b b' e
        exact ne rfl
      unfold Apart; omega
    · exact line u u' (fun e => by cases e; exact ne (by rw [g, g'])) v v' y y' f f'
  · obtain ⟨a, i, b, u, v, f⟩ := drawing h
    obtain ⟨o', l⟩ := origin h v f
    have := inside h u f
    rw [o'] at ho
    obtain rfl := List.mem_singleton.1 ho
    simp only [show r - (r - 1) = 1 by omega, one, Committee.batchesFor, d]
    exact ⟨by omega, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), Nat.mod_lt _ bp⟩
  · obtain ⟨a, i, b, u, v, f⟩ := drawing h
    rw [(origin h v f).1]
    exact ⟨rfl, (f.draws t e h).2.2⟩
  · obtain ⟨a, i, b, u, v, f⟩ := drawing h
    obtain ⟨a', i', b', u', v', f'⟩ := drawing h'
    have := line h h' ne u u' v v' f f'
    simp only [(origin h v f).1, (origin h' v' f').1, Origin.onwards, List.headD_cons, Prod.mk.injEq]
    intro ⟨_, x, y⟩
    have e : (used a + stride a * t) / 128 = (used a' + stride a' * t') / 128 := by
      rw [← Nat.div_add_mod (_ / 128) G.scheme.batch, x, y, Nat.div_add_mod]
    unfold Apart at *; omega
  · have st : Stocked path := hp' ▸ Stocked.append (x := [_]) (fun a op b e id m => by
      cases a with
      | nil => cases (List.cons.inj e).1; cases m
      | cons _ a => cases a <;> cases (List.cons.inj e).2) (stocked_from branch [])
    by_cases l : r < path.length
    · rw [show opAt path r = path[r] by simp [opAt, l]] at m
      exact st _ _ (path.drop (r + 1)) (by simp) id m
    · rw [Paths.opAt_ge (Nat.le_of_not_lt l)] at m; cases m
  · obtain ⟨r, l, e⟩ := List.getElem_of_mem m
    have e' : opAt path r = .certify c s mono fresh := by simp [opAt, l, e]
    obtain ⟨a, i, b, k, u, -, y, w⟩ := Paths.locate S inputs branch (r := r) (Nat.pos_of_ne_zero fun z => by rw [z, zero] at e'; cases e') (hp' ▸ l)
    rw [hp', e'] at w
    obtain ⟨rfl, rfl, x, z⟩ := cert_ops (w ▸ Paths.opAt_mem y)
    have small := (packed_at (before := []) (u ▸ hp)).2.2.1
    rw [List.nil_append] at small
    have : (bitCount fresh + 127) / 128 < 2 ^ 32 := by
      rcases x with rfl | ⟨rfl, rfl⟩
      · simp only [bitCount, List.append_nil]; omega
      · have : ((extra plan a).map (·.2.size)).sum = 128 * (checkNeeds plan a).length := by
          simp [extra, ids, Function.comp_def, Subfield.size, Three.Plans.sum_const, Nat.mul_comm]
        simp only [bitCount, List.map_append, List.sum_append, this, room] at small ⊢; omega
    exact ⟨Nat.le_refl _, Layout.plain_keeps (Nat.le_refl _), fun j (h : j < (bitCount fresh + 127) / 128) => ⟨Nat.succ_pos j, show j + 1 < _ by omega, fun _ _ e => Nat.succ.inj e⟩⟩

end Pack

theorem packedSettingsValid : PackedSettingsValid := fun n G L P plan king via parts T B laws valid plans ⟨j, next, e⟩ h h1 h2 =>
  ⟨valid, fun _ _ _ => plans _, fun b k => by
    have := h b k
    subst e
    cases k with | step v _ k => exact Pack.fits laws this.1 this.2 h1 h2⟩

end Faest.Shamir
