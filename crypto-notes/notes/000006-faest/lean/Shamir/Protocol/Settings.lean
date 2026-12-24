import Shamir.Protocol.Layout
import Shamir.Spec.Settings
import Rep3.Protocol.Plain
import Shamir.Protocol.Stable
/-! The plain settings fit every path. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
namespace Set
variable {n : Nat} {X : Scheme n} {I : Nat} {king : Fin n} {via parts : Bool} {W : Nat} {inputs : Party → Nat} {before : List Instr} {i : Instr}

abbrev S (X : Scheme n) (king : Fin n) (via parts : Bool) (I W : Nat) := plainSettings X king via parts I W

def ids (W : Nat) (before : List Instr) : List Nat := (range (plainNeeds before).length).map (before.length * W + ·)
def extra (W : Nat) (before : List Instr) : Items := (ids W before).map fun id => (.stock id, .big)

/-- The steps of a check after its certification. -/
def tail (X : Scheme n) (king : Fin n) (via parts : Bool) (I W : Nat) (before : List Instr) : List (Op n) :=
  let q := before.length
  let p := Three.plainPlan (unchecked before)
  let take (m : Nat) : Op n := .take ((needs q p m).map fun it => (it, (S X king via parts I W).taken before it))
  take 0 :: (reveal parts (.toss q p 0 parts) ++ (take 1 :: .reshare q p (unchecked before) 0 :: take 2 :: (reveal parts (.toss q p 1 parts) ++
    (take 3 :: .reshare q p (unchecked before) 1 :: take 4 :: (reveal parts (.toss q p 2 parts) ++
      .compare :: reveal parts (.verify q p (unchecked before) parts))))))

theorem ops_check : (S X king via parts I W).ops inputs before .check =
    (S X king via parts I W).certify before 0 (freshWires inputs before) (extra W before) ++ tail X king via parts I W before := by
  have f : ((S X king via parts I W).plan before).folds.length = 1 := rfl
  simp only [Settings.ops, f, show range (2 * 1 + 3) = [0, 1, 2, 3, 4] from rfl, List.flatMap_cons, List.flatMap_nil, Settings.stage]
  simp [S, plainSettings, tail, extra, ids]

def Idle (op : Op n) : Prop := op.draws = [] ∧ op.products = [] ∧ op.batches = 0 ∧ (∀ b u, op ≠ .input b u) ∧ ∀ c s m f, op ≠ .certify c s m f

theorem idle_tail : ∀ op ∈ tail X king via parts I W before, Idle op := by
  cases parts <;> simp [tail, reveal, Idle, Op.draws, Op.products, Op.batches]

theorem slots_nodup : ((Three.plainPlan []).slots 0).Nodup ∧ ((Three.plainPlan []).slots 1).Nodup :=
  ⟨Full.nodup_slots .., Full.nodup_slots ..⟩

theorem slots_eq (ps) : (Three.plainPlan ps).slots 0 = (Three.plainPlan []).slots 0 ∧ (Three.plainPlan ps).slots 1 = (Three.plainPlan []).slots 1 :=
  ⟨rfl, rfl⟩

theorem needs_nodup (before) : (plainNeeds before).Nodup := by
  have s0 := (slots_eq (unchecked before)).1.symm ▸ slots_nodup.1
  have s1 := (slots_eq (unchecked before)).2.symm ▸ slots_nodup.2
  have f : (Three.plainPlan (unchecked before)).folds.length = 1 := rfl
  have m {α} {l : List α} {g : α → Item} (h : l.Nodup) (e : ∀ a b, g a = g b → a = b) : (l.map g).Nodup :=
    List.Pairwise.map _ (fun a b x y => x (e a b y)) h
  have ap {a b : List Item} (x : a.Nodup) (y : b.Nodup) (z : ∀ u ∈ a, ∀ v ∈ b, u ≠ v) : (a ++ b).Nodup := List.nodup_append.2 ⟨x, y, z⟩
  simp only [plainNeeds, show range 5 = [0, 1, 2, 3, 4] from rfl, List.flatMap_cons, List.flatMap_nil, needs, f]
  simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, Nat.reduceEqDiff, List.append_nil]
  generalize Three.plainPlan (unchecked before) = p at s0 s1
  have t (q s k) := m (g := Item.toss q s) (List.nodup_range (n := k)) fun _ _ e => by cases e; rfl
  refine ap (t ..) (ap (m s0 fun _ _ e => by cases e; rfl) (ap (t ..) (ap (ap (m s1 fun _ _ e => by cases e; rfl)
    (m List.nodup_range fun _ _ e => by cases e; rfl) ?_) (t ..) ?_) ?_) ?_) ?_
  all_goals
    simp only [List.forall_mem_append, List.forall_mem_map]
    simp

theorem taken_tail : (tail X king via parts I W before).flatMap Op.taken = ids W before := by
  have e : (plainNeeds before).map ((S X king via parts I W).taken before) = ids W before := by
    refine List.ext_getElem (by simp [ids]) fun k h _ => ?_
    simp only [List.getElem_map, ids, List.getElem_range, S, plainSettings, (needs_nodup before).idxOf_getElem]
  rw [← e]
  cases parts <;> simp [tail, reveal, Op.taken, plainNeeds, show range 5 = [0, 1, 2, 3, 4] from rfl, Function.comp_def]

theorem stocked_tail : (tail X king via parts I W before).flatMap Op.stocked = [] :=
  List.flatMap_eq_nil_iff.2 fun op h => by simp [Op.stocked, (idle_tail op h).1]

theorem stocked_cert {fresh} {l : List Nat} : ((S X king via parts I W).certify before 0 fresh (l.map fun id => (.stock id, .big))).flatMap Op.stocked = l := by
  simp [Settings.certify, Op.stocked, Op.draws, List.filterMap_map, Function.comp_def]

theorem stocked_ops : ((S X king via parts I W).ops inputs before i).flatMap Op.stocked = if i matches .check then ids W before else [] := by
  have c {fresh} := stocked_cert (X := X) (I := I) (king := king) (via := via) (parts := parts) (W := W) (before := before) (fresh := fresh) (l := [])
  rw [List.map_nil] at c
  cases i with
  | check => rw [ops_check, List.flatMap_append, stocked_tail, extra, stocked_cert]; simp
  | layer ps => simp [Settings.ops, Op.stocked, Op.draws, results, List.filterMap_map, Function.comp_def]
  | opening x =>
    have r (b : Bool) (op : Op n) (h : op.draws = []) : (reveal b op).flatMap Op.stocked = [] := by
      cases b <;> simp [reveal, Op.stocked, h] <;> simp [Op.draws]
    simp only [Settings.ops, List.flatMap_append, r _ (.opening ..) rfl]; split <;> simp [c]
  | give x => simp only [Settings.ops, List.flatMap_append]; split <;> simp [c, Op.stocked, Op.draws]
  | _ => simp [Settings.ops, Op.stocked, Op.draws]

theorem taken_ops : ((S X king via parts I W).ops inputs before i).flatMap Op.taken = if i matches .check then ids W before else [] := by
  cases i with
  | check => rw [ops_check, List.flatMap_append, taken_tail]; simp [Settings.certify, Op.taken]
  | opening x => simp only [Settings.ops, List.flatMap_append]; split <;> cases parts <;> simp [Settings.certify, reveal, Op.taken, S, plainSettings]
  | give x => simp only [Settings.ops, List.flatMap_append]; split <;> simp [Settings.certify, Op.taken]
  | _ => simp [Settings.ops, Op.taken]

theorem cert_ops {c s mono fresh} (h : Op.certify c s mono fresh ∈ (S X king via parts I W).ops inputs before i) :
    s = 32 ∧ mono = ⟨.plain (bitCount fresh), (· + 1)⟩ ∧ (fresh = freshWires inputs before ++ [] ∨ fresh = freshWires inputs before ++ extra W before) := by
  cases i with
  | check =>
    rw [ops_check] at h
    rcases List.mem_append.1 h with h | h
    · simp only [Settings.certify, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false, Op.certify.injEq] at h
      exact ⟨h.2.1, h.2.2.2 ▸ h.2.2.1, .inr h.2.2.2⟩
    · exact absurd rfl ((idle_tail _ h).2.2.2.2 _ _ _ _)
  | opening x | give x =>
    simp only [Settings.ops] at h
    split at h <;> cases parts <;> simp [Settings.certify, reveal, S, plainSettings] at h <;> exact ⟨h.2.1, h.2.2.2 ▸ h.2.2.1, .inl (by simp [h.2.2.2])⟩
  | _ => simp [Settings.ops] at h

theorem fresh_ops {c s mono fresh} (h : Op.certify c s mono fresh ∈ (S X king via parts I W).ops inputs before i) :
    fresh = freshWires inputs before ++ [] ∨ fresh = freshWires inputs before ++ extra W before := (cert_ops h).2.2

/-! ## The steps that read -/

def Reading : Op n → Prop | .input .. | .draw .. | .layer .. => True | _ => False

def need (before : List Instr) (i : Instr) : Nat := i.products.length + (plainNeeds before).length + 33

theorem reading_of {G : Committee n} {op s F t k p} (h : G.Reads op s F t k p) : Reading op := by
  cases op <;> first | trivial | (cases h <;> simp_all [Op.batches, Op.draws, Op.products])

/-- At most one step of an instruction reads. It is the first one. -/
theorem ops_shape : ∃ op rest, (S X king via parts I W).ops inputs before i = op :: rest ∧ (∀ o ∈ rest, ¬ Reading o) ∧
    (Reading op → op.supply = plainSupply X W (I + before.length * (W + 1)) ∧ op.draws.length ≤ need before i ∧ op.products.length ≤ need before i ∧
      ∀ b u, op ≠ .input b u) := by
  cases i with
  | check =>
    rw [ops_check]
    refine ⟨_, _, rfl, fun o h => ?_, fun _ => ⟨rfl, by simp [Op.draws, extra, ids, need, S, plainSettings], by simp [Op.products], nofun⟩⟩
    cases parts <;> simp [tail, reveal] at h <;> rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | (subst h; exact id) | (rcases h with h | h | h | h | h <;> subst h <;> exact id)
  | layer ps =>
    refine ⟨_, _, rfl, by simp [Reading], fun _ => ⟨rfl, ?_, by simp [Op.products, need, Instr.products]; omega, nofun⟩⟩
    have := List.length_filter_le (!·.masked) ps
    simp only [Op.draws, results, ordinary, List.length_map, need, Instr.products]; omega
  | coin j | mask m F => exact ⟨_, _, rfl, nofun, fun _ => ⟨rfl, by simp [Op.draws, need], by simp [Op.products], nofun⟩⟩
  | opening x | give x =>
    simp only [Settings.ops]
    split
    · cases parts <;> exact ⟨_, _, rfl, by simp [Reading], nofun⟩
    · cases parts <;>
        exact ⟨_, _, rfl, by simp [Reading, reveal, S, plainSettings], fun _ => ⟨rfl, by simp [Op.draws, need, S, plainSettings], by simp [Op.products], nofun⟩⟩

def Tagged (X : Scheme n) (I W lo hi : Nat) (op : Op n) : Prop := Reading op → ∃ c, lo ≤ c ∧ c < hi ∧
  op.supply = plainSupply X W (I + c * (W + 1)) ∧ op.draws.length ≤ W ∧ op.products.length ≤ W ∧ ∀ b u, op ≠ .input b u
def Differ (X : Scheme n) (I W : Nat) (a b : Op n) : Prop := Reading a → Reading b →
  ∃ c c', c ≠ c' ∧ a.supply = plainSupply X W (I + c * (W + 1)) ∧ b.supply = plainSupply X W (I + c' * (W + 1))

theorem from_tagged (rest : List Instr) : ∀ before, Within W before rest →
    (∀ op ∈ (S X king via parts I W).opsFrom inputs before rest, Tagged X I W before.length (before.length + rest.length) op) ∧
    ((S X king via parts I W).opsFrom inputs before rest).Pairwise (Differ X I W) := by
  induction rest with
  | nil => exact fun _ _ => ⟨nofun, .nil⟩
  | cons i rest ih =>
    intro before w
    obtain ⟨op, r, e, no, yes⟩ := ops_shape (X := X) (I := I) (king := king) (via := via) (parts := parts) (W := W) (inputs := inputs) (before := before) (i := i)
    obtain ⟨a, b⟩ := ih (before ++ [i]) w.2
    have w1 : need before i ≤ W := w.1
    simp only [List.length_append, List.length_singleton] at a
    rw [Settings.opsFrom, e]
    refine ⟨fun o h x => ?_, List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨fun o h _ y => absurd y (no o h), ?_⟩, b, fun o h o' h' x y => ?_⟩⟩
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · have := yes x
          exact ⟨_, Nat.le_refl _, by simp only [List.length_cons]; omega, this.1, Nat.le_trans this.2.1 w1, Nat.le_trans this.2.2.1 w1, this.2.2.2⟩
        · exact absurd x (no o h)
      · obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := a o h x
        exact ⟨c, by omega, by simp; omega, h3, h4, h5, h6⟩
    · exact List.pairwise_of_forall_mem_list fun o h _ _ x => absurd x (no o h)
    · rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨c, h1, -, h3, -⟩ := a o' h' y
        exact ⟨_, c, by omega, (yes x).1, h3⟩
      · exact absurd x (no o h)

theorem from_ids (f : Op n → List Nat)
    (hf : ∀ before i, ((S X king via parts I W).ops inputs before i).flatMap f = if i matches .check then ids W before else [])
    (rest : List Instr) : ∀ before, Within W before rest →
    (((S X king via parts I W).opsFrom inputs before rest).flatMap f).Nodup ∧
      ∀ x ∈ ((S X king via parts I W).opsFrom inputs before rest).flatMap f, before.length * W ≤ x := by
  induction rest with
  | nil => exact fun _ _ => ⟨.nil, nofun⟩
  | cons i rest ih =>
    intro before le
    obtain ⟨a, b⟩ := ih (before ++ [i]) le.2
    replace le := le.1
    simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul] at b
    have m : ∀ x ∈ ids W before, before.length * W ≤ x ∧ x < before.length * W + W := fun x h => by
      simp only [ids, List.mem_map, List.mem_range] at h; omega
    have nd : (ids W before).Nodup := List.Pairwise.map _ (fun a b x y => x (by omega)) List.nodup_range
    rw [Settings.opsFrom, List.flatMap_append, hf]
    split
    · refine ⟨List.nodup_append.2 ⟨nd, a, fun x h y k => by have := m x h; have := b y k; omega⟩, fun x h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact (m x h).1
      · have := b x h; omega
    · exact ⟨a, fun x h => by have := b x h; omega⟩

def Stocked (path : List (Op n)) : Prop := ∀ a op b, path = a ++ op :: b → ∀ id ∈ op.taken, id ∈ a.flatMap Op.stocked

theorem Stocked.append {x y : List (Op n)} (h : Stocked x) (k : Stocked y) : Stocked (x ++ y) := fun a op b e id m => by
  rcases List.append_eq_append_iff.1 e with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · rw [h1, List.flatMap_append]; exact List.mem_append_right _ (k c op b h2 id m)
  · cases c with
    | nil => exact absurd (k [] op b h2.symm id m) nofun
    | cons o c => cases (List.cons.inj h2).1; exact h a _ c h1 id m

theorem stocked_of_ops : Stocked ((S X king via parts I W).ops inputs before i) := fun a op b e id m => by
  have t := taken_ops (X := X) (I := I) (king := king) (via := via) (parts := parts) (W := W) (inputs := inputs) (before := before) (i := i)
  have mem : id ∈ ((S X king via parts I W).ops inputs before i).flatMap Op.taken := List.mem_flatMap.2 ⟨op, by simp [e], m⟩
  rw [t] at mem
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

theorem stocked_from (rest : List Instr) : ∀ before, Stocked ((S X king via parts I W).opsFrom inputs before rest) := by
  induction rest with
  | nil => exact fun _ a _ _ e => by cases a <;> cases e
  | cons i rest ih => exact fun before => stocked_of_ops.append (ih _)

theorem cert_from {c s mono fresh} (rest : List Instr) : ∀ before,
    Op.certify c s mono fresh ∈ (S X king via parts I W).opsFrom inputs before rest → s = 32 ∧ mono = ⟨.plain (bitCount fresh), (· + 1)⟩ := by
  induction rest with
  | nil => exact fun _ => nofun
  | cons i rest ih => exact fun before h => (List.mem_append.1 h).elim (fun h => ⟨(cert_ops h).1, (cert_ops h).2.1⟩) (ih _)

theorem digit {W a b x y : Nat} (hx : x < W) (hy : y < W) (e : a * W + x = b * W + y) : a = b ∧ x = y := by
  have p : 0 < W := by omega
  have h1 := congrArg (· / W) e
  have h2 := congrArg (· % W) e
  simp only [Nat.mul_comm _ W, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at h1 h2
  omega

theorem digit_lt {W a x V : Nat} (ha : a < V) (hx : x < W) : a * W + x < V * W :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha)

theorem king_from {ps k v u} (rest : List Instr) : ∀ before, Op.layer ps k v u ∈ (S X king via parts I W).opsFrom inputs before rest →
    k = .each fun _ _ => king := by
  induction rest with
  | nil => nofun
  | cons i rest ih =>
    refine fun before h => (List.mem_append.1 h).elim (fun h => ?_) (ih _)
    obtain ⟨op, l, e, no, -⟩ := ops_shape (X := X) (king := king) (via := via) (parts := parts) (I := I) (W := W) (inputs := inputs) (before := before) (i := i)
    have f : Op.layer ps k v u = op := (List.mem_cons.1 (e ▸ h)).resolve_right fun m => no _ m trivial
    subst f
    cases i with
    | layer => cases (List.cons.inj e).1; rfl
    | check => rw [ops_check] at e; cases (List.cons.inj e).1
    | coin | mask => cases (List.cons.inj e).1
    | opening | give =>
      simp only [Settings.ops] at e
      split at e <;> cases parts <;> cases (List.cons.inj e).1

theorem mem_inputBits {a b} (h : (a, b) ∈ inputBits inputs) : b < (inputBits inputs).length := by
  have : b < inputs a := by simp [inputBits] at h; omega
  have : inputs a ≤ (inputBits inputs).length := by
    simp [inputBits, List.finRange_succ]
    match a with | 0 => omega | 1 => omega | 2 => omega
  omega

theorem fits (G : Committee n) (laws : G.scheme.Laws) {branch : List Instr} {N B} (hI : I = (inputBits inputs).length)
    (hN : branch.length ≤ N) (hW : Within W [] branch) (hB : 128 * (G.ν + 2) ^ 2 * (I + N * (W + 1)) ≤ B)
    (small : ∀ c s mono fresh, Op.certify c s mono fresh ∈ (S G.scheme king via parts I W).path inputs branch → mono.count < 2 ^ 32) :
    G.Fits B ((S G.scheme king via parts I W).path inputs branch) := by
  obtain ⟨tag, dif⟩ := from_tagged (X := G.scheme) (I := I) (king := king) (via := via) (parts := parts) (inputs := inputs) branch [] hW
  generalize hp : (S G.scheme king via parts I W).path inputs branch = path at small
  have hp' : path = .input (inputBits inputs) (plainSupply G.scheme W 0) :: (S G.scheme king via parts I W).opsFrom inputs [] branch := hp.symm
  have bp : 0 < G.scheme.batch := Nat.mul_pos laws.planes (Nat.succ_pos _)
  have np : 0 < G.ν := laws.planes
  have lt {r} (h : Reading (opAt path r)) : r < path.length := Nat.lt_of_not_le fun le => by simp [opAt, le] at h; exact h
  have get {r} (h : r < path.length) : opAt path r = path[r] := by simp [opAt, h]
  have info {r} (h : Reading (opAt path r)) : (r = 0 ∧ opAt path r = .input (inputBits inputs) (plainSupply G.scheme W 0)) ∨
      (0 < r ∧ ∃ c, c < N ∧ (opAt path r).supply = plainSupply G.scheme W (I + c * (W + 1)) ∧ (opAt path r).draws.length ≤ W ∧
      (opAt path r).products.length ≤ W ∧ ∀ b u, opAt path r ≠ .input b u) := by
    cases r with
    | zero => exact .inl ⟨rfl, by rw [hp']; rfl⟩
    | succ r =>
      have l := lt h
      have m : opAt path (r + 1) ∈ (S G.scheme king via parts I W).opsFrom inputs [] branch := by
        rw [get l]; subst hp'; exact List.getElem_mem _
      obtain ⟨c, -, h2, h3⟩ := tag _ m h
      simp only [List.length_nil] at h2
      exact .inr ⟨Nat.succ_pos _, c, by omega, h3⟩
  have differ {r r'} (p : 0 < r) (p' : 0 < r') (ne : r ≠ r') (h : Reading (opAt path r)) (h' : Reading (opAt path r')) :
      ∃ c c', c ≠ c' ∧ (opAt path r).supply = plainSupply G.scheme W (I + c * (W + 1)) ∧
        (opAt path r').supply = plainSupply G.scheme W (I + c' * (W + 1)) := by
    have a := lt h; have b := lt h'
    rw [get a] at h ⊢; rw [get b] at h' ⊢
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ k, r' = k + 1 := ⟨r' - 1, by omega⟩
    subst hp'
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at a b
    rcases Nat.lt_or_gt_of_ne (show r ≠ r' by omega) with l | l
    · exact List.pairwise_iff_getElem.1 dif r r' a b l h h'
    · obtain ⟨c, c', x, y, z⟩ := List.pairwise_iff_getElem.1 dif r' r b a l h' h
      exact ⟨c', c, x.symm, z, y⟩
  have batches {op : Op n} {c} (h : op.supply = plainSupply G.scheme W c) : op.batches ≤ W + 1 := by
    have := Nat.div_le_self W G.scheme.batch
    cases op <;> first | exact Nat.zero_le _ | (simp only [Op.supply] at h; simp only [Op.batches, h, plainSupply]; omega)
  have spot {r s F t k p} (h : G.Reads (opAt path r) s F t k p) : k < G.ν + 2 ∧ p < G.ν + 2 ∧ ∃ base,
      (opAt path r).supply = plainSupply G.scheme W base ∧
      ((r = 0 ∧ base = 0 ∧ t < I) ∨ 0 < r ∧ t < W + 1 ∧ ∃ c, c < N ∧ base = I + c * (W + 1)) := by
    refine ⟨by cases h <;> omega, by cases h <;> omega, ?_⟩
    rcases info (reading_of h) with ⟨z, e⟩ | ⟨z, c, h1, h2, h3, h4, h5⟩
    · refine ⟨0, by rw [e]; rfl, .inl ⟨z, rfl, ?_⟩⟩
      rw [e] at h
      cases h with
      | input p e m => cases e; exact hI ▸ mem_inputBits m
      | own _ _ x | share _ _ _ _ x | pad _ _ _ x => cases x
      | group _ _ x | additive _ _ _ x | zero _ _ x => cases x
    · refine ⟨_, h2, .inr ⟨z, ?_, c, h1, rfl⟩⟩
      have := batches h2
      cases h with
      | input p e m => exact absurd e (h5 _ _)
      | own | share | pad => omega
      | group _ _ e | additive _ _ _ e => have := (List.getElem?_eq_some_iff.1 e).1; omega
      | zero _ _ e => have := (List.getElem?_eq_some_iff.1 e).1; omega
  have drawing {r t e} (h : (opAt path r).draws[t]? = some e) : (opAt path r).batches = W / G.scheme.batch + 1 ∧ t < W ∧
      (opAt path r).supply.origin t = Origin.onwards ⟨0, t / G.scheme.batch, t % G.scheme.batch, 0⟩ := by
    have rd : Reading (opAt path r) := by generalize opAt path r = op at h; cases op <;> first | trivial | cases h
    rcases info rd with ⟨-, e⟩ | ⟨-, c, -, h2, h3, -⟩
    · rw [e] at h; cases h
    have := (List.getElem?_eq_some_iff.1 h).1
    refine ⟨?_, by omega, by rw [h2]; rfl⟩
    generalize opAt path r = op at h h2
    cases op <;> first | cases h | (simp only [Op.supply] at h2; simp only [Op.batches, h2]; rfl)
  have nd (f : Op n → List Nat) (z : f (.input (inputBits inputs) (plainSupply G.scheme W 0)) = [])
      (hf : ∀ before i, ((S G.scheme king via parts I W).ops inputs before i).flatMap f = if i matches .check then ids W before else []) :
      (path.flatMap f).Nodup := by
    rw [hp', List.flatMap_cons, z]
    exact (from_ids (X := G.scheme) (I := I) (king := king) (via := via) (parts := parts) (inputs := inputs) f hf branch [] hW).1
  have layer {ps k v u} (m : Op.layer ps k v u ∈ path) : k = .each (fun _ _ => king) ∧ u.hashed = .plain (128 * W) ∧ ps.length ≤ W := by
    obtain ⟨r, l, e⟩ := List.getElem_of_mem m
    rw [← get l] at e
    have m' := m
    rw [hp'] at m'
    refine ⟨king_from branch [] ((List.mem_cons.1 m').resolve_left nofun), ?_⟩
    rcases info (r := r) (by rw [e]; trivial) with ⟨-, x⟩ | ⟨-, c, -, h2, -, h4, -⟩
    · rw [e] at x; cases x
    · rw [e] at h2 h4; exact ⟨congrArg Supply.hashed h2, h4⟩
  let place (r : Nat) (s : StreamId n) (t k p : Nat) := ((opAt path r).supply.place s t k p 0).headD 0
  refine ⟨fun r s F t k p h b hb m hm => ?_, apart_of_places place (fun r s F t k p h => ?_) fun r r' s F F' t t' k k' p p' h h' ne => ?_,
    fun _ r t e h b hb o ho => ?_, fun _ => once_of_origins (fun _ t => ⟨0, t / G.scheme.batch, t % G.scheme.batch, 0⟩)
      (fun r t e h => ⟨(drawing h).2.2, by have := e.2.size_le; show 0 + _ ≤ _; omega⟩) fun r r' t t' e e' h h' ne => ?_,
    fun ps k u m p _ w => (layer m).1 ▸ Kings.each_pieces .., fun ps k v u m => (layer m).2.1 ▸ Layout.plain_keeps ?_, nd _ rfl fun _ _ => stocked_ops, nd _ rfl fun _ _ => taken_ops, fun r id m => ?_, fun c s mono fresh m => ?_⟩
  · have lt := hb
    obtain ⟨b, d, base, h2, x⟩ := spot h
    have a : base + t < I + N * (W + 1) := by
      rcases x with ⟨-, rfl, x⟩ | ⟨-, x, c, y, rfl⟩
      · omega
      · have := digit_lt y x; omega
    have := digit_lt (digit_lt a b) d
    have := F.size_le
    rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm _ (I + _), ← Nat.mul_assoc (I + _)] at hB
    rw [h2] at hm; simp only [plainSupply, consecutive, List.mem_singleton, Committee.ν] at *; omega
  · obtain ⟨-, -, base, x, -⟩ := spot h
    simp only [place, x]; rfl
  · obtain ⟨b, d, base, x, u⟩ := spot h
    obtain ⟨b', d', base', y, u'⟩ := spot h'
    have : ((base + t) * (G.ν + 2) + k) * (G.ν + 2) + p ≠ ((base' + t') * (G.ν + 2) + k') * (G.ν + 2) + p' := fun e => by
      obtain ⟨e1, rfl⟩ := digit d d' e
      obtain ⟨e2, rfl⟩ := digit b b' e1
      rcases u with ⟨rfl, rfl, u⟩ | ⟨z, u, c, -, rfl⟩ <;> rcases u' with ⟨rfl, rfl, u'⟩ | ⟨z', u', c', -, rfl⟩
      · exact ne (by rw [show t = t' by omega])
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := digit u u' (show c * (W + 1) + t = c' * (W + 1) + t' by omega)
        by_cases q : r = r'
        · exact ne (by rw [q])
        · obtain ⟨a, a', n1, v, v'⟩ := differ z z' q (reading_of h) (reading_of h')
          have inj {a b} (e : plainSupply G.scheme W (I + a * (W + 1)) = plainSupply G.scheme W (I + b * (W + 1))) : a = b := by
            have := congrArg (fun u : Supply n => u.place s 0 0 0 0) e
            simp only [plainSupply, consecutive, Nat.add_zero, List.cons.injEq, and_true] at this
            have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.eq_of_mul_eq_mul_left (by decide) this))
            exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos W) (Nat.add_left_cancel this)
          exact n1 ((inj (v.symm.trans x)).trans (inj (y.symm.trans v')))
    have := F.size_le; have := F'.size_le
    simp only [place, x, y]; clear x y; simp only [plainSupply, consecutive, List.headD_cons, Apart, Committee.ν] at *; omega
  · clear hb
    obtain ⟨a, b, c⟩ := drawing h
    have := Nat.mod_lt t bp
    have := Nat.div_le_div_right (c := G.scheme.batch) (Nat.le_of_lt b)
    rw [c] at ho
    obtain rfl := List.mem_singleton.1 ho
    simp only [Nat.sub_zero]; omega
  · simp only [Nat.sub_zero, Prod.mk.injEq]
    refine fun x => absurd ?_ ne
    rw [x.1, ← Nat.div_add_mod t G.scheme.batch, x.2.1, x.2.2, Nat.div_add_mod]
  · have : ∀ l : List Product, Three.packedSize l ≤ 128 * l.length := fun l => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons p l ih => have := p.field.size_le; rw [Three.packedSize_cons, List.length_cons]; omega
    have := this (Three.maskedOf ps)
    have := List.length_filter_le (·.masked) ps
    have := (layer m).2.2
    unfold Three.maskedOf at *
    omega
  · have st : Stocked path := hp' ▸ Stocked.append (x := [_]) (fun a op b e id m => by
      cases a with
      | nil => cases (List.cons.inj e).1; cases m
      | cons _ a => cases a <;> cases (List.cons.inj e).2) (stocked_from branch [])
    by_cases l : r < path.length
    · rw [get l] at m
      exact st _ _ (path.drop (r + 1)) (by simp) id m
    · simp [opAt, Nat.le_of_not_lt l, Op.taken] at m
  · have m' := m
    rw [hp'] at m'
    obtain ⟨rfl, rfl⟩ := cert_from branch [] ((List.mem_cons.1 m').resolve_left nofun)
    have := small _ _ _ _ m
    exact ⟨Nat.le_refl _, Layout.plain_keeps (Nat.le_refl _), fun j h => ⟨Nat.succ_pos j, show j + 1 < _ by omega, fun _ _ e => Nat.succ.inj e⟩⟩

def most : (before rest : List Instr) → Nat
  | _, [] => 0
  | before, i :: rest => need before i + most (before ++ [i]) rest

theorem within (rest : List Instr) : ∀ before, most before rest ≤ W → Within W before rest := by
  induction rest with
  | nil => exact fun _ _ => trivial
  | cons i rest ih => exact fun before h => ⟨Nat.le_trans (Nat.le_add_right ..) h, ih _ (Nat.le_trans (Nat.le_add_left ..) h)⟩

end Set

theorem settingsExist : SettingsExist := fun n G L P king via parts laws valid => by
  refine ⟨?_, fun N W B h small hB => ⟨valid, fun _ _ _ => Three.plainPlanValid _, fun b k =>
    Set.fits G laws rfl (h b k).1 (h b k).2 hB (small b k)⟩⟩
  obtain ⟨B, hB⟩ := Three.Plans.bound_branches L fun b => b.length + Set.most [] b
  exact ⟨B, B, fun b h => ⟨by have := hB b h; omega, Set.within b [] (by have := hB b h; omega)⟩⟩

end Faest.Shamir
