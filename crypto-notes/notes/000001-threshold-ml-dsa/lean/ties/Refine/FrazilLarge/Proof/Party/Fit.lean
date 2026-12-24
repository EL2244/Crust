import Refine.FrazilLarge.Statement.Party
/-! # What entries keep -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)

@[simp] theorem remap_val {α : Type} (v : alloc.vec.Vec α) (f : ℕ → α → α) : (remap v f).val = v.val.mapIdx f := by simp [remap]
@[simp] theorem putAt_val {α : Type} (v : alloc.vec.Vec α) (i : ℕ) (x : α) : (putAt v i x).val = v.val.set i x := by
  refine List.ext_getElem (by simp [putAt]) fun k h1 h2 => ?_
  simp [putAt, List.getElem_set, eq_comm]
theorem all_modify {α : Type} {P : α → Prop} {l : List α} (i : ℕ) {f : α → α} (h : ∀ x ∈ l, P x) (hf : ∀ x ∈ l, P (f x)) :
    ∀ x ∈ l.modify i f, P x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  split
  exacts [hf _ (List.getElem_mem _), h _ (List.getElem_mem _)]
theorem vec_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (LargeEngine.vec l).val = l := by simp [LargeEngine.vec, h]

/-- The digest and the number of places for attempts of each batch. -/
def shape (s : Store) : List (Bytes × ℕ) := s.map fun h => (bytes h.digest.val, h.attempts.val.length)
def Lent (s : Store) (x : Ident) : Prop := ∃ i ∈ s.batch x.1, ∃ h ∈ s[i]?, x.2 < h.attempts.val.length
theorem lent_iff (s : Store) (x : Ident) :
    Lent s x ↔ ∃ h ∈ s.find? (fun h => x.1 <+: bytes h.digest.val), x.2 < h.attempts.val.length := by
  rw [List.find?_eq_bind_findIdx?_getElem?]
  simp only [Lent, Store.batch, Option.mem_def, Option.bind_eq_some_iff]
  exact ⟨fun ⟨i, a, h, b, c⟩ => ⟨h, ⟨i, a, b⟩, c⟩, fun ⟨h, ⟨i, a, b⟩, c⟩ => ⟨i, a, h, b, c⟩⟩
theorem lent_shape (s : Store) (x : Ident) : Lent s x ↔ ∃ y ∈ (shape s).find? (fun y => x.1 <+: y.1), x.2 < y.2 := by
  rw [lent_iff, shape, List.find?_map]
  simp only [Option.mem_def, Option.map_eq_some_iff, Function.comp_def]
  exact ⟨fun ⟨h, a, c⟩ => ⟨_, ⟨h, a, rfl⟩, c⟩, fun ⟨_, ⟨h, a, rfl⟩, c⟩ => ⟨h, a, c⟩⟩
theorem Lent.of_shape {s s' : Store} {x} (h : Lent s x) (e : shape s' = shape s) : Lent s' x := by
  rwa [lent_shape, e, ← lent_shape]
theorem shape_length {s s' : Store} (e : shape s' = shape s) : s'.length = s.length := by simpa [shape] using congrArg List.length e
theorem shape_batch {s s' : Store} (e : shape s' = shape s) (b : Bytes) : s'.batch b = s.batch b := by
  have (t : Store) : t.batch b = (shape t).findIdx? (fun y => b <+: y.1) := by rw [shape, List.findIdx?_map]; rfl
  rw [this, this, e]
theorem shape_modify (s : Store) (i : ℕ) (f : Held → Held)
    (hf : ∀ h, (f h).digest = h.digest ∧ (f h).attempts.val.length = h.attempts.val.length) : shape (s.modify i f) = shape s := by
  refine List.ext_getElem (by simp [shape]) fun k h1 h2 => ?_
  simp only [shape, List.getElem_map, List.getElem_modify]
  split <;> simp [hf]
theorem name_length (x : Position) : (attemptName x).1.length = 64 := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show x.names.val.length = 2 by simp)
  simp [attemptName, e, ident]
theorem Lent.sweep {s : Store} {x : Ident} {lent : List Bytes} (h : Lent s x) (hx : x.1.length = 64) (hl : x.1 ∈ lent) : Lent (s.sweep lent) x := by
  rw [lent_iff] at h ⊢
  rw [Store.sweep, List.find?_filter]
  convert h using 4 with h
  refine congrArg (List.find? · s) (funext fun h => decide_eq_decide.2 ?_)
  simp only [decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun c => .inr (c.eq_of_length (by simp [hx]) ▸ hl)

variable {p : Profile} {j : ℕ} {m m' m'' : Memory}
/-- m' fits, and holds no more batches and loads than m. -/
structure Keeps (p : Profile) (j : ℕ) (m m' : Memory) : Prop where
  fit : FitMemory p j m'
  store : m'.store.length ≤ m.store.length
  loads : m'.loads.val.Sublist m.loads.val
theorem Keeps.refl (h : FitMemory p j m) : Keeps p j m m := ⟨h, le_rfl, .refl _⟩
theorem Keeps.trans (h : Keeps p j m m') (h' : Keeps p j m' m'') : Keeps p j m m'' := ⟨h'.fit, h'.store.trans h.store, h'.loads.trans h.loads⟩
theorem keeps_of (h : FitMemory p j m) (hs : shape m'.store = shape m.store) (hf : ∀ x ∈ m'.store, FitHeld p x)
    (hl : m'.lists.length ≤ 64 ∧ ∀ o ∈ m'.lists, FitList p j o ∧ ∀ x ∈ o.positions, Lent m.store (attemptName x))
    (hd : m'.loads.val.Sublist m.loads.val) : Keeps p j m m' :=
  ⟨⟨⟨shape_length hs ▸ h.store.1, hf⟩, ⟨hl.1, fun o ho => (hl.2 o ho).1⟩, fun o ho x hx => ((hl.2 o ho).2 x hx).of_shape hs⟩,
    (shape_length hs).le, hd⟩
theorem FitMemory.sub (h : FitMemory p j m) {l : List Opened} (hl : l.Sublist m.lists) :
    l.length ≤ 64 ∧ ∀ o ∈ l, FitList p j o ∧ ∀ x ∈ o.positions, Lent m.store (attemptName x) :=
  ⟨hl.length_le.trans h.lists.1, fun o ho => ⟨h.lists.2 o (hl.subset ho), h.lent o (hl.subset ho)⟩⟩
theorem keeps_lists (h : FitMemory p j m) {l : List Opened} (hl : l.Sublist m.lists) : Keeps p j m { m with lists := l } :=
  keeps_of h rfl h.store.2 (h.sub hl) (.refl _)
theorem close_keeps (h : FitMemory p j m) (i : ℕ) : Keeps p j m (m.close i) := keeps_lists h (List.eraseIdx_sublist ..)
theorem sweep_keeps (h : FitMemory p j m) : Keeps p j m m.sweep :=
  ⟨⟨⟨(List.length_filter_le ..).trans h.store.1, fun x hx => h.store.2 x (List.mem_filter.1 hx).1⟩, h.lists, fun o ho x hx =>
    Lent.sweep (h.lent o ho x hx) (name_length x) (List.mem_flatMap.2 ⟨o, ho, List.mem_map_of_mem hx⟩)⟩, List.length_filter_le .., .refl _⟩

theorem erased_fit {h : Held} (f : FitHeld p h) (hit : ℕ → Prop) : FitHeld p (erased hit h) := by
  have sub {α : Type} (v : alloc.vec.Vec (Option α)) (y : α) (hy : some y ∈ (remap v fun k y => if hit k then none else y).val) : some y ∈ v.val := by
    simp only [remap_val, List.mem_mapIdx] at hy
    obtain ⟨i, hi, e⟩ := hy
    split at e
    · cases e
    · exact e ▸ List.getElem_mem hi
  refine ⟨?_, fun y hy => f.attempts y (sub _ y hy), fun y hy => f.kits y (sub _ y hy)⟩
  simpa [erased] using f.sizes
theorem spend_keeps (h : FitMemory p j m) (b : Bytes) (all : Prop) : Keeps p j m (m.spend p b all) := by
  unfold Memory.spend
  refine keeps_of h ?_ ?_ (h.sub List.filter_sublist) ?_
  · cases m.store.batch (b.take 8)
    exacts [rfl, shape_modify _ _ _ fun _ => ⟨rfl, by simp [erased]⟩]
  · cases m.store.batch (b.take 8)
    exacts [h.store.2, all_modify _ h.store.2 fun x hx => erased_fit (h.store.2 x hx) _]
  · cases (loadAt m.loads.val (b.take 8)).filter fun _ => all ∧ p.absent
    · exact .refl _
    · simp only [Option.elim]
      rw [vec_val ((List.length_eraseIdx_le ..).trans m.loads.property)]
      exact List.eraseIdx_sublist ..

theorem put_fit {h : Held} (f : FitHeld p h) (i : ℕ) {y : Option Attempt} (hy : ∀ a ∈ y, FitAttempt p a) :
    FitHeld p { h with attempts := putAt h.attempts i y } := by
  refine ⟨by simpa using f.sizes, fun a ha => ?_, f.kits⟩
  rcases List.mem_or_eq_of_mem_set (by simpa using ha) with c | c
  exacts [f.attempts a c, hy a c.symm]
theorem freed_shape (s : Store) (x : Position) : shape (Memory.freed s x) = shape s := by
  unfold Memory.freed
  cases s.batch (attemptName x).1
  exacts [rfl, shape_modify _ _ _ fun _ => ⟨rfl, by simp⟩]
theorem freed_all (l : List Position) (hl : ∀ x ∈ l, FitPosition p x) (s : Store) (hs : ∀ h ∈ s, FitHeld p h) :
    shape (l.foldl Memory.freed s) = shape s ∧ ∀ h ∈ l.foldl Memory.freed s, FitHeld p h := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons x l ih =>
    rw [List.foldl_cons, ← freed_shape s x]
    refine ih (fun y hy => hl y (.tail _ hy)) _ ?_
    unfold Memory.freed
    cases s.batch (attemptName x).1
    exacts [hs, all_modify _ hs fun h hh => put_fit (hs h hh) _ fun a e => Option.some.inj e ▸ (hl x (.head _)).1]
theorem show_keeps (h : FitMemory p j m) (k : ℕ) {o : Opened} (ho : o ∈ m.lists) (i : ℕ) (key : Bytes) : Keeps p j m (m.show k o i key) := by
  have := freed_all (o.positions.drop (i + 1)).reverse
    (fun x hx => (h.lists.2 o ho).positions.2.2 x (List.mem_of_mem_drop (List.mem_reverse.1 hx))) _ h.store.2
  unfold Memory.show
  refine keeps_of h ?_ ?_ (h.sub (List.eraseIdx_sublist ..)) (.refl _) <;> dsimp only <;> split
  exacts [this.1, rfl, this.2, h.store.2]
theorem list_some {b : Bytes} {y : ℕ × Opened} (e : m.list b = some y) : m.lists[y.1]? = some y.2 := by
  simp only [Memory.list, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨i, -, o, ho, rfl⟩ := e
  exact ho
theorem entry_keeps (h : FitMemory p j m) {b : Bytes} {x} (e : m.entry p b = some x) : Keeps p j m x.2 := by
  unfold Memory.entry at e
  dsimp only at e
  generalize (if byteAt b 0 = 7 then 44 else 11) = len at e
  split at e <;> cases e
  refine Keeps.trans ?_ (sweep_keeps (Keeps.fit (m := m) ?_))
  all_goals
    split
    · exact spend_keeps h ..
    cases e : m.list (b.drop 1)
    · exact .refl h
    simp only [Option.elim]
    split
    exacts [show_keeps h _ (List.mem_of_getElem? (list_some e)) .., close_keeps h _]
theorem settle_keeps (n : ℕ) (h : FitMemory p j m) (b : Bytes) : Keeps p j m (m.settle p n b).2 := by
  induction n generalizing m b with
  | zero => exact .refl h
  | succ n ih =>
    unfold Memory.settle
    split
    · exact .refl h
    cases e : m.entry p b
    · exact .refl h
    · exact (entry_keeps h e).trans (ih (entry_keeps h e).fit _)

/-- P' is P with the memory m. -/
def Same (P P' : Party) (m : Memory) : Prop :=
  P' = { P with signer := { P.signer with loads := m.loads }, stock := P'.stock, lists := P'.lists } ∧ memory P' = m
theorem Same.refl (P : Party) : Same P P (memory P) := ⟨rfl, rfl⟩
theorem Same.trans {P P' P'' : Party} (h : Same P P' m) (h' : Same P' P'' m') : Same P P'' m' := ⟨by rw [h'.1, h.1], h'.2⟩
theorem Same.signer {P P' : Party} (h : Same P P' m) : P'.signer = { P.signer with loads := m.loads } := by rw [h.1]
theorem Same.share {P P' : Party} (h : Same P P' m) : P'.signer.share = P.signer.share := by rw [h.1]
theorem FitSigner.fewer {s : Signer} (h : FitSigner s) {l : alloc.vec.Vec Load} (hl : l.val.Sublist s.loads.val) : FitSigner { s with loads := l } :=
  ⟨h.share, h.keys, h.layer, h.table, h.readers, hl.length_le.trans h.loads.1, fun x hx => h.loads.2 x (hl.subset hx)⟩
theorem Same.fit {P P' : Party} (h : Same P P' m) (hP : FitParty P)
    (hm : Keeps P.signer.share.group.profile P.signer.share.me.val (memory P) m) : With P P' m := by
  refine ⟨h.1, h.2, h.signer ▸ FitSigner.fewer hP.signer hm.loads, by rw [h.share, h.2]; exact hm.fit, fun B hB => ?_⟩
  have := hP.room B (by rw [h.1] at hB; exact hB)
  have e := hm.store
  have e' := hm.loads.length_le
  rw [← h.2] at e e'
  split <;> rename_i c <;> simp only [c, if_true, if_false] at this
  exacts [lt_of_le_of_lt e' this, lt_of_le_of_lt e this]
theorem With.same {P P' : Party} (h : With P P' m) : Same P P' m := ⟨h.1, h.2.1⟩
theorem With.after {P Q R : Party} (h : With P Q m) (h' : With Q R m') : With P R m' := ⟨by rw [h'.1, h.1], h'.2⟩
theorem With.refl {P : Party} (h : FitParty P) : With P P (memory P) := ⟨rfl, rfl, h⟩
theorem lists_at (P : Party) {i : ℕ} (h : i < P.lists.val.length) : (memory P).lists[i]? = some (opened P.lists.val[i]) := by
  simp [memory, h]
theorem lists_length (P : Party) : (memory P).lists.length = P.lists.val.length := by simp [memory]

end Refine.FrazilLarge.Holder
