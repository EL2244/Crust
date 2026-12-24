import Refine.Serac.Statement.Keygen
import Refine.Serac.Proof.Turns
import Refine.SeedEngine.Proof.Prime.Field
import Refine.NunatakCores.Proof.Keygen.Values
import Refine.Serac.Proof.Keys
/-! # Lists of residues, vectors end to end, and steps that keep the round -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
variable {α β W : Type} {r r' : run.Run}

/-! ## Residues modulo P -/
theorem holdsP_of {v : List U64} {l : List Fp} (hl : v.length = l.length) (h : ∀ i < l.length, IsP v[i]! l[i]!) : HoldsP v l := by
  refine ⟨redP_of fun i hi => (h i (hl ▸ hi)).1, List.ext_getElem (by simpa) fun i h1 h2 => ?_⟩
  have := (h i h2).2
  rwa [getElem!_pos v i (hl ▸ h2), getElem!_pos l i h2, ← List.getElem_map resP (h := h1)] at this
theorem _root_.Refine.Serac.Keygen.HoldsP.length {v : List U64} {l : List Fp} (h : HoldsP v l) : v.length = l.length := by simp [← h.2]
theorem _root_.Refine.Serac.Keygen.HoldsP.get {v : List U64} {l : List Fp} (h : HoldsP v l) (i : ℕ) : IsP v[i]! l[i]! := by
  refine ⟨redP_get h.1 i, ?_⟩
  rw [← h.2]
  by_cases c : i < v.length
  · rw [getElem!_pos v i c, getElem!_pos (v.map resP) i (by simpa), List.getElem_map]
  · rw [getElem!_neg v i c, getElem!_neg (v.map resP) i (by simpa using c)]; rfl
theorem _root_.Refine.Serac.Keygen.HoldsP.at {v : List U64} {l : List Fp} (h : HoldsP v l) {i : ℕ} (c : i < v.length) : IsP v[i] l[i]! := by
  have := h.get i; rwa [getElem!_pos v i c] at this
theorem holdsP_nats {v : List U64} {l : List Fp} (h : nats v = l.map ZMod.val) : HoldsP v l := by
  have hl : v.length = l.length := by simpa using congrArg List.length h
  refine holdsP_of hl fun i hi => ?_
  have : (v[i]'(by omega)).val = l[i].val := by simpa [nats] using List.getElem_of_eq h (i := i) (by simpa [hl] using hi)
  rw [getElem!_pos v i (by omega), getElem!_pos l i hi]
  have _ : NeZero wideP := ⟨wideP_pos.ne'⟩
  exact ⟨this ▸ ZMod.val_lt _, by rw [resP, this, ZMod.natCast_zmod_val]⟩
theorem nats_resP {v : List U64} (h : RedP v) : (v.map resP).map ZMod.val = nats v := by
  rw [List.map_map, nats]
  exact List.map_congr_left fun x hx => (isP_self (h x hx)).val.symm
theorem isP_one : IsP 1#u64 1 := by simpa using isP_of_val (a := 1#u64) (n := 1) rfl (by decide)
theorem isP_zero : IsP 0#u64 0 := by simpa using isP_of_val (a := 0#u64) (n := 0) rfl (by decide)
theorem holdsP_zeros (n : ℕ) : HoldsP (List.replicate n 0#u64) (List.replicate n 0) :=
  ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; decide, by simp [isP_zero.2]⟩
theorem get_map_range [Inhabited α] {n i : ℕ} (g : ℕ → α) (h : i < n) : ((List.range n).map g)[i]! = g i := by
  rw [getElem!_pos _ i (by simpa)]; simp
theorem get_set [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases c : j = i
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]
theorem digitsP_length {good : Fp → Prop} {point : ℕ → Fp} {l : List ℕ} {n : ℕ} {y : List Fp}
    (e : digitPointsP good point l n = .ok y) : y.length = n := by
  unfold digitPointsP at e
  split_ifs at e
  cases h : (List.range n).mapM (pick l n) <;> rw [h] at e <;> cases e
  have len : ∀ {a : List ℕ} {b : List ℕ}, a.mapM (pick l n) = some b → b.length = a.length := by
    intro a
    induction a with
    | nil => intro b h; cases h; rfl
    | cons x a ih =>
      intro b h
      rw [List.mapM_cons] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, hz, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      simp [ih hz]
  simpa using len h
theorem to_vec' {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec c s ⦃ v => v.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec c s fun x _ => h x)
  simp [e]

/-! ## Vectors end to end -/
/-- The calls on the items give these values, end to end. -/
inductive Cat (call : α → Result (Slice W)) : List α → List W → Prop
  | nil : Cat call [] []
  | cons {a s l rest} : call a = ok s → Cat call l rest → Cat call (a :: l) (s.val ++ rest)
/-- v holds the values of the first k items. -/
def Left (call : α → Result (Slice W)) (l : List α) (all : List W) (k : ℕ) (v : List W) : Prop := ∃ rest, v ++ rest = all ∧ Cat call (l.drop k) rest
theorem Cat.left {call : α → Result (Slice W)} {l all} (h : Cat call l all) : Left call l all 0 [] := ⟨all, rfl, h⟩
theorem Left.next {call : α → Result (Slice W)} {l all k v} (h : Left call l all k v) (hk : k < l.length) :
    ∃ s, call l[k] = ok s ∧ Left call l all (k + 1) (v ++ s.val) ∧ v.length + s.val.length ≤ all.length ∧ ∀ x ∈ s.val, x ∈ all := by
  obtain ⟨rest, rfl, h⟩ := h
  rw [List.drop_eq_getElem_cons hk] at h
  generalize l[k] = a at h
  generalize ht : l.drop (k + 1) = t at h
  cases h with
  | cons e h => exact ⟨_, e, ⟨_, List.append_assoc .., ht ▸ h⟩, by simp, fun x hx => by simp [hx]⟩
theorem Left.done {call : α → Result (Slice W)} {l all v} (h : Left call l all l.length v) : v = all := by
  obtain ⟨rest, rfl, h⟩ := h
  rw [List.drop_length] at h
  cases h; simp
/-- The words are good, and read as l. -/
def Has (good : W → Prop) (g : W → β) (v : List W) (l : List β) : Prop := (∀ x ∈ v, good x) ∧ v.map g = l
theorem reads_joined {l : List α} {read : α → Turn (List β)} {n} (h : ∀ a, Reads (read a)) : Reads (joined l read n) :=
  ((Reads.mapM fun a _ => h a).map _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem joined_cat {l : List α} {read : α → Turn (List β)} {n ys} {call : α → Result (Slice W)} {good : W → Prop} {g : W → β}
    (hr : ∀ a, Reads (read a)) (hc : ∀ a y, read a r = some (.ok y, r) → ∃ s, call a = ok s ∧ Has good g s.val y)
    (e : joined l read n r = some (.ok ys, r')) : ∃ all, Cat call l all ∧ Has good g all ys ∧ all.length = n := by
  obtain ⟨y, e1, e⟩ := ((Reads.mapM fun a _ => hr a).map _).bind e
  obtain ⟨hn, e⟩ := need_bind e
  cases pure_some e
  obtain ⟨parts, e2, rfl⟩ := map_value e1
  have f := mapM_reads (fun a _ => hr a) e2
  suffices h : ∃ all, Cat call l all ∧ Has good g all parts.flatten by
    obtain ⟨all, a, b⟩ := h
    exact ⟨all, a, b, by rw [← hn, ← b.2, List.length_map]⟩
  clear * - f hc
  induction f with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | cons h _ ih =>
    obtain ⟨s, a, b⟩ := hc _ _ h
    obtain ⟨all, c, d⟩ := ih
    exact ⟨_, .cons a c, fun x hx => (List.mem_append.1 hx).elim (b.1 x) (d.1 x), by rw [List.map_append, b.2, d.2, List.flatten_cons]⟩

/-! ## Reads with their calls -/
theorem read_point {f : store.Data × ℕ → Turn β} {w z} (e : (point w >>= f) r = some z) : ∃ x, point w r = some (.ok x, r) ∧ f x r = some z :=
  (reads_point w).bind e
theorem wide_primes {w y} (e : (point w >>= primes) r = some (.ok y, r')) : ∃ s, run.Run.wide r w = ok s ∧ HoldsP s.val y ∧ 0 < y.length ∧ y.length < 2 ^ 32 := by
  obtain ⟨x, a, b⟩ := (reads_point w).bind e
  obtain ⟨v, c, d1, d2, d3, d4, rfl⟩ := primes_some b
  exact ⟨_, wide_eq a c, by simpa using ⟨d4, rfl⟩, by simp; omega, by simp; omega⟩
theorem told_primes {u y} (e : (told u >>= primes) r = some (.ok y, r')) :
    ∃ s, run.Run.public_wide r u = ok s ∧ HoldsP s.val y ∧ 0 < y.length ∧ y.length < 2 ^ 32 := by
  obtain ⟨x, a, b⟩ := (reads_told u).bind e
  obtain ⟨v, c, d1, d2, d3, d4, rfl⟩ := primes_some b
  exact ⟨_, public_wide_eq a c, by simpa using ⟨d4, rfl⟩, by simp; omega, by simp; omega⟩
/-- A read of residues modulo P at a wire, or of a public vector, before the rest of a turn. -/
theorem wide_bind {w z} {k : List Fp → Turn β} (e : (point w >>= fun x => primes x >>= k) r = some z) :
    ∃ s y, run.Run.wide r w = ok s ∧ HoldsP s.val y ∧ 0 < y.length ∧ y.length < 2 ^ 32 ∧ k y r = some z := by
  rw [← bind_assoc] at e
  obtain ⟨y, a, b⟩ := ((reads_point w).then reads_primes).bind e
  obtain ⟨s, c, d⟩ := wide_primes a
  exact ⟨s, y, c, d.1, d.2.1, d.2.2, b⟩
theorem told_bind {u z} {k : List Fp → Turn β} (e : (told u >>= fun x => primes x >>= k) r = some z) :
    ∃ s y, run.Run.public_wide r u = ok s ∧ HoldsP s.val y ∧ 0 < y.length ∧ y.length < 2 ^ 32 ∧ k y r = some z := by
  rw [← bind_assoc] at e
  obtain ⟨y, a, b⟩ := ((reads_told u).then reads_primes).bind e
  obtain ⟨s, c, d⟩ := told_primes a
  exact ⟨s, y, c, d.1, d.2.1, d.2.2, b⟩
/-- r' differs from r in points alone. -/
def Moved (r r' : run.Run) : Prop := ∃ v, r' = { r with store.points := v }
theorem Moved.refl (r : run.Run) : Moved r r := ⟨_, rfl⟩
theorem Moved.trans {a b c : run.Run} (h : Moved a b) (h' : Moved b c) : Moved a c := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem Moved.done (h : Moved r r') : r'.done = r.done := by obtain ⟨_, rfl⟩ := h; rfl
theorem Moved.told (h : Moved r r') (u : Public) : run.Run.public_wide r' u = run.Run.public_wide r u := by obtain ⟨_, rfl⟩ := h; rfl
theorem give_moved {w ring c d z} (h : give w ring c d r = some z) : z.1 = .ok () ∧ Moved r z.2 := by
  rw [(give_some h).1]; exact ⟨rfl, _, rfl⟩
/-- A gift of residues modulo P before the rest of a turn. -/
theorem primes_bind {w y z} {k : Unit → Turn β} (e : (givePrimes w y >>= k) r = some z) : ∃ s, givePrimes w y r = some (.ok (), s) ∧ Moved r s ∧
    (∀ v : alloc.vec.Vec U64, HoldsP v.val y → run.Run.give_primes r w v = ok s) ∧ k () s = some z := by
  obtain ⟨a, s, h1, h2⟩ := (calm_givePrimes w y).bind e
  exact ⟨s, h1, (give_moved h1).2, fun v h => give_primes_eq h1 v h.1 h.2, h2⟩

end Refine.Serac.Proof.Keygen
