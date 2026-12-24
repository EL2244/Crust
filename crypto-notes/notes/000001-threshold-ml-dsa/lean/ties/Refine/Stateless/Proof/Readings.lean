import Refine.Stateless.Proof.Listing
import Refine.Stateless.Statement.Relay
import Refine.Nunatak.Proof.Bits
import Common.Tools.Encoding
/-! # Facts on bytes: honest messages read back, and codes fix their facts -/
noncomputable section
namespace Refine.Stateless
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (bitsAt tagBytes residuesAt)
open nunatak_stateless (Abort)

/-! ## Claims -/

theorem poly_lawful : LawfulBEq Poly where
  rfl := by intro a; revert a; decide
  eq_of_beq := by intro a b; revert a b; decide
theorem poly_place {ps : List Poly} {p : Poly} (hp : p ∈ ps) : ∃ h : ps.idxOf p < ps.length, ps[ps.idxOf p] = p :=
  haveI := poly_lawful
  ⟨List.idxOf_lt_length_of_mem hp, List.getElem_idxOf _⟩

theorem number_drop (x : Bytes) (a : ℕ) : number (x.drop a) = number x / 256 ^ a := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    cases x with
    | nil => simp [number]
    | cons y x =>
      rw [List.drop_succ_cons, ih, number_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt y.isLt, zero_add]
/-- A value after j values that fill a bytes is a value of the rest. -/
theorem bitsAt_skip {b a j : ℕ} (h : 8 * a = b * j) (x : Bytes) (i : ℕ) : bitsAt b x 0 (j + i) = bitsAt b (x.drop a) 0 i := by
  unfold bitsAt
  rw [List.drop_zero, List.drop_zero, number_drop, Nat.div_div_eq_div_mul, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, h,
    ← pow_add, Nat.mul_add]
theorem cut_append {n : ℕ} (x y : Bytes) (h : x.length = n) : cut n (x ++ y) = some (x, y) := by
  subst h; simp [cut]
theorem tagBytes_length (τ : Tag) : (tagBytes τ).length = 27 := by simp [tagBytes, bitPack_length]
theorem values_length (ps : List Poly) (v : Polys) :
    (ps.flatMap fun p => bitPack 23 fun k => (v p k).val).length = 736 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, List.length_append, ih, bitPack_length, List.length_cons]; omega
theorem claimBytes_length (ps : List Poly) (v : Polys) (τ : Tag) : (claimBytes ps v τ).length = 736 * ps.length + 27 := by
  rw [claimBytes, List.length_append, values_length, tagBytes_length]
theorem bitsAt_values (v : Polys) (k : Fin 256) : ∀ (ps : List Poly) (m : ℕ) (hm : m < ps.length),
    bitsAt 23 (ps.flatMap fun p => bitPack 23 fun k => (v p k).val) 0 (256 * m + k) = (v ps[m] k).val
  | p :: ps, 0, _ => by
    have := Nunatak.bitsAt_pack (b := 23) [] (ps.flatMap fun p => bitPack 23 fun k => (v p k).val)
      (fun k : Fin 256 => (v p k).val) 0 rfl (fun i => lt_of_lt_of_le (ZMod.val_lt _) (by norm_num [q])) (by norm_num) k
    simpa using this
  | p :: ps, m + 1, hm => by
    rw [show 256 * (m + 1) + k.val = 256 + (256 * m + k) by ring, bitsAt_skip (a := 736) (by norm_num), List.flatMap_cons,
      List.drop_left' (by rw [bitPack_length]), bitsAt_values v k ps m (by simpa using hm)]
    rfl
/-- The claim that bytes of these values and this tag name. -/
def claimOn (ps : List Poly) (v : Polys) (τ : Tag) : Claim := ⟨ps.toFinset, fun p => if p ∈ ps then v p else 0, τ⟩
theorem readClaim_parts (ps : List Poly) (w y x : Bytes) (τ : Tag) (hw : w.length = 736 * ps.length) (ht : y.length = 27)
    (tag : residuesAt 24 9 y 0 = some τ) (small : ∀ j < 256 * ps.length, bitsAt 23 w 0 j < q) :
    readClaim ps (w ++ (y ++ x)) =
      some (⟨ps.toFinset, fun p k => if p ∈ ps then (bitsAt 23 w 0 (256 * ps.idxOf p + k) : Fq) else 0, τ⟩, x) := by
  unfold readClaim
  rw [cut_append _ _ hw]
  show (cut 27 (y ++ x)).bind _ = _
  rw [cut_append _ _ ht]
  show (residuesAt 24 9 y 0).bind _ = _
  rw [tag]
  exact if_pos small
theorem readClaim_bytes (ps : List Poly) (v : Polys) (τ : Tag) (x : Bytes) :
    readClaim ps (claimBytes ps v τ ++ x) = some (claimOn ps v τ, x) := by
  have tag : residuesAt 24 9 (tagBytes τ) 0 = some τ := by
    simpa [tagBytes] using Nunatak.residuesAt_pack (b := 24) [] [] τ 0 rfl (by norm_num [q]) (by norm_num)
  have small : ∀ j < 256 * ps.length, bitsAt 23 (ps.flatMap fun p => bitPack 23 fun k => (v p k).val) 0 j < q := fun j hj => by
    have := bitsAt_values v ⟨j % 256, Nat.mod_lt _ (by norm_num)⟩ ps (j / 256) (by omega)
    rw [show 256 * (j / 256) + j % 256 = j from Nat.div_add_mod j 256] at this
    rw [this]; exact ZMod.val_lt _
  have val : (fun (p : Poly) (k : Fin 256) => if p ∈ ps then
      (bitsAt 23 (ps.flatMap fun p => bitPack 23 fun k => (v p k).val) 0 (256 * ps.idxOf p + k) : Fq) else 0) =
      fun p => if p ∈ ps then v p else 0 := by
    funext p k
    by_cases hp : p ∈ ps
    · obtain ⟨h1, h2⟩ := poly_place hp
      rw [if_pos hp, if_pos hp, bitsAt_values v k ps _ h1, h2, ZMod.natCast_zmod_val]
    · rw [if_neg hp, if_neg hp, Pi.zero_apply]
  rw [claimBytes, List.append_assoc, readClaim_parts ps _ _ x τ (values_length ps v) (tagBytes_length τ) tag small, val, claimOn]
/-- What a reading of a claim leaves, and what it names. -/
theorem readClaim_some {ps : List Poly} {x y : Bytes} {cl : Claim} (h : readClaim ps x = some (cl, y)) :
    cl.ps = ps.toFinset ∧ (∀ p ∉ ps, cl.val p = 0) ∧ y = x.drop (736 * ps.length + 27) ∧ 736 * ps.length + 27 ≤ x.length := by
  simp only [readClaim, cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
  obtain ⟨_, ⟨h1, e1⟩, _, ⟨h2, e2⟩, τ, -, -, e⟩ := h
  cases e1; cases e2; cases e
  refine ⟨rfl, fun p hp => funext fun k => if_neg hp, by simp, ?_⟩
  simp only [List.length_drop] at h2; omega

theorem number_le4 (a : Index) : number (le 4 a.val) = a.val ∧ (le 4 a.val).length = 4 :=
  ⟨by rw [number_le, Nat.mod_eq_of_lt (lt_trans a.isLt (by norm_num))], le_length _ _⟩
/-- The dither and the masks of a release stand after its claim. -/
theorem release_bits (v : Polys) (τ : Tag) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) (hm : ∀ j, m j < 256) (y : Bytes) :
    let x := claimBytes highs v τ ++ (bitPack 3 (fun j => (u j).val) ++ (bitPack 8 m ++ y))
    5467 ≤ x.length ∧ (∀ j : Fin (5 * 256), (bitsAt 3 x 3707 j : ZMod 8) = u j ∧ bitsAt 8 x 4187 j = m j) ∧
      (bitPack 3 (fun j => (u j).val) ++ (bitPack 8 m ++ y)).drop 1760 = y := by
  have len : (claimBytes highs v τ).length = 3707 := by rw [claimBytes_length]; rfl
  have l3 : (bitPack 3 fun k => (u k).val).length = 480 := by rw [bitPack_length]
  have l8 : (bitPack 8 m).length = 1280 := by rw [bitPack_length]
  refine ⟨by simp only [List.length_append, len, l3, l8]; omega, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [Nunatak.bitsAt_pack _ _ _ _ len (fun i => ZMod.val_lt _) (by norm_num), ZMod.natCast_zmod_val]
  · rw [← List.append_assoc, Nunatak.bitsAt_pack _ _ _ _ (by rw [List.length_append, len, l3]) hm (by norm_num)]
  · rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, l3, l8])]

/-! ## Valid sessions, in the forms that the proofs on the relay read -/

theorem listed_sorted {s : Listing} (h : s.Valid) : s.listed.Pairwise fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 :=
  h.listed_sorted
theorem listed_nodup {s : Listing} (h : s.Valid) : s.listed.Nodup := h.listed_nodup
theorem lists_iff {s : Listing} (h : s.Valid) {i : Item} : s.model.Lists i ↔ i ∈ s.listed := h.lists_iff
theorem items_isSome {s : Listing} (h : s.Valid) (ν : Index) : (s.model.items ν).isSome ↔ ν ∈ s.listed.map (·.1) := by
  rw [← h.mem_dedup, List.mem_dedup]
theorem items_last {s : Listing} (h : s.Valid) (ν : Index) :
    ∀ r ∈ s.model.items ν, 1024 ≤ r.2 ↔ (ν, (1023 : Index)) ∈ s.listed := fun _ hr => h.last_iff hr

/-! ## Readings of honest messages -/

theorem entry_bytes (i : Item) (ps : List Poly) (test : Test) (v : Polys) (τ : Tag) (x : Bytes) (rest : Bytes → Reading) :
    entry i ps test (claimBytes ps v τ ++ x) rest = (⟨i, claimOn ps v τ, test⟩ :: (rest x).1, (rest x).2) := by
  rw [entry, readClaim_bytes]
theorem entry_twice (i : Item) (ps ps' : List Poly) (t t' : Test) (v v' : Polys) (τ τ' : Tag) (x : Bytes) (r : Bytes → Reading) :
    entry i ps t (claimBytes ps v τ ++ (claimBytes ps' v' τ' ++ x)) (fun z => entry i ps' t' z r) =
      (⟨i, claimOn ps v τ, t⟩ :: ⟨i, claimOn ps' v' τ', t'⟩ :: (r x).1, (r x).2) := by
  simp only [entry_bytes]
theorem read6_bytes (v : Item → Polys) (τ : Item → Tag) (l : List Item) :
    read6 l (l.flatMap fun i => claimBytes lows (v i) (τ i)) = (l.map fun i => ⟨i, claimOn lows (v i) (τ i), .none⟩, none) := by
  induction l with
  | nil => simp [read6, close]
  | cons i l ih => rw [read6, List.flatMap_cons, entry_bytes, ih]; rfl
section Seven
variable {i : Item} {l : List Item} {opened : List Index}
theorem read7_skip (h : i.1 ∈ opened) (x : Bytes) : read7 (i :: l) opened x = read7 l opened x := by
  rw [read7.eq_def]; exact if_pos h
variable (h : i.1 ∉ opened) (v v' : Polys) (τ τ' : Tag) (x : Bytes)
include h
theorem read7_window (p : Fin 6) : read7 (i :: l) opened (0 :: p.castLE (by norm_num) :: (claimBytes [.inr p] v τ ++ x)) =
    (⟨i, claimOn [.inr p] v τ, .window⟩ :: (read7 l opened x).1, (read7 l opened x).2) := by
  rw [read7, if_neg h]
  exact (dif_pos p.isLt).trans (entry_bytes ..)
theorem read7_low : read7 (i :: l) opened (1 :: (claimBytes lows v τ ++ x)) =
    (⟨i, claimOn lows v τ, .low⟩ :: (read7 l opened x).1, (read7 l opened x).2) := by
  rw [read7, if_neg h]
  exact entry_bytes ..
theorem read7_pass : read7 (i :: l) opened (2 :: (claimBytes lows v τ ++ (claimBytes highs v' τ' ++ x))) =
    (⟨i, claimOn lows v τ, .pass⟩ :: ⟨i, claimOn highs v' τ', .none⟩ :: (read7 l (i.1 :: opened) x).1,
      (read7 l (i.1 :: opened) x).2) := by
  have two (y : Bytes) : read7 (i :: l) opened (2 :: y) =
      entry i lows .pass y fun z => entry i highs .none z (read7 l (i.1 :: opened)) := by rw [read7, if_neg h]
  exact (two _).trans (entry_twice ..)
end Seven
section Eight
variable {passes : Index → Option Index} {last : Index → Prop} {ν a : Index} {l : List Index} {free : Bool}
theorem read8_zero (h : ¬ (free = true ∧ passes ν ≠ none)) (x : Bytes) : read8 passes last (ν :: l) free (0 :: x) =
    read8 passes last l (free && decide (last ν ∧ passes ν = none)) x := by
  rw [read8, if_pos rfl, if_neg h]
variable (h : passes ν = some a) (v : Polys) (τ : Tag) (x : Bytes)
include h
omit h in
theorem number_index (a : Index) : number (le 4 a.val) = a.val := by
  rw [number_le, Nat.mod_eq_of_lt (lt_trans a.isLt (by norm_num))]
theorem read8_resp (p : Fin 5) :
    read8 passes last (ν :: l) free (1 :: (le 4 a.val ++ p.castLE (by norm_num) :: (claimBytes [.inl p] v τ ++ x))) =
    (⟨(ν, a), claimOn [.inl p] v τ, .resp⟩ :: (read8 passes last l free x).1, (read8 passes last l free x).2) := by
  rw [read8, if_neg (by decide), cut_append _ _ (le_length 4 _), h]
  simp only [number_index, ne_eq, not_true, if_false, if_true]
  exact (dif_pos p.isLt).trans (entry_bytes ..)
theorem read8_final (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) (hm : ∀ k, m k < 256) :
    read8 passes last (ν :: l) true (2 :: (le 4 a.val ++
      (claimBytes highs v τ ++ (bitPack 3 (fun k => (u k).val) ++ (bitPack 8 m ++ x))))) =
    (⟨(ν, a), claimOn highs v τ, .final u m⟩ :: (read8 passes last l false x).1, (read8 passes last l false x).2) := by
  have len : (claimBytes highs v τ).length = 3707 := by rw [claimBytes_length]; rfl
  have l3 : (bitPack 3 fun k => (u k).val).length = 480 := by rw [bitPack_length]
  have l8 : (bitPack 8 m).length = 1280 := by rw [bitPack_length]
  have e3 : (fun j : Fin (5 * 256) => (bitsAt 3 (claimBytes highs v τ ++ (bitPack 3 (fun k => (u k).val) ++
      (bitPack 8 m ++ x))) 3707 j : ZMod 8)) = u := funext fun j => by
    rw [Nunatak.bitsAt_pack _ _ _ _ len (fun i => ZMod.val_lt _) (by norm_num), ZMod.natCast_zmod_val]
  have e8 : (fun j : Fin (5 * 256) => bitsAt 8 (claimBytes highs v τ ++ (bitPack 3 (fun k => (u k).val) ++
      (bitPack 8 m ++ x))) 4187 j) = m := funext fun j => by
    rw [← List.append_assoc, Nunatak.bitsAt_pack _ _ _ _ (by rw [List.length_append, len, l3]) hm (by norm_num)]
  have rest : (bitPack 3 (fun k => (u k).val) ++ (bitPack 8 m ++ x)).drop 1760 = x := by
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, l3, l8])]
  rw [read8, if_neg (by decide), cut_append _ _ (le_length 4 _), h]
  simp only [number_index, ne_eq, not_true, if_false]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by simp only [List.length_append, len, l3, l8]; omega), entry_bytes,
    e3, e8, rest]
end Eight

/-! ## Facts -/

/-- The numbers of the fact fit four bytes, as those of each fact that is read or reported do. -/
def Told.Small : Told → Prop
  | .rounding ν _ | .high ν => ν < 2 ^ 32
  | .low ν a => ν < 2 ^ 32 ∧ a < 2 ^ 32
theorem Told.bytes_inj {f g : Told} (hf : f.Small) (hg : g.Small) (h : f.bytes = g.bytes) : f = g := by
  cases f <;> cases g <;> simp only [Told.bytes, List.cons.injEq] at h <;> obtain ⟨h0, h⟩ := h <;>
    try exact absurd h0 (by decide)
  · obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have := bitPack_inj (b := 3) (by norm_num) (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) h2
    rw [Nunatak.le_inj hf hg h1, funext fun i => ZMod.val_injective _ (congrFun this i)]
  · obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [Nunatak.le_inj hf.1 hg.1 h1, Nunatak.le_inj hf.2 hg.2 h2]
  · rw [Nunatak.le_inj hf hg h]
/-- The input of a cookie fixes μ and the fact. -/
theorem Seals.code_inj (Z : Seals) {mu mu' : Bytes} {f g : Told} (hm : mu.length = mu'.length) (hf : f.Small) (hg : g.Small)
    (h : Z.code mu f = Z.code mu' g) : mu = mu' ∧ f = g := by
  simp only [Seals.code, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h1, h⟩ := List.append_inj h hm
  exact ⟨h1, Told.bytes_inj hf hg (List.append_inj h (by simp)).2⟩
theorem failed_small (i : Item) : ∀ f ∈ failed i, f.Small := by
  have h1 := i.1.isLt; have h2 := i.2.isLt
  intro f hf
  unfold failed at hf
  split at hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl <;> simp only [Told.Small] <;> omega
  · subst hf; simp only [Told.Small]; omega

/-! ## Caps that a request keeps -/

theorem run_bind {α β : Type} {r : Reader α} {f : α → Reader β} {x y : Bytes} {b : β} (h : (r >>= f).run x = some (b, y)) :
    ∃ a z, r.run x = some (a, z) ∧ (f a).run z = some (b, y) := by
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, z⟩, h1, h2⟩ := h
  exact ⟨a, z, h1, h2⟩
theorem take_length {n : ℕ} {x y a : Bytes} (h : (take n).run x = some (a, y)) : a.length = n := by
  have h : cut n x = some (a, y) := h
  simp only [cut, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, -⟩ := h
  simpa using h1
theorem word_lt {x y : Bytes} {n : ℕ} (h : word.run x = some (n, y)) : n < 2 ^ 32 := by
  rw [word, ← bind_pure_comp] at h
  obtain ⟨a, z, h1, h2⟩ := run_bind h
  cases h2
  have := number_lt a
  rwa [take_length h1] at this
theorem string_le {cap : ℕ} {x y a : Bytes} (h : (string cap).run x = some (a, y)) : a.length ≤ cap := by
  obtain ⟨n, z, -, h2⟩ := run_bind h
  split at h2
  · cases h2
  · rw [take_length h2]; omega
theorem mapM_all {α β : Type} {r : Reader α} {P : α → Prop} (hr : ∀ x y a, r.run x = some (a, y) → P a) :
    ∀ (l : List β) {x y : Bytes} {m : List α}, (l.mapM fun _ => r).run x = some (m, y) → m.length = l.length ∧ ∀ a ∈ m, P a
  | [], _, _, _, h => by cases h; simp
  | _ :: l, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, z, h1, h⟩ := run_bind h
    obtain ⟨m, w, h2, h⟩ := run_bind h
    cases h
    have := mapM_all hr l h2
    exact ⟨by simp [this.1], List.forall_mem_cons.2 ⟨hr _ _ _ h1, this.2⟩⟩
theorem times_all {α : Type} {cap : ℕ} {r : Reader α} {P : α → Prop} (hr : ∀ x y a, r.run x = some (a, y) → P a)
    {x y : Bytes} {m : List α} (h : (times cap r).run x = some (m, y)) : m.length ≤ cap ∧ ∀ a ∈ m, P a := by
  obtain ⟨n, z, -, h2⟩ := run_bind h
  split at h2
  · cases h2
  · have := mapM_all hr _ h2
    exact ⟨by rw [this.1, List.length_range]; omega, this.2⟩
theorem readTold_small {x y : Bytes} {f : Told} (h : readTold.run x = some (f, y)) : f.Small := by
  obtain ⟨k, _, -, h⟩ := run_bind h
  obtain ⟨ν, _, hν, h⟩ := run_bind h
  have hν' := word_lt hν
  split at h
  · rw [← bind_pure_comp] at h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h; exact hν'
  · rw [← bind_pure_comp] at h; obtain ⟨_, _, ha, h⟩ := run_bind h; cases h; exact ⟨hν', word_lt ha⟩
  · cases h; exact hν'
  · cases h
theorem readOffered_small (x y : Bytes) (o : Offered) (h : readOffered.run x = some (o, y)) : o.fact.Small := by
  obtain ⟨f, _, hf, h⟩ := run_bind h
  obtain ⟨k, _, -, h⟩ := run_bind h
  have hf := readTold_small hf
  split at h
  · rw [← bind_pure_comp] at h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h; exact hf
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h; exact hf
  · cases h
theorem whole_some {α : Type} {r : Reader α} {x : Bytes} {a : α} (h : whole r x = some a) : r.run x = some (a, []) := by
  simp only [whole, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨b, y⟩, h1, rfl, rfl⟩ := h
  exact h1
theorem readSession_msg {x y : Bytes} {s : Listing} (h : readSession.run x = some (s, y)) : s.msg.length ≤ 2 ^ 16 := by
  obtain ⟨b, z, -, h⟩ := run_bind h
  have h : whole readListing b = some s := by
    cases e : whole readListing b with
    | none => rw [e] at h; cases h
    | some a => rw [e] at h; cases h; rfl
  obtain ⟨k, _, -, h⟩ := run_bind (whole_some h)
  split at h
  · cases h
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h
    obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨m, _, hm, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h
    cases h; exact string_le hm
/-- A request Start that is read keeps the caps on its message and its facts. -/
theorem readAsked_start {x : Bytes} {s : Listing} {l : List Offered} (h : readAsked x = some (.start s l)) :
    s.msg.length ≤ 2 ^ 16 ∧ l.length ≤ 5120 ∧ ∀ o ∈ l, o.fact.Small := by
  obtain ⟨_, _, -, h⟩ := run_bind (whole_some h)
  obtain ⟨k, _, -, h⟩ := run_bind h
  split at h
  · obtain ⟨_, _, hs, h⟩ := run_bind h
    obtain ⟨_, _, hl, h⟩ := run_bind h
    cases h
    exact ⟨readSession_msg hs, times_all readOffered_small hl⟩
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h
  · obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; obtain ⟨_, _, -, h⟩ := run_bind h; cases h
  · cases h

end Refine.Stateless
