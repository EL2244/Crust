import Refine.OutsideTables.Proof.Sums.Base
import Refine.OutsideTables.Proof.Fitting.Rows
import Refine.OutsideTables.Proof.Keys.Macs
/-! # An honest hand-off, part by part -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open Refine.Frazil (chunk)

theorem partOf_flatten (l : List Bytes) {k : ℕ} (hk : k < l.length) : partOf (l.map List.length) l.flatten k = l[k]! := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero => simp [partOf, piece]
    | succ k =>
      have := ih (k := k) (by simpa using hk)
      simp only [partOf, piece, List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons, List.getElem!_cons_succ] at this ⊢
      rwa [← List.drop_drop, List.drop_left]
theorem flat_get {α : Type} [Inhabited α] (f : ℕ → List α) {w : ℕ} {n y i : ℕ} (hf : ∀ y < n, (f y).length = w) (hy : y < n) (hi : i < w) :
    ((List.range n).flatMap f)[w * y + i]! = (f y)[i]! ∧ ((List.range n).flatMap f).length = w * n := by
  have len (n) (hf : ∀ y < n, (f y).length = w) : ((List.range n).flatMap f).length = w * n := by
    rw [List.length_flatMap, List.map_congr_left fun y hy => hf y (List.mem_range.1 hy)]; simp [mul_comm]
  refine ⟨?_, len n hf⟩
  induction n with
  | zero => omega
  | succ n ih =>
    have l := len n fun y hy => hf y (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with c | rfl
    · have := Nat.mul_le_mul_left w (show y + 1 ≤ n from c)
      rw [Nat.mul_succ] at this
      rw [← ih (fun y hy => hf y (by omega)) c, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD]
theorem mapM_some {β : Type} [Inhabited β] {f : ℕ → Option β} : ∀ {n : ℕ} {l}, (List.range n).mapM f = some l →
    ∃ g : ℕ → β, l = (List.range n).map g ∧ ∀ i < n, f i = some (g i) := by
  intro n l h
  have all : ∀ i < n, f i = some ((f i).getD default) := fun i hi => by
    cases e : f i with
    | none => rw [Take.mapM_none f _ (List.mem_range.2 hi) e] at h; cases h
    | some x => rfl
  exact ⟨fun i => (f i).getD default, Option.some.inj (h.symm.trans (mapM_range all)), all⟩
theorem chunk_at {O : List ℕ} {f : ℕ → Bytes} {w a : ℕ} (hf : ∀ x ∈ O, (f x).length = w) (ha : a ∈ O) : chunk w (O.flatMap f) (O.idxOf a) = f a := by
  induction O with
  | nil => cases ha
  | cons x O ih =>
    rw [List.flatMap_cons, chunk]
    by_cases c : x = a
    · subst c; rw [List.idxOf_cons_self, Nat.mul_zero, List.drop_zero, List.take_left' (hf x ha)]
    · rw [List.idxOf_cons_ne _ c, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf x (by simp))]
      exact ih (fun y hy => hf y (by simp [hy])) ((List.mem_cons.1 ha).resolve_left (Ne.symm c))
theorem pack_len (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := pack_length' w l
theorem residues_len {m : ℕ} (n : ℕ) (x : ℕ → ZMod m) : (residues n x).length = n := by rw [residues, List.length_map, List.length_range]
theorem row_length {sh layer O' z v l x b} (h : row sh layer O' z v l x = some b) : b.length = valLen l := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact valBytes_len ..

/-- The five parts that helper a sends for attempt y, and its commitments. -/
structure SentAttempt (sh : key.Share) (layer : List Bytes) (O' : List ℕ) (m : batch.Made) (y : ℕ) (l : List Bytes) (s : Bytes) : Prop where
  lens : l.map List.length = attemptLens (pro sh) m.order sh.me.val y ∧ s.length = ifIn sh.me.val (keepersOf (pro sh) m.order.turn.val y) 64
  digits : sh.me.val ∈ makersOf (pro sh) 1 m.order.turn.val y → (unpack (pro sh).digits.val 1536 l[0]!).isSome
  long : sh.me.val ∈ makersOf (pro sh) 0 m.order.turn.val y → (unpackQ 1280 l[1]!).isSome
  wires : sh.me.val ∈ sendersOf (pro sh) m.order.turn.val y →
    row sh layer O' (.hand (itemOf m 0 y)) (0, 1) (rows (pro sh), 0) (packedSecond sh m y) = some l[2]!
  products : row sh layer O' (.hand (itemOf m 0 y)) (2, 3) (4 * rows (pro sh), 0) (packedLocked sh m y) = some l[3]!
  wrap : sh.me.val ∈ keepersOf (pro sh) m.order.turn.val y → (readVals (0, 2 * keepers (pro sh)) l[4]!).isSome
theorem maker_parts {sh layer O' m fresh y κ b} (e : makerBytes sh layer O' m fresh y κ = some b) : ∃ d z, b = d ++ z ∧
    d.length = 192 * (pro sh).digits.val ∧ (unpack (pro sh).digits.val 1536 d).isSome ∧ z.length = ifIn sh.me.val (makersOf (pro sh) 0 m.order.turn.val y) 3680 ∧
    (sh.me.val ∈ makersOf (pro sh) 0 m.order.turn.val y → (unpackQ 1280 z).isSome) := by
  have digits (d : ℕ → Fq) : let x := pack (pro sh).digits.val ((residues 1536 d).map fun d => 2 ^ (pro sh).digits.val * d / q)
      x.length = 192 * (pro sh).digits.val ∧ (unpack (pro sh).digits.val 1536 x).isSome := by
    intro x
    have := Batch.Proof.Codes.unpack_pack (w := (pro sh).digits.val) (l := (residues 1536 d).map fun d => 2 ^ (pro sh).digits.val * d / q) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm q]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Nat.two_pow_pos _))
    rw [List.length_map, residues_len] at this
    exact ⟨by rw [pack_len, List.length_map, residues_len]; omega, by rw [this]; rfl⟩
  simp only [makerBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at e
  obtain ⟨pad, -, e⟩ := e
  split at e <;> rename_i wide
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨pad', -, e⟩ := e
    have : ∃ (d v : ℕ → Fq), b = pack (pro sh).digits.val ((residues 1536 d).map fun d => 2 ^ (pro sh).digits.val * d / q) ++ pack 23 (residues 1280 v) := by
      split at e <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
      · obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact ⟨_, _, rfl⟩
      · obtain ⟨_, -, rfl⟩ := e; exact ⟨_, _, rfl⟩
    obtain ⟨d, v, rfl⟩ := this
    have := Batch.Proof.Codes.unpackQ_pack (l := residues 1280 v) fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact ZMod.val_lt _
    rw [residues_len] at this
    exact ⟨_, _, rfl, (digits _).1, (digits _).2, by rw [pack_len, residues_len, ifIn, if_pos wide], fun _ => by rw [this]; rfl⟩
  · cases e
    exact ⟨_, [], (List.append_nil _).symm, (digits _).1, (digits _).2, by rw [ifIn, if_neg wide]; rfl, fun c => absurd c wide⟩
theorem row_read {sh layer O' z v l x b} (h : row sh layer O' z v l x = some b) : ∃ r w, total O' (fun j => pairOf layer[j]! z v sh.me.val j l.1) = some r ∧
    readVals l b = some w ∧ (∀ i < l.1, w.1 i = (x - r).1 i) ∧ ∀ i < l.2, w.2 i = (x - r).2 i := by
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w, hw, a, b⟩ := read_written l (x - r)
  exact ⟨r, w, e, hw, a, b⟩
theorem ite_part {c : Prop} [Decidable c] {o : Option Bytes} {b : Bytes} (h : (if c then o else some []) = some b) : (c → o = some b) ∧ (¬ c → b = []) :=
  ⟨fun d => by rwa [if_pos d] at h, fun d => by rw [if_neg d] at h; exact (Option.some.inj h).symm⟩
theorem ifIn_of {a O n} {b : Bytes} (h : a ∈ O → b.length = n) (h' : a ∉ O → b = []) : b.length = ifIn a O n := by
  unfold ifIn; split
  exacts [h ‹_›, by rw [h' ‹_›]; rfl]
theorem attemptBytes_eq (sh layer O' m fresh y) : attemptBytes sh layer O' m fresh y =
    let p := pro sh; let x := itemOf m 0 y; let τ := m.order.turn.val; let a := sh.me.val
    (total (if a ∈ keepersOf p τ y then O' else []) fun j => tokenOf layer[j]! x a j).bind fun κ =>
    (if a ∈ makersOf p 1 τ y then makerBytes sh layer O' m fresh y κ else some []).bind fun terms =>
    (if a ∈ sendersOf p τ y then row sh layer O' (.hand x) (0, 1) (rows p, 0) (packedSecond sh m y) else some []).bind fun wires =>
    (row sh layer O' (.hand x) (2, 3) (4 * rows p, 0) (packedLocked sh m y)).bind fun products =>
    (if a ∈ keepersOf p τ y then row sh layer O' (.hand x) (9, 9) (0, 2 * keepers p) (0, drawK (wrapTape (kidOf sh) x a κ.1) 0) else some []).bind fun wrap =>
    some (terms ++ wires ++ products ++ wrap,
      if a ∈ keepersOf p τ y then showing (kidOf sh) x a 0 (κ.2 0) ++ showing (kidOf sh) x a 1 (κ.2 1) else []) := by
  refine congrArg (Option.bind _) (funext fun κ => ?_)
  split_ifs <;> rfl
theorem attempt_parts {sh layer O' m fresh y x} (h : Row (pro sh)) (e : attemptBytes sh layer O' m fresh y = some x) :
    ∃ l, x.1 = l.flatten ∧ SentAttempt sh layer O' m y l x.2 := by
  have z := sizes h
  simp only [attemptBytes_eq, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨κ, -, t, e0, w, e1, pr, e2, wr, e3, rfl⟩ := e
  replace e0 := ite_part e0; replace e1 := ite_part e1; replace e3 := ite_part e3
  have sub : sh.me.val ∈ makersOf (pro sh) 0 m.order.turn.val y → sh.me.val ∈ makersOf (pro sh) 1 m.order.turn.val y := fun c => by
    rw [makersOf, ← arc_take _ (c := makers (pro sh) 1) (by omega)] at c; exact List.mem_of_mem_take c
  obtain ⟨d, u, rfl, l0, r0, l1, r1⟩ : ∃ d u, t = d ++ u ∧ d.length = ifIn sh.me.val (makersOf (pro sh) 1 m.order.turn.val y) (192 * (pro sh).digits.val) ∧
      (sh.me.val ∈ makersOf (pro sh) 1 m.order.turn.val y → (unpack (pro sh).digits.val 1536 d).isSome) ∧
      u.length = ifIn sh.me.val (makersOf (pro sh) 0 m.order.turn.val y) 3680 ∧ (sh.me.val ∈ makersOf (pro sh) 0 m.order.turn.val y → (unpackQ 1280 u).isSome) := by
    by_cases c : sh.me.val ∈ makersOf (pro sh) 1 m.order.turn.val y
    · obtain ⟨d, u, e, a, b, r⟩ := maker_parts (e0.1 c)
      exact ⟨d, u, e, by rwa [ifIn, if_pos c], fun _ => b, r⟩
    · exact ⟨[], [], e0.2 c, by rw [ifIn, if_neg c]; rfl, fun d => absurd d c, by rw [ifIn, if_neg (mt sub c)]; rfl, fun d => absurd (sub d) c⟩
  refine ⟨[d, u, w, pr, wr], by simp, ⟨?_, ifIn_of (fun c => ?_) fun c => if_neg c⟩, r0, r1, e1.1, e2, fun c => ?_⟩
  · rw [attemptLens, ← l0, ← l1, ← row_length e2, ← ifIn_of (fun c => row_length (e1.1 c)) e1.2,
      ← ifIn_of (fun c => (row_length (e3.1 c)).trans (show _ = 64 * keepers (pro sh) by rw [valLen]; omega)) e3.2]
    rfl
  · rw [if_pos c]; simp [showing, Refine.Mldsa.read]
  · obtain ⟨_, _, -, e, -⟩ := row_read (e3.1 c)
    exact Option.isSome_iff_exists.2 ⟨_, e⟩
/-- The two rows that helper a sends for bundle b. -/
structure SentBundle (sh : key.Share) (layer : List Bytes) (O' : List ℕ) (m : batch.Made) (b : ℕ) (l : List Bytes) : Prop where
  lens : l.map List.length = bundleLens (pro sh) m.order sh.me.val b
  wires : sh.me.val ∈ sendersOf (pro sh) m.order.turn.val b →
    row sh layer O' (.hand (itemOf m 1 b)) (0, 1) (wireLens (pro sh)) (packedWires sh m b) = some l[0]!
  products : row sh layer O' (.hand (itemOf m 1 b)) (2, 3) (productLens (pro sh)) (packedProducts sh m b) = some l[1]!
theorem bundle_parts {sh layer O' m b x} (e : bundleBytes sh layer O' m b = some x) : ∃ l, x = l.flatten ∧ SentBundle sh layer O' m b l := by
  simp only [bundleBytes, Option.bind_eq_bind, Option.pure_def] at e
  split at e <;> rename_i c <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at e
  · obtain ⟨w, ew, pr, epr, rfl⟩ := e
    exact ⟨[w, pr], by simp, by simp [bundleLens, ifIn, c, row_length ew, row_length epr], fun _ => ew, epr⟩
  · obtain ⟨pr, epr, rfl⟩ := e
    exact ⟨[[], pr], by simp, by simp [bundleLens, ifIn, c, row_length epr], fun d => absurd d c, epr⟩
/-- All parts of a hand-off. -/
structure Sent (sh : key.Share) (layer : List Bytes) (m : batch.Made) (b : Bytes) (part : ℕ → Bytes) : Prop where
  length : b.length = (handLens (pro sh) m.order sh.me.val).sum
  attempts : ∀ y < count m.order 0, ∃ l, SentAttempt sh layer (numbers (pro sh) m.order.signers.val) m y l (part (shownAt (pro sh) m.order + y)) ∧
    ∀ i < 5, part (5 * y + i) = l[i]!
  bundles : ∀ y < bundles (pro sh) m.order, ∃ l, SentBundle sh layer (numbers (pro sh) m.order.signers.val) m y l ∧
    ∀ i < 2, part (5 * count m.order 0 + 2 * y + i) = l[i]!
  macs : part (macsAt (pro sh) m.order) = (numbers (pro sh) m.order.signers.val).flatMap fun j => verdictMac layer[j]! (bytes m.rid.val)
    ((List.range (count m.order 0)).flatMap (fun y => part (shownAt (pro sh) m.order + y)) ++
      (List.range (count m.order 2)).flatMap fun i => part (6 * count m.order 0 + 2 * Proof.bundles (pro sh) m.order + i)) sh.me.val j
theorem hand_parts {sh layer m fresh b} (h : Row (pro sh)) (f : Fits (pro sh) m.order) (e : handOff sh layer m fresh = some b) :
    Sent sh layer m b (partOf (handLens (pro sh) m.order sh.me.val) b) := by
  simp only [handOff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨xs, ea, ys, eb, rfl⟩ := e
  obtain ⟨A, rfl, hA⟩ := mapM_some ea
  obtain ⟨B, rfl, hB⟩ := mapM_some eb
  choose! lA eA sA using fun y hy => attempt_parts h (hA y hy)
  choose! lB eB sB using fun y hy => bundle_parts (hB y hy)
  generalize hO : numbers (pro sh) m.order.signers.val = O' at *
  let C := coinBytes sh layer O' m
  let shown := (List.range (count m.order 0)).flatMap (fun y => (A y).2) ++ (List.range (count m.order 2)).flatMap C
  let M := O'.flatMap fun j => verdictMac layer[j]! (bytes m.rid.val) shown sh.me.val j
  let P := (List.range (count m.order 0)).flatMap lA ++ ((List.range (bundles (pro sh) m.order)).flatMap lB ++
    ((List.range (count m.order 0)).map (fun y => (A y).2) ++ ((List.range (count m.order 2)).map C ++ [M])))
  have five : ∀ y < count m.order 0, (lA y).length = 5 := fun y hy => by simpa [attemptLens] using congrArg List.length (sA y hy).lens.1
  have two : ∀ y < bundles (pro sh) m.order, (lB y).length = 2 := fun y hy => by simpa [bundleLens] using congrArg List.length (sB y hy).lens
  have lens : P.map List.length = handLens (pro sh) m.order sh.me.val := by
    simp only [P, handLens, List.map_append, List.map_flatMap, List.map_map, List.append_assoc]
    refine congrArg₂ _ (List.flatMap_congr fun y hy => (sA y (List.mem_range.1 hy)).lens.1) (congrArg₂ _
      (List.flatMap_congr fun y hy => (sB y (List.mem_range.1 hy)).lens) (congrArg₂ _ (List.map_congr_left fun y hy => (sA y (List.mem_range.1 hy)).lens.2)
      (congrArg₂ _ (List.map_congr_left fun i _ => ?_) ?_)))
    · simp only [Function.comp, C, coinBytes, ifIn]; split <;> simp [commitTo, Refine.Mldsa.read]
    · have := f.2.2.2.2.2.2.2
      rw [hO] at this
      simp [M, List.length_flatMap, verdictMac, mac_length, this, mul_comm]
  have flat : List.flatMap (·.1) ((List.range (count m.order 0)).map A) ++ ((List.range (count m.order 1 / slots (pro sh))).map B).flatten ++
      (List.flatMap (·.2) ((List.range (count m.order 0)).map A) ++ List.flatMap (coinBytes sh layer O' m) (List.range (count m.order 2))) ++
      O'.flatMap (fun j => verdictMac layer[j]! (bytes m.rid.val) (List.flatMap (·.2) ((List.range (count m.order 0)).map A) ++
        List.flatMap (coinBytes sh layer O' m) (List.range (count m.order 2))) sh.me.val j) = P.flatten := by
    have one {f : ℕ → Bytes} {l : ℕ → List Bytes} {n : ℕ} (h : ∀ y < n, f y = (l y).flatten) : (List.range n).flatMap f = ((List.range n).flatMap l).flatten := by
      rw [List.flatMap_congr fun y hy => h y (List.mem_range.1 hy)]
      induction List.range n with
      | nil => rfl
      | cons a t ih => simp [ih]
    simp only [P, List.flatten_append, List.flatMap_map, ← one eA, ← one eB, List.append_assoc, List.flatten_singleton, M, shown, C]
    rfl
  rw [flat, ← lens]
  have lP : P.length = macsAt (pro sh) m.order + 1 := by rw [← lens_length _ _ sh.me.val, ← lens, List.length_map]
  have l1 : ((List.range (count m.order 0)).flatMap lA).length = 5 * count m.order 0 := by
    rw [List.length_flatMap, List.map_congr_left fun y hy => five y (List.mem_range.1 hy)]; simp [mul_comm]
  have l2 : ((List.range (bundles (pro sh) m.order)).flatMap lB).length = 2 * bundles (pro sh) m.order := by
    rw [List.length_flatMap, List.map_congr_left fun y hy => two y (List.mem_range.1 hy)]; simp [mul_comm]
  have left {l r : List Bytes} {i : ℕ} (h : i < l.length) : (l ++ r)[i]! = l[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h, List.getElem!_eq_getElem?_getD]
  have right {l r : List Bytes} {i n : ℕ} (h : l.length = n) : (l ++ r)[n + i]! = r[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD]
  have sh' (y) (hy : y < count m.order 0) : partOf (P.map List.length) P.flatten (shownAt (pro sh) m.order + y) = (A y).2 := by
    rw [partOf_flatten _ (by unfold macsAt shownAt at *; omega), Nat.add_assoc, right l1, right l2, left (by simpa using hy)]; simp [hy]
  have co (i) (hi : i < count m.order 2) : partOf (P.map List.length) P.flatten (6 * count m.order 0 + 2 * bundles (pro sh) m.order + i) = C i := by
    rw [partOf_flatten _ (by unfold macsAt at *; omega), show 6 * count m.order 0 + 2 * bundles (pro sh) m.order + i =
      5 * count m.order 0 + (2 * bundles (pro sh) m.order + (count m.order 0 + i)) by omega, right l1, right l2, right (by simp), left (by simpa using hi)]
    simp [hi]
  refine ⟨by rw [← lens, List.length_flatten], fun y hy => ⟨lA y, by rw [hO, sh' y hy]; exact sA y hy, fun i hi => ?_⟩,
    fun y hy => ⟨lB y, hO ▸ sB y hy, fun i hi => ?_⟩, ?_⟩
  · rw [partOf_flatten _ (by unfold macsAt at *; omega), left (by omega), (flat_get lA five hy hi).1]
  · rw [partOf_flatten _ (by unfold macsAt at *; omega), Nat.add_assoc, right l1, left (by omega), (flat_get lB two hy hi).1]
  · rw [List.flatMap_congr fun y hy => sh' y (List.mem_range.1 hy), List.flatMap_congr fun y hy => co y (List.mem_range.1 hy), hO,
      partOf_flatten _ (by omega), show macsAt (pro sh) m.order = 5 * count m.order 0 + (2 * bundles (pro sh) m.order + (count m.order 0 + (count m.order 2 + 0))) by
        unfold macsAt; omega, right l1, right l2, right (by simp), right (by simp)]
    rfl

end Refine.OutsideTables.Proof
