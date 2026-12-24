import Refine.StatelessKeygen.Statement.RoundTrip
/-! # Readers of numbers, strings and lists take back what was written -/
noncomputable section
namespace Refine.StatelessKeygen.Trip
open Common Rust
variable {α β : Type}

theorem bind_ok {p : Reads α} {f : α → Reads β} {x y : Bytes} {a : α} (h : p x = some (a, y)) : (p >>= f) x = f a y := by
  show (p x).bind _ = _
  rw [h]; rfl
theorem map_ok {p : Reads α} {f : α → β} {x y : Bytes} {a : α} (h : p x = some (a, y)) : (f <$> p) x = some (f a, y) := by
  show (p x).bind _ = _
  rw [h]; rfl
theorem pure_ok (a : α) (x : Bytes) : (pure a : Reads α) x = some (a, x) := rfl
theorem take_ok {n : ℕ} {a : Bytes} (h : a.length = n) (x : Bytes) : take n (a ++ x) = some (a, x) := by
  subst h; simp [take]
theorem must_ok {P : Prop} (h : P) (x : Bytes) : must P x = some ((), x) := if_pos h
theorem number_le' {n k : ℕ} (h : k < 256 ^ n) : number (le n k) = k := by
  induction n generalizing k with
  | zero => simp at h; simp [h, number, le]
  | succ n ih =>
    have := ih (k := k / 256) (by rw [pow_succ] at h; omega)
    rw [le_succ]
    simp only [number, List.map_cons, Nat.ofDigits_cons, Fin.val_ofNat] at this ⊢
    rw [this]; omega
theorem byte_ok {n : ℕ} (h : n < 256) (x : Bytes) : byte (n1 n ++ x) = some (n, x) := by
  rw [byte, map_ok (take_ok (le_length 1 n) x), number_le' (by simpa)]
theorem num_ok {n : ℕ} (h : n < 2 ^ 32) (x : Bytes) : num (n4 n ++ x) = some (n, x) := by
  rw [num, map_ok (take_ok (le_length 4 n) x), number_le' (by simpa)]
theorem party_ok {n : ℕ} (h : n < 4) (x : Bytes) : party (n1 n ++ x) = some (n, x) := by
  rw [party, bind_ok (byte_ok (by omega) x), bind_ok (must_ok h x)]; rfl
theorem flag_ok (b : Bool) (x : Bytes) : flag (bit b ++ x) = some (b, x) := by
  rw [flag, bit, bind_ok (byte_ok (by cases b <;> decide) x), bind_ok (must_ok (by cases b <;> decide) x)]
  cases b <;> rfl
theorem party_back : Back party n1 (· < 4) := fun _ h x => party_ok h x
theorem take_back (n : ℕ) : Back (take n) id (·.length = n) := fun _ h x => take_ok h x
theorem signature_back : Back signature id (·.length = 3309) := take_back _

theorem times_ok {p : Reads α} {w P} (h : Back p w P) (l : List α) (hl : ∀ a ∈ l, P a) (x : Bytes) :
    times p l.length (l.flatMap w ++ x) = some (l, x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, times, List.flatMap_cons, List.append_assoc, bind_ok (h a (hl a (by simp)) _),
      bind_ok (ih fun b hb => hl b (by simp [hb]))]; rfl
theorem upTo_back {p : Reads α} {w P} (h : Back p w P) {cap : ℕ} (hc : cap < 256) : Back (upTo cap p) (counted w) (UpTo cap P) :=
  fun l hl x => by
    rw [upTo, counted, List.append_assoc, bind_ok (byte_ok (hl.1.trans_lt hc) _), bind_ok (must_ok hl.1 _), times_ok h l hl.2]
theorem maybe_back {p : Reads α} {w P} (h : Back p w P) : Back (maybe p) (flagged w) (∀ a ∈ ·, P a)
  | none, _, x => by rw [maybe, show flagged w none = bit false from rfl, bind_ok (flag_ok _ _)]; rfl
  | some a, ha, x => by
    rw [maybe, show flagged w (some a) = bit true ++ w a from rfl, List.append_assoc, bind_ok (flag_ok _ _)]
    exact map_ok (h a (ha a rfl) x)
theorem both_back {p : Reads α} {r : Reads β} {w v P Q} (h : Back p w P) (g : Back r v Q) :
    Back (both p r) (fun x => w x.1 ++ v x.2) fun x => P x.1 ∧ Q x.2 := fun a ha x => by
  rw [both, List.append_assoc, bind_ok (h _ ha.1 _), bind_ok (g _ ha.2 _)]; rfl
theorem string_ok {cap : ℕ} {a : Bytes} (h : a.length ≤ cap) (hc : cap < 2 ^ 32) (x : Bytes) :
    string cap (str4 a ++ x) = some (a, x) := by
  rw [string, str4, List.append_assoc, bind_ok (num_ok (h.trans_lt hc) _), bind_ok (must_ok h _), take_ok rfl]
theorem all_ok {p : Reads α} {w P} (h : Back p w P) {a : α} (ha : P a) : p.all (w a) = some a := by
  have := h a ha []
  rw [List.append_nil] at this
  simp [Reads.all, this]
/-- A reader for each key of a list. -/
theorem mapM_ok {ι : Type} {p : ι → Reads α} {w : ι → Bytes} {v : ι → α} (l : List ι)
    (h : ∀ i ∈ l, ∀ x, p i (w i ++ x) = some (v i, x)) (x : Bytes) : l.mapM p (l.flatMap w ++ x) = some (l.map v, x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.flatMap_cons, List.append_assoc, bind_ok (h a (by simp) _),
      bind_ok (ih fun b hb => h b (by simp [hb]))]; rfl
theorem places_ok {i n : ℕ} {f : Bytes} {l : List Bytes} (hi : i < 4) (hl : l.length = 4) (hf : l[i]! = f)
    (hn : ∀ k < 4, k ≠ i → l[k]!.length = n) (x : Bytes) : places i n f (apart i l ++ x) = some (l, x) := by
  have e : apart i l = (List.range 4).flatMap fun k => if k = i then [] else l[k]! := by
    interval_cases i <;> simp [apart, others, List.range_succ]
  have m : (List.range 4).map (l[·]!) = l := List.ext_getElem (by simp [hl]) fun k _ h => by simp [h]
  rw [places, e, mapM_ok (v := (l[·]!)) _ ?_, m]
  intro k hk y
  split_ifs with c
  · rw [c, hf]; rfl
  · exact take_ok (hn k (by simpa using hk) c) y

/-- Block i of a string of blocks of n bytes. -/
theorem block_at {f : α → Bytes} {n : ℕ} (l : List α) (h : ∀ a ∈ l, (f a).length = n) {i : ℕ} (hi : i < l.length) :
    ((l.flatMap f).drop (n * i)).take n = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (by simp)
    cases i with
    | zero => simp [ha]
    | succ i =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      exact ih (fun b hb => h b (by simp [hb])) (by simpa using hi)
theorem blocks_length {f : α → Bytes} {n : ℕ} (l : List α) (h : ∀ a ∈ l, (f a).length = n) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb])]; simp; ring
theorem residues_ok (v : List Fq) (x : Bytes) : residues v.length (v.flatMap (le 3 ·.val) ++ x) = some (v, x) := by
  have e : ((List.range v.length).map fun i => number (((v.flatMap (le 3 ·.val)).drop (3 * i)).take 3)) = v.map (·.val) :=
    List.ext_getElem (by simp) fun i h1 h2 => by
      have hi : i < v.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range]
      rw [block_at v (fun _ _ => le_length ..) hi, number_le' ((ZMod.val_lt _).trans (by norm_num [q]))]
  rw [residues, bind_ok (take_ok (blocks_length v fun _ _ => le_length ..) x)]
  simp only [e]
  rw [bind_ok (must_ok (fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact ZMod.val_lt b) x), pure_ok]
  simp
theorem values_back {cap : ℕ} (hc : cap < 2 ^ 32) : Back (values cap) valueBytes (·.length ≤ cap) := fun v h x => by
  rw [values, valueBytes, List.append_assoc, bind_ok (num_ok (h.trans_lt hc) _), bind_ok (must_ok h _), residues_ok]
theorem vector_back : Back values valueBytes Vector14 := values_back (by norm_num)
theorem element_back : Back K.read K.bytes fun _ => True := fun e _ x => by
  have := residues_ok ((List.range 16).map e.coeff) x
  rw [List.length_map, List.length_range, List.flatMap_map] at this
  rw [K.read, K.bytes, bind_ok this, pure_ok]
  refine congrArg (fun y => some (y, x)) (Eq.trans ?_ (K.mk_coeff e))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
theorem sigs_back : Back Sigs.read Sigs.bytes Sigs.Fits := upTo_back (both_back party_back signature_back) (by norm_num)
theorem macs_back : Back macs List.flatten Macs := fun t h x => by
  have := times_ok (take_back 32) t h.2 x
  rwa [h.1, List.flatMap_id] at this
theorem replies_back : Back replies (counted valueBytes) Replies := fun r h x => by
  have := times_ok vector_back r h.2 x
  rw [h.1] at this
  rw [replies, counted, List.append_assoc, h.1, bind_ok (byte_ok (by norm_num) _), bind_ok (must_ok rfl _), this]

end Refine.StatelessKeygen.Trip
