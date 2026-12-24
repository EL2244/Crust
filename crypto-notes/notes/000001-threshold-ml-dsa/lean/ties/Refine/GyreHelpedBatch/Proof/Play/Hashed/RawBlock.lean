import Refine.GyreHelpedBatch.Statement.Play.Raw
import Refine.GyreHelpedBatch.Proof.Hash
/-! # A value can be put into a block, and taken out again -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Raw
open Classical Function Common Refine.GyreHelped
open Mldsa (accepted)
open scoped ENNReal
variable {m n : ℕ}

theorem spread_lt {i : ℕ} (f : Block n) (h : i < 3 * n) : spread f i = f ⟨i, h⟩ := dif_pos h
theorem spread_ge {i : ℕ} (f : Block n) (h : ¬ i < 3 * n) : spread f i = 0 := dif_neg h
/-- Value number `k` among the triples below `q`. -/
def kept (x : ℕ → Fin 256) (k : ℕ) : Fq := triple x (Nat.nth (triple x · < q) k)
theorem kept_at {x : ℕ → Fin 256} {i : ℕ} (h : triple x i < q) : kept x (before x i) = triple x i := by
  rw [kept, before, Nat.nth_count (p := (triple x · < q)) h]
theorem coeff_eq (x : ℕ → Fin 256) (i : ℕ) : Fips204.coeffFromThreeBytes (x (3 * i)) (x (3 * i + 1)) (x (3 * i + 2)) =
    if triple x i < q then some (triple x i : Fq) else none := by
  have e : 2 ^ 16 * (if (x (3 * i + 2)).val > 127 then (x (3 * i + 2)).val - 128 else (x (3 * i + 2)).val) + 2 ^ 8 * (x (3 * i + 1)).val +
      (x (3 * i)).val = triple x i := by
    have := (x (3 * i + 2)).2
    unfold triple; split <;> omega
  simp only [Fips204.coeffFromThreeBytes, e]
theorem accepted_kept (x : ℕ → Fin 256) (t : ℕ) : accepted x t = (List.range (before x t)).map (kept x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [accepted, List.range_succ, List.filterMap_append, ← accepted, ih, List.filterMap_cons, List.filterMap_nil, coeff_eq, before, before, Nat.count_succ]
    by_cases h : triple x t < q
    · rw [if_pos h, if_pos h, List.range_succ, List.map_append, List.map_singleton, ← kept_at h]; rfl
    · rw [if_neg h, if_neg h]; simp
theorem full_iff (f : Block n) : Full m f ↔ m ≤ before (spread f) n := by rw [Full, accepted_kept, List.length_map, List.length_range]
theorem getD_kept {f : Block n} (h : Full m f) {k : ℕ} (hk : k < m) : (accepted (spread f) n).getD k 0 = kept (spread f) k := by
  have := hk.trans_le ((full_iff f).1 h)
  rw [accepted_kept, List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_range]

/-- The three bytes of triple `i` after `put`. -/
theorem spread_put (v : Fin m → Fq) (f : Block n) {i c : ℕ} (hi : i < n) (hc : c < 3) : (spread (put v f) (3 * i + c)).val =
    if h : triple (spread f) i < q ∧ before (spread f) i < m then
      ((v ⟨_, h.2⟩).val + 2 ^ 23 * ((spread f (3 * i + 2)).val / 128)) / 256 ^ c % 256
    else (spread f (3 * i + c)).val := by
  have h : 3 * i + c < 3 * n := by omega
  rw [spread_lt _ h, spread_lt _ h, put]
  simp only [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega]
  split <;> rfl
theorem val_lt (x : Fq) : x.val < 8380417 := ZMod.val_lt x
theorem triple_put (v : Fin m → Fq) (f : Block n) (i) : triple (spread (put v f)) i =
    if h : i < n ∧ triple (spread f) i < q ∧ before (spread f) i < m then (v ⟨_, h.2.2⟩).val else triple (spread f) i := by
  by_cases hi : i < n
  · have a := spread_put v f hi (c := 0) (by omega); have b := spread_put v f hi (c := 1) (by omega)
    have c := spread_put v f hi (c := 2) (by omega)
    have := (spread f (3 * i + 2)).2
    by_cases h : triple (spread f) i < q ∧ before (spread f) i < m
    · have := val_lt (v ⟨_, h.2⟩)
      rw [dif_pos h] at a b c
      rw [dif_pos ⟨hi, h⟩, triple, show 3 * i = 3 * i + 0 from rfl, a, b, c]; omega
    · rw [dif_neg h] at a b c
      rw [dif_neg fun e => h e.2, triple, show 3 * i = 3 * i + 0 from rfl, a, b, c]; rfl
  · rw [dif_neg fun e => hi e.1, triple, triple, spread_ge _ (by omega), spread_ge _ (by omega), spread_ge _ (by omega),
      spread_ge _ (by omega), spread_ge _ (by omega), spread_ge _ (by omega)]
theorem keeps_put (v : Fin m → Fq) (f : Block n) (i) : triple (spread (put v f)) i < q ↔ triple (spread f) i < q := by
  rw [triple_put]; split <;> rename_i h
  · exact iff_of_true (val_lt _) h.2.1
  · rfl
theorem before_put (v : Fin m → Fq) (f : Block n) (i) : before (spread (put v f)) i = before (spread f) i := by
  simp only [before, keeps_put]
theorem full_put (v : Fin m → Fq) (f : Block n) {k} : Full k (put v f) ↔ Full k f := by rw [full_iff, full_iff, before_put]
/-- The place of kept triple number `k`. -/
theorem place {x : ℕ → Fin 256} {k t : ℕ} (h : k < before x t) : ∃ i < t, triple x i < q ∧ before x i = k ∧ kept x k = triple x i := by
  have lt := Nat.nth_lt_of_lt_count h
  have c : ∀ hf : {i | triple x i < q}.Finite, k < hf.toFinset.card := fun hf => h.trans_le (Nat.count_le_card hf t)
  exact ⟨_, lt, Nat.nth_mem k c, Nat.count_nth c, rfl⟩
theorem kept_put (v : Fin m → Fq) {f : Block n} (h : Full m f) (k : Fin m) : kept (spread (put v f)) k = v k := by
  obtain ⟨i, hi, a, b, e⟩ := place (k.2.trans_le ((full_iff _).1 ((full_put v f).2 h)))
  rw [before_put] at b
  rw [e, triple_put, dif_pos ⟨hi, (keeps_put ..).1 a, b ▸ k.2⟩, ZMod.natCast_zmod_val]
  exact congrArg v (Fin.ext b)
theorem put_put (v : Fin m → Fq) (f : Block n) : put (fun k : Fin m => kept (spread f) k) (put v f) = f := by
  funext j
  obtain ⟨i, c, hc, e⟩ : ∃ i c, c < 3 ∧ j.val = 3 * i + c := ⟨j / 3, j % 3, by omega, by omega⟩
  have hi : i < n := by omega
  have back (g : Block n) : g j = spread g (3 * i + c) := by rw [spread_lt _ (e ▸ j.2)]; exact congrArg g (Fin.ext e)
  refine Fin.ext ?_
  rw [back (put _ _), back f, spread_put _ _ hi hc]
  have two := spread_put v f hi (c := 2) (by omega); have own := spread_put v f hi hc
  by_cases h : triple (spread f) i < q ∧ before (spread f) i < m
  · rw [dif_pos h] at two
    rw [dif_pos (by rw [keeps_put, before_put]; exact h)]
    simp only [before_put]
    rw [kept_at h.1, ZMod.val_natCast, Nat.mod_eq_of_lt h.1, two]
    have := val_lt (v ⟨_, h.2⟩)
    generalize (v ⟨_, h.2⟩).val = y at this
    unfold triple
    have := (spread f (3 * i)).2; have := (spread f (3 * i + 1)).2; have := (spread f (3 * i + 2)).2
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals (try simp only [Nat.add_zero]); omega
  · rw [dif_neg (by rw [keeps_put, before_put]; exact h), own, dif_neg h]
theorem spread_front (h : m ≤ 3 * n) (v : Fin m → Fin 256) (f : Block n) (i : Fin m) : spread (front v f) i = v i :=
  (spread_lt _ (i.2.trans_le h)).trans (dif_pos i.2)

/-- An involution that takes the value out and puts the new one in keeps the uniform law. -/
theorem swap {V B : Type} [Fintype V] [Nonempty V] [Fintype B] [Nonempty B] (out : B → V) (mend : V → B → B)
    (h1 : ∀ v f, out (mend v f) = v) (h2 : ∀ v f, mend (out f) (mend v f) = f) : ((unif V).bind fun v => (unif B).map (mend v)) = unif B := by
  let φ : V × B → V × B := fun x => (out x.2, mend x.1 x.2)
  have inv : Involutive φ := fun x => Prod.ext (h1 ..) (h2 ..)
  refine ext_mean fun g => ?_
  have := congrArg (mean · fun x : V × B => g x.2) (unif_map_equiv inv.toPerm)
  simp only [mean_map, mean_unif_prod, mean_const] at this
  simp only [mean_bind, mean_map]
  exact this
theorem put_over (v w : Fin m → Fq) (f : Block n) : put w (put v f) = put w f := by
  funext j
  obtain ⟨i, c, hc, e⟩ : ∃ i c, c < 3 ∧ j.val = 3 * i + c := ⟨j / 3, j % 3, by omega, by omega⟩
  have hi : i < n := by omega
  have back (g : Block n) : g j = spread g (3 * i + c) := by rw [spread_lt _ (e ▸ j.2)]; exact congrArg g (Fin.ext e)
  refine Fin.ext ?_
  rw [back (put _ (put _ _)), back (put w f), spread_put _ _ hi hc, spread_put w f hi hc]
  have two := spread_put v f hi (c := 2) (by omega); have own := spread_put v f hi hc
  by_cases h : triple (spread f) i < q ∧ before (spread f) i < m
  · rw [dif_pos h] at two
    rw [dif_pos (by rw [keeps_put, before_put]; exact h), dif_pos h, two]
    simp only [before_put]
    have := val_lt (v ⟨_, h.2⟩)
    generalize (v ⟨_, h.2⟩).val = y at this
    have := (spread f (3 * i + 2)).2
    rw [show (y + 2 ^ 23 * ((spread f (3 * i + 2)).val / 128)) / 256 ^ 2 % 256 / 128 = (spread f (3 * i + 2)).val / 128 by omega]
  · rw [dif_neg (by rw [keeps_put, before_put]; exact h), own, dif_neg h, dif_neg h]

variable {z : Inp}
attribute [local irreducible] put accepted
theorem full_mend (k : Kind) (v : (k.at z).V) (f : Cell k) : k = .val → Full (2 ^ 30) (mend k v f.1) := by
  rintro rfl; exact (full_put ..).2 (f.2 rfl)
theorem read_val {f : Block (2 ^ 31)} (h : Full (2 ^ 30) f) : readAt (.val z) f = fun k : Fin (2 ^ 30) => kept (spread f) k :=
  funext fun k => getD_kept h k.2
theorem read_mend (k : Kind) (v : (k.at z).V) (f : Cell k) : readAt (k.at z) (mend k v f.1) = v := by
  cases k
  · exact funext (spread_front (by norm_num) _ _)
  · exact funext (spread_front (by norm_num) _ _)
  · exact (read_val ((full_put ..).2 (f.2 rfl))).trans (funext (kept_put v (f.2 rfl)))
theorem mend_over (k : Kind) (v w : (k.at z).V) (f) : mend k w (mend k v f) = mend k w f := by
  cases k
  · funext j; simp only [mend, front]; split <;> rfl
  · funext j; simp only [mend, front]; split <;> rfl
  · exact put_over ..
theorem mend_read (k : Kind) (f : Cell k) : mend k (readAt (k.at z) f.1) f.1 = f.1 := by
  cases k
  · funext j; simp only [mend, front, readAt]; split; exacts [spread_lt _ j.2, rfl]
  · funext j; simp only [mend, front, readAt]; split; exacts [spread_lt _ j.2, rfl]
  · show put (readAt (.val z) f.1) f.1 = f.1
    rw [read_val (f.2 rfl), ← put_over 0, put_put]
def mendIn (k : Kind) (v : (k.at z).V) (f : Cell k) : Cell k := ⟨mend k v f.1, full_mend k v f⟩
/-- A uniform value inside a uniform block is a uniform block. -/
theorem fills {c : Scene} (k : Kind) :
    ((Hashed.Seat.law (c := c) (.inl (k.at z))).bind fun v => (Cell.law k).map (mendIn k v)) = Cell.law k := by
  unfold Cell.law
  have e (v : (k.at z).V) (f : Cell k) : mendIn k (readAt (k.at z) f.1) (mendIn k v f) = f :=
    Subtype.ext ((mend_over k v _ f.1).trans (mend_read k f))
  have o := read_mend (z := z) k
  cases k
  · exact swap (V := Dig) (fun f => readAt (.dig z) f.1) (mendIn .dig) o e
  · exact swap (V := Fin 32 → Fin 256) (fun f => readAt (.mac z) f.1) (mendIn .mac) o e
  · exact swap (V := Stream) (fun f => readAt (.val z) f.1) (mendIn .val) o e

theorem upto {x : ℕ → Fin 256} {u : ℕ} (k : ℕ) {t s} {f : ℕ → Fq} (g : Mldsa.Gives s x (3 * t))
    (len : (accepted x t).length + k ≤ (accepted x u).length) (hf : ∀ i < k, f i = (accepted x u).getD ((accepted x t).length + i) 0) :
    Upto k s f := by
  induction k generalizing t s f with
  | zero => trivial
  | succ k ih =>
    refine Aeneas.Std.WP.spec_mono (uniform_spec (u := u) s g (by omega)) ?_
    rintro ⟨a, s'⟩ ⟨t', y, h1, h2, h3⟩
    have l : (accepted x t').length = (accepted x t).length + 1 := by rw [h3]; simp
    refine ⟨?_, ih h2 (by omega) fun i hi => by rw [hf _ (by omega), l]; congr 1; omega⟩
    rw [hf 0 (by omega), Nat.add_zero, ← accepted_getD x (t := t') (by omega) (by omega), h3]
    simpa [Is] using h1
theorem real : Real := by
  intro _ r l p hi e
  have same {i} (h : i < 3 * 2 ^ 31) : spread (r (Rust.bytes l.val, Rust.parts p.val)) i = stream (Rust.bytes l.val) (Rust.parts p.val) i :=
    (spread_lt _ h).trans (e _)
  have acc : accepted (spread (r (Rust.bytes l.val, Rust.parts p.val))) (2 ^ 31) = accepted (stream (Rust.bytes l.val) (Rust.parts p.val)) (2 ^ 31) := by
    unfold accepted
    refine List.filterMap_congr fun t ht => ?_
    have := List.mem_range.1 ht
    rw [same (by omega), same (by omega), same (by omega)]
  obtain ⟨a, b, c⟩ := hashes l p hi
  refine ⟨Aeneas.Std.WP.spec_mono a fun v h => h.trans (congrArg _ (funext fun i => (same (i.2.trans (by norm_num))).symm)),
    Aeneas.Std.WP.spec_mono b fun v h => h.trans (congrArg _ (funext fun i => (same (i.2.trans (by norm_num))).symm)), fun full => ?_⟩
  replace full : 2 ^ 30 ≤ (accepted (stream (Rust.bytes l.val) (Rust.parts p.val)) (2 ^ 31)).length := acc ▸ full
  refine ⟨fun k hk => ?_, Aeneas.Std.WP.spec_mono (stream_spec l p hi) fun s g k hk => upto (u := 2 ^ 31) (t := 0) k g (by
    simpa [accepted] using hk.trans full) fun i h => ?_⟩
  swap
  · simp only [oraclesOf, read, readAt, acc]
    rw [dif_pos (h.trans_le hk)]; simp [accepted]
  have len := hk.trans full
  refine Aeneas.Std.WP.spec_mono (c k (2 ^ 31) (hk.trans_lt (by norm_num)) len) fun v h => ?_
  convert h using 1
  simp only [oraclesOf, read, readAt, acc]
  generalize accepted _ _ = L at len
  apply List.ext_getElem (by simpa using len)
  intro i i1 i2
  have i0 : i < k.val := by simpa using i1
  rw [List.getElem_map, List.getElem_range, List.getElem_take, dif_pos (i0.trans_le hk), List.getD_eq_getElem]
end Refine.GyreHelpedBatch.Play.Hashed.Raw
