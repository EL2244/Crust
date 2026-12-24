import Refine.Freshet.Statement.Prepare.Raw
import Refine.Nilas.Proof.RawBlock
/-! # Bytes and values can be put into a stream, and taken out again -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable {F G : Flow} {h : ℕ} {b : Bytes} {w : Vals}

theorem val_lt (x : Fq) : x.val < 8380417 := ZMod.val_lt x
theorem cand (F : Flow) (h i : ℕ) : candidate F h i = (F (h + 3 * i)).val + 256 * (F (h + 3 * i + 1)).val + 65536 * ((F (h + 3 * i + 2)).val % 128) := rfl
theorem cand_congr {i : ℕ} (e : ∀ c < 3, F (h + 3 * i + c) = G (h + 3 * i + c)) : candidate F h i = candidate G h i := by
  rw [cand, cand, e 1 (by omega), e 2 (by omega), show F (h + 3 * i) = G (h + 3 * i) from e 0 (by omega)]
theorem put_at (i : ℕ) {c : ℕ} (hc : c < 3) : (put h w F (h + 3 * i + c)).val = if candidate F h i < q ∧ before F h i < w.length then
    (w[before F h i]!.val + 2 ^ 23 * ((F (h + 3 * i + 2)).val / 128)) / 256 ^ c % 256 else (F (h + 3 * i + c)).val := by
  simp only [put, show (h + 3 * i + c - h) / 3 = i by omega, show (h + 3 * i + c - h) % 3 = c by omega, show h ≤ h + 3 * i + c by omega, true_and]
  split <;> rfl
/-- The bytes b in front, and the values w after the head. -/
def inside (h : ℕ) (b : Bytes) (w : Vals) (F : Flow) : Flow := fun p => b.getD p (put h w F p)
theorem inside_lt {p : ℕ} (hp : p < b.length) : inside h b w F p = b[p]! := by simp [inside, hp]
theorem inside_ge (hb : b.length ≤ h) {p : ℕ} (hp : h ≤ p) : inside h b w F p = put h w F p := List.getD_eq_default _ _ (by omega)
theorem cand_inside (hb : b.length ≤ h) (i : ℕ) : candidate (inside h b w F) h i =
    if candidate F h i < q ∧ before F h i < w.length then w[before F h i]!.val else candidate F h i := by
  rw [cand_congr (G := put h w F) fun c _ => inside_ge hb (by omega), cand, put_at i (c := 1) (by omega), put_at i (c := 2) (by omega),
    show (put h w F (h + 3 * i)).val = _ from put_at i (c := 0) (by omega)]
  have := val_lt w[before F h i]!; have := (F (h + 3 * i + 2)).2
  split
  · omega
  · rfl
theorem keeps_inside (hb : b.length ≤ h) (i : ℕ) : candidate (inside h b w F) h i < q ↔ candidate F h i < q := by
  rw [cand_inside hb]; split <;> rename_i c
  · exact iff_of_true (val_lt _) c.1
  · rfl
theorem before_inside (hb : b.length ≤ h) (i : ℕ) : before (inside h b w F) h i = before F h i := by simp only [before, keeps_inside hb]
/-- The place of kept triple number k. -/
theorem place_of {k m : ℕ} (e : k < before F h m) : ∃ i < m, candidate F h i < q ∧ before F h i = k ∧ kept F h k = (candidate F h i : ℕ) := by
  have lt := Nat.nth_lt_of_lt_count e
  have c : ∀ hf : {i | candidate F h i < q}.Finite, k < hf.toFinset.card := fun hf => e.trans_le (Nat.count_le_card hf m)
  exact ⟨_, lt, Nat.nth_mem k c, Nat.count_nth c, rfl⟩
theorem kept_at {i : ℕ} (e : candidate F h i < q) : kept F h (before F h i) = (candidate F h i : ℕ) := by
  rw [kept, before, Nat.nth_count (p := (candidate F h · < q)) e]
theorem kept_inside (hb : b.length ≤ h) {m k : ℕ} (hw : w.length ≤ before F h m) (hk : k < w.length) : kept (inside h b w F) h k = w[k]! := by
  obtain ⟨i, -, a, c, e⟩ := place_of (F := inside h b w F) (h := h) (m := m) (k := k) (by rw [before_inside hb]; omega)
  rw [before_inside hb] at c
  rw [e, cand_inside hb, if_pos ⟨(keeps_inside hb i).1 a, c ▸ hk⟩, c, ZMod.natCast_zmod_val]
theorem split {p : ℕ} (e : h ≤ p) : ∃ i c, c < 3 ∧ p = h + 3 * i + c := ⟨(p - h) / 3, (p - h) % 3, by omega, by omega⟩
theorem inside_far (hb : b.length ≤ h) {m p : ℕ} (hw : w.length ≤ before F h m) (hp : h + 3 * m ≤ p) : inside h b w F p = F p := by
  obtain ⟨i, c, hc, rfl⟩ := split (h := h) (p := p) (by omega)
  refine (inside_ge hb (by omega)).trans (Fin.ext ?_)
  have : before F h m ≤ before F h i := Nat.count_monotone _ (by omega)
  rw [put_at i hc, if_neg (by omega)]
theorem inside_back (hb : b.length = h) : inside h (first F h) ((List.range w.length).map (kept F h)) (inside h b w F) = F := funext fun p => by
  by_cases n : p < h
  · rw [inside_lt (by simpa [first] using n)]; simp [first, n]
  obtain ⟨i, c, hc, rfl⟩ := split (not_lt.1 n)
  refine (inside_ge (by simp [first]) (by omega)).trans (Fin.ext ?_)
  rw [put_at i hc, inside_ge hb.le (by omega), inside_ge hb.le (by omega), put_at i hc, put_at i (c := 2) (by omega)]
  simp only [keeps_inside hb.le, before_inside hb.le, List.length_map, List.length_range]
  split <;> rename_i e
  · have : ((List.range w.length).map (kept F h))[before F h i]!.val = candidate F h i := by
      rw [getElem!_pos _ _ (by simpa using e.2), List.getElem_map, List.getElem_range, kept_at e.1, ZMod.val_natCast, Nat.mod_eq_of_lt e.1]
    rw [this, cand]
    have := val_lt w[before F h i]!; have := (F (h + 3 * i)).2; have := (F (h + 3 * i + 1)).2; have := (F (h + 3 * i + 2)).2
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals (try simp only [Nat.add_zero]); omega
  · rfl
/-- The values read no byte past the triples that hold them. -/
theorem kept_congr {m k : ℕ} (e : ∀ p < h + 3 * m, F p = G p) (hk : k < before F h m) : kept F h k = kept G h k := by
  have tr {i} (hi : i < m) : candidate F h i = candidate G h i := cand_congr fun c _ => e _ (by omega)
  obtain ⟨i, hi, a, c, d⟩ := place_of hk
  have : before G h i = k := by
    rw [← c, before, before, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact congrArg _ (Finset.filter_congr fun j hj => by rw [tr ((Finset.mem_range.1 hj).trans hi)])
  rw [d, ← this, kept_at (tr hi ▸ a), tr hi]
/-- Values at three bytes each are all kept. -/
theorem kept_laid {v : ℕ → Fq} (e : ∀ i, ∀ c < 3, (F (h + 3 * i + c)).val = (v i).val / 256 ^ c % 256) (k : ℕ) : kept F h k = v k := by
  have c (i) : candidate F h i = (v i).val := by
    have := val_lt (v i)
    rw [cand, e i 1 (by omega), e i 2 (by omega), show (F (h + 3 * i)).val = _ from e i 0 (by omega)]; omega
  have : before F h k = k := Nat.count_iff_forall.2 fun i _ => by rw [c]; exact val_lt _
  rw [← this, kept_at (by rw [c]; exact val_lt _), this, c, ZMod.natCast_zmod_val]
theorem flow_lt (f : Block) {p : ℕ} (e : p < 2 ^ 18) : flow f p = f ⟨p, e⟩ := dif_pos e
theorem flow_cut {f : Block} (e : ∀ p, 2 ^ 18 ≤ p → G p = flow f p) : flow (fun p => G p) = G := funext fun p => by
  by_cases c : p < 2 ^ 18
  · exact flow_lt _ c
  · rw [e p (not_lt.1 c), flow, flow, dif_neg c, dif_neg c]

/-! ## A digest with six polynomials -/
open Refine.Nilas.Raw (Full Alike)
def around (d : Dig) (v : Vec 6 Fq) (F : Flow) : Flow := fun p => (List.ofFn d).getD p (Nilas.Raw.put v F p)
theorem around_ge {d v} {p : ℕ} (e : 64 ≤ p) : around d v F p = Nilas.Raw.put v F p := List.getD_eq_default _ _ (by simpa using e)
theorem around_lt {d v} (p : Fin 64) : around d v F p = d p :=
  (List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact p.2)).trans (List.getElem_ofFn _)
theorem digest_eq (F : Flow) : (padOfStream F).1 = fun i : Fin 64 => F i := fix_ofFn _
theorem full_around {d v} (f : Full F) : Full (around d v F) :=
  (show Alike (Nilas.Raw.put v F) _ from fun t => by rw [Nilas.Raw.triple_congr fun p e => around_ge (d := d) e]).full
    ((Nilas.Raw.alike_put v F).full f)
theorem pad_around {d v} (f : Full F) : padOfStream (around d v F) = (d, v) :=
  Prod.ext ((digest_eq _).trans (funext around_lt)) ((Nilas.Raw.pad_congr fun _ e _ => around_ge e).trans (Nilas.Raw.pad_put f v))
theorem around_back {d v} : around (padOfStream F).1 (padOfStream F).2 (around d v F) = F := funext fun p => by
  by_cases c : p < 64
  · exact (around_lt ⟨p, c⟩).trans (congrFun (digest_eq F) _)
  · have c := not_lt.1 c
    rw [around_ge c, Nilas.Raw.put_congr (fun _ e => around_ge e) _ c, Nilas.Raw.put_twice _ _ _ c, Nilas.Raw.put_own _ c]
theorem around_far {d v} {p : ℕ} (e : 6112 ≤ p) : around d v F p = F p := by
  rw [around_ge (by omega), Nilas.Raw.put]
  rcases c : Nilas.Raw.slot F ((p - 64) / 3) with _ | s
  · rfl
  · have := (Nilas.Raw.slot_some c).2; omega

end Refine.Freshet.Whole.Raw
