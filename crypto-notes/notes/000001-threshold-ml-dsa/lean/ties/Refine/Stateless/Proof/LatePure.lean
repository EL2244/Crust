import Refine.Stateless.Proof.Readings
import Refine.Stateless.Proof.RelayEqns
import Refine.Stateless.Proof.SignResponse
import Refine.Stateless.Proof.Tags
/-! # Steps 6 to 9: facts on readings and values, with no code -/
noncomputable section
namespace Refine.Stateless.Late
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (bitsAt tagBytes residuesAt)
open nunatak_stateless (Abort)
open Refine.Stateless.Setting

/-! ## Readings, taken entry by entry -/

/-- The abort of one entry, if any. -/
def bad (L : Setting) (e : Entry) : Option Abort := if L.Holds e then L.tests e else some .Tag
variable {L : Setting} {R rest : Reading} {pre : List Entry}
theorem refusal_eq (r : Reading) : L.refusal r = (r.1.findSome? (bad L)).or r.2 := rfl
theorem entry_none {i ps test x} {f : Bytes → Reading} (h : readClaim ps x = none) : entry i ps test x f = stop .Malformed := by
  simp only [entry, h]
theorem entry_some {i ps test x cl y} {f : Bytes → Reading} (h : readClaim ps x = some (cl, y)) :
    entry i ps test x f = (⟨i, cl, test⟩ :: (f y).1, (f y).2) := by simp only [entry, h]
/-- The entries pre passed, and rest is what remains of the reading R. -/
def Splits (L : Setting) (R : Reading) (pre : List Entry) (rest : Reading) : Prop :=
  R = (pre ++ rest.1, rest.2) ∧ ∀ e ∈ pre, bad L e = none
theorem Splits.start : Splits L R [] R := ⟨rfl, by simp⟩
theorem Splits.refusal (h : Splits L R pre rest) : L.refusal R = L.refusal rest := by
  rw [refusal_eq, refusal_eq, h.1, List.findSome?_append, List.findSome?_eq_none_iff.2 h.2]; rfl
theorem Splits.stop {a : Abort} (h : Splits L R pre (stop a)) : L.refusal R = some a := h.refusal
theorem Splits.fail {e : Entry} {l z a} (h : Splits L R pre (e :: l, z)) (hb : bad L e = some a) : L.refusal R = some a := by
  rw [h.refusal, refusal_eq]; simp [hb]
theorem Splits.next {e : Entry} (h : Splits L R pre (e :: rest.1, rest.2)) (hb : bad L e = none) :
    Splits L R (pre ++ [e]) rest :=
  ⟨by rw [h.1]; simp, fun x hx => (List.mem_append.1 hx).elim (h.2 x) fun c => by rw [List.mem_singleton.1 c]; exact hb⟩
theorem Splits.close {x : Bytes} (h : Splits L R pre (close x)) :
    R.1 = pre ∧ L.refusal R = if x = [] then none else some .Malformed := ⟨by rw [h.1]; simp [Stateless.close], h.refusal⟩

/-! ## Values -/

/-- The values of the polynomials ps, one after the other. -/
def valuesOf (ps : List Poly) (v : Polys) : List ℕ := ps.flatMap fun r => .ofFn fun k => (v r k).val
theorem valuesOf_length (ps : List Poly) (v : Polys) : (valuesOf ps v).length = 256 * ps.length :=
  (Sign.blocks_get (n := 256) _ ps fun _ => List.length_ofFn).1
theorem valuesOf_lt (ps : List Poly) (v : Polys) : ∀ x ∈ valuesOf ps v, x < q := by
  intro x hx
  obtain ⟨r, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact ZMod.val_lt _
theorem valuesOf_flat {n : ℕ} (emb : Fin n → Poly) (v : Polys) :
    valuesOf ((List.finRange n).map emb) v = .ofFn fun j : Fin (n * 256) => (v (emb j.divNat) j.modNat).val := by
  have h := Sign.blocks_get (n := 256) (fun r => List.ofFn fun k => (v r k).val) ((List.finRange n).map emb)
    fun _ => List.length_ofFn
  refine List.ext_getElem? fun j => ?_
  by_cases c : j < n * 256
  · have := h.2 (j / 256) (by simp; omega) (j % 256) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at this
    rw [valuesOf, this, List.getElem?_ofFn, List.getElem?_ofFn, dif_pos c, dif_pos (Nat.mod_lt _ (by norm_num))]
    simp only [List.getElem_map, List.getElem_finRange]; rfl
  · rw [List.getElem?_eq_none (by rw [valuesOf_length]; simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem values_low (v : Polys) : valuesOf lows v = .ofFn fun j => (v.low j).val := valuesOf_flat _ v
theorem values_high (v : Polys) : valuesOf highs v = .ofFn fun j => (v.resp j).val := valuesOf_flat _ v
theorem values_one (r : Poly) (v : Polys) : valuesOf [r] v = .ofFn fun k => (v r k).val := List.append_nil _
theorem lows_length : lows.length = 6 := by simp [lows]
theorem highs_length : highs.length = 5 := by simp [highs]
theorem lows_nodup : lows.Nodup := (List.nodup_finRange 6).map Sum.inr_injective
theorem highs_nodup : highs.Nodup := (List.nodup_finRange 5).map Sum.inl_injective
theorem lows_places : lows.map place = [5, 6, 7, 8, 9, 10] := by decide
theorem highs_places : highs.map place = [0, 1, 2, 3, 4] := by decide
theorem mem_lows {p : Poly} : p ∈ lows ↔ p.isRight := by cases p <;> simp [lows]
theorem mem_highs {p : Poly} : p ∈ highs ↔ p.isLeft := by cases p <;> simp [highs]
theorem highs_set : highs.toFinset = respPolys := by ext p; rw [List.mem_toFinset, mem_highs]; simp [respPolys]
theorem not_resp {ps : List Poly} (h : ∀ p ∈ ps, p.isRight) : ps.toFinset ≠ respPolys := fun e => by
  have : (Sum.inl 0 : Poly) ∈ ps.toFinset := by rw [e]; simp [respPolys]
  simpa using h _ (List.mem_toFinset.1 this)

theorem le_add (a b N : ℕ) : le (a + b) N = le a N ++ le b (N / 256 ^ a) := by
  induction a generalizing N with
  | zero => simp [le]
  | succ a ih =>
    rw [Nat.add_right_comm, le_succ, le_succ, ih, Nat.div_div_eq_div_mul, pow_succ']; rfl
theorem le_mod (a N M : ℕ) : le a (N + 256 ^ a * M) = le a N := by
  induction a generalizing N with
  | zero => simp [le]
  | succ a ih =>
    rw [le_succ, le_succ, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by norm_num), ih]
    congr 1; ext; simp [Fin.ofNat, Nat.add_mul_mod_self_left]
/-- The values packed at once are the polynomials packed one by one. -/
theorem pack_values (v : Polys) : ∀ ps : List Poly, le (736 * ps.length) (Nat.ofDigits (2 ^ 23) (valuesOf ps v)) =
    ps.flatMap fun p => bitPack 23 fun k => (v p k).val
  | [] => by simp [le]
  | p :: ps => by
    have e : ((2 : ℕ) ^ 23) ^ 256 = 256 ^ 736 := by rw [show (256 : ℕ) ^ 736 = (2 ^ 8) ^ 736 from rfl, ← pow_mul, ← pow_mul]
    have lt : Nat.ofDigits (2 ^ 23) (List.ofFn fun k => (v p k).val) < 256 ^ 736 := by
      have := Nunatak.ofDigits_lt 23 (List.ofFn fun k => (v p k).val) fun x hx => by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact (ZMod.val_lt _).trans (by norm_num [q])
      rwa [List.length_ofFn, pow_mul, e] at this
    rw [List.flatMap_cons, ← pack_values v ps, Nunatak.bitPack_eq, List.length_cons, show 736 * (ps.length + 1) = 736 +
      736 * ps.length by ring, le_add, valuesOf, List.flatMap_cons, Nat.ofDigits_append, List.length_ofFn, e, le_mod,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
    rfl

theorem find_congr {α : Type} (l : List α) {P Q : α → Prop} (d : DecidablePred P) (d' : DecidablePred Q) (h : ∀ p, P p ↔ Q p) :
    l.find? (fun p => @decide _ (d p)) = l.find? fun p => @decide _ (d' p) := by
  rw [show (fun p => @decide _ (d p)) = fun p => @decide _ (d' p) from funext fun p => decide_eq_decide.2 (h p)]
/-- The first polynomial outside a window, in the two forms. -/
theorem firstOut_low (v : Polys) : (firstOut InLowWindow fun p => v (.inr p)) = firstLow v.low :=
  find_congr _ _ _ fun p => exists_congr fun k => by rw [Polys.low, div_pair, mod_pair]
theorem firstOut_resp (v : Polys) : (firstOut InResponseWindow fun p => v (.inl p)) = firstResp v.resp :=
  find_congr _ _ _ fun p => exists_congr fun k => by rw [Polys.resp, div_pair, mod_pair]
/-- The expected tag as a sum over a list. -/
theorem expected_list (κ : TagKey) (l : Dig) (i : Item) (c : Fin 256 → ℤ) {ps : List Poly} (h : ps.Nodup) (v : Polys) :
    expectedTag κ l i c ps.toFinset v =
      (ps.map fun r => applyChi κ r (v r) + κ.2.2 l (maskAt i r) r + ∑ k, (c k : Fq) • κ.2.1 r k).sum := by
  rw [expectedTag, List.sum_toFinset _ h]

/-! ## What the readings and step 7 list -/

theorem entry_items {i ps test x} {f : Bytes → Reading} {P : Item → Prop} (hi : P i) (hf : ∀ y, ∀ e ∈ (f y).1, P e.i) :
    ∀ e ∈ (entry i ps test x f).1, P e.i := by
  unfold entry
  split
  · simp [stop]
  · intro e he
    rcases List.mem_cons.1 he with rfl | c
    exacts [hi, hf _ e c]
theorem read7_items {P : Item → Prop} : ∀ (l : List Item) (o : List Index) (x : Bytes), (∀ i ∈ l, P i) →
    ∀ e ∈ (read7 l o x).1, P e.i
  | [], _, _, _ => by simp [read7, close]
  | i :: l, o, x, h => by
    have ih (o y) := read7_items l o y fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i List.mem_cons_self
    unfold read7
    split
    · exact ih _ _
    · split
      · split
        · exact entry_items hi (ih _)
        · simp [stop]
      · exact entry_items hi (ih _)
      · exact entry_items hi fun y => entry_items hi (ih _)
      · simp [stop]
theorem read7_skips {ν : Index} {o : List Index} (hν : ν ∈ o) (later : List Item) :
    ∀ l : List Item, (∀ i ∈ l, i.1 = ν) → read7 (l ++ later) o = read7 later o
  | [], _ => rfl
  | i :: l, h => funext fun x => by
    rw [List.cons_append, read7_skip (by rw [h i List.mem_cons_self]; exact hν),
      read7_skips hν later l fun j hj => h j (List.mem_cons_of_mem _ hj)]
theorem read6_items : ∀ (l : List Item) (x : Bytes), L.refusal (read6 l x) = none → (read6 l x).1.map (·.i) = l
  | [], _, _ => by simp [read6, close]
  | i :: l, x, h => by
    rw [read6] at h ⊢
    cases c : readClaim lows x with
    | none => rw [entry_none c] at h; cases h
    | some y =>
      rw [entry_some c] at h ⊢
      have : L.refusal (read6 l y.2) = none := by
        rw [refusal_eq] at h ⊢
        simp only [List.findSome?_cons] at h
        split at h
        · simp at h
        · exact h
      simp [read6_items l y.2 this]
/-- Step 7 opens listed attempts, and a listed attempt on a nonce that did not open has its facts. -/
theorem answer7_facts : ∀ (es : List Entry) (o : List Item), (∀ i ∈ (L.answer7 es o).2.2, i ∈ o ∨ i ∈ es.map (·.i)) ∧
    (∀ i ∈ o, i ∈ (L.answer7 es o).2.2) ∧
    (∀ e ∈ es, e.i.1 ∉ (L.answer7 es o).2.2.map (·.1) → ∀ f ∈ failed e.i, f ∈ (L.answer7 es o).2.1) ∧
    (L.answer7 es o).2.1.length ≤ 2 * es.length
  | [], o => by simp [answer7_nil]
  | e :: l, o => by
    by_cases h : e.i.1 ∈ o.map (·.1)
    · obtain ⟨h1, h2, h3, h4⟩ := answer7_facts l o
      rw [answer7_skip L l h]
      refine ⟨fun i hi => (h1 i hi).imp_right fun c => by simp_all, h2, fun x hx hn => ?_, by simp; omega⟩
      rcases List.mem_cons.1 hx with rfl | c
      · obtain ⟨j, hj, ej⟩ := List.mem_map.1 h
        exact absurd (List.mem_map.2 ⟨j, h2 j hj, ej⟩) hn
      · exact h3 x c hn
    · by_cases hp : PassesLow L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim).low
      · obtain ⟨h1, h2, h3, h4⟩ := answer7_facts l (e.i :: o)
        rw [answer7_pass L l h hp]
        refine ⟨fun i hi => ?_, fun i hi => h2 i (List.mem_cons_of_mem _ hi), fun x hx hn => ?_, by simp; omega⟩
        · rcases h1 i hi with c | c
          · rcases List.mem_cons.1 c with rfl | c
            exacts [.inr (by simp), .inl c]
          · exact .inr (by simp_all)
        · rcases List.mem_cons.1 hx with rfl | c
          · exact absurd (List.mem_map.2 ⟨_, h2 _ List.mem_cons_self, rfl⟩) hn
          · exact h3 x c hn
      · obtain ⟨h1, h2, h3, h4⟩ := answer7_facts l o
        rw [answer7_fail L l h hp]
        refine ⟨fun i hi => (h1 i hi).imp_right fun c => by simp_all, h2, fun x hx hn f hf => ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | c
          exacts [List.mem_append_left _ hf, List.mem_append_right _ (h3 x c hn f hf)]
        · have : (failed e.i).length ≤ 2 := by unfold failed; split <;> simp
          simp only [List.length_append, List.length_cons]; omega

end Refine.Stateless.Late
