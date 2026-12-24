import Refine.SeedEngine.Proof.Keys.Store.Form
import Refine.SeedEngine.Statement.Setup
import Refine.SeedEngine.Proof.Digits
/-! # The set-up: sets, makers, parts and pads -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {n j l v U : ℕ} {t : Ground} {u : Entry} {len : ℕ → ℕ}

theorem mem_outside : j ∈ outside n U ↔ j < n ∧ U.testBit j = false := by simp [outside]
theorem mem_others : l ∈ others n j ↔ l < n ∧ l ≠ j := by simp [others]
theorem others_succ (n j : ℕ) : others (n + 1) j = others n j ++ if n = j then [] else [n] := by
  by_cases h : n = j <;> simp [others, List.range_succ, List.filter_append, h]
@[simp] theorem others_zero (j : ℕ) : others 0 j = [] := rfl
theorem others_length (n j : ℕ) : (others n j).length = if j < n then n - 1 else n := by
  induction n with
  | zero => simp
  | succ n ih => rw [others_succ, List.length_append, ih]; split_ifs <;> simp <;> omega
theorem others_nodup (n j : ℕ) : (others n j).Nodup := List.nodup_range.filter _
@[simp] theorem total_zero (j : ℕ) (len : ℕ → ℕ) : total 0 j len = 0 := rfl
theorem total_succ (n j : ℕ) (len : ℕ → ℕ) : total (n + 1) j len = total n j len + if n = j then 0 else len n := by
  rw [total, others_succ]; split_ifs <;> simp [total]
theorem total_const (n j c : ℕ) : total n j (fun _ => c) = c * if j < n then n - 1 else n := by
  rw [total, List.map_const', List.sum_replicate, others_length, smul_eq_mul, mul_comm]
theorem total_mono {a b : ℕ} (h : a ≤ b) : total a j len ≤ total b j len := by
  induction h with
  | refl => rfl
  | step _ ih => rw [total_succ]; omega
theorem total_part (hl : l < n) (ne : l ≠ j) : total l j len + len l ≤ total n j len := by
  have := total_mono (j := j) (len := len) (Nat.succ_le_of_lt hl)
  rwa [total_succ, if_neg ne] at this
theorem total_le {c : ℕ} (h : ∀ l, len l ≤ c) : total n j len ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih => have := h n; rw [total_succ, Nat.succ_mul]; split_ifs <;> omega
theorem flatMap_length {f : ℕ → Bytes} (h : ∀ l ∈ others n j, (f l).length = len l) : ((others n j).flatMap f).length = total n j len := by
  rw [List.length_flatMap, total, List.map_congr_left h]
/-- The part for l of parts end to end. -/
theorem part_flatMap {f : ℕ → Bytes} (h : ∀ l ∈ others n j, (f l).length = len l) (hl : l < n) (ne : l ≠ j) :
    part j len ((others n j).flatMap f) l = f l := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ l ∈ others n j, (f l).length = len l := fun a ha => h a (by rw [mem_others] at ha ⊢; omega)
    have e := flatMap_length h'
    rw [others_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
    · have := total_part (len := len) c ne
      rw [← ih h' c, part, part, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · rw [if_neg ne, part, ← e, List.drop_left, ← h l (mem_others.2 ⟨hl, ne⟩)]; simp
theorem part_length {b : Bytes} (h : b.length = total n j len) (hl : l < n) (ne : l ≠ j) : (part j len b l).length = len l := by
  have := total_part (len := len) hl ne
  simp [part]; omega

theorem ranked_mem (h : outside n U ≠ []) (r : ℕ) : ranked n U r ∈ outside n U := by
  have := Nat.mod_lt (((List.range n).filter U.testBit).sum + r) (List.length_pos_iff.2 h)
  rw [ranked, getElem!_pos (outside n U) _ this]; exact List.getElem_mem _
theorem mem_heldBy : u ∈ heldBy t j ↔ u ∈ keyed t ∧ u.set.testBit j = false := by simp [heldBy]
theorem mem_sends : u ∈ sends t j v ↔
    u ∈ keyed t ∧ u.set.testBit v = false ∧ maker t.n.val u.set = j ∧ v ≠ j ∧ v ≠ next t.n.val u.set := by
  simp [sends, mem_heldBy, and_assoc]
theorem covers_lt {t : keys.Terms} {B : ℕ} (h : B ∈ covers t) : B < 2 ^ t.n.val := by
  simp only [covers, List.mem_filter, List.mem_range] at h; exact h.1
theorem _root_.Refine.SeedEngine.Ground.Good.valid (h : t.Good) : Valid t.toTerms := Kin.Serves.valid h.2
theorem crews_sub {t : keys.Terms} {on B} (h : B ∈ Kin.crewsOn t on) : ∃ f, B ∈ covers { t with f := f } := by
  cases on with
  | none => exact ⟨t.f, h⟩
  | some F =>
    unfold Kin.crewsOn at h
    dsimp only at h
    split at h
    exacts [⟨_, h⟩, by simp at h]
theorem crews_lt {t : keys.Terms} {on B} (h : B ∈ Kin.crewsOn t on) : B < 2 ^ t.n.val := by
  obtain ⟨f, c⟩ := crews_sub h
  exact covers_lt (t := { t with f := f }) c
theorem crews_nodup (t : keys.Terms) (on) : (Kin.crewsOn t on).Nodup := by
  cases on with
  | none => exact List.nodup_range.filter _
  | some F =>
    unfold Kin.crewsOn
    dsimp only
    split
    exacts [List.nodup_range.filter _, List.nodup_nil]
theorem sets_nodup (h : t.Good) : (Kin.setsOn t.toTerms t.on).Nodup := by
  obtain ⟨t, _ | F⟩ := t
  exacts [List.nodup_range.filter _, (h.1 F rfl).rising.1.imp ne_of_lt]
theorem family_nodup (h : t.Good) : (keyed t).Nodup := by
  refine List.Nodup.append ((sets_nodup h).map fun a b e => by simpa using e)
    ((crews_nodup _ _).map_on fun a ha b hb e => ?_) fun x h1 h2 => ?_
  · have h1 := crews_lt ha
    have h2 := crews_lt hb
    simp only [Entry.mk.injEq, true_and] at e; omega
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨b, -, e⟩ := List.mem_map.1 h2
    simp at e
theorem heldBy_nodup (h : t.Good) (j : ℕ) : (heldBy t j).Nodup := (family_nodup h).filter _
theorem sends_nodup (h : t.Good) (j v : ℕ) : (sends t j v).Nodup := (heldBy_nodup h v).filter _
theorem family_length (h : t.Good) : (keyed t).length ≤ 2 ^ 32 := by
  have h1 := Store.setsOn_length h.1 h.2
  have h2 := Store.crewsOn_length h.2
  simp only [keyed, List.length_append, List.length_map]; omega
theorem heldBy_length (h : t.Good) (j : ℕ) : (heldBy t j).length ≤ 2 ^ 32 := (List.length_filter_le ..).trans (family_length h)
theorem sends_length (h : t.Good) (j v : ℕ) : (sends t j v).length ≤ 2 ^ 32 := (List.length_filter_le ..).trans (heldBy_length h v)
theorem testBit_outside {B : ℕ} (h : B < 2 ^ n) (j : ℕ) : (2 ^ n - 1 - B).testBit j = (decide (j < n) && !B.testBit j) := by
  rw [← Nat.testBit_two_pow_sub_succ h, Nat.sub_sub, Nat.add_comm]
theorem heldBy_eq (hj : j < t.n.val) : heldBy t j = ((Kin.setsOn t.toTerms t.on).filter (!·.testBit j)).map (⟨false, ·⟩) ++
    ((Kin.crewsOn t.toTerms t.on).filter (·.testBit j)).map fun B => ⟨true, 2 ^ t.n.val - 1 - B⟩ := by
  rw [heldBy, keyed, List.filter_append, List.filter_map, List.filter_map]
  congr 2
  refine List.filter_congr fun x hx => ?_
  simp [testBit_outside (crews_lt hx), hj]
theorem members_card (hn : n ≤ 32) (h : U < 2 ^ n) : (members U).card = ((List.range n).filter U.testBit).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp only [mem_members, List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨fun c => ⟨?_, c.2⟩, fun c => ⟨by omega, c.2⟩⟩
  by_contra hc
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at c
  simp at c
/-- Each set of the family leaves out two holders or more. -/
theorem family_two (h : t.Good) (hu : u ∈ keyed t) : u.set < 2 ^ t.n.val ∧ 2 ≤ (outside t.n.val u.set).length := by
  obtain ⟨h1, h2, h3, -⟩ := h.valid
  rcases List.mem_append.1 hu with c | c
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c
    have small : a < 2 ^ t.n.val ∧ (members a).card + 2 ≤ t.n.val := by
      obtain ⟨t, _ | F⟩ := t
      · simp only [Kin.setsOn, sets, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
        dsimp only at *
        exact ⟨ha.1, by omega⟩
      · have K := h.1 F rfl
        have e : t.n = F.n := h.2.2.1
        have := K.rising.2 a ha
        have := K.sizes
        dsimp only
        rw [e]
        omega
    have e := List.length_eq_length_filter_add (l := List.range t.n.val) a.testBit
    rw [← members_card (by omega) small.1, List.length_range] at e
    exact ⟨small.1, by unfold outside; dsimp only; omega⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 c
    have hl := crews_lt hB
    obtain ⟨f, hB⟩ := crews_sub hB
    simp only [covers, List.mem_filter, List.mem_range, decide_eq_true_eq] at hB
    obtain ⟨-, hs, i, hi, hc, -⟩ := hB
    rw [Finset.card_erase_of_mem hi, members_card (by omega) hl] at hc
    dsimp only at hc hs
    refine ⟨by dsimp only; omega, ?_⟩
    have : outside t.n.val (2 ^ t.n.val - 1 - B) = (List.range t.n.val).filter B.testBit :=
      List.filter_congr fun x hx => by simp [testBit_outside hl, List.mem_range.1 hx]
    dsimp only
    rw [this]; omega
theorem family_outside (h : t.Good) (hu : u ∈ keyed t) : outside t.n.val u.set ≠ [] :=
  List.length_pos_iff.1 (by have := (family_two h hu).2; omega)
/-- The maker and the next holder are two holders of the key. -/
theorem makers_hold (h : t.Good) (hu : u ∈ keyed t) : maker t.n.val u.set < t.n.val ∧ next t.n.val u.set < t.n.val ∧
    u.set.testBit (maker t.n.val u.set) = false ∧ u.set.testBit (next t.n.val u.set) = false ∧
    maker t.n.val u.set ≠ next t.n.val u.set := by
  have a := mem_outside.1 (ranked_mem (family_outside h hu) 0)
  have b := mem_outside.1 (ranked_mem (family_outside h hu) 1)
  refine ⟨a.1, b.1, a.2, b.2, fun e => ?_⟩
  have two := (family_two h hu).2
  have nd : (outside t.n.val u.set).Nodup := List.nodup_range.filter _
  unfold maker next ranked at e
  rw [getElem!_pos (outside _ _) _ (Nat.mod_lt _ (by omega)), getElem!_pos (outside _ _) _ (Nat.mod_lt _ (by omega)),
    nd.getElem_inj_iff] at e
  have := (Nat.modEq_iff_dvd' (by omega)).1 e
  rw [Nat.add_sub_add_left] at this
  have := Nat.le_of_dvd (by omega) this
  omega
/-- The list as its sender forms it. -/
theorem sends_eq (h : t.Good) (j v : ℕ) : sends t j v =
    (heldBy t j).filter fun u => maker t.n.val u.set = j ∧ u.set.testBit v = false ∧ v ≠ j ∧ v ≠ next t.n.val u.set := by
  rw [sends, heldBy, heldBy, List.filter_filter, List.filter_filter]
  refine List.filter_congr fun u hu => ?_
  have := (makers_hold h hu).2.2.1
  by_cases e : maker t.n.val u.set = j
  · subst e; cases u.set.testBit v <;> simp [this]
  · simp [e]

@[simp] theorem read_length (f : Tape) (i k : ℕ) : (read f i k).length = k := by simp [Refine.Mldsa.read]
@[simp] theorem read_zero (f : Tape) (i : ℕ) : read f i 0 = [] := rfl
theorem read_add (f : Tape) (i a b : ℕ) : read f i (a + b) = read f i a ++ read f (i + a) b := by
  simp [Refine.Mldsa.read, List.ofFn_add, Nat.add_assoc]
@[simp] theorem digest_length (s : String) (x : Bytes) : (digest s x).length = 64 := by simp [digest]
@[simp] theorem zeros_length (k : ℕ) : (zeros k).length = k := by simp [zeros]
theorem xorBytes_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by simp [xorBytes]
@[simp] theorem padded_length (f : Tape) (x : Bytes) : (padded f x).length = x.length := by simp [padded, xorBytes]
@[simp] theorem padded_nil (f : Tape) : padded f [] = [] := rfl
theorem padded_append (f : Tape) (x y : Bytes) : padded f (x ++ y) = padded f x ++ xorBytes (read f x.length y.length) y := by
  rw [padded, padded, List.length_append, read_add, xorBytes, List.zipWith_append (by simp), Nat.zero_add]; rfl
theorem padded_padded (f : Tape) (x : Bytes) : padded f (padded f x) = x := by
  refine List.ext_getElem (by simp) fun i h1 h2 => Fin.ext ?_
  have a := (f i).isLt
  have b := x[i].isLt
  have c : (f i).val ^^^ x[i].val < 256 := Nat.xor_lt_two_pow (n := 8) a b
  simp only [padded, xorBytes, Refine.Mldsa.read, List.getElem_zipWith, List.getElem_ofFn, Fin.val_ofNat, Nat.zero_add,
    Nat.mod_eq_of_lt c]
  show ((f i).val ^^^ _) % 256 = _
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.mod_eq_of_lt b]
/-- Piece i of a padded string. -/
theorem padded_piece (f : Tape) (x : Bytes) (i k : ℕ) (_h : i + k ≤ x.length) :
    ((padded f x).drop i).take k = xorBytes (read f i k) ((x.drop i).take k) := by
  refine List.ext_getElem (by simp [xorBytes]) fun a h1 h2 => ?_
  simp [padded, xorBytes, Refine.Mldsa.read]
theorem flatMap_const_length {α : Type} (g : α → Bytes) (k : ℕ) (l : List α) (h : ∀ a ∈ l, (g a).length = k) :
    (l.flatMap g).length = k * l.length := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
/-- Piece number i of strings of k bytes end to end. -/
theorem flatMap_piece {α : Type} (g : α → Bytes) (k : ℕ) (l : List α) (h : ∀ a ∈ l, (g a).length = k) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap g).drop (k * i)).take k = g l[i] := by
  have e := flatMap_const_length g k (l.take i) fun a ha => h a (List.mem_of_mem_take ha)
  rw [List.length_take, min_eq_left hi.le] at e
  conv_lhs => rw [← List.take_append_drop i l, List.flatMap_append, ← e, List.drop_left, List.drop_eq_getElem_cons hi, List.flatMap_cons]
  exact List.take_left' (h _ (List.getElem_mem _))

end Refine.SeedEngine.Proof.Setup
