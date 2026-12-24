import Refine.RimeEarned.Witness.Keys.Groups.Toy
/-! # Ask, and the first two rounds of a run -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Small
open Classical Rust Fips204 Finset Groups
open RimeCapped (first)
open Rime (xorBytes)

/-! ## Strings made of parts -/
theorem flat_length (g : ℕ → Bytes) (n : ℕ) : ((List.range n).flatMap g).length = ∑ l ∈ range n, (g l).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp
theorem part_flat (g : ℕ → Bytes) {n j : ℕ} (h : j < n) :
    part ((List.range n).flatMap g) (∑ l ∈ range j, (g l).length) (g j).length = g j := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + 1 + r := ⟨n - j - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc, ← Nat.add_zero (∑ l ∈ range j, _),
    part_right _ _ (flat_length g j), List.flatMap_singleton, part_left _ _ rfl]
theorem erase_flat (f : ℕ → Bytes) (n i : ℕ) :
    ((List.range n).erase i).flatMap f = (List.range n).flatMap fun j => if i = j then [] else f j := by
  rw [List.nodup_range.erase_eq_filter]
  induction List.range n with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]
    by_cases c : i = a
    · simp [c]
    · simp [c, Ne.symm c]
theorem at_range {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by simp [h]

/-! ## The relay -/
section
variable {d : Description} {n : ℕ} {c : ℕ → Bytes} {g : ℕ → ℕ → Bytes}
/-- The values for all and the parts from party to party have the lengths of round n. -/
structure Fit (d : Description) (n : ℕ) (c : ℕ → Bytes) (g : ℕ → ℕ → Bytes) : Prop where
  (round : n ≤ 3) (common : ∀ i, (c i).length = 64) (width : ∀ i j, (g i j).length = d.width n i j)
def values (d : Description) (c : ℕ → Bytes) : Bytes := (List.range d.ρ.N).flatMap c
def message (d : Description) (c : ℕ → Bytes) (g : ℕ → ℕ → Bytes) (i : ℕ) : Bytes := c i ++ (List.range d.ρ.N).flatMap (g i)
def answer (d : Description) (c : ℕ → Bytes) (g : ℕ → ℕ → Bytes) (j : ℕ) : Bytes := values d c ++ (List.range d.ρ.N).flatMap (g · j)
theorem Fit.values_length (h : Fit d n c g) : (values d c).length = 64 * d.ρ.N := by
  rw [values, length_flatMap_const _ _ 64 h.common, List.length_range]
theorem Fit.relay (h : Fit d n c g) {seen : List Bytes} (hn : seen.length + 1 = n) :
    d.relay seen ((List.range d.ρ.N).map (message d c g)) = .ok (values d c, (List.range d.ρ.N).map (answer d c g)) := by
  have := h.round
  have e : d.common n = 64 := by rw [Description.common, if_neg (by omega), if_neg (by omega)]
  rw [Description.relay]
  simp only [hn, e]
  rw [need_pos ⟨by simp, by omega⟩, need_pos fun i hi => by
    rw [at_range _ hi, message, List.length_append, h.common, flat_length]; simp only [h.width]]
  have a : ((List.range d.ρ.N).map (message d c g)).flatMap (·.take 64) = values d c := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun i _ => List.take_left' (h.common i)
  show Except.ok _ = _
  rw [a]
  refine congrArg (Except.ok <| Prod.mk _ ·) (List.map_congr_left fun j hj => congrArg (_ ++ ·) (List.flatMap_congr fun i hi => ?_))
  rw [at_range _ (List.mem_range.1 hi), message, part_right _ _ (h.common i)]
  simp only [← h.width]
  exact part_flat (g i) (List.mem_range.1 hj)
variable {u : Run}
theorem Fit.piece (h : Fit u.d u.round c g) {j : ℕ} (hj : j < u.d.ρ.N) : u.piece (answer u.d c g u.k.i) j = g j u.k.i := by
  rw [Run.piece, answer, part_right _ _ h.values_length]
  simp only [← h.width]
  exact part_flat (g · u.k.i) hj
theorem Fit.value (h : Fit d n c g) {j : ℕ} (hj : j < d.ρ.N) (rest : Bytes) : part (values d c ++ rest) (64 * j) 64 = c j := by
  rw [values, part_flatMap _ _ 64 h.common rest j (by simpa), List.getElem_range]
theorem Fit.list (h : Fit u.d u.round c g) (hi : u.k.i < u.d.ρ.N) (ho : c u.k.i = u.own) :
    u.list (answer u.d c g u.k.i) = .ok (values u.d c) := by
  rw [Run.list, Run.sized, need_pos (by rw [answer, List.length_append, h.values_length, flat_length]; simp only [h.width]),
    need_pos (by rw [answer, h.value hi, ho]), answer, List.take_left' h.values_length]
  rfl
end

/-! ## The parties -/
theorem asked {i : ℕ} (h : i < 19) : ∃ dz b, Receiver.start toy (seed i) (D true).bytes (seed 21) = .ok (⟨D true, i, dz⟩, b) := by
  rw [Receiver.start, for_deal]
  simp only [bind, Except.bind, party true h]
  rw [need_pos ((by decide +kernel : ∀ i < 19, seed 21 ≠ zeros 64 ∧ seed 21 ≠ seed i) i h)]
  exact ⟨_, _, rfl⟩
attribute [local irreducible] Hk handed holding dealer D
abbrev E : Description := D false
theorem E_N : E.ρ.N = 19 := by unfold E D; rfl
def base (i : ℕ) : Run := ⟨E, seed i, first (Hk "run" [seed i, E.did, le 2 i, le 4 1, seed 20]) 64, 1, ⟨E.ρ, [], [], i, [], fun _ => []⟩,
  fun _ => ([], []), [], [], [], [], [], 0⟩
def cm (i : ℕ) : Bytes := E.coin i ((base i).draw 0 0 64)
def shared (i H : ℕ) : Bytes := if dealer E.ρ H = i then (base i).draw 1 ((holding E.ρ (2 ^ i)).idxOf H) 32 else zeros 32
def link (i j : ℕ) : List Bytes := linked E.did i j (cm i) (Z 1568, Z 32)
def box (i j : ℕ) : Bytes := let plain := (handed E.ρ i j).flatMap (shared i); xorBytes (first (Hk "pad" (link i j)) plain.length) plain
/-- The part from i to j in round 1. -/
def parcel (i j : ℕ) : Bytes := if i = j then [] else Z 1568 ++ box i j ++ first (Hk "tag" (link i j ++ [box i j])) 32
def begun (i : ℕ) : Run :=
  { base i with k := { (base i).k with own := (base i).draw 6 0 32, shared := shared i }, sent := fun _ => (Z 1568, Z 32), own := cm i }
theorem box_length (i j : ℕ) : (box i j).length = 32 * (handed E.ρ i j).length := by
  have (H : ℕ) : (shared i H).length = 32 := by unfold shared; split <;> simp [Run.draw, zeros]
  simp [box, xorBytes, -List.length_flatMap, length_flatMap_const _ _ 32 this]
theorem fit_one : Fit E 1 cm parcel := ⟨by omega, fun _ => first_length .., fun i j => by
  unfold parcel Description.width
  by_cases c : i = j <;> simp [c, box_length]; omega⟩
theorem started {i : ℕ} (h : i < 19) : Run.start toy (seed i) E.bytes 1 (seed 20) = .ok (begun i, message E cm parcel i) := by
  rw [Run.start, for_runs]
  simp only [bind, Except.bind, party false h]
  rw [need_pos ⟨le_rfl, by norm_num, (apart.2.2 i (by omega)).2.2, (apart.2.2 i (by omega)).2.1⟩, Run.others, erase_flat]
  rfl
theorem compared {i : ℕ} (h : i < 19) : ∃ u c g, (begun i).reply toy (answer E cm parcel i) = .ok (.inl (u, c ++ (List.range E.ρ.N).flatMap g)) ∧
    c.length = 64 ∧ ∀ j, (g j).length = E.width 2 i j := by
  have F : Fit (begun i).d (begun i).round cm parcel := fit_one
  have L : (begun i).list (answer E cm parcel i) = .ok (values E cm) := F.list (E_N ▸ h) rfl
  have P {j : ℕ} (hj : j ∈ (begun i).others) : (begun i).piece (answer E cm parcel i) j =
      Z 1568 ++ (box j i ++ first (Hk "tag" (link j i ++ [box j i])) 32) ∧ part (values E cm) (64 * j) 64 = cm j := by
    rw [Run.others, List.nodup_range.mem_erase_iff, List.mem_range] at hj
    exact ⟨(F.piece hj.2).trans ((if_neg hj.1).trans (List.append_assoc ..)), by simpa using fit_one.value hj.2 []⟩
  rw [Run.reply, if_neg (show ¬ (begun i).round = 4 from (by omega : ¬ 1 = 4)), if_pos (show (begun i).round = 1 from rfl), Run.compare, L]
  simp only [bind, Except.bind]
  rw [need_pos fun j hj => ?_, Run.others, erase_flat]
  · refine ⟨_, _, _, rfl, first_length .., fun j => ?_⟩
    show List.length (if i = j then _ else _) = _
    unfold Description.width
    by_cases c : i = j <;> simp [c, Run.same]
  · have b : part ((begun i).piece (answer E cm parcel i) j) 1568 (32 * (handed E.ρ j i).length) = box j i := by
      rw [(P hj).1, ← Nat.add_zero 1568, part_right _ _ (Z_length _), part_left _ _ (box_length j i)]
    show List.drop (1568 + (part _ 1568 (32 * (handed E.ρ j i).length)).length) _ =
      first (Hk "tag" (linked E.did j i _ (_, Z 32) ++ [part _ 1568 (32 * (handed E.ρ j i).length)])) 32
    rw [b, (P hj).2, (P hj).1, List.take_left' (Z_length _), ← List.drop_drop, List.drop_left' (Z_length _), List.drop_left]
    rfl
end Refine.RimeEarned.Witness.Keys.Small
