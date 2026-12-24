import Ogive.Proof.Plan.Circuit
/-! # What a wire reads, layers, and values on plain bits -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ}

/-- Each gate that the wire reads meets P. -/
def Wire.Reads (P : ℕ → Prop) : Wire → Prop | gate t => P t | add x y => x.Reads P ∧ y.Reads P | _ => True
theorem Wire.reads_of_most {L : ℕ → ℕ} {m : ℕ} {P : ℕ → Prop} (hP : ∀ t, L t ≤ m → P t) {w : Wire} (h : w.most L ≤ m) : w.Reads P := by
  induction w with
  | gate t => exact hP t h
  | add x y hx hy => exact ⟨hx (le_of_max_le_left h), hy (le_of_max_le_right h)⟩
  | _ => trivial
theorem Wire.most_congr {L L' : ℕ → ℕ} {w : Wire} (h : w.Reads fun t => L t = L' t) : w.most L = w.most L' := by
  induction w with
  | gate t => exact h
  | add x y hx hy => simp only [most, hx h.1, hy h.2]
  | _ => rfl
theorem Wire.value_congr {R : Fin 3 → ℕ → Bits J} {z z' : ℕ → Bits J} {w : Wire} (h : w.Reads fun t => z t = z' t) : w.value R z = w.value R z' := by
  induction w with
  | gate t => exact h
  | add x y hx hy => simp only [value, hx h.1, hy h.2]
  | _ => rfl
theorem Wire.piece_congr {g : Fin 3} {s s' : Store J} (hb : s.bit = s'.bit) {w : Wire} (h : w.Reads fun t => s.z t = s'.z t) :
    w.piece g s = w.piece g s' := by
  induction w with
  | gate t => exact h
  | add x y hx hy => simp only [piece, hx h.1, hy h.2]
  | _ => simp only [piece, hb]
theorem Gate.most_le {L : ℕ → ℕ} {m : ℕ} {G : Gate} : G.most L ≤ m ↔ ∀ p ∈ G, p.1.most L ≤ m ∧ p.2.most L ≤ m := by
  induction G with
  | nil => simp [most]
  | cons p G ih => simp only [most, List.map_cons, List.foldr_cons, max_le_iff, List.forall_mem_cons] at ih ⊢; rw [ih]
/-- Each gate that a factor reads meets P. -/
def Gate.Reads (P : ℕ → Prop) (G : Gate) : Prop := ∀ p ∈ G, p.1.Reads P ∧ p.2.Reads P
theorem Gate.reads_of_most {L : ℕ → ℕ} {m : ℕ} {P : ℕ → Prop} (hP : ∀ t, L t ≤ m → P t) {G : Gate} (h : G.most L ≤ m) : G.Reads P :=
  fun p hp => ⟨Wire.reads_of_most hP (most_le.1 h p hp).1, Wire.reads_of_most hP (most_le.1 h p hp).2⟩
theorem Gate.most_congr {L L' : ℕ → ℕ} {G : Gate} (h : G.Reads fun t => L t = L' t) : G.most L = G.most L' := by
  unfold most; rw [List.map_congr_left fun p hp => by rw [Wire.most_congr (h p hp).1, Wire.most_congr (h p hp).2]]
theorem Gate.value_congr {R : Fin 3 → ℕ → Bits J} {z z' : ℕ → Bits J} {G : Gate} (h : G.Reads fun t => z t = z' t) : G.value R z = G.value R z' := by
  unfold value; rw [List.map_congr_left fun p hp => by rw [Wire.value_congr (h p hp).1, Wire.value_congr (h p hp).2]]

/-- A list that gains one value for each gate, from the values before. -/
theorem fold_spec {β : Type} (d : β) (F : (ℕ → β) → Gate → β) (hF : ∀ G z z', (Gate.Reads (fun t => z t = z' t) G) → F z G = F z' G) (l : List Gate)
    (ord : ∀ t < l.length, Gate.most (· + 1) (l.getD t []) ≤ t) : let L := l.foldl (fun L G => L ++ [F (L.getD · d) G]) []
    L.length = l.length ∧ ∀ t < l.length, L.getD t d = F (L.getD · d) (l.getD t []) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l G ih =>
    have o (t) (h : t < l.length) : (l ++ [G]).getD t [] = l.getD t [] := List.getD_append _ _ _ _ h
    obtain ⟨len, val⟩ := ih fun t h => o t h ▸ ord t (by simp; omega)
    rw [List.foldl_concat]
    set L := l.foldl (fun L G => L ++ [F (L.getD · d) G]) []
    refine ⟨by simp [len], fun t ht => ?_⟩
    have ht' : t ≤ l.length := by simpa [Nat.lt_succ_iff] using ht
    rw [hF _ _ (L.getD · d) (Gate.reads_of_most (fun u (hu : u + 1 ≤ t) => List.getD_append _ _ _ _ (by omega)) (ord t ht))]
    rcases ht'.lt_or_eq with h | rfl
    · rw [List.getD_append _ _ _ _ (len ▸ h), o t h, val t h]
    · rw [List.getD_append_right _ _ _ _ len.le, List.getD_append_right _ _ _ _ le_rfl]; simp [len]

namespace Circuit
variable {C : Circuit}
theorem Ordered.below (h : C.Ordered) : ∀ t < C.size, Gate.most (· + 1) (C.gates.getD t []) ≤ t := fun t ht => by
  rw [List.getD_eq_getElem _ _ ht]; exact h ⟨t, ht⟩
theorem Ordered.reads (h : C.Ordered) {t : ℕ} (ht : t < C.size) {P : ℕ → Prop} (hP : ∀ u < t, P u) : Gate.Reads P (C.gates.getD t []) :=
  Gate.reads_of_most hP (h.below t ht)
theorem Has.reads {w : Wire} (h : C.Has w) {P : ℕ → Prop} (hP : ∀ u < C.size, P u) : w.Reads P := Wire.reads_of_most hP h
theorem Ordered.layer_eq (h : C.Ordered) {t : ℕ} (ht : t < C.size) : C.layer t = Gate.most C.layer (C.gates.getD t []) + 1 :=
  (fold_spec 0 (fun L G => G.most L + 1) (fun _ _ _ e => by rw [Gate.most_congr e]) C.gates h.below).2 t ht
theorem Ordered.length_layers (h : C.Ordered) : C.layers.length = C.size :=
  (fold_spec 0 (fun L G => G.most L + 1) (fun _ _ _ e => by rw [Gate.most_congr e]) C.gates h.below).1
theorem Ordered.layer_zero (h : C.Ordered) {t : ℕ} (ht : C.size ≤ t) : C.layer t = 0 := List.getD_eq_default _ _ (h.length_layers ▸ ht)
theorem Ordered.layer_pos (h : C.Ordered) {t : ℕ} (ht : t < C.size) : 0 < C.layer t := h.layer_eq ht ▸ Nat.succ_pos _
/-- A gate reads gates of lower layers alone. -/
theorem Ordered.lower (h : C.Ordered) {t : ℕ} (ht : t < C.size) {P : ℕ → Prop} (hP : ∀ u, C.layer u < C.layer t → P u) : Gate.Reads P (C.gates.getD t []) :=
  Gate.reads_of_most (L := C.layer) (fun u hu => hP u (h.layer_eq ht ▸ Nat.lt_succ_of_le hu)) le_rfl
theorem layer_le (C : Circuit) (t : ℕ) : C.layer t ≤ C.depth := by
  unfold layer depth
  induction C.layers generalizing t with
  | nil => simp
  | cons a l ih => cases t with
    | zero => simp
    | succ t => exact (ih t).trans (le_max_right _ _)
theorem Ordered.plain (h : C.Ordered) (R : Fin 3 → ℕ → Bits J) : C.Holds R ((C.plain R).getD · 0) :=
  (fold_spec 0 (fun z G => G.value R z) (fun _ _ _ e => Gate.value_congr e) C.gates h.below).2
theorem Ordered.unique (h : C.Ordered) {R : Fin 3 → ℕ → Bits J} {z z' : ℕ → Bits J} (a : C.Holds R z) (b : C.Holds R z') : ∀ t < C.size, z t = z' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih => intro ht; rw [a t ht, b t ht]; exact Gate.value_congr (h.reads ht fun u hu => ih u hu (hu.trans ht))
/-- A function that meets the rule of layers is the layer. -/
theorem Ordered.layers_eq (h : C.Ordered) {L : ℕ → ℕ} (hL : ∀ t < C.size, L t = Gate.most L (C.gates.getD t []) + 1) : C.layers = (List.range C.size).map L := by
  have e : ∀ t < C.size, C.layer t = L t := fun t => by
    induction t using Nat.strong_induction_on with
    | _ t ih => intro ht; rw [h.layer_eq ht, hL t ht, Gate.most_congr (h.reads ht fun u hu => ih u hu (hu.trans ht))]
  refine List.ext_getElem (by simp [h.length_layers]) fun t a _ => ?_
  rw [List.getElem_map, List.getElem_range, ← e t (h.length_layers ▸ a), layer, List.getD_eq_getElem _ _ a]
end Circuit
end Ogive.Wires
