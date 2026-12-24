import Gyre.Keyed.Quantum.Proof.ShiftSim
/-! # Single reads in the two runs

A read of honest code on the shifted tables at the moved point gives the value of the read on the tables at the point, up
to the shift of the value itself, whenever the point is exact: where the shift moves something, honest code reads at the
dealer's key, the tag key, the pad key or the uniform link key. A read of the adversary in game 1 gives the same value on
both tables while the shift moves nothing that is shown. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α : Type}

/-- The private entry of a point, and the adversary's entry. -/
abbrev Table.pv (T : Table p π) (x : In p π) : x.Out := T (.inr (.inr (.inl x)))
abbrev Table.ad (T : Table p π) (x : In p π) : x.Out := T (.inr (.inl x))
section
variable (T : Table p π)
@[simp] theorem evalT_ask' [Inhabited α] (y) (k : _ → Tabs p π α) : evalT T (Prog.ask y k) = evalT T (k (T y)) := rfl
@[simp] theorem evalT_ret' [Inhabited α] (a : α) : evalT T (Prog.ret a : Tabs p π α) = a := rfl
theorem Table.pv_congr {x y : In p π} (h : x = y) : HEq (T.pv x) (T.pv y) := by subst h; rfl
theorem Table.ad_congr {x y : In p π} (h : x = y) : HEq (T.ad x) (T.ad y) := by subst h; rfl
/-- The program reads the late tables alone. -/
def OnlyLate : Tabs p π α → Prop
  | .ret _ => True
  | .draw _ _ => True
  | .ask (.inl _) k => ∀ r, OnlyLate (k r)
  | .ask (.inr _) _ => False
theorem OnlyLate.bind {β : Type} {c : Tabs p π α} {f : α → Tabs p π β} (hc : OnlyLate c) (hf : ∀ a, OnlyLate (f a)) :
    OnlyLate (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => trivial
  | ask y k ih => rcases y with y | y; · exact fun r => ih r (hc r)
                  · exact hc.elim
theorem OnlyLate.each {n : ℕ} {f : Fin n → Tabs p π α} (h : ∀ i, OnlyLate (f i)) : OnlyLate (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [each_succ]
    exact OnlyLate.bind (h 0) fun _ => OnlyLate.bind (ih fun i => h i.succ) fun _ => trivial
theorem onlyLate_late (x : Late.In (kinds p π)) : OnlyLate (late x) := fun _ => trivial
theorem onlyLate_column (k sid d b) (i l : Party p) : OnlyLate (column (π := π) k sid d b i l) := by
  unfold column
  refine OnlyLate.each ?_
  intro c
  exact onlyLate_late _
theorem evalT_onlyLate [Inhabited α] {T' : Table p π} (h : ∀ y, T' (.inl y) = T (.inl y)) {c : Tabs p π α} (hc : OnlyLate c) :
    evalT T' c = evalT T c := by
  induction c with
  | ret a => rfl
  | draw q k ih => rfl
  | ask y k ih => rcases y with y | y
                  · show evalT T' (k (T' (.inl y))) = evalT T (k (T (.inl y))); rw [h y]; exact ih _ (hc _)
                  · exact hc.elim
end

attribute [local irreducible] column
section Reads
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
theorem rd_mask (b K ct sid i l κ) : rd T z ν inlaid m (.mask b K ct sid i l κ) =
    if b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K then T.pv (.mask b K ct sid i l κ) else T.ad (.mask b K ct sid i l κ) := by
  unfold rd look
  by_cases h : b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K <;> simp [h, pub, priv, side, call]
theorem rd_kappa (k sid i l) : rd T z ν inlaid m (.kappa k sid i l) =
    if i ∉ p.C ∧ (T.keys (sid, i)).1 l = k then T.pv (.kappa k sid i l) else T (.inl (.kappa k sid i l)) := by
  unfold rd look
  simp only [Table.keys] at *
  by_cases h : i ∈ p.C
  · simp [h, pub, late, call]
  · by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, late, priv, side, drawn, call]
theorem rd_stream (hin : ¬ inlaid) (k sid i l) : rd T z ν inlaid m (.stream k sid i l) =
    if i ∉ p.C ∧ (T.keys (sid, i)).1 l = k then T.pv (.stream k sid i l) else T (.inl (.stream k sid i l)) := by
  unfold rd look
  simp only [Table.keys] at *
  by_cases h : i ∈ p.C
  · simp [h, pub, late, call]
  · by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', hin, pub, late, priv, side, drawn, call]
theorem rd_half (k sid i l) : rd T z ν inlaid m (.half k sid i l) =
    if i ∉ p.C ∧ (T.keys (sid, i)).1 l = k then T.pv (.half k sid i l) else T.ad (.half k sid i l) := by
  unfold rd look
  simp only [Table.keys] at *
  by_cases h : i ∈ p.C
  · simp [h, pub, side, call]
  · by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, priv, side, drawn, call]
theorem rd_tagKey (k sid i l) : rd T z ν inlaid m (.tagKey k sid i l) =
    if i ∉ p.C ∧ (T.keys (sid, i)).1 l = k then T.pv (.tagKey k sid i l) else T.ad (.tagKey k sid i l) := by
  unfold rd look
  simp only [Table.keys] at *
  by_cases h : i ∈ p.C
  · simp [h, pub, side, call]
  · by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, priv, side, drawn, call]
theorem rd_tag (k sid i l y) : rd T z ν inlaid m (.tag k sid i l y) =
    if i ∉ p.C ∧ k = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l) then T.pv (.tag 0 sid i l y) else T.ad (.tag k sid i l y) := by
  unfold rd look
  simp only [Table.keys] at *
  by_cases h : i ∈ p.C
  · simp [h, pub, call, side]
  · by_cases h' : k = T.pv (.tagKey ((T (.inr (.inr (.inr (sid, i))))).1 l) sid i l) <;> simp [h, h', pub, priv, side, drawn, call]
/-- The pad key of an honest pair in the batch. -/
def Table.padKey (sid : Digest) (i l : Party p) : Key :=
  T.pv (.half ((T.keys (sid, i)).1 l) sid i l) + T.pv (.half ((T.keys (sid, l)).1 i) sid l i)
theorem rd_pad (k sid i l d b) : rd T z ν inlaid m (.pad k sid i l d b) =
    if h : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C then
      (if k = T.padKey sid i l then evalT T (column none sid d ⟨b, h.1⟩ i l) else T.ad (.pad k sid i l d b))
    else evalT T (pub (.pad k sid i l d b)) := by
  unfold rd look
  simp only [true_or, and_true]
  split
  · rename_i h
    simp only [Table.padKey, Table.keys] at *
    by_cases h' : k = T.pv (.half ((T (.inr (.inr (.inr (sid, i))))).1 l) sid i l) + T.pv (.half ((T (.inr (.inr (.inr (sid, l))))).1 i) sid l i)
    · simp only [h', if_true]; simp [priv, side, drawn, call]
    · have h2 : ¬ (b ≤ p.N ∧ (i ∈ p.C ∨ l ∈ p.C)) := fun e => e.2.elim h.2.2.1 h.2.2.2
      simp only [h', if_false]; simp [h', h2, priv, side, drawn, call, pub]
  · rfl
end Reads

section Moves
variable (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) (inlaid : Prop)
  (m m' : Mem p π)
theorem late_table (y) : (δ.table z₀ T) (.inl y) = T (.inl y) := rfl
theorem evalT_pub (x : In p π) : evalT (δ.table z₀ T) (pub x) = evalT T (pub x) := by
  cases x with
  | pad k sid i l d b =>
    dsimp only [pub]
    split
    · exact evalT_onlyLate T (late_table δ z₀ T) (onlyLate_column ..)
    · rfl
  | _ => rfl
theorem rd_move_kappa {k k' : Key} {sid : Digest} {i l : Party p} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → i ∉ p.C ∧ (T.keys (sid, i)).1 l = k) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.kappa k' sid i l) = rd T (withU z₀ u) ν inlaid m (.kappa k sid i l) := by
  rw [rd_kappa, rd_kappa, Shift.table_keys]
  by_cases hD : δ.D sid i l = 0
  · obtain rfl : k' = k := by rw [hk, hD, add_zero]
    have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by
      rw [show δ.dk (sid, i) l = δ.D sid i l from rfl, hD, add_zero]
    simp only [Pi.add_apply, e]
    split
    · exact eq_of_heq (T.pv_congr (by rw [hD, add_zero]))
    · rfl
  · obtain ⟨hi, rfl⟩ := hx hD
    subst hk
    simp only [Pi.add_apply, show δ.dk (sid, i) l = δ.D sid i l from rfl, hi, not_false_eq_true, true_and, if_true]
    exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem rd_move_stream (hin : ¬ inlaid) {k k' : Key} {sid : Digest} {i l : Party p} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → i ∉ p.C ∧ (T.keys (sid, i)).1 l = k) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.stream k' sid i l) = rd T (withU z₀ u) ν inlaid m (.stream k sid i l) := by
  rw [rd_stream _ _ _ _ _ hin, rd_stream _ _ _ _ _ hin, Shift.table_keys]
  by_cases hD : δ.D sid i l = 0
  · obtain rfl : k' = k := by rw [hk, hD, add_zero]
    have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by
      rw [show δ.dk (sid, i) l = δ.D sid i l from rfl, hD, add_zero]
    simp only [Pi.add_apply, e]
    split
    · exact eq_of_heq (T.pv_congr (by rw [hD, add_zero]))
    · rfl
  · obtain ⟨hi, rfl⟩ := hx hD
    subst hk
    simp only [Pi.add_apply, show δ.dk (sid, i) l = δ.D sid i l from rfl, hi, not_false_eq_true, true_and, if_true]
    exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem rd_move_half {k k' : Key} {sid : Digest} {i l : Party p} (hk : k' = k + δ.D sid i l)
    (hx : (δ.D sid i l ≠ 0 ∨ δ.dh (sid, i) l ≠ 0) → i ∉ p.C ∧ (T.keys (sid, i)).1 l = k) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.half k' sid i l) = rd T (withU z₀ u) ν inlaid m (.half k sid i l) + δ.dh (sid, i) l := by
  rw [rd_half, rd_half, Shift.table_keys]
  by_cases hD : δ.D sid i l = 0 ∧ δ.dh (sid, i) l = 0
  · obtain rfl : k' = k := by rw [hk, hD.1, add_zero]
    have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by
      rw [show δ.dk (sid, i) l = δ.D sid i l from rfl, hD.1, add_zero]
    simp only [Pi.add_apply, e, hD.2, add_zero]
    split
    · change (T.pv (.half (_ + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
      rw [hD.2, add_zero]; exact eq_of_heq (T.pv_congr (by rw [hD.1, add_zero]))
    · rfl
  · obtain ⟨hi, rfl⟩ := hx (by tauto)
    subst hk
    simp only [Pi.add_apply, show δ.dk (sid, i) l = δ.D sid i l from rfl, hi, not_false_eq_true, true_and, if_true]
    show (T.pv (.half ((T.keys (sid, i)).1 l + δ.D sid i l + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem rd_move_tagKey {k k' : Key} {sid : Digest} {i l : Party p} (hk : k' = k + δ.D sid i l)
    (hx : (δ.D sid i l ≠ 0 ∨ δ.dt (sid, i) l ≠ 0) → i ∉ p.C ∧ (T.keys (sid, i)).1 l = k) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.tagKey k' sid i l) = rd T (withU z₀ u) ν inlaid m (.tagKey k sid i l) + δ.dt (sid, i) l := by
  rw [rd_tagKey, rd_tagKey, Shift.table_keys]
  by_cases hD : δ.D sid i l = 0 ∧ δ.dt (sid, i) l = 0
  · obtain rfl : k' = k := by rw [hk, hD.1, add_zero]
    have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by
      rw [show δ.dk (sid, i) l = δ.D sid i l from rfl, hD.1, add_zero]
    simp only [Pi.add_apply, e, hD.2, add_zero]
    split
    · change (T.pv (.tagKey (_ + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
      rw [hD.2, add_zero]; exact eq_of_heq (T.pv_congr (by rw [hD.1, add_zero]))
    · rfl
  · obtain ⟨hi, rfl⟩ := hx (by tauto)
    subst hk
    simp only [Pi.add_apply, show δ.dk (sid, i) l = δ.D sid i l from rfl, hi, not_false_eq_true, true_and, if_true]
    show (T.pv (.tagKey ((T.keys (sid, i)).1 l + δ.D sid i l + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem rd_move_mask {b : Bool} {K K' : Key} {ct : π.kem.CT} {sid : Digest} {i l : Party p} {κ : Digest}
    (hK : K' = K + δ.U z₀ b l ct)
    (hx : (δ.U z₀ b l ct ≠ 0 ∨ δ.D sid i l ≠ 0) → b = false ∧ l ∉ p.C ∧ uniformKey p.C True (withU z₀ u) l ct = some K) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.mask b K' ct sid i l κ) = rd T (withU z₀ u) ν inlaid m (.mask b K ct sid i l κ) + δ.D sid i l := by
  rw [rd_mask, rd_mask]
  by_cases h0 : δ.U z₀ b l ct = 0 ∧ δ.D sid i l = 0
  · have hKK : K = K' := by rw [hK, h0.1, add_zero]
    subst hKK
    have e2 : b = false → l ∉ p.C → uniformKey p.C True (withU z₀ (δ.uni u)) l ct = uniformKey p.C True (withU z₀ u) l ct := by
      rintro rfl hl; rw [uniformKey_withU δ z₀ u hl, h0.1]; simp
    rw [h0.2, add_zero]
    by_cases hc : b = false ∧ l ∉ p.C ∧ uniformKey p.C True (withU z₀ u) l ct = some K
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, (e2 hc.1 hc.2.1).trans hc.2.2⟩]
      change (T.pv (.mask b (_ + δ.U z₀ b l ct) ct sid i l κ) : Key) + δ.D sid i l = _
      rw [h0.2, add_zero]; exact eq_of_heq (T.pv_congr (by rw [h0.1, add_zero]))
    · rw [if_neg hc, if_neg fun h => hc ⟨h.1, h.2.1, (e2 h.1 h.2.1).symm.trans h.2.2⟩]; rfl
  · obtain ⟨rfl, hl, hu⟩ := hx (by tauto)
    have hu' : uniformKey p.C True (withU z₀ (δ.uni u)) l ct = some K' := by rw [uniformKey_withU δ z₀ u hl, hu, hK]; rfl
    rw [if_pos ⟨rfl, hl, hu'⟩, if_pos ⟨rfl, hl, hu⟩]
    change (T.pv (.mask false (K' + δ.U z₀ false l ct) ct sid i l κ) : Key) + δ.D sid i l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [hK, key_add_add]))
theorem tagKey_table (sid : Digest) (i l : Party p) :
    (δ.table z₀ T).pv (.tagKey (((δ.table z₀ T).keys (sid, i)).1 l) sid i l) =
      T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l) + δ.dt (sid, i) l := by
  rw [Shift.table_keys]
  change (T.pv (.tagKey (((T.keys (sid, i)).1 + δ.dk (sid, i)) l + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
  congr 1; exact eq_of_heq (T.pv_congr (by simp only [Pi.add_apply, Shift.D, key_add_add]))
theorem rd_move_tag {k k' : Key} {sid : Digest} {i l : Party p} {y : Digest} (hk : k' = k + δ.dt (sid, i) l)
    (hx : δ.dt (sid, i) l ≠ 0 → i ∉ p.C ∧ k = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l)) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.tag k' sid i l y) = rd T (withU z₀ u) ν inlaid m (.tag k sid i l y) := by
  rw [rd_tag, rd_tag, tagKey_table]
  have ec : (k' = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l) + δ.dt (sid, i) l) ↔ k = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l) := by
    rw [hk]; exact add_left_inj _
  by_cases hd : δ.dt (sid, i) l = 0
  · obtain rfl : k' = k := by rw [hk, hd, add_zero]
    simp only [ec]
    split
    · rfl
    · rfl
  · obtain ⟨hi, hk0⟩ := hx hd
    rw [if_pos ⟨hi, ec.2 hk0⟩, if_pos ⟨hi, hk0⟩]; rfl
theorem padKey_table (sid : Digest) (i l : Party p) :
    (δ.table z₀ T).padKey sid i l = T.padKey sid i l + δ.dh (sid, i) l + δ.dh (sid, l) i := by
  unfold Table.padKey
  rw [Shift.table_keys, Shift.table_keys]
  change ((T.pv (.half (((T.keys (sid, i)).1 + δ.dk (sid, i)) l + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l) +
    ((T.pv (.half (((T.keys (sid, l)).1 + δ.dk (sid, l)) i + δ.D sid l i) sid l i) : Key) + δ.dh (sid, l) i) = _
  have e1 : (T.pv (.half (((T.keys (sid, i)).1 + δ.dk (sid, i)) l + δ.D sid i l) sid i l) : Key) = T.pv (.half ((T.keys (sid, i)).1 l) sid i l) :=
    eq_of_heq (T.pv_congr (by simp only [Pi.add_apply, Shift.D, key_add_add]))
  have e2 : (T.pv (.half (((T.keys (sid, l)).1 + δ.dk (sid, l)) i + δ.D sid l i) sid l i) : Key) = T.pv (.half ((T.keys (sid, l)).1 i) sid l i) :=
    eq_of_heq (T.pv_congr (by simp only [Pi.add_apply, Shift.D, key_add_add]))
  rw [e1, e2]; abel
theorem rd_move_pad {k k' : Key} {sid : Digest} {i l : Party p} {d : Digest} {b : ℕ}
    (hk : k' = k + δ.dh (sid, i) l + δ.dh (sid, l) i)
    (hx : (δ.dh (sid, i) l ≠ 0 ∨ δ.dh (sid, l) i ≠ 0) → b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ k = T.padKey sid i l) :
    rd (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' (.pad k' sid i l d b) = rd T (withU z₀ u) ν inlaid m (.pad k sid i l d b) := by
  rw [rd_pad, rd_pad, padKey_table]
  have ec : k' = T.padKey sid i l + δ.dh (sid, i) l + δ.dh (sid, l) i ↔ k = T.padKey sid i l := by
    rw [hk, add_assoc, add_assoc]; exact add_left_inj _
  by_cases hd : δ.dh (sid, i) l = 0 ∧ δ.dh (sid, l) i = 0
  · obtain rfl : k' = k := by rw [hk, hd.1, hd.2, add_zero, add_zero]
    split
    · rename_i h
      simp only [ec]
      split
      · exact evalT_onlyLate T (late_table δ z₀ T) (onlyLate_column ..)
      · rfl
    · exact evalT_pub δ z₀ T _
  · obtain ⟨hb, hil, hi, hl, hk0⟩ := hx (by tauto)
    rw [dif_pos ⟨hb, hil, hi, hl⟩, dif_pos ⟨hb, hil, hi, hl⟩, if_pos hk0, if_pos (ec.2 hk0)]
    exact evalT_onlyLate T (late_table δ z₀ T) (onlyLate_column ..)
end Moves
end Gyre.Keyed.Typed.Lifted
