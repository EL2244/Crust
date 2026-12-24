import Gyre.Records.Quantum.Proof.ShiftLook
import Gyre.Records.Quantum.Proof.HideOk
/-! # Where the two worlds of Hide read differently

A read of the adversary with any flag `all` is evaluated on fixed tables. The two worlds read a point differently only before a stop, and only
where one hidden value is matched: a key of an address that is not shown, its tag key, the pad key of a pair that is not shown on both
sides, or a uniform link key. In world false the adversary reads alike on the tables and on the shifted tables while the shift moves
nothing shown. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column

theorem evalT_bind_noDraw [Inhabited α] [Inhabited β] (T : Table p π) {c : Tabs p π α} (hc : NoDraw c) (f : α → Tabs p π β) :
    evalT T (c >>= f) = evalT T (f (evalT T c)) := by
  induction c with
  | ret a => rfl
  | draw => exact hc.elim
  | ask y k ih => exact ih _ (hc _)

section Eval
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (all : Prop) (m : Mem p π)
/-- The adversary reads the private table at the key of this address and receiver. -/
def Peeks (sid : Digest) (i l : ℕ) : Prop := l ≤ p.T ∧ (all ∨ m.Shown sid i l)
theorem lk_mask (b K ct sid i l κ) : evalT T (look z ν False all False m (.mask b K ct sid i l κ)) =
    if all ∧ b = false ∧ secret z ct = some K then T.pv (.mask b K ct sid i l κ) else T.ad (.mask b K ct sid i l κ) := by
  unfold look
  by_cases h : all ∧ b = false ∧ secret z ct = some K <;> simp [h, pub, priv, side, call]
theorem lk_give (K ct sid V i l) : evalT T (look z ν False all False m (.give K ct sid V i l)) =
    if all ∧ secret z ct = some K then T.pv (.give K ct sid V i l) else T.ad (.give K ct sid V i l) := by
  unfold look
  by_cases h : all ∧ secret z ct = some K <;> simp [h, pub, priv, side, call]
theorem lk_kappa (k sid i l) : evalT T (look z ν False all False m (.kappa k sid i l)) =
    if Peeks all m sid i l ∧ T.keys (sid, i) l = k then T.pv (.kappa k sid i l) else T (.inl (.kappa k sid i l)) := by
  unfold look
  simp only [Table.keys, Peeks, if_false]
  by_cases h : l ≤ p.T ∧ (all ∨ m.Shown sid i l)
  · by_cases h' : nth (T (.inr (.inr (.inr (sid, i))))) l = k <;> simp [h, h', pub, late, priv, side, drawn, call]
  · rw [if_neg h]; exact (if_neg fun e => h e.1).symm
theorem lk_stream (k sid i l) : evalT T (look z ν False all False m (.stream k sid i l)) =
    if Peeks all m sid i l ∧ T.keys (sid, i) l = k then T.pv (.stream k sid i l) else T (.inl (.stream k sid i l)) := by
  unfold look
  simp only [Table.keys, Peeks, if_false]
  by_cases h : l ≤ p.T ∧ (all ∨ m.Shown sid i l)
  · by_cases h' : nth (T (.inr (.inr (.inr (sid, i))))) l = k <;> simp [h, h', pub, late, priv, side, drawn, call]
  · rw [if_neg h]; exact (if_neg fun e => h e.1).symm
theorem lk_half (k sid i l) : evalT T (look z ν False all False m (.half k sid i l)) =
    if Peeks all m sid i l ∧ T.keys (sid, i) l = k then T.pv (.half k sid i l) else T.ad (.half k sid i l) := by
  unfold look
  simp only [Table.keys, Peeks, if_false]
  by_cases h : l ≤ p.T ∧ (all ∨ m.Shown sid i l)
  · by_cases h' : nth (T (.inr (.inr (.inr (sid, i))))) l = k <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg h]; exact (if_neg fun e => h e.1).symm
theorem lk_tagKey (k sid i l) : evalT T (look z ν False all False m (.tagKey k sid i l)) =
    if Peeks all m sid i l ∧ T.keys (sid, i) l = k then T.pv (.tagKey k sid i l) else T.ad (.tagKey k sid i l) := by
  unfold look
  simp only [Table.keys, Peeks, if_false]
  by_cases h : l ≤ p.T ∧ (all ∨ m.Shown sid i l)
  · by_cases h' : nth (T (.inr (.inr (.inr (sid, i))))) l = k <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg h]; exact (if_neg fun e => h e.1).symm
theorem lk_tag (k sid i l y) : evalT T (look z ν False all False m (.tag k sid i l y)) =
    if Peeks all m sid i l ∧ k = T.pv (.tagKey (T.keys (sid, i) l) sid i l) then T.pv (.tag 0 sid i l y) else T.ad (.tag k sid i l y) := by
  unfold look
  simp only [Table.keys, Peeks, if_false]
  by_cases h : l ≤ p.T ∧ (all ∨ m.Shown sid i l)
  · by_cases h' : k = T.pv (.tagKey (nth (T (.inr (.inr (.inr (sid, i))))) l) sid i l) <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg h]; exact (if_neg fun e => h e.1).symm
theorem lk_pad (k sid i l d b) : evalT T (look z ν False all False m (.pad k sid i l d b)) =
    if h : (b < p.N + 1 ∧ i ≠ l ∧ Peeks all m sid i l ∧ Peeks all m sid l i) ∧ k = T.padKey sid i l then
      evalT T (column none sid d ⟨b, h.1.1⟩ i l) else evalT T (pub (.pad k sid i l d b)) := by
  unfold look
  simp only [Peeks, if_false]
  split
  · rename_i h
    by_cases h' : k = T.padKey sid i l
    · refine .trans ?_ (dif_pos ⟨h, h'⟩).symm
      simp only [Table.padKey, Table.keys] at h'
      simp only [h']; simp [priv, side, drawn, call]
    · refine .trans ?_ (dif_neg fun e => h' e.2).symm
      simp only [Table.padKey, Table.keys] at h'
      simp [h', priv, side, drawn, call]
  · rename_i h
    symm
    exact dif_neg fun e => h e.1
variable {m} in
theorem peeks_ne {A B c : Prop} [Decidable c] (hB : ¬ B) {sid : Digest} {i l : ℕ} {a b : α}
    (h : (if Peeks A m sid i l ∧ c then a else b) ≠ if Peeks B m sid i l ∧ c then a else b) : l ≤ p.T ∧ ¬ m.Shown sid i l ∧ c := by
  by_contra n
  refine h (if_congr ⟨fun e => ⟨⟨e.1.1, .inr (by_contra fun s => n ⟨e.1.1, s, e.2⟩)⟩, e.2⟩,
    fun e => ⟨⟨e.1.1, .inr (e.1.2.resolve_left hB)⟩, e.2⟩⟩ rfl rfl)
end Eval

/-! ## Hidden values and the points that name them -/
/-- A hidden value: the key of an address that has dealt, the key of another address, a tag key, the pad key of a pair by the half
of one side, or a uniform link key. -/
abbrev Target (π : Primitives) := (Address × ℕ) ⊕ (Address × ℕ) ⊕ (Address × ℕ) ⊕ (Address × ℕ) ⊕ (Tag π.seats × Slot π)
/-- The hidden value that a point could match. A pad point names the half of a side that is not shown. -/
def tgt (z₀ : Seeds p.N π) (m : Mem p π) : In p π → Option (Target π)
  | .kappa _ sid i l | .half _ sid i l | .tagKey _ sid i l | .stream _ sid i l =>
    some (if m.Dealt sid i then .inl ((sid, i), l) else .inr (.inl ((sid, i), l)))
  | .tag _ sid i l _ => some (.inr (.inr (.inl ((sid, i), l))))
  | .pad _ sid i l _ _ => some (.inr (.inr (.inr (.inl (if m.Shown sid i l then ((sid, l), i) else ((sid, i), l))))))
  | .mask _ _ ct .. | .give _ ct .. => (owner z₀ ct).map fun o => .inr (.inr (.inr (.inr o)))
  | _ => none
/-- The key in the point. -/
def keyIn : In p π → Key
  | .kappa k .. | .half k .. | .tagKey k .. | .stream k .. | .tag k .. | .pad k .. | .mask _ k .. | .give k .. => k
  | _ => 0
/-- The hidden value itself, on the tables and the uniform link keys. -/
def prize (T : Table p π) (u : LinkKeys π) : Target π → Key
  | .inl (a, l) | .inr (.inl (a, l)) => T.keys a l
  | .inr (.inr (.inl (a, l))) => T.pv (.tagKey (T.keys a l) a.1 a.2 l)
  | .inr (.inr (.inr (.inl (a, l)))) => T.padKey a.1 a.2 l
  | .inr (.inr (.inr (.inr o))) => u o.1 o.2
/-- The hidden value is not shown in the memory. -/
def Unshown (m : Mem p π) : Target π → Prop
  | .inl (a, l) => l ≤ p.T ∧ ¬ m.Shown a.1 a.2 l ∧ m.Dealt a.1 a.2
  | .inr (.inl (a, l)) => l ≤ p.T ∧ ¬ m.Dealt a.1 a.2
  | .inr (.inr (.inl (a, l))) => ¬ m.Shown a.1 a.2 l
  | .inr (.inr (.inr (.inl (a, l)))) => a.2 ≠ l ∧ ¬ m.Shown a.1 a.2 l
  | .inr (.inr (.inr (.inr _))) => True
theorem padKey_comm (T : Table p π) (sid : Digest) (i l : ℕ) : T.padKey sid i l = T.padKey sid l i := by
  unfold Table.padKey; exact add_comm _ _
/-- A read with the flag differs from a read without it only where the point names a hidden value that is not shown. -/
theorem look_split (T : Table p π) (z₀ : Seeds p.N π) (u : LinkKeys π) (m : Mem p π) {A B : Prop} (hB : ¬ B) (x : In p π)
    (hx : evalT T (look (withU z₀ u) 0 False A False m x) ≠ evalT T (look (withU z₀ u) 0 False B False m x)) :
    ∃ t, tgt z₀ m x = some t ∧ keyIn x = prize T u t ∧ Unshown m t := by
  have keyed {x : In p π} {sid i l} (e : tgt z₀ m x = some (if m.Dealt sid i then .inl ((sid, i), l) else .inr (.inl ((sid, i), l))))
      (c : keyIn x = T.keys (sid, i) l) (a : l ≤ p.T) (b : ¬ m.Shown sid i l) :
      ∃ t, tgt z₀ m x = some t ∧ keyIn x = prize T u t ∧ Unshown m t := by
    refine ⟨_, e, ?_⟩
    split
    exacts [⟨c, a, b, ‹_›⟩, ⟨c, a, ‹_›⟩]
  have link {x : In p π} {ct} (e : tgt z₀ m x = (owner z₀ ct).map fun o => .inr (.inr (.inr (.inr o))))
      (c : secret (withU z₀ u) ct = some (keyIn x)) : ∃ t, tgt z₀ m x = some t ∧ keyIn x = prize T u t ∧ Unshown m t := by
    rw [secret_owner] at c
    obtain ⟨o, ho, c⟩ := Option.map_eq_some_iff.1 c
    exact ⟨.inr (.inr (.inr (.inr o))), by rw [e, ho]; rfl, c.symm, trivial⟩
  cases x with
  | nonce n i t e => exact (hx rfl).elim
  | coin d => exact (hx rfl).elim
  | hash y => exact (hx rfl).elim
  | mask b K ct sid i l κ =>
    refine link rfl (by_contra fun h => hx ?_)
    rw [lk_mask, lk_mask, if_neg fun e => h e.2.2, if_neg fun e => h e.2.2]
  | give K ct sid V i l =>
    refine link rfl (by_contra fun h => hx ?_)
    rw [lk_give, lk_give, if_neg fun e => h e.2, if_neg fun e => h e.2]
  | kappa k sid i l =>
    rw [lk_kappa, lk_kappa] at hx
    have ⟨a, b, c⟩ := peeks_ne hB hx
    exact keyed rfl c.symm a b
  | half k sid i l =>
    rw [lk_half, lk_half] at hx
    have ⟨a, b, c⟩ := peeks_ne hB hx
    exact keyed rfl c.symm a b
  | tagKey k sid i l =>
    rw [lk_tagKey, lk_tagKey] at hx
    have ⟨a, b, c⟩ := peeks_ne hB hx
    exact keyed rfl c.symm a b
  | stream k sid i l =>
    rw [lk_stream, lk_stream] at hx
    have ⟨a, b, c⟩ := peeks_ne hB hx
    exact keyed rfl c.symm a b
  | tag k sid i l y =>
    rw [lk_tag, lk_tag] at hx
    have ⟨_, b, c⟩ := peeks_ne hB hx
    exact ⟨_, rfl, c, b⟩
  | pad k sid i l d b =>
    have h : i ≠ l ∧ k = T.padKey sid i l ∧ ¬ (m.Shown sid i l ∧ m.Shown sid l i) := by
      by_contra n
      refine hx ?_
      rw [lk_pad, lk_pad]
      by_cases hs : m.Shown sid i l ∧ m.Shown sid l i
      · exact dite_congr (by simp only [Peeks, hs.1, hs.2, or_true]) (fun _ => rfl) fun _ => rfl
      · rw [dif_neg fun e => n ⟨e.1.2.1, e.2, hs⟩, dif_neg fun e => n ⟨e.1.2.1, e.2, hs⟩]
    refine ⟨_, rfl, ?_⟩
    split
    · exact ⟨h.2.1.trans (padKey_comm T sid i l), h.1.symm, fun a => h.2.2 ⟨‹_›, a⟩⟩
    · exact ⟨h.2.1, h.1, ‹_›⟩
/-- The two worlds read a point differently only before a stop, where the point names a hidden value that is not shown. -/
theorem hit_split (T : Table p π) (z₀ : Seeds p.N π) (s : HState p π) (x : In p π)
    (hx : evalT T (hread z₀ true s x) ≠ evalT T (hread z₀ false s x)) :
    ¬ Stopped (withU z₀ s.1) s.2 ∧ ∃ t, tgt z₀ s.2.1 x = some t ∧ keyIn x = prize T s.1 t ∧ Unshown s.2.1 t := by
  refine ⟨fun hc => hx ?_, ?_⟩
  · have e : (true = true ∧ ¬ Stopped (withU z₀ s.1) s.2) = (false = true ∧ ¬ Stopped (withU z₀ s.1) s.2) :=
      propext ⟨fun h => (h.2 hc).elim, fun h => (h.2 hc).elim⟩
    unfold hread
    rw [e]
  refine look_split T z₀ s.1 s.2.1 (A := true = true ∧ ¬ Stopped (withU z₀ s.1) s.2) (B := false = true ∧ ¬ Stopped (withU z₀ s.1) s.2)
    (fun h => by cases h.1) x ?_
  cases x <;> first | exact (hx rfl).elim | exact hx

/-! ## The single shift of one hidden value -/
/-- The offset `d` at the number `l`. -/
def offsetAt (p : Setup) (l : ℕ) (d : Key) : Fin (p.T + 1) → Key := fun i => if i.val = l then d else 0
/-- The shift that moves one hidden value by `d`. -/
def single (t : Target π) (d : Key) : Shift p π := match t with
  | .inl (a, l) => ⟨0, Pi.single a (offsetAt p l d), 0, 0, 0⟩
  | .inr (.inl (a, l)) => ⟨0, 0, Pi.single a (offsetAt p l d), 0, 0⟩
  | .inr (.inr (.inl (a, l))) => ⟨0, 0, 0, Pi.single a (Pi.single l d), 0⟩
  | .inr (.inr (.inr (.inl (a, l)))) => ⟨0, 0, 0, 0, Pi.single a (Pi.single l d)⟩
  | .inr (.inr (.inr (.inr o))) => ⟨Pi.single o.1 (Pi.single o.2 d), 0, 0, 0, 0⟩
theorem nth_offsetAt {l : ℕ} (hl : l ≤ p.T) (d : Key) : nth (offsetAt p l d) l = d := by simp [nth, offsetAt, Nat.lt_succ_of_le hl]
theorem nth_none (l : ℕ) : nth (0 : Fin (p.T + 1) → Key) l = 0 := by simp [nth]
theorem single_ne {ι V : Type} [DecidableEq ι] [Zero V] {a a' : ι} {v : V} (h : (Pi.single a v : ι → V) a' ≠ 0) : a' = a :=
  by_contra fun e => h (by rw [Pi.single_eq_of_ne e])
theorem single_apply_ne {a a' : Address} {l l' : ℕ} {d : Key}
    (h : (Pi.single a (Pi.single l d) : Address → ℕ → Key) a' l' ≠ 0) : a' = a ∧ l' = l := by
  obtain rfl : a' = a := single_ne fun e => h (congrFun e l')
  rw [Pi.single_eq_same] at h
  exact ⟨rfl, single_ne h⟩
theorem offsetAt_ne {a a' : Address} {l l' : ℕ} {d : Key}
    (h : nth ((Pi.single a (offsetAt p l d) : Address → Fin (p.T + 1) → Key) a') l' ≠ 0) : a' = a ∧ l' = l := by
  obtain rfl : a' = a := single_ne fun e => h (by rw [e, nth_none])
  rw [Pi.single_eq_same] at h
  refine ⟨rfl, by_contra fun e => h ?_⟩
  simp [nth, offsetAt, e]
/-- The single shift moves its hidden value by its offset. -/
theorem prize_single (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π) (m : Mem p π) {t : Target π}
    (ht : Unshown m t) (d : Key) : prize ((single t d).table z₀ T) ((single (p := p) t d).uni u) t = prize T u t + d := by
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨⟨sid, i⟩, l⟩ | ⟨⟨sid, i⟩, l⟩ | ⟨i, l⟩
  · simp [prize, single, Shift.table_keys, Shift.D, nth_offsetAt ht.1, nth_none]
  · simp [prize, single, Shift.table_keys, Shift.D, nth_offsetAt ht.1, nth_none]
  · simp only [prize, single]; rw [tagKey_table _ _ _ rfl]; simp
  · simp only [prize, single]; rw [padKey_table _ _ _ rfl rfl]
    have : ((sid, l) : Address) ≠ (sid, i) := fun e => ht.1 (Prod.mk.inj e).2.symm
    simp [Pi.single_eq_of_ne this]
  · simp [prize, single, Shift.uni]
/-- The shift of a value that is not shown moves nothing shown, if no address that has dealt bears the number of a corrupt member. -/
theorem live_of_unshown {m : Mem p π} (ho : ∀ e ∈ m.dealt, ∀ i ∈ e.2, ¬ m.Dealt e.1.1 i) {t : Target π} (ht : Unshown m t) (d : Key) :
    (single t d).Live m := by
  have z (l : ℕ) : ¬ nth (0 : Fin (p.T + 1) → Key) l ≠ 0 := not_not.2 (nth_none l)
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩
  · refine ⟨fun a' l' h => ?_, fun e he i hi => by_contra fun h => ?_, fun _ h => (h rfl).elim⟩
    · obtain ⟨rfl, rfl⟩ := offsetAt_ne (h.resolve_right fun h => h.elim (· rfl) (· rfl))
      exact ht.2.1
    · obtain rfl := single_ne h
      exact ho e he i hi ht.2.2
  · refine ⟨fun a' l' h => (h.elim (z l') fun h => h.elim (· rfl) (· rfl)).elim, fun _ _ _ _ => rfl, fun a' h => ?_⟩
    obtain rfl := single_ne h
    exact ht.2
  · refine ⟨fun a' l' h => ?_, fun _ _ _ _ => rfl, fun _ h => (h rfl).elim⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne ((h.resolve_left (z l')).resolve_right (· rfl))
    exact ht
  · refine ⟨fun a' l' h => ?_, fun _ _ _ _ => rfl, fun _ h => (h rfl).elim⟩
    obtain ⟨rfl, rfl⟩ := single_apply_ne ((h.resolve_left (z l')).resolve_left (· rfl))
    exact ht.2
  · exact ⟨fun a' l' h => (h.elim (z l') fun h => h.elim (· rfl) (· rfl)).elim, fun _ _ _ _ => rfl, fun _ h => (h rfl).elim⟩

/-! ## The adversary's reads on the two tables -/
/-- In world false the adversary reads alike on the tables and on the shifted tables. -/
theorem adv_read (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π) (ν : ℕ → Digest) {all all' : Prop}
    (hall : ¬ all) (hall' : ¬ all') {m : Mem p π} (hq : δ.Live m) (x : In p π) :
    evalT (δ.table z₀ T) (look (withU z₀ (δ.uni u)) ν False all' False (δ.mem m) x) = evalT T (look (withU z₀ u) ν False all False m x) := by
  obtain rfl : all' = all := propext ⟨fun h => (hall' h).elim, fun h => (hall h).elim⟩
  have hz {sid : Digest} {i l : ℕ} (hs : m.Shown sid i l) : δ.D sid i l = 0 ∧ δ.dt (sid, i) l = 0 ∧ δ.dh (sid, i) l = 0 ∧ δ.dr (sid, i) = 0 := by
    have h := mt (hq.1 (sid, i) l) (not_not.2 hs)
    simp only [not_or, not_not] at h
    exact ⟨h.1, h.2.1, h.2.2, by_contra fun e => hq.2.2 _ e (hs.imp fun _ a => ⟨a.1, a.2.1⟩)⟩
  cases x with
  | nonce n i t e => rfl
  | coin d => exact evalT_pub δ z₀ T (.coin d)
  | hash y => exact evalT_pub δ z₀ T (.hash y)
  | mask b K ct sid i l κ => rw [lk_mask, lk_mask, if_neg fun e => hall e.1, if_neg fun e => hall e.1]; rfl
  | give K ct sid V i l => rw [lk_give, lk_give, if_neg fun e => hall e.1, if_neg fun e => hall e.1]; rfl
  | kappa k sid i l =>
    rw [lk_kappa, lk_kappa]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2, h3⟩ := hz hs
      rw [keys_table δ z₀ T h3, h0, add_zero]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      exact eq_of_heq (T.pv_congr (by rw [h0, add_zero]))
    · rw [if_neg fun e => e.1.2.elim hall hs, if_neg fun e => e.1.2.elim hall hs]; rfl
  | stream k sid i l =>
    rw [lk_stream, lk_stream]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2, h3⟩ := hz hs
      rw [keys_table δ z₀ T h3, h0, add_zero]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      exact eq_of_heq (T.pv_congr (by rw [h0, add_zero]))
    · rw [if_neg fun e => e.1.2.elim hall hs, if_neg fun e => e.1.2.elim hall hs]; rfl
  | half k sid i l =>
    rw [lk_half, lk_half]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2, h3⟩ := hz hs
      rw [keys_table δ z₀ T h3, h0, add_zero]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      change (T.pv (.half (_ + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
      rw [h2, add_zero]; exact eq_of_heq (T.pv_congr (by rw [h0, add_zero]))
    · rw [if_neg fun e => e.1.2.elim hall hs, if_neg fun e => e.1.2.elim hall hs]; rfl
  | tagKey k sid i l =>
    rw [lk_tagKey, lk_tagKey]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2, h3⟩ := hz hs
      rw [keys_table δ z₀ T h3, h0, add_zero]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      change (T.pv (.tagKey (_ + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
      rw [h1, add_zero]; exact eq_of_heq (T.pv_congr (by rw [h0, add_zero]))
    · rw [if_neg fun e => e.1.2.elim hall hs, if_neg fun e => e.1.2.elim hall hs]; rfl
  | tag k sid i l y =>
    rw [lk_tag, lk_tag]
    by_cases hs : m.Shown sid i l
    · obtain ⟨-, h1, -, h3⟩ := hz hs
      rw [tagKey_table δ z₀ T h3, h1, add_zero]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rw [if_neg fun e => e.1.2.elim hall hs, if_neg fun e => e.1.2.elim hall hs]; rfl
  | pad k sid i l d b =>
    rw [lk_pad, lk_pad]
    by_cases hs : m.Shown sid i l ∧ m.Shown sid l i
    · obtain ⟨-, -, h2, h3⟩ := hz hs.1
      obtain ⟨-, -, h2', h3'⟩ := hz hs.2
      refine dite_congr (by rw [padKey_table δ z₀ T h3 h3', h2, h2', add_zero, add_zero]; rfl)
        (fun _ => evalT_onlyLate T (late_table δ z₀ T) (onlyLate_column ..)) fun _ => evalT_pub δ z₀ T _
    · have n {k' : Key} : ¬ ((b < p.N + 1 ∧ i ≠ l ∧ Peeks all' m sid i l ∧ Peeks all' m sid l i) ∧ k = k') := fun e =>
        hs ⟨e.1.2.2.1.2.resolve_left hall, e.1.2.2.2.2.resolve_left hall⟩
      rw [dif_neg n]
      exact (dif_neg n).trans (evalT_pub δ z₀ T _)
end Gyre.Records.Typed.Lifted
