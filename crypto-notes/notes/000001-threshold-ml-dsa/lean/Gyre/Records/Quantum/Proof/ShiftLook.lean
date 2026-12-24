import Gyre.Records.Quantum.Proof.ShiftSim
/-! # Single reads in the two runs

A read of honest code on the shifted tables at the moved point gives the value of the read on the tables at the point, up
to the shift of the value itself, whenever the point is exact: where the shift moves something, honest code reads at the
dealer's key, the tag key, the pad key or the key of a link. A key that does not come from a link is read in the adversary's table
in both runs. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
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
theorem onlyLate_column (k sid d b) (i l : ℕ) : OnlyLate (column (p := p) (π := π) k sid d b i l) := by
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
/-- Honest code reads the private table at the key of this address and receiver. -/
def Sees (sid : Digest) (i l : ℕ) : Prop := l ≤ p.T ∧ m.Dealt sid i
theorem rd_mask (b K ct sid i l κ) : rd T z ν inlaid m (.mask b K ct sid i l κ) =
    if b = false ∧ secret z ct = some K then T.pv (.mask b K ct sid i l κ) else T.ad (.mask b K ct sid i l κ) := by
  unfold rd look
  by_cases h : b = false ∧ secret z ct = some K <;> simp [h, pub, priv, side, call]
theorem rd_give (hin : ¬ inlaid) (K ct sid V i l) : rd T z ν inlaid m (.give K ct sid V i l) =
    if secret z ct = some K then T.pv (.give K ct sid V i l) else T.ad (.give K ct sid V i l) := by
  unfold rd look
  by_cases h : secret z ct = some K <;> simp [h, hin, pub, priv, side, call]
theorem rd_kappa (k sid i l) : rd T z ν inlaid m (.kappa k sid i l) =
    if Sees m sid i l ∧ T.keys (sid, i) l = k then T.pv (.kappa k sid i l) else T (.inl (.kappa k sid i l)) := by
  by_cases h : Sees m sid i l
  · by_cases h' : T.keys (sid, i) l = k
    · rw [if_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, late, priv, side, drawn, call]
    · rw [if_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, late, priv, side, drawn, call]
  · rw [if_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [if_neg h]; rfl
theorem rd_stream (hin : ¬ inlaid) (k sid i l) : rd T z ν inlaid m (.stream k sid i l) =
    if Sees m sid i l ∧ T.keys (sid, i) l = k then T.pv (.stream k sid i l) else T (.inl (.stream k sid i l)) := by
  by_cases h : Sees m sid i l
  · by_cases h' : T.keys (sid, i) l = k
    · rw [if_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', hin, pub, late, priv, side, drawn, call]
    · rw [if_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', hin, pub, late, priv, side, drawn, call]
  · rw [if_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [if_neg h]; rfl
theorem rd_half (k sid i l) : rd T z ν inlaid m (.half k sid i l) =
    if Sees m sid i l ∧ T.keys (sid, i) l = k then T.pv (.half k sid i l) else T.ad (.half k sid i l) := by
  by_cases h : Sees m sid i l
  · by_cases h' : T.keys (sid, i) l = k
    · rw [if_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
    · rw [if_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [if_neg h]; rfl
theorem rd_tagKey (k sid i l) : rd T z ν inlaid m (.tagKey k sid i l) =
    if Sees m sid i l ∧ T.keys (sid, i) l = k then T.pv (.tagKey k sid i l) else T.ad (.tagKey k sid i l) := by
  by_cases h : Sees m sid i l
  · by_cases h' : T.keys (sid, i) l = k
    · rw [if_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
    · rw [if_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [if_neg h]; rfl
theorem rd_tag (k sid i l y) : rd T z ν inlaid m (.tag k sid i l y) =
    if Sees m sid i l ∧ k = T.pv (.tagKey (T.keys (sid, i) l) sid i l) then T.pv (.tag 0 sid i l y) else T.ad (.tag k sid i l y) := by
  by_cases h : Sees m sid i l
  · by_cases h' : k = T.pv (.tagKey (T.keys (sid, i) l) sid i l)
    · rw [if_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
    · rw [if_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees] at h h'; simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [if_neg h]; rfl
/-- The pad key of a pair in the batch. -/
def Table.padKey (sid : Digest) (i l : ℕ) : Key :=
  T.pv (.half (T.keys (sid, i) l) sid i l) + T.pv (.half (T.keys (sid, l) i) sid l i)
theorem rd_pad (k sid i l d b) : rd T z ν inlaid m (.pad k sid i l d b) =
    if h : (b < p.N + 1 ∧ i ≠ l ∧ Sees m sid i l ∧ Sees m sid l i) ∧ k = T.padKey sid i l then
      evalT T (column none sid d ⟨b, h.1.1⟩ i l) else evalT T (pub (.pad k sid i l d b)) := by
  by_cases h : b < p.N + 1 ∧ i ≠ l ∧ Sees m sid i l ∧ Sees m sid l i
  · by_cases h' : k = T.padKey sid i l
    · rw [dif_pos ⟨h, h'⟩]; unfold rd look; simp only [Table.keys, Sees, Table.padKey] at h h'
      simp only [if_true]; rw [dif_pos h]; simp [← h', priv, side, drawn, call]
    · rw [dif_neg fun e => h' e.2]; unfold rd look; simp only [Table.keys, Sees, Table.padKey] at h h'
      simp only [if_true]; rw [dif_pos h]; simp [h', priv, side, drawn, call]
  · rw [dif_neg fun e => h e.1]; unfold rd look; simp only [Sees] at h; simp only [if_true]; rw [dif_neg h]
end Reads

section Tables
variable (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π)
theorem late_table (y) : (δ.table z₀ T) (.inl y) = T (.inl y) := rfl
theorem evalT_pub_of {T' : Table p π} (h : ∀ y, T' (.inl y) = T (.inl y)) (h' : ∀ x, T'.ad x = T.ad x) (x : In p π) :
    evalT T' (pub x) = evalT T (pub x) := by
  cases x with
  | pad k sid i l d b =>
    dsimp only [pub]
    split
    · exact evalT_onlyLate T h (onlyLate_column ..)
    · exact h' _
  | hash => exact h _
  | kappa => exact h _
  | coin => exact h _
  | stream => exact h _
  | _ => exact h' _
theorem evalT_pub (x : In p π) : evalT (δ.table z₀ T) (pub x) = evalT T (pub x) :=
  evalT_pub_of T (T' := δ.table z₀ T) (fun _ => rfl) (fun _ => rfl) x
theorem keys_table {a : Address} (hr : δ.dr a = 0) (l : ℕ) : (δ.table z₀ T).keys a l = T.keys a l + δ.D a.1 a.2 l := by
  rw [Shift.table_keys, hr]; simp [nth]
theorem tagKey_table {sid : Digest} {i : ℕ} (hr : δ.dr (sid, i) = 0) (l : ℕ) :
    (δ.table z₀ T).pv (.tagKey ((δ.table z₀ T).keys (sid, i) l) sid i l) =
      T.pv (.tagKey (T.keys (sid, i) l) sid i l) + δ.dt (sid, i) l := by
  rw [keys_table δ z₀ T hr]
  change (T.pv (.tagKey (T.keys (sid, i) l + δ.D sid i l + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
  congr 1; exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem half_table {sid : Digest} {i : ℕ} (hr : δ.dr (sid, i) = 0) (l : ℕ) :
    (δ.table z₀ T).pv (.half ((δ.table z₀ T).keys (sid, i) l) sid i l) =
      T.pv (.half (T.keys (sid, i) l) sid i l) + δ.dh (sid, i) l := by
  rw [keys_table δ z₀ T hr]
  change (T.pv (.half (T.keys (sid, i) l + δ.D sid i l + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
  congr 1; exact eq_of_heq (T.pv_congr (by rw [key_add_add]))
theorem padKey_table {sid : Digest} {i l : ℕ} (hi : δ.dr (sid, i) = 0) (hl : δ.dr (sid, l) = 0) :
    (δ.table z₀ T).padKey sid i l = T.padKey sid i l + δ.dh (sid, i) l + δ.dh (sid, l) i := by
  unfold Table.padKey
  rw [half_table δ z₀ T hi, half_table δ z₀ T hl]; abel
theorem blind_pv {ψ : In p π → Prop} {x : In p π} (h : ψ x) : (T.blind ψ).pv x = T.pv x := if_pos h
theorem blind_ad {ψ : In p π → Prop} {x : In p π} (h : ¬ ψ x) : (T.blind ψ).pv x = T.ad x := if_neg h
/-- The tables of the shifted run in a move, where `f` tells the keys that come from links. -/
abbrev Shift.ghost (f : π.kem.CT → ℕ → Prop) : Table p π := (δ.table z₀ T).blind (Through f)
end Tables

section Moves
variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {m : Mem p π}
/-- The shift moves no lone key at an address that has dealt. -/
def Shift.Still (δ : Shift p π) (m : Mem p π) : Prop := ∀ a, δ.dr a ≠ 0 → ¬ m.Dealt a.1 a.2
theorem Shift.Still.zero (h : δ.Still m) {sid : Digest} {i l : ℕ} (hs : Sees m sid i l) : δ.dr (sid, i) = 0 :=
  not_not.1 fun e => h _ e hs.2
theorem exact_cases (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → Sees m sid i l ∧ T.keys (sid, i) l = k) :
    (Sees (δ.mem m) sid i l ∧ (δ.ghost z₀ T f).keys (sid, i) l = k') ∧ (Sees m sid i l ∧ T.keys (sid, i) l = k) ∨
      ¬ (Sees (δ.mem m) sid i l ∧ (δ.ghost z₀ T f).keys (sid, i) l = k') ∧ ¬ (Sees m sid i l ∧ T.keys (sid, i) l = k) ∧ k' = k := by
  have e (hs : Sees m sid i l) : (δ.ghost z₀ T f).keys (sid, i) l = k' ↔ T.keys (sid, i) l = k := by
    rw [show (δ.ghost z₀ T f).keys (sid, i) l = _ from keys_table δ z₀ T (hR.zero hs) l, hk]; exact add_left_inj _
  by_cases h : Sees m sid i l ∧ T.keys (sid, i) l = k
  · exact .inl ⟨⟨h.1, (e h.1).2 h.2⟩, h⟩
  · exact .inr ⟨fun a => h ⟨a.1, (e a.1).1 a.2⟩, h, by rw [hk, not_not.1 (mt hx h), add_zero]⟩
theorem rd_move_kappa (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → Sees m sid i l ∧ T.keys (sid, i) l = k) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.kappa k' sid i l) = rd T (withU z₀ u) ν inlaid m (.kappa k sid i l) := by
  rw [rd_kappa, rd_kappa]
  rcases exact_cases (z₀ := z₀) (f := f) hR hk hx with ⟨a, b⟩ | ⟨a, b, rfl⟩
  · rw [if_pos a, if_pos b, blind_pv _ (by trivial)]
    exact eq_of_heq (T.pv_congr (by rw [hk, key_add_add]))
  · rw [if_neg a, if_neg b]; rfl
theorem rd_move_stream (hin : ¬ inlaid) (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → Sees m sid i l ∧ T.keys (sid, i) l = k) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.stream k' sid i l) = rd T (withU z₀ u) ν inlaid m (.stream k sid i l) := by
  rw [rd_stream _ _ _ _ _ hin, rd_stream _ _ _ _ _ hin]
  rcases exact_cases (z₀ := z₀) (f := f) hR hk hx with ⟨a, b⟩ | ⟨a, b, rfl⟩
  · rw [if_pos a, if_pos b, blind_pv _ (by trivial)]
    exact eq_of_heq (T.pv_congr (by rw [hk, key_add_add]))
  · rw [if_neg a, if_neg b]; rfl
theorem rd_move_half (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → Sees m sid i l ∧ T.keys (sid, i) l = k) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.half k' sid i l) = rd T (withU z₀ u) ν inlaid m (.half k sid i l) +
      if Sees m sid i l ∧ T.keys (sid, i) l = k then δ.dh (sid, i) l else 0 := by
  rw [rd_half, rd_half]
  rcases exact_cases (z₀ := z₀) (f := f) hR hk hx with ⟨a, b⟩ | ⟨a, b, rfl⟩
  · rw [if_pos a, if_pos b, if_pos b, blind_pv _ (by trivial)]
    change (T.pv (.half (k' + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [hk, key_add_add]))
  · rw [if_neg a, if_neg b, if_neg b, add_zero]; rfl
theorem rd_move_tagKey (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} (hk : k' = k + δ.D sid i l)
    (hx : δ.D sid i l ≠ 0 → Sees m sid i l ∧ T.keys (sid, i) l = k) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.tagKey k' sid i l) = rd T (withU z₀ u) ν inlaid m (.tagKey k sid i l) +
      if Sees m sid i l ∧ T.keys (sid, i) l = k then δ.dt (sid, i) l else 0 := by
  rw [rd_tagKey, rd_tagKey]
  rcases exact_cases (z₀ := z₀) (f := f) hR hk hx with ⟨a, b⟩ | ⟨a, b, rfl⟩
  · rw [if_pos a, if_pos b, if_pos b, blind_pv _ (by trivial)]
    change (T.pv (.tagKey (k' + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [hk, key_add_add]))
  · rw [if_neg a, if_neg b, if_neg b, add_zero]; rfl
theorem rd_move_tag (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} {y : Digest}
    (h : Sees m sid i l ∧ k = T.pv (.tagKey (T.keys (sid, i) l) sid i l) ∧ k' = k + δ.dt (sid, i) l ∨ k' = k ∧ ¬ Sees m sid i l) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.tag k' sid i l y) = rd T (withU z₀ u) ν inlaid m (.tag k sid i l y) := by
  rw [rd_tag, rd_tag]
  rcases h with ⟨hs, hk, hk'⟩ | ⟨rfl, hs⟩
  · have e : k' = (δ.ghost z₀ T f).pv (.tagKey ((δ.ghost z₀ T f).keys (sid, i) l) sid i l) := by
      rw [blind_pv _ (by trivial), hk', hk]; exact (tagKey_table δ z₀ T (hR.zero hs) l).symm
    rw [if_pos ⟨hs, e⟩, if_pos ⟨hs, hk⟩, blind_pv _ (by trivial)]; rfl
  · rw [if_neg fun e => hs e.1, if_neg fun e => hs e.1]; rfl
theorem rd_move_pad (hR : δ.Still m) {k k' : Key} {sid : Digest} {i l : ℕ} {d : Digest} {b : ℕ}
    (h : (b < p.N + 1 ∧ i ≠ l ∧ Sees m sid i l ∧ Sees m sid l i) ∧ k = T.padKey sid i l ∧ k' = k + δ.dh (sid, i) l + δ.dh (sid, l) i ∨
      k' = k ∧ ¬ (Sees m sid i l ∧ Sees m sid l i)) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.pad k' sid i l d b) = rd T (withU z₀ u) ν inlaid m (.pad k sid i l d b) := by
  rw [rd_pad, rd_pad]
  rcases h with ⟨hs, hk, hk'⟩ | ⟨rfl, hs⟩
  · have e : k' = (δ.ghost z₀ T f).padKey sid i l := by
      rw [hk', hk, ← padKey_table δ z₀ T (hR.zero hs.2.2.1) (hR.zero hs.2.2.2)]
      unfold Table.padKey
      rw [blind_pv _ (by trivial), blind_pv _ (by trivial)]; rfl
    rw [dif_pos ⟨hs, e⟩, dif_pos ⟨hs, hk⟩]
    exact evalT_onlyLate T (T' := δ.ghost z₀ T f) (fun _ => rfl) (onlyLate_column ..)
  · rw [dif_neg fun e => hs e.1.2.2, dif_neg fun e => hs e.1.2.2]
    exact evalT_pub_of T (T' := δ.ghost z₀ T f) (fun _ => rfl) (fun _ => rfl) _
/-- The key `K` for the ciphertext is hidden exactly if `s` holds, and then the shifted run holds it moved. -/
def Tied (δ : Shift p π) (z₀ : Seeds p.N π) (u : LinkKeys π) (s : Prop) (ct : π.kem.CT) (K' K : Key) : Prop :=
  (s ∧ secret (withU z₀ u) ct = some K ∧ K' = K + δ.U z₀ ct) ∨ (¬ s ∧ secret (withU z₀ u) ct ≠ some K ∧ K' = K)
theorem rd_move_mask {s : Prop} {K K' : Key} {ct : π.kem.CT} {sid : Digest} {i l : ℕ} {κ : Digest} (h : Tied δ z₀ u s ct K' K)
    (hf : f ct l ↔ s) (hD : δ.D sid i l ≠ 0 → s) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.mask false K' ct sid i l κ) =
      rd T (withU z₀ u) ν inlaid m (.mask false K ct sid i l κ) + δ.D sid i l := by
  rw [rd_mask, rd_mask]
  rcases h with ⟨hs, h, hK⟩ | ⟨hs, h, rfl⟩
  · rw [if_pos ⟨rfl, by rw [secret_uni, h, hK]; rfl⟩, if_pos ⟨rfl, h⟩, blind_pv _ (show Through f (.mask ..) from hf.2 hs)]
    change (T.pv (.mask false (K' + δ.U z₀ ct) ct sid i l κ) : Key) + δ.D sid i l = _
    congr 1; exact eq_of_heq (T.pv_congr (by rw [hK, key_add_add]))
  · rw [if_neg (c := _ ∧ secret (withU z₀ u) ct = _) fun e => h e.2, not_not.1 (mt hD hs), add_zero]
    split
    · exact blind_ad _ (show ¬ Through f (.mask ..) from mt hf.1 hs)
    · rfl
theorem rd_move_spare {K : Key} {ct : π.kem.CT} {sid : Digest} {i l : ℕ} {κ : Digest} :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.mask true K ct sid i l κ) =
      rd T (withU z₀ u) ν inlaid m (.mask true K ct sid i l κ) := by
  rw [rd_mask, rd_mask, if_neg (by simp), if_neg (by simp)]; rfl
theorem rd_move_give (hin : ¬ inlaid) {s : Prop} {K K' : Key} {ct : π.kem.CT} {sid V : Digest} {i l : ℕ} (h : Tied δ z₀ u s ct K' K)
    (hf : f ct l ↔ s) :
    rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.give K' ct sid V i l) =
      rd T (withU z₀ u) ν inlaid m (.give K ct sid V i l) := by
  rw [rd_give _ _ _ _ _ hin, rd_give _ _ _ _ _ hin]
  rcases h with ⟨hs, h, hK⟩ | ⟨hs, h, rfl⟩
  · rw [if_pos h, if_pos (by rw [secret_uni, h, hK]; rfl), blind_pv _ (show Through f (.give ..) from hf.2 hs)]
    exact eq_of_heq (T.pv_congr (by rw [hK, key_add_add]))
  · rw [if_neg h]
    split
    · exact blind_ad _ (show ¬ Through f (.give ..) from mt hf.1 hs)
    · rfl
end Moves
end Gyre.Records.Typed.Lifted
