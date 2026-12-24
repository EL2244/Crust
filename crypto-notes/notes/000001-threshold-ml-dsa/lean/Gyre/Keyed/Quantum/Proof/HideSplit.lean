import Gyre.Keyed.Quantum.Proof.ShiftClaims
import Gyre.Keyed.Quantum.Proof.HideOk
/-! # Where the two worlds of Hide read differently

A read of the adversary with any flag `all` is evaluated on fixed tables. Off a clash, the two worlds read a point differently only
where one hidden value is matched: a dealer's key for a member that is not shown, its tag key, the pad key of an honest pair
that is not shown on both sides, or a uniform link key. In world false the adversary reads alike on the tables and on the
shifted tables while the shift moves nothing shown. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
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
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (all inlaid : Prop) (m : Mem p π)
theorem lk_mask (b K ct sid i l κ) : evalT T (look z ν all inlaid m (.mask b K ct sid i l κ)) =
    if all ∧ b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K then T.pv (.mask b K ct sid i l κ) else T.ad (.mask b K ct sid i l κ) := by
  unfold look
  by_cases h : all ∧ b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K <;> simp [h, pub, priv, side, call]
theorem lk_kappa (k sid i l) : evalT T (look z ν all inlaid m (.kappa k sid i l)) =
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) ∧ (T.keys (sid, i)).1 l = k then T.pv (.kappa k sid i l) else T (.inl (.kappa k sid i l)) := by
  unfold look
  by_cases h : i ∉ p.C ∧ (all ∨ m.Shown sid i l)
  · simp only [Table.keys]
    by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, late, priv, side, drawn, call]
  · rw [if_neg (show ¬ _ from fun e => h ⟨e.1, e.2.1⟩)]; simp [h, pub, late, call]
theorem lk_stream (hin : ¬ inlaid) (k sid i l) : evalT T (look z ν all inlaid m (.stream k sid i l)) =
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) ∧ (T.keys (sid, i)).1 l = k then T.pv (.stream k sid i l) else T (.inl (.stream k sid i l)) := by
  unfold look
  by_cases h : i ∉ p.C ∧ (all ∨ m.Shown sid i l)
  · simp only [Table.keys]
    by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', hin, pub, late, priv, side, drawn, call]
  · rw [if_neg (show ¬ _ from fun e => h ⟨e.1, e.2.1⟩)]; simp [h, pub, late, call]
theorem lk_half (k sid i l) : evalT T (look z ν all inlaid m (.half k sid i l)) =
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) ∧ (T.keys (sid, i)).1 l = k then T.pv (.half k sid i l) else T.ad (.half k sid i l) := by
  unfold look
  by_cases h : i ∉ p.C ∧ (all ∨ m.Shown sid i l)
  · simp only [Table.keys]
    by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg (show ¬ _ from fun e => h ⟨e.1, e.2.1⟩)]; simp [h, pub, call, side]
theorem lk_tagKey (k sid i l) : evalT T (look z ν all inlaid m (.tagKey k sid i l)) =
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) ∧ (T.keys (sid, i)).1 l = k then T.pv (.tagKey k sid i l) else T.ad (.tagKey k sid i l) := by
  unfold look
  by_cases h : i ∉ p.C ∧ (all ∨ m.Shown sid i l)
  · simp only [Table.keys]
    by_cases h' : (T (.inr (.inr (.inr (sid, i))))).1 l = k <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg (show ¬ _ from fun e => h ⟨e.1, e.2.1⟩)]; simp [h, pub, call, side]
theorem lk_tag (k sid i l y) : evalT T (look z ν all inlaid m (.tag k sid i l y)) =
    if i ∉ p.C ∧ (all ∨ m.Shown sid i l) ∧ k = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l) then T.pv (.tag 0 sid i l y)
    else T.ad (.tag k sid i l y) := by
  unfold look
  by_cases h : i ∉ p.C ∧ (all ∨ m.Shown sid i l)
  · simp only [Table.keys]
    by_cases h' : k = T.pv (.tagKey ((T (.inr (.inr (.inr (sid, i))))).1 l) sid i l) <;> simp [h, h', pub, priv, side, drawn, call]
  · rw [if_neg (show ¬ _ from fun e => h ⟨e.1, e.2.1⟩)]; simp [h, pub, call, side]
theorem lk_pad (k sid i l d b) : evalT T (look z ν all inlaid m (.pad k sid i l d b)) =
    if h : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ (all ∨ m.Shown sid i l ∧ m.Shown sid l i) then
      (if k = T.padKey sid i l then evalT T (column none sid d ⟨b, h.1⟩ i l) else T.ad (.pad k sid i l d b))
    else evalT T (pub (.pad k sid i l d b)) := by
  unfold look
  dsimp only
  split
  · rename_i h
    have h2 : ¬ (b ≤ p.N ∧ (i ∈ p.C ∨ l ∈ p.C)) := fun e => e.2.elim h.2.2.1 h.2.2.2.1
    simp only [Table.padKey, Table.keys] at *
    by_cases h' : k = T.pv (.half ((T (.inr (.inr (.inr (sid, i))))).1 l) sid i l) + T.pv (.half ((T (.inr (.inr (.inr (sid, l))))).1 i) sid l i)
    · simp only [h', if_true]; simp [priv, side, drawn, call]
    · simp only [h', if_false]; simp [h', h2, priv, side, drawn, call, pub]
  · rfl
end Eval

/-! ## Hidden values and the points that name them -/
/-- A hidden value: a dealer's key for a member, its tag key, the pad key of a pair by the half of one side, or a uniform link key. -/
abbrev Target (p : Setup) := (Address p × Party p) ⊕ (Address p × Party p) ⊕ (Address p × Party p) ⊕ (Party p × Party p)
/-- The hidden value that a point could match. A pad point names the half of a side that is not shown. -/
def tgt (z₀ : Seeds p.N π) (m : Mem p π) : In p π → Option (Target p)
  | .kappa _ sid i l | .half _ sid i l | .tagKey _ sid i l | .stream _ sid i l => some (.inl ((sid, i), l))
  | .tag _ sid i l _ => some (.inr (.inl ((sid, i), l)))
  | .pad _ sid i l _ _ => some (.inr (.inr (.inl (if m.Shown sid i l then ((sid, l), i) else ((sid, i), l)))))
  | .mask _ _ ct _ _ l _ => (owner z₀ l ct).map fun o => .inr (.inr (.inr (o, l)))
  | _ => none
/-- The key in the point. -/
def named : In p π → Key
  | .kappa k .. | .half k .. | .tagKey k .. | .stream k .. | .tag k .. | .pad k .. | .mask _ k .. => k
  | _ => 0
/-- The hidden value itself, on the tables and the uniform link keys. -/
def secret (T : Table p π) (u : Party p → Party p → Key) : Target p → Key
  | .inl (a, l) => (T.keys a).1 l
  | .inr (.inl (a, l)) => T.pv (.tagKey ((T.keys a).1 l) a.1 a.2 l)
  | .inr (.inr (.inl (a, l))) => T.padKey a.1 a.2 l
  | .inr (.inr (.inr (i, l))) => u i l
/-- The hidden value is not shown in the memory. -/
def Unshown (m : Mem p π) : Target p → Prop
  | .inl (a, l) | .inr (.inl (a, l)) => a.2 ∉ p.C ∧ ¬ m.Shown a.1 a.2 l
  | .inr (.inr (.inl (a, l))) => a.2 ≠ l ∧ a.2 ∉ p.C ∧ l ∉ p.C ∧ ¬ m.Shown a.1 a.2 l
  | .inr (.inr (.inr (i, l))) => i ∉ p.C ∧ l ∉ p.C
theorem padKey_comm (T : Table p π) (sid : Digest) (i l : Party p) : T.padKey sid i l = T.padKey sid l i := by
  unfold Table.padKey; exact add_comm _ _
theorem uniformKey_owner (z₀ : Seeds p.N π) (u : Party p → Party p → Key) (l : Party p) (ct : π.kem.CT) :
    uniformKey p.C True (withU z₀ u) l ct = (owner z₀ l ct).map (u · l) := by
  simp only [uniformKey, owner, withU]; congr 2; funext i; exact decide_eq_decide.2 Iff.rfl
theorem owner_honest {z₀ : Seeds p.N π} {l : Party p} {ct : π.kem.CT} {o : Party p} (h : owner z₀ l ct = some o) : o ∉ p.C := by
  unfold owner at h
  have := List.find?_some h
  exact (by simpa using this : _ ∧ _).1
/-- Off a clash, the two worlds read a point differently only where the point names a hidden value that is not shown. -/
theorem hit_split (T : Table p π) (z₀ : Seeds p.N π) (s : HState p π) (x : In p π) (hc : ¬ Clash s.2.2)
    (hx : evalT T (hread z₀ true s x) ≠ evalT T (hread z₀ false s x)) :
    ∃ t, tgt z₀ s.2.1 x = some t ∧ named x = secret T s.1 t ∧ Unshown s.2.1 t := by
  obtain ⟨u, m, l₀⟩ := s
  have af : ¬ (false = true ∧ ¬ Clash l₀) := fun h => by cases h.1
  cases x with
  | nonce n i t e => exact (hx rfl).elim
  | coin d => exact (hx rfl).elim
  | hash y => exact (hx rfl).elim
  | mask b K ct sid i l κ =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_mask, lk_mask] at hx
    by_cases h : b = false ∧ l ∉ p.C ∧ uniformKey p.C True (withU z₀ u) l ct = some K
    · obtain ⟨rfl, hl, hu⟩ := h
      rw [uniformKey_owner] at hu
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨.inr (.inr (.inr (o, l))), by simp [tgt, ho], rfl, owner_honest ho, hl⟩
    · exact (hx (by rw [if_neg fun e => h e.2, if_neg fun e => h e.2])).elim
  | kappa k sid i l =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_kappa, lk_kappa] at hx
    by_cases h : i ∉ p.C ∧ ¬ m.Shown sid i l ∧ (T.keys (sid, i)).1 l = k
    · exact ⟨.inl ((sid, i), l), rfl, h.2.2.symm, h.1, h.2.1⟩
    · refine (hx ?_).elim
      congr 1; apply propext
      constructor
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact ⟨h1, .inr (by_contra fun h4 => h ⟨h1, h4, h3⟩), h3⟩
        · exact ⟨h1, .inr h2, h3⟩
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact (af h2).elim
        · exact ⟨h1, .inr h2, h3⟩
  | half k sid i l =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_half, lk_half] at hx
    by_cases h : i ∉ p.C ∧ ¬ m.Shown sid i l ∧ (T.keys (sid, i)).1 l = k
    · exact ⟨.inl ((sid, i), l), rfl, h.2.2.symm, h.1, h.2.1⟩
    · refine (hx ?_).elim
      congr 1; apply propext
      constructor
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact ⟨h1, .inr (by_contra fun h4 => h ⟨h1, h4, h3⟩), h3⟩
        · exact ⟨h1, .inr h2, h3⟩
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact (af h2).elim
        · exact ⟨h1, .inr h2, h3⟩
  | tagKey k sid i l =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_tagKey, lk_tagKey] at hx
    by_cases h : i ∉ p.C ∧ ¬ m.Shown sid i l ∧ (T.keys (sid, i)).1 l = k
    · exact ⟨.inl ((sid, i), l), rfl, h.2.2.symm, h.1, h.2.1⟩
    · refine (hx ?_).elim
      congr 1; apply propext
      constructor
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact ⟨h1, .inr (by_contra fun h4 => h ⟨h1, h4, h3⟩), h3⟩
        · exact ⟨h1, .inr h2, h3⟩
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact (af h2).elim
        · exact ⟨h1, .inr h2, h3⟩
  | stream k sid i l =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_stream _ _ _ _ _ _ not_false, lk_stream _ _ _ _ _ _ not_false] at hx
    by_cases h : i ∉ p.C ∧ ¬ m.Shown sid i l ∧ (T.keys (sid, i)).1 l = k
    · exact ⟨.inl ((sid, i), l), rfl, h.2.2.symm, h.1, h.2.1⟩
    · refine (hx ?_).elim
      congr 1; apply propext
      constructor
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact ⟨h1, .inr (by_contra fun h4 => h ⟨h1, h4, h3⟩), h3⟩
        · exact ⟨h1, .inr h2, h3⟩
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact (af h2).elim
        · exact ⟨h1, .inr h2, h3⟩
  | tag k sid i l y =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_tag, lk_tag] at hx
    by_cases h : i ∉ p.C ∧ ¬ m.Shown sid i l ∧ k = T.pv (.tagKey ((T.keys (sid, i)).1 l) sid i l)
    · exact ⟨.inr (.inl ((sid, i), l)), rfl, h.2.2, h.1, h.2.1⟩
    · refine (hx ?_).elim
      congr 1; apply propext
      constructor
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact ⟨h1, .inr (by_contra fun h4 => h ⟨h1, h4, h3⟩), h3⟩
        · exact ⟨h1, .inr h2, h3⟩
      · rintro ⟨h1, h2 | h2, h3⟩
        · exact (af h2).elim
        · exact ⟨h1, .inr h2, h3⟩
  | pad k sid i l d b =>
    change evalT T (look (withU z₀ u) 0 (true = true ∧ ¬ Clash l₀) False m _) ≠
      evalT T (look (withU z₀ u) 0 (false = true ∧ ¬ Clash l₀) False m _) at hx
    rw [lk_pad, lk_pad] at hx
    by_cases h : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C ∧ ¬ (m.Shown sid i l ∧ m.Shown sid l i) ∧ k = T.padKey sid i l
    · obtain ⟨hb, hil, hi, hl, hs, hk⟩ := h
      by_cases hs1 : m.Shown sid i l
      · exact ⟨.inr (.inr (.inl ((sid, l), i))), by simp [tgt, hs1], hk.trans (padKey_comm T sid i l), hil.symm, hl, hi,
          fun h2 => hs ⟨hs1, h2⟩⟩
      · exact ⟨.inr (.inr (.inl ((sid, i), l))), by simp [tgt, hs1], hk, hil, hi, hl, hs1⟩
    · refine (hx ?_).elim
      by_cases h1 : b < p.N + 1 ∧ i ≠ l ∧ i ∉ p.C ∧ l ∉ p.C
      · by_cases hs : m.Shown sid i l ∧ m.Shown sid l i
        · rw [dif_pos ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .inr hs⟩, dif_pos ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .inr hs⟩]
        · have hk : k ≠ T.padKey sid i l := fun e => h ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hs, e⟩
          rw [dif_pos ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, .inl ⟨rfl, hc⟩⟩, dif_neg fun e => e.2.2.2.2.elim af hs, if_neg hk]
          have h2 : ¬ (b < p.N + 1 ∧ (i ∈ p.C ∨ l ∈ p.C)) := fun e => e.2.elim h1.2.2.1 h1.2.2.2
          dsimp only [pub]; rw [dif_neg h2]; rfl
      · rw [dif_neg fun e => h1 ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩, dif_neg fun e => h1 ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩]

/-! ## The single shift of one hidden value -/
/-- The shift that moves one hidden value by `d`. -/
def single (t : Target p) (d : Key) : Shift p := match t with
  | .inl (a, l) => ⟨0, Pi.single a (Pi.single l d), 0, 0⟩
  | .inr (.inl (a, l)) => ⟨0, 0, Pi.single a (Pi.single l d), 0⟩
  | .inr (.inr (.inl (a, l))) => ⟨0, 0, 0, Pi.single a (Pi.single l d)⟩
  | .inr (.inr (.inr (i, l))) => ⟨Pi.single i (Pi.single l d), 0, 0, 0⟩
theorem single_apply_ne {ι : Type} [DecidableEq ι] {a a' : ι} {l l' : Party p} {d : Key}
    (h : (Pi.single a (Pi.single l d) : ι → Party p → Key) a' l' ≠ 0) : a' = a ∧ l' = l := by
  by_contra hne
  apply h
  by_cases ha : a' = a
  · subst ha; rw [Pi.single_eq_same, Pi.single_eq_of_ne fun e => hne ⟨rfl, e⟩]
  · rw [Pi.single_eq_of_ne ha]; rfl
/-- The single shift moves its hidden value by its offset. -/
theorem secret_single (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (m : Mem p π) {t : Target p}
    (ht : Unshown m t) (d : Key) :
    secret ((single t d).table z₀ T) ((single t d).uni u) t = secret T u t + d := by
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩
  · simp [secret, single, Shift.table_keys]
  · obtain ⟨sid, i⟩ := a
    simp only [secret, single]; rw [tagKey_table]; simp
  · obtain ⟨sid, i⟩ := a
    simp only [secret, single]; rw [padKey_table]
    have : ((sid, l) : Address p) ≠ (sid, i) := fun e => ht.1 (Prod.mk.inj e).2.symm
    simp [Pi.single_eq_of_ne this]
  · simp [secret, single, Shift.uni]

/-! ## The adversary's reads on the two tables -/
/-- The shift moves nothing that is shown. -/
def Shift.Quiet (δ : Shift p) (m : Mem p π) : Prop :=
  ∀ a l, (δ.dk a l ≠ 0 ∨ δ.dt a l ≠ 0 ∨ δ.dh a l ≠ 0) → ¬ m.Shown a.1 a.2 l
/-- In world false the adversary reads alike on the tables and on the shifted tables. -/
theorem adv_read (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) {all : Prop}
    (hall : ¬ all) {m : Mem p π} (hq : δ.Quiet m) (x : In p π) :
    evalT (δ.table z₀ T) (look (withU z₀ (δ.uni u)) ν all False (δ.mem m) x) = evalT T (look (withU z₀ u) ν all False m x) := by
  have hz (a : Address p) (l : Party p) (hs : m.Shown a.1 a.2 l) : δ.dk a l = 0 ∧ δ.dt a l = 0 ∧ δ.dh a l = 0 := by
    by_contra h; exact hq a l (by tauto) hs
  cases x with
  | nonce n i t e => rfl
  | coin d => exact evalT_pub δ z₀ T (.coin d)
  | hash y => exact evalT_pub δ z₀ T (.hash y)
  | mask b K ct sid i l κ => rw [lk_mask, lk_mask, if_neg fun e => hall e.1, if_neg fun e => hall e.1]; rfl
  | kappa k sid i l =>
    rw [lk_kappa, lk_kappa, Shift.table_keys, Shift.mem_shown]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2⟩ := hz (sid, i) l hs
      have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by rw [h0, add_zero]
      simp only [Pi.add_apply, e]
      split
      · exact eq_of_heq (T.pv_congr (by rw [Shift.D, h0, add_zero]))
      · rfl
    · rw [if_neg fun e => e.2.1.elim hall hs, if_neg fun e => e.2.1.elim hall hs]; rfl
  | stream k sid i l =>
    rw [lk_stream _ _ _ _ _ _ not_false, lk_stream _ _ _ _ _ _ not_false, Shift.table_keys, Shift.mem_shown]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2⟩ := hz (sid, i) l hs
      have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by rw [h0, add_zero]
      simp only [Pi.add_apply, e]
      split
      · exact eq_of_heq (T.pv_congr (by rw [Shift.D, h0, add_zero]))
      · rfl
    · rw [if_neg fun e => e.2.1.elim hall hs, if_neg fun e => e.2.1.elim hall hs]; rfl
  | half k sid i l =>
    rw [lk_half, lk_half, Shift.table_keys, Shift.mem_shown]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2⟩ := hz (sid, i) l hs
      have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by rw [h0, add_zero]
      simp only [Pi.add_apply, e]
      split
      · change (T.pv (.half (_ + δ.D sid i l) sid i l) : Key) + δ.dh (sid, i) l = _
        rw [h2, add_zero]; exact eq_of_heq (T.pv_congr (by rw [Shift.D, h0, add_zero]))
      · rfl
    · rw [if_neg fun e => e.2.1.elim hall hs, if_neg fun e => e.2.1.elim hall hs]; rfl
  | tagKey k sid i l =>
    rw [lk_tagKey, lk_tagKey, Shift.table_keys, Shift.mem_shown]
    by_cases hs : m.Shown sid i l
    · obtain ⟨h0, h1, h2⟩ := hz (sid, i) l hs
      have e : (T.keys (sid, i)).1 l + δ.dk (sid, i) l = (T.keys (sid, i)).1 l := by rw [h0, add_zero]
      simp only [Pi.add_apply, e]
      split
      · change (T.pv (.tagKey (_ + δ.D sid i l) sid i l) : Key) + δ.dt (sid, i) l = _
        rw [h1, add_zero]; exact eq_of_heq (T.pv_congr (by rw [Shift.D, h0, add_zero]))
      · rfl
    · rw [if_neg fun e => e.2.1.elim hall hs, if_neg fun e => e.2.1.elim hall hs]; rfl
  | tag k sid i l y =>
    rw [lk_tag, lk_tag, tagKey_table, Shift.mem_shown]
    by_cases hs : m.Shown sid i l
    · obtain ⟨-, h1, -⟩ := hz (sid, i) l hs
      simp only [h1, add_zero]
      split <;> rfl
    · rw [if_neg fun e => e.2.1.elim hall hs, if_neg fun e => e.2.1.elim hall hs]; rfl
  | pad k sid i l d b =>
    rw [lk_pad, lk_pad, padKey_table, Shift.mem_shown, Shift.mem_shown]
    by_cases hs : m.Shown sid i l ∧ m.Shown sid l i
    · obtain ⟨-, -, h2⟩ := hz (sid, i) l hs.1
      obtain ⟨-, -, h2'⟩ := hz (sid, l) i hs.2
      simp only [h2, h2', add_zero]
      split
      · split
        · exact evalT_onlyLate T (late_table δ z₀ T) (onlyLate_column ..)
        · rfl
      · exact evalT_pub δ z₀ T _
    · rw [dif_neg fun e => e.2.2.2.2.elim hall hs, dif_neg fun e => e.2.2.2.2.elim hall hs]; exact evalT_pub δ z₀ T _
end Gyre.Keyed.Typed.Lifted
