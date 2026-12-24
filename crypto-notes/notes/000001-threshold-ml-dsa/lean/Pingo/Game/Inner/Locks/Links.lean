import Pingo.Game.Inner.Locks.Steps
import Pingo.Game.Inner.Locks.Tapes
import Pingo.Game.Inner.Ledger.Unique

/-! # Pingo: what ties the ledger to the records of the game on keys -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
open Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {few : #C ≤ Γ.row.f} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s₀ : St Γ}
  {vw pid : Dig} {x : Scene Γ} {b : Serial} {L : Layout Γ} {j q : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F}
  {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {y : Inner Γ} {a : y.Ans}

/-- The game on keys compares labels by the classical test. -/
scoped instance (priority := high) labelEq : DecidableEq (Label Γ) := fun a b => propDecidable (a = b)
theorem found_keep (u : l.Allows C T pick y) {z} (h : found l vw = some z) : found (⟨y, a⟩ :: l) vw = some z := by
  obtain ⟨x, pid, b, L⟩ := z
  exact found_some.2 ⟨u.scene (found_some.1 h).1, u.place (found_some.1 h).2⟩
theorem found_part (u : l.Allows C T pick (.part vw j p)) : ∃ x pid b L, found l vw = some (x, pid, b, L) :=
  let ⟨_, _, x, e, _, ⟨pid, b, L⟩, e', _⟩ := u; ⟨x, pid, b, L, found_some.2 ⟨e, e'⟩⟩
theorem honest_part (g : Legal C l) (u : l.Allows C T pick (.part vw j p)) (h : found l vw = some (x, pid, b, L)) : L.S j ∉ C := by
  obtain ⟨_, _, x', e, m, _⟩ := u
  cases e.symm.trans (found_some.1 h).1
  exact g.bind_honest (found_some.1 h).2 m
theorem found_has (g : Legal C l) (m : l.Has (.part vw j p)) : ∃ x pid b L, found l vw = some (x, pid, b, L) :=
  let ⟨_, x, e, _, ⟨pid, b, L⟩, e', _⟩ := g.backed m; ⟨x, pid, b, L, found_some.2 ⟨e, e'⟩⟩
theorem honest_has (g : Legal C l) (m : l.Has (.part vw j p)) (h : found l vw = some (x, pid, b, L)) : L.S j ∉ C := by
  obtain ⟨_, x', e, m, _⟩ := g.backed m
  cases e.symm.trans (found_some.1 h).1
  exact g.bind_honest (found_some.1 h).2 m
/-- At a closing all honest active signers have responded. -/
theorem responded (g : Legal C l) (u : l.Allows C T pick (.part vw j p)) (h : found l vw = some (x, pid, b, L))
    (c : l.Closes C L vw j p) (hq : L.S q ∉ C) (act : Γ.Active b q) : l.Has (.respond vw q) := by
  by_cases e : q = j
  · obtain ⟨_, _, x', e₁, _, z, e₂, k, _⟩ := u
    cases e₁.symm.trans (found_some.1 h).1; cases e₂.symm.trans (found_some.1 h).2
    exact e ▸ k (e ▸ act)
  · obtain ⟨_, x', e₁, _, z, e₂, k⟩ := g.backed (c q hq e)
    cases e₁.symm.trans (found_some.1 h).1; cases e₂.symm.trans (found_some.1 h).2
    exact k act

variable (few s₀ l) in
/-- The scene that the ledger gives to a label. -/
def Names (w : Label Γ) (z : Seeds.Lock.Scene Γ.places Γ.row.f) : Prop :=
  ∃ x pid b L q, found l w.1 = some (x, pid, b, L) ∧ L.S q = w.2 ∧ z = named few s₀ L x w.1 q
theorem Names.keep {w z} (u : l.Allows C T pick y) : Names few l s₀ w z → Names few (⟨y, a⟩ :: l) s₀ w z :=
  fun ⟨x, pid, b, L, q, h, e⟩ => ⟨x, pid, b, L, q, found_keep u h, e⟩
theorem Names.eq {z} (n : Names few l s₀ (vw, L.S q) z) (h : found l vw = some (x, pid, b, L)) : z = named few s₀ L x vw q := by
  obtain ⟨x', pid', b', L', q', h', e, rfl⟩ := n
  cases h.symm.trans h'; cases L.S.injective e; rfl
variable (l) in
/-- The keeper in slot `p` of the view is the party `i`. -/
def Slotted (w : Label Γ) (j : Place Γ) (p : Slot Γ) : Prop :=
  ∃ x pid b L, found l w.1 = some (x, pid, b, L) ∧ L.S (Γ.seat j b p) = w.2
theorem Slotted.keep {w} (u : l.Allows C T pick y) : Slotted l w j p → Slotted (⟨y, a⟩ :: l) w j p :=
  fun ⟨x, pid, b, L, h, e⟩ => ⟨x, pid, b, L, found_keep u h, e⟩
theorem Slotted.back {w} (g : Legal C l) (u : l.Allows C T pick y) (m : l.Has (.part w.1 j p)) :
    Slotted (⟨y, a⟩ :: l) w j p → Slotted l w j p := fun ⟨x, pid, b, L, h, e⟩ => by
  obtain ⟨x', pid', b', L', h'⟩ := found_has g m
  cases h.symm.trans (found_keep u h'); exact ⟨x, pid, b, L, h', e⟩
theorem Slotted.eq (r : Lasting.OnLine Γ.row) {p'} (n : Slotted l (vw, L.S (Γ.seat j b p)) q p') (h : found l vw = some (x, pid, b, L)) : p' = p := by
  obtain ⟨x', pid', b', L', h', e⟩ := n
  cases h.symm.trans h'; exact (seat_inj r).1 (L.S.injective e)

/-- The calls of the hash and the inner calls that both stages answer alike. -/
def Plain (z : Bytes ⊕ Inner Γ) : Prop := ∀ y, z = .inr y → ¬ Special y
theorem plain_or (z : Bytes ⊕ Inner Γ) : Plain z ∨ (∃ vw j p, z = .inr (.part vw j p)) ∨ ∃ vw i ξ, z = .inr (.tryKey vw i ξ) := by
  rcases z with y | y
  · exact .inl nofun
  cases y
  case part => exact .inr (.inl ⟨_, _, _, rfl⟩)
  case tryKey => exact .inr (.inr ⟨_, _, _, rfl⟩)
  all_goals exact .inl fun _ e => by cases e; exact id
theorem front_plain {z : Bytes ⊕ Inner Γ} (h : Plain z) (w : Whole Γ) : front few key part z w = sample (hostAt 9 C key part z w) := by
  rcases z with y | y
  · rfl
  cases y
  case part => exact (h _ rfl trivial).elim
  case tryKey => exact (h _ rfl trivial).elim
  all_goals rfl
theorem under_sample {τ : Type} (g : (z : Call Γ) → τ → PMF (Option F × τ)) {z : Bytes ⊕ Inner Γ} {w : Whole Γ} {m}
    (h : front few key part z w = sample m) (ρ : τ) : under g (front few key part) z (w, ρ) = m.map fun r => (r.1, r.2, ρ) := by
  simp only [under, h, lawWith_sample, PMF.map_comp]; rfl
theorem front_refused {f t} (u : ¬ l.Allows C s.tapes s.pick (.part vw j p)) : front few key part (.inr (.part vw j p)) ((l, f, s), t) =
    sample (.pure (Classical.arbitrary _, (l, True, s), t)) := by
  simp only [front, if_neg u, hostAt_refused u]
variable (C l s L b x vw j p) in
/-- The state after the part `a`. -/
def after (a : F) : St Γ := if l.Closes C L vw j p ∧ x.Clears s.tapes L C then
  closed C s vw (L.S (Γ.seat j b p)) (a + before C l s L x vw (Γ.seat j b p) p) else s
theorem front_part {f t} (u : l.Allows C s.tapes s.pick (.part vw j p)) (e : found l vw = some (x, pid, b, L)) :
    front few key part (.inr (.part vw j p)) ((l, f, s), t) =
      ask (.name (vw, L.S (Γ.seat j b p)) (named few s L x vw (Γ.seat j b p))) >>= fun _ => ask (.part (vw, L.S (Γ.seat j b p)) j) >>= fun a =>
        pure (a.getD 0, (⟨.part vw j p, a.getD 0⟩ :: l, f, after C l s vw x b L j p (a.getD 0)), t) := by
  simp only [front, if_pos u, e, Option.elim_some]; rfl
variable (C l s L b x vw q) in
/-- The answer and the state after a test with the result `a`. -/
def tried (a : Option F) : Option (Vec 5 Fq) × St Γ := if a = none then (none, s) else
  if Released C l s.tapes L b x vw q then (s.lock vw q, s) else (none, { s with bad := True })
theorem front_try {f t} (e : found l vw = some (x, pid, b, L)) (hq : L.S q ∉ C) (hk : q ∈ Γ.keepers b) :
    front few key part (.inr (.tryKey vw (L.S q) ξ)) ((l, f, s), t) =
      ask (.name (vw, L.S q) (named few s L x vw q)) >>= fun _ => ask (.test (vw, L.S q) ξ) >>= fun a =>
        pure ((tried C l s vw x b L q a).1, (⟨.tryKey vw (L.S q) ξ, (tried C l s vw x b L q a).1⟩ :: l, f, (tried C l s vw x b L q a).2), t) := by
  have c : ∃ p, L.S p = L.S q ∧ L.S q ∉ C ∧ p ∈ Γ.keepers b := ⟨q, rfl, hq, hk⟩
  simp only [front, e, Option.elim_some, dif_pos c, L.S.injective c.choose_spec.1]; rfl
theorem front_miss {f t} (e : ∀ x pid b L, found l vw = some (x, pid, b, L) → ¬ ∃ q, L.S q = i ∧ i ∉ C ∧ q ∈ Γ.keepers b) :
    front few key part (.inr (.tryKey vw i ξ)) ((l, f, s), t) = pure (none, (⟨.tryKey vw i ξ, none⟩ :: l, f, s), t) := by
  rcases c : found l vw with _ | ⟨x, pid, b, L⟩
  · simp only [front, c, Option.elim_none]; rfl
  · simp only [front, c, Option.elim_some, dif_neg (e _ _ _ _ c)]; rfl
theorem front_tests (z : Bytes ⊕ Inner Γ) (w : Whole Γ) :
    Law.Calls Seeds.Lock.Call.tests (front few key part z w) ((guesses z).toNat * 1) := by
  rcases plain_or z with h | ⟨vw, j, p, rfl⟩ | ⟨vw, i, ξ, rfl⟩
  · rw [front_plain h]; exact fun _ _ => trivial
  · simp only [front]
    split_ifs
    · cases found w.1.1 vw
      · trivial
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact fun _ _ => trivial
  · simp only [front]
    cases found w.1.1 vw
    · trivial
    · simp only [Option.elim_some]
      split_ifs <;> first | exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | trivial
end Pingo.Game.Locks
