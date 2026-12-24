import Refine.Freshet.Proof.Game.Rel
import Refine.Freshet.Proof.Members
/-! # Calls of the crate in the game, and what a move leaves as it was -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

open Refine.Nilas.Code (value_ok)
section Code
variable {α : Type} {s : State Y} {i : Party Y} {T : table.Table} {h : holding.Holding} {y : α} {e : freshet.Abort}
theorem step_ok {r : Result (core.result.Result α freshet.Abort)} (er : r = ok (.Ok y)) (f) : step r s f = f y := by
  rw [step, value_ok er]
theorem step_err {r : Result (core.result.Result α freshet.Abort)} (er : r = ok (.Err e)) (f) :
    step r s f = pure (some (.error e), s) := by
  rw [step, value_ok er]
theorem stepOn_ok {r : Result (core.result.Result α freshet.Abort × holding.Holding)} (er : r = ok (.Ok y, h)) (f) :
    stepOn i T r s f = f y { s with held := update s.held i (some (T, h)) } := by
  rw [stepOn, value_ok er]; exact step_ok rfl _
theorem stepOn_err {r : Result (core.result.Result α freshet.Abort × holding.Holding)} (er : r = ok (.Err e, h))
    (hs : s.held i = some (T, h)) (f) : stepOn i T r s f = pure (some (.error e), s) := by
  rw [stepOn, value_ok er]
  simp only [← hs, update_eq_self]
  exact step_err rfl _
end Code
/-- A party signs the string that the specification gives for the body. -/
theorem fixed_signs (ok : Y.Ok) (hw : Wide) (g : Y.Table) (k : Pairs Y) (m : members.Members) (i : Party Y)
    (body : alloc.vec.Vec U8) (h : body.val.length < 2 ^ 61 + 256) (reply : Bytes) (s : State Y) :
    Common.fixed g (signs k m i body reply s) = (Common.fixed g (onH (Y.K.sign (k i).2
      (stringOf (membersOf m) i (bytes body.val))))).map fun σ => (some (.ok (reply, σ)), s) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (message_spec hw m ⟨.ofNat _ (i + 1)⟩ body.deref (by rwa [deref_val]))
  have hi : (⟨.ofNat _ (i + 1)⟩ : Usize).val = i + 1 := by
    have := ok.1.2
    have := i.isLt
    show (i.val + 1) % 2 ^ _ = _
    refine Nat.mod_eq_of_lt ?_
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
  rw [signs, value_ok e]
  dsimp only
  rw [fixed_over, hb, hi, deref_val]; rfl

variable {C : Calls Y} {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m m' : Views.State Y.St}
/-- A table stays laid while what was dealt for the session stays. -/
theorem Laid.keep {T : Table} (h : Laid a m T) (sh : Shaped m') (hk : m'.keys = m.keys)
    (hn : ∀ κ < Y.count, m'.nonces κ = m.nonces κ) (hl : ∀ p Φ, m.locks p = some Φ → m'.locks p = some Φ) : Laid a m' T :=
  { h with
    shaped := sh
    ready := ⟨fun κ c => by simpa only [hk, hn κ c] using h.ready.1 κ c, fun p c => by
      obtain ⟨Φ, e⟩ := Option.isSome_iff_exists.1 (h.ready.2 p c); simp only [hl p Φ e, Option.isSome_some]⟩
    terms := hk ▸ h.terms }
/-- The tie of party i stays while its own records and what was dealt for the session stay. -/
theorem HeldRel.keep {i T x n} (h : HeldRel C g a m i T x n) (sh : Shaped m') (hk : m'.keys = m.keys)
    (hn : ∀ κ < Y.count, m'.nonces κ = m.nonces κ) (hl : ∀ p Φ, m.locks p = some Φ → m'.locks p = some Φ)
    (ht : m'.tabs i = m.tabs i) (h1 : m'.v1 i = m.v1 i) (h3 : m'.v3 i = m.v3 i) : HeldRel C g a m' i T x n :=
  { h with
    laid := h.laid.keep sh hk hn hl
    holding := by
      rw [h.holding, holds, holds, dealt_congr (m := m) (m' := m') (fun κ c => ⟨by rw [hk], hn κ c⟩) (fun p c => by
        obtain ⟨Φ, e⟩ := Option.isSome_iff_exists.1 (h.laid.ready.2 p c); rw [e, hl p Φ e]) h.laid.ok]
    tabs := ht ▸ h.tabs
    first := fun p => by
      have := h.first p
      revert this; rw [h1]; split
      · exact id
      · exact fun ⟨Φ, d, e, r⟩ => ⟨Φ, d, hl p Φ e, r⟩
    second := fun p => by
      have := h.second p
      revert this; rw [h3]; split
      · exact id
      · next u e =>
        have := (h.laid.place (h.marked true p u e).1).2.2.1
        exact fun ⟨Φ, e, r, v⟩ => ⟨Φ, hl p Φ e, r, by rw [v, secondVote, secondVote, nonceShare, nonceShare, keyShare, keyShare,
          hk, hn _ this]⟩ }
/-- The tie of one party in the three states. -/
def Alike (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (m : Views.State Y.St) (i : Party Y) :
    Option (table.Table × holding.Holding) → Option (Note Y) → Prop
  | some x, some n => HeldRel C g a m i x.1 x.2 n
  | none, none => (∀ κ, m.tabs i κ = none) ∧ (∀ p, m.v1 i p = none) ∧ ∀ p, m.v3 i p = none
  | _, _ => False
theorem Rel.tied {s t} (r : Rel C g a k s t m) (i) : Alike C g a m i (s.held i) (t.held i) := r.held i
theorem Alike.keep {i x n} (h : Alike C g a m i x n) (sh : Shaped m') (hd : ∀ T, Laid a m T → m'.keys = m.keys ∧
    (∀ κ < Y.count, m'.nonces κ = m.nonces κ) ∧ ∀ p Φ, m.locks p = some Φ → m'.locks p = some Φ)
    (ht : m'.tabs i = m.tabs i) (h1 : m'.v1 i = m.v1 i) (h3 : m'.v3 i = m.v3 i) : Alike C g a m' i x n := by
  cases x <;> cases n
  · rw [Alike, ht, h1, h3]; exact h
  · exact h
  · exact h
  · obtain ⟨e1, e2, e3⟩ := hd _ h.laid
    exact HeldRel.keep h sh e1 e2 e3 ht h1 h3
/-- The ties after party i has moved in the three states, with the dealing as it was. -/
theorem Rel.held_keep {s t} (r : Rel C g a k s t m) {i : Party Y} {x n} (hk : m'.keys = m.keys) (hn : m'.nonces = m.nonces)
    (hl : m'.locks = m.locks) (ho : ∀ j ≠ i, m'.tabs j = m.tabs j ∧ m'.v1 j = m.v1 j ∧ m'.v3 j = m.v3 j)
    (h : HeldRel C g a m' i x.1 x.2 n) (j) : Alike C g a m' j (update s.held i (some x) j) (update t.held i (some n) j) := by
  by_cases e : j = i
  · subst e; rw [update_self, update_self]; exact h
  · rw [update_of_ne e, update_of_ne e]
    exact (r.tied j).keep h.laid.shaped (fun _ _ => ⟨hk, fun _ _ => by rw [hn], fun _ _ c => by rw [hl, c]⟩)
      (ho j e).1 (ho j e).2.1 (ho j e).2.2
/-- A party keeps its table when a note is set. -/
theorem noted_update {held : Party Y → Option (Note Y)} {i j : Party Y} {n n' : Note Y} (h : ∀ u ∈ held i, n'.T = u.T)
    (e : n ∈ held j) : ∃ u ∈ update held i (some n') j, u.T = n.T := by
  by_cases c : j = i
  · subst c; exact ⟨n', by rw [update_self]; rfl, h n e⟩
  · exact ⟨n, by rwa [update_of_ne c], rfl⟩
/-- A fact on the note of a party stays when a note is set that keeps it. -/
theorem noted_keep {held : Party Y → Option (Note Y)} {i j : Party Y} {n' : Note Y} {P : Note Y → Prop}
    (h : ∀ u ∈ held i, P u → P n') (e : ∃ n ∈ held j, P n) : ∃ n ∈ update held i (some n') j, P n := by
  obtain ⟨n, e, hn⟩ := e
  by_cases c : j = i
  · subst c; exact ⟨n', by rw [update_self]; rfl, h n e hn⟩
  · exact ⟨n, by rwa [update_of_ne c], hn⟩
/-- A holding that the specification gives for the table has the digest of the table. -/
theorem tab_of_holds {T : table.Table} {y : holding.Holding} {i o marks} (e : holdingOf y = holds m i o (tableOf T) marks) :
    y.tab = T.tab := Aeneas.Std.Array.ext _ _ (bytes_inj.1 (congrArg Holding.tab e))

end Refine.Freshet.Code
