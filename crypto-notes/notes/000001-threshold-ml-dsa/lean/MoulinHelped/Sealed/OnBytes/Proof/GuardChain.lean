import MoulinHelped.Sealed.OnBytes.Proof.Plan
/-! # With no collision among the strings that honest calls read, a hash of a batch fixes the task and the number of replies -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Guard
open Classical Finset Function Common
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- The task that the parts name. -/
class Naming (G : Setup) where task : List Bytes → Option (Task G)
abbrev Log' (G : Setup) := List ((Hashed G ⊕ Party G × Source) × Dig)
variable {l l' : Log' G} {t t' : Task G} {rid rid' v : Dig} {d d' : ℕ}
theorem raw_mono (h : RawApart l') (u : l ⊆ l') : RawApart l := fun a ma b mb => h a (u ma) b (u mb)
theorem raw_eq (h : RawApart l) {x y : Hashed G} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l) : x.raw = y.raw :=
  Sum.inl.inj (h _ a _ b rfl)
variable [Naming G]
/-- rid is the identifier of a run on the task t, whose parts name t. -/
def Named (l : Log' G) (t : Task G) (rid : Dig) : Prop := ∃ n : Nonces G, (.inl (.rid t n), rid) ∈ l ∧ Naming.task n.parts = some t
theorem Named.mono (h : Named l t rid) (u : l ⊆ l') : Named l' t rid := let ⟨n, a, b⟩ := h; ⟨n, u a, b⟩
theorem Named.eq (A : RawApart l) (h : Named l t rid) (h' : Named l t' rid) : t = t' := by
  obtain ⟨n, a, b⟩ := h; obtain ⟨n', a', b'⟩ := h'
  have := (Raw.rid.inj (raw_eq A a a')).1
  exact Option.some.inj (b.symm.trans (this ▸ b'))
/-- v is the hash of a batch after d replies from round 2 on. -/
inductive Rung (l : Log' G) (t : Task G) (rid : Dig) : ℕ → Dig → Prop
  | first {r list v} : Named l t rid → (.inl (.view rid r list), v) ∈ l → Rung l t rid 0 v
  | next {d th r list v} : Rung l t rid d th → (.inl (.view th r list), v) ∈ l → Rung l t rid (d + 1) v
theorem Rung.mono (h : Rung l t rid d v) (u : l ⊆ l') : Rung l' t rid d v := by
  induction h with
  | first a b => exact .first (a.mono u) (u b)
  | next _ b ih => exact .next ih (u b)
theorem Rung.named (h : Rung l t rid d v) : Named l t rid := by
  induction h with
  | first a _ => exact a
  | next _ _ ih => exact ih
theorem Rung.ne_rid (A : RawApart l) (h : Rung l t rid d v) (b : Named l t' v) : False := by
  obtain ⟨_, b, -⟩ := b
  cases h with
  | first _ a => cases raw_eq A a b
  | next _ a => cases raw_eq A a b
theorem Rung.unique (A : RawApart l) (h : Rung l t rid d v) (h' : Rung l t' rid' d' v) : t = t' ∧ d = d' := by
  induction h generalizing d' with
  | first a b =>
    cases h' with
    | first a' b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; exact ⟨a.eq A a', rfl⟩
    | next c b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; exact (c.ne_rid A a).elim
  | next c b ih =>
    cases h' with
    | first a' b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; exact (c.ne_rid A a').elim
    | next c' b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; obtain ⟨e, rfl⟩ := ih c'; exact ⟨e, rfl⟩
omit [Naming G] in
/-- v is the context of round d + 1 of a four-round phase on the hash th and the attempts ts, of which n have a challenge. -/
inductive Ring (l : Log' G) (th : Dig) (ts : List ℕ) : ℕ → ℕ → Dig → Prop
  | first {msg v} : (.inl (.opening th true ts msg), v) ∈ l → Ring l th ts 0 0 v
  | next {d n u s m y z v} : Ring l th ts d n u → (.inl (.context u s m y z), v) ∈ l → Ring l th ts (d + 1) z.live v
section
omit [Naming G]
variable {th th' : Dig} {ts ts' : List ℕ} {n n' : ℕ}
theorem Ring.mono (h : Ring l th ts d n v) (u : l ⊆ l') : Ring l' th ts d n v := by
  induction h with
  | first a => exact .first (u a)
  | next _ b ih => exact .next ih (u b)
theorem Ring.ne_deposit (A : RawApart l) (h : Ring l th ts d n v) {m} (b : (.inl (.deposit rid m), v) ∈ l) : False := by
  cases h with
  | first a => cases raw_eq A a b
  | next _ a => cases raw_eq A a b
theorem Ring.unique (A : RawApart l) (h : Ring l th ts d n v) (h' : Ring l th' ts' d' n' v) : th = th' ∧ ts = ts' ∧ d = d' ∧ n = n' := by
  induction h generalizing d' n' with
  | first a =>
    cases h' with
    | first a' => obtain ⟨rfl, -, rfl, -⟩ := Raw.opening.inj (raw_eq A a a'); exact ⟨rfl, rfl, rfl, rfl⟩
    | next _ b' => cases raw_eq A a b'
  | next c b ih =>
    cases h' with
    | first a' => cases raw_eq A b a'
    | next c' b' => obtain ⟨rfl, rfl⟩ := Raw.context.inj (raw_eq A b b'); obtain ⟨e, e', rfl, -⟩ := ih c'; exact ⟨e, e', rfl, rfl⟩
end
end MoulinHelped.Sealed.OnBytes.Guard
