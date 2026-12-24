import Glaze.Game.Proof.Argument.Argues.Ops
import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Defs
import Common.Tools.Challenge
import Glaze.Game.Proof.Argument.Argues.Keeps
/-! # How the invariants pass over a change of one block, one round or the ghost -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Spent Took blocks holds staged)
end Glaze.Game.At228.Argument.Host
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G G' : Ghost Γ} {id : B32} {C : Finset (Party Γ.ρ)}

theorem Grows.refl (c) (G : Ghost Γ) : Grows c G G :=
  ⟨⟨fun _ h => ⟨h, rfl⟩, fun _ _ h => h, fun _ _ h => h, subset_rfl, subset_rfl⟩, fun _ _ => ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩⟩
theorem Grows.trans {c} {G'' : Ghost Γ} (a : Grows c G G') (b : Grows c G' G'') : Grows c G G'' :=
  ⟨⟨fun id h => ⟨(b.blocks id (a.blocks id h).1).1, (b.blocks id (a.blocks id h).1).2.trans (a.blocks id h).2⟩,
    fun id l h => b.took id l (a.took id l h), fun id B h => b.size id B (a.size id B h), a.committed.trans b.committed,
    a.accepted.trans b.accepted⟩, fun l h => ⟨fun id x => (a.others l h).1 id ((b.others l h).1 id x),
      fun id n x => (a.others l h).2.1 id n ((b.others l h).2.1 id n x), fun id x => (a.others l h).2.2 id ((b.others l h).2.2 id x)⟩⟩
/-- The ghost grows, and what is new in the name of the party is accounted for. -/
theorem Sound.grow (h : Sound i k s G) (a : Rises G G') (hc : ∀ id, (id, i) ∈ G'.2.committed → Took G'.1 id i)
    (hp : ∀ id b, (id, i, b) ∈ G'.2.proved → ∃ x, s.1.2.1.pools id = some x ∧ Spent (x.stage b)) : Sound i k s G' := by
  refine ⟨h.key, fun id p e => ?_, fun id x e => ?_, hc, hp⟩
  · obtain ⟨r₁, r₂, r₃, r₄⟩ := h.round id p e
    rw [(a.blocks id r₁.ne).2]
    exact ⟨a.took _ _ r₁, r₂, fun l => ⟨a.committed (r₃ l).1, a.size _ _ (r₃ l).2⟩, fun l m hm => a.accepted (r₄ l m hm)⟩
  · obtain ⟨p, e', r⟩ := h.held id x e
    rw [(a.blocks id (h.round id p e').1.ne).2]; exact ⟨p, e', r⟩
theorem Sound.other {c} (h : Sound i k s G) (a : Grows c G G') (hc : c ≠ some i) : Sound i k s G' :=
  h.grow a.toRises (fun id x => a.took _ _ (h.committed id ((a.others i hc).1 id x))) fun id b x => h.proved id b ((a.others i hc).2.1 id b x)
/-- A call of the coins. -/
theorem coins_grow {bad c} {x : Ask₃ Γ} {z : Ideal Γ} {n : Noted Γ} {r} (hr : r ∈ (ideal₂ bad c x.1 z).support) (h : Sized (z, n)) :
    Grows c (z, n) (r.2, n) ∧ Sized (r.2, n) := by
  have key (id q) (e : z.coins id = none ∧ q.blocks * Γ.ρ.K < 2 ^ 16 ∨ ∃ p, z.coins id = some p ∧ q.blocks = p.blocks ∧ p.taken ⊆ q.taken)
      (e₀ : ∀ l ∈ q.taken, c ≠ some l → Took z id l) :
      Grows c (z, n) ({ z with coins := update z.coins id (some q) }, n) ∧ Sized ({ z with coins := update z.coins id (some q) }, n) := by
    have b (id') (h : z.coins id' ≠ none) : update z.coins id (some q) id' ≠ none ∧
        blocks { z with coins := update z.coins id (some q) } id' = blocks z id' := by
      by_cases e' : id' = id
      · subst e'; obtain e | ⟨p, e, e₂, -⟩ := e
        · exact (h e.1).elim
        · simp [blocks, e, e₂]
      · simp [blocks, update_of_ne e', h]
    refine ⟨⟨⟨b, fun id' l ⟨p, e₁, e₂⟩ => ?_, fun _ _ h => h, subset_rfl, subset_rfl⟩, fun l hl => ⟨fun _ h => h, fun _ _ h => h,
      fun id' ⟨p, e₁, e₂⟩ => ?_⟩⟩, fun id' => ?_, fun id' B x => ⟨(b id' (h.size id' B x).1).1, (b id' (h.size id' B x).1).2.trans (h.size id' B x).2⟩⟩
    · by_cases e' : id' = id
      · subst e'; obtain e | ⟨p', e, -, e₃⟩ := e
        · simp [e.1] at e₁
        · exact ⟨q, update_self .., e₃ (by rwa [Option.some_inj.1 (e.symm.trans e₁)])⟩
      · exact ⟨p, (update_of_ne e' ..).trans e₁, e₂⟩
    · by_cases e' : id' = id
      · subst e'; obtain rfl : q = p := by simpa using e₁
        exact e₀ l e₂ hl
      · exact ⟨p, (update_of_ne e' ..).symm.trans e₁, e₂⟩
    · by_cases e' : id' = id
      · subst e'; obtain e | ⟨p', e, -⟩ := e
        · simpa [blocks] using e.2
        · rw [(b id' (by simp [e])).2]; exact h.small id'
      · simpa [blocks, update_of_ne e'] using h.small id'
  obtain ⟨x, hx⟩ := x
  cases x <;> try cases hx
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only; split
    · exact key _ _ (.inl ⟨by tauto, by tauto⟩) fun _ h => (notMem_empty _ h).elim
    · exact ⟨.refl .., h⟩
  · rename_i id S B
    simp only [ideal₂] at hr
    split at hr
    · rename_i p e
      split at hr
      · obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact key _ _ (.inr ⟨p, e, rfl, subset_insert ..⟩) fun l hl n => ⟨p, e, (mem_insert.1 hl).resolve_left fun e => n (by rw [e])⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨.refl .., h⟩
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨.refl .., h⟩
/-- A use at the size of the coins. -/
theorem Sized.sizing {n' : Noted Γ} (h : Sized G) (hz : G.1.coins id ≠ none) (e : n'.size = update G.2.size id (some (blocks G.1 id))) :
    Sized (G.1, n') ∧ ∀ id' B, G.2.size id' = some B → n'.size id' = some B := by
  refine ⟨⟨h.small, fun id' B x => ?_⟩, fun id' B x => ?_⟩ <;> by_cases e' : id' = id
  · subst e'; simp only [e, update_self, Option.some_inj] at x; exact ⟨hz, x⟩
  · simp only [e, update_of_ne e'] at x; exact h.size id' B x
  · subst e'; rw [e, update_self, (h.size id' B x).2]
  · rwa [e, update_of_ne e']

/-! ## One pool of the ledger -/
theorem Sound.holds {x : Held Γ} {v} (h : Sound i k s G) (a : Rises G G') (hc : ∀ id, (id, i) ∈ G'.2.committed → Took G'.1 id i)
    (hx : ∃ p, s.2 id = some p ∧ x.set = p.set ∧ x.blocks = blocks G.1 id ∧ 1 ≤ p.step ∧
      (x.tag ≠ none → p.step = 7) ∧ ∀ b, (x.stage b ≠ .fresh → x.tag ≠ none ∧ b < x.blocks) ∧
        ∀ ct picks o, x.stage b = .scored ct picks o → ∀ m c, picks m = some c → ∀ t, |c t| ≤ 1)
    (hp : ∀ id' b, (id', i, b) ∈ G'.2.proved → if id' = id then Spent (x.stage b) else (id', i, b) ∈ G.2.proved) :
    Sound i k (holds s id x v) G' := by
  have : Sound i k (Host.holds s id x v) (G.1, { G.2 with proved := ∅ }) := ⟨h.key, h.round, fun id' y e => by
    by_cases e' : id' = id
    · subst e'; obtain rfl : x = y := by simpa [Host.holds] using e
      exact hx
    · exact h.held id' y (by simpa [Host.holds, update_of_ne e'] using e), h.committed, fun _ _ m => m.elim⟩
  refine this.grow ⟨a.blocks, a.took, a.size, a.committed, a.accepted⟩ hc fun id' b m => ?_
  have := hp id' b m
  split at this
  · subst id'; exact ⟨x, update_self .., this⟩
  · obtain ⟨y, e, sp⟩ := h.proved id' b this; exact ⟨y, (update_of_ne ‹_› ..).trans e, sp⟩
theorem Sound.staged {x : Held Γ} {b y v} (h : Sound i k s G) (e : s.1.2.1.pools id = some x) (a : Rises G G')
    (hc : G'.2.committed = G.2.committed) (hb : x.stage b ≠ .fresh ∨ x.tag ≠ none ∧ b < x.blocks)
    (hy : ∀ ct picks o, y = .scored ct picks o → ∀ m c, picks m = some c → ∀ t, |c t| ≤ 1)
    (hp : ¬ Spent (x.stage b) ∧ G'.2.proved = G.2.proved ∨ Spent y ∧ G'.2.proved ⊆ insert (id, i, b) G.2.proved) :
    Sound i k (staged s id x b y v) G' := by
  obtain ⟨p, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.held id x e
  have old (b') (m : (id, i, b') ∈ G.2.proved) : Spent (x.stage b') := by
    obtain ⟨x', e', sp⟩ := h.proved id b' m; rwa [Option.some_inj.1 (e.symm.trans e')]
  refine h.holds a (fun id m => a.took _ _ (h.committed id (hc ▸ m))) ⟨p, e₁, e₂, e₃, e₄, e₅, fun b' => ?_⟩ fun id' b' m => ?_
  · by_cases e' : b' = b
    · subst e'; simp only [update_self]; exact ⟨fun _ => hb.elim (e₆ b').1 fun h => h, hy⟩
    · simpa only [update_of_ne e'] using e₆ b'
  · obtain ⟨sp, hp⟩ | ⟨sp, hp⟩ := hp
    · rw [hp] at m; split
      · subst id'; simp only [update_of_ne fun e' : b' = b => sp (e' ▸ old b' m)]; exact old b' m
      · exact m
    · split
      · subst id'
        by_cases e' : b' = b
        · subst e'; simpa using sp
        · simp only [update_of_ne e']; exact old b' ((hp m).resolve_left fun e'' => e' (by simpa using e''))
      · exact (hp m).resolve_left fun e'' => ‹¬ _› (congrArg (·.1) e'')

/-! ## One round -/
theorem Sound.turn {p p' : Round Γ} (h : Sound i k s G) (e : s.2 id = some p) (a : Rises G G') (hc : G'.2.committed = G.2.committed)
    (hp : G'.2.proved = G.2.proved) (set : p'.set = p.set) (size : p'.size = p.size) (low : 1 ≤ p.step) (high : p.step ≠ 7) (up : 1 ≤ p'.step)
    (lines : ∀ m ∈ p'.set, (id, m, (p'.lines m).1) ∈ G'.2.accepted) : Sound i k (s.1, update s.2 id (some p')) G' := by
  have h' := h.grow a (fun id m => a.took _ _ (h.committed id (hc ▸ m))) fun id b m => h.proved id b (hp ▸ m)
  refine ⟨h.key, fun id' q m => ?_, fun id' x m => ?_, h'.committed, h'.proved⟩ <;> by_cases e' : id' = id
  · subst e'; obtain rfl : p' = q := by simpa using m
    obtain ⟨r₁, r₂, r₃, -⟩ := h'.round id' p e
    exact ⟨r₁, size.trans r₂, fun _ => r₃ low, fun _ => lines⟩
  · exact h'.round id' q (by simpa [update_of_ne e'] using m)
  · subst e'; obtain ⟨q, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h'.held id' x m
    obtain rfl := Option.some_inj.1 (e.symm.trans e₁)
    exact ⟨p', update_self .., e₂.trans set.symm, e₃, up, fun m => (high (e₅ m)).elim, e₆⟩
  · simpa [update_of_ne e'] using h'.held id' x m
/-- Before the pool is ready no block is proved. -/
theorem Sound.unproved {p : Round Γ} (h : Sound i k s G) (e : s.2 id = some p) (high : p.step ≠ 7) {x b ct n c os}
    (e' : s.1.2.1.pools id = some x) : x.stage b ≠ .proved ct n c os := fun st => by
  obtain ⟨q, e₁, -, -, -, e₅, e₆⟩ := h.held id x e'
  obtain rfl := Option.some_inj.1 (e.symm.trans e₁)
  exact high (e₅ ((e₆ b).1 (by simp [st])).1)

end Glaze.Game.At228.Argument.Host
