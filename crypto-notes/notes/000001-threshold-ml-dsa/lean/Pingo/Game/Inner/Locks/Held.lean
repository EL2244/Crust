import Pingo.Game.Inner.Locks.Links
import Pingo.Game.Inner.Locks.Frame

/-! # Pingo: locks and keys in stage 9 -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
open Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s' : St Γ}
  {vw pid : Dig} {x : Pingo.Scene Γ} {b : Serial} {L : Layout Γ} {j q : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F} {y : Inner Γ}
  {a : y.Ans} {T T' : Tapes Γ}

theorem Released.cons {e} (h : Released C l T L b x vw q) : Released C (e :: l) T L b x vw q :=
  ⟨h.1, h.2.imp fun _ k => ⟨k.1, fun j c => (k.2 j c).cons⟩⟩
variable (C l s vw i) in
/-- The key of `i` was released: the lock that a test returns is the lock of its response. -/
def Keyed : Prop := ∃ x pid b L q u, found l vw = some (x, pid, b, L) ∧ L.S q = i ∧ i ∉ C ∧ q ∈ Γ.keepers b ∧
  Released C l s.tapes L b x vw q ∧ l.Has (.respond vw q) ∧ s.locks vw = some u ∧ s.lock vw q = some (u q)
variable (C) in
structure Kept (l : Ledger Γ) (s : St Γ) : Prop where
  legal : Legal C l
  lock : ∀ vw q, l.Has (.respond vw q) → s.lock vw q ≠ none
  keys : ∀ vw i ξ, s.key vw i = some ξ → Keyed C l s vw i
theorem Keyed.keep (h : Keyed C l s vw i) (u : l.Allows C s.tapes s.pick y) (e : s'.tapes = s.tapes)
    (k : ∀ q u, l.Has (.respond vw q) → s.locks vw = some u → s.lock vw q = some (u q) →
      ∃ u', s'.locks vw = some u' ∧ s'.lock vw q = some (u' q)) : Keyed C (⟨y, a⟩ :: l) s' vw i := by
  obtain ⟨x, pid, b, L, q, v, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  obtain ⟨v', k₁, k₂⟩ := k q v h₆ h₇ h₈
  exact ⟨x, pid, b, L, q, v', found_keep u h₁, h₂, h₃, h₄, e ▸ h₅.cons, h₆.cons, k₁, k₂⟩
theorem Kept.same (h : Kept C l s) (u : l.Allows C s.tapes s.pick y) (n : ∀ v j, y ≠ .respond v j) (e : s'.tapes = s.tapes)
    (e₁ : s'.lock = s.lock) (e₂ : s'.key = s.key) (e₃ : s'.locks = s.locks) : Kept C (⟨y, a⟩ :: l) s' :=
  ⟨h.legal.cons a u, fun vw q m => e₁ ▸ h.lock vw q ((has_cons.1 m).resolve_left fun c => n _ _ c.symm),
    fun vw i ξ m => (h.keys vw i ξ (e₂ ▸ m)).keep u e fun _ v _ c d => ⟨v, e₃ ▸ c, e₁ ▸ d⟩⟩
theorem Kept.closed (r : Lasting.OnLine Γ.row) (h : Kept C l s) (u : l.Allows C s.tapes s.pick (.part vw j p))
    (e : found l vw = some (x, pid, b, L)) (c : l.Closes C L vw j p ∧ x.Clears s.tapes L C) {a : F} :
    Kept C (⟨.part vw j p, a⟩ :: l) (closed C s vw (L.S (Γ.seat j b p)) ξ) := by
  have old vw' i' (k : Keyed C l s vw' i') : Keyed C (⟨.part vw j p, a⟩ :: l) (Locks.closed C s vw (L.S (Γ.seat j b p)) ξ) vw' i' :=
    k.keep u rfl fun q v _ c d => by
      by_cases o : vw' = vw
      · subst o; exact ⟨_, update_self .., by simp only [Locks.closed, d, Option.getD_some]⟩
      · exact ⟨v, (update_of_ne o _ _).trans c, d⟩
  refine ⟨h.legal.cons a u, fun v q m => h.lock v q (by simpa using m), fun vw' i' ξ' m => ?_⟩
  by_cases o : (vw', i') = (vw, L.S (Γ.seat j b p)) ∧ L.S (Γ.seat j b p) ∉ C
  · obtain ⟨o, hq⟩ := o; cases o
    have m := responded h.legal u e c.1 hq (active_seat j b p)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h.lock _ _ m)
    refine ⟨x, pid, b, L, _, _, found_keep u e, rfl, hq, (seat_mem_keepers r).2 u.2.1, ⟨c.2, p, rfl, fun j' k => ?_⟩, m.cons,
      update_self .., by simp only [Locks.closed, hv, Option.getD_some]⟩
    by_cases o : j' = j
    · exact has_cons.2 (.inl (o ▸ rfl))
    · exact (c.1 j' k o).cons
  · refine old vw' i' (h.keys vw' i' ξ' ?_)
    simp only [Locks.closed] at m
    split_ifs at m with k
    · exact m
    · by_cases o₁ : vw' = vw
      · subst o₁
        rwa [update_self, update_of_ne fun o₂ => o ⟨by rw [o₂], k⟩] at m
      · rwa [update_of_ne o₁] at m
theorem nine_respond (u : l.Allows C s.tapes s.pick (.respond vw j)) : Ends (fun r => ∃ v, r.2.lock =
    fun w j' => if (w, j') = (vw, j) then some v else s.lock w j') (stage C key part 9 l (.respond vw j) s) := by
  obtain ⟨x, e, -, z, e', -⟩ := u
  simp only [stage, Nat.reduceLT, if_true, if_false, Option.mem_def.1 e, Option.mem_def.1 e', Option.bind_some, Option.map_some,
    Option.elim_some]
  exact .ite (fun _ => .seq _ fun _ => .pure ⟨_, rfl⟩) fun _ => .pure ⟨_, rfl⟩
theorem Kept.keeps (r : Lasting.OnLine Γ.row) (h : Kept C l s) (u : l.Allows C s.tapes s.pick y) (t : Fips) :
    ∀ v ∈ (lawWith fipsRo (stage C key part 9 l y s) t).support, Kept C (⟨y, v.1.1⟩ :: l) v.1.2 := fun v m => by
  have fr := (frame C key part l y s).law t v m
  by_cases c : ∃ vw j p, y = .part vw j p
  · obtain ⟨vw, j, p, rfl⟩ := c
    obtain ⟨x, pid, b, L, e⟩ := found_part u
    rw [nine_part e] at m
    split_ifs at m with c <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exacts [h.closed r u e c, h.closed r u e c, h.same u nofun rfl rfl rfl rfl]
  have n v j p : y ≠ .part v j p := fun e => c ⟨_, _, _, e⟩
  by_cases d : ∃ vw j, y = .respond vw j
  · obtain ⟨vw, j, rfl⟩ := d
    obtain ⟨z, hz⟩ := (nine_respond u).law t v m
    refine ⟨h.legal.cons _ u, fun vw' q k => ?_, fun vw' i ξ k => (h.keys vw' i ξ (fr.key n ▸ k)).keep u fr.tapes
      fun q w o₁ o₂ o₃ => ⟨w, fr.locks n ▸ o₂, ?_⟩⟩
    · rw [hz]; dsimp only; split_ifs with o
      · nofun
      · exact h.lock _ _ ((has_cons.1 k).resolve_left fun e => o (by cases e; rfl))
    · rw [hz]; dsimp only; rw [if_neg, o₃]
      intro e; cases e; exact u.fresh h.legal trivial o₁
  · have n' v j : y ≠ .respond v j := fun e => d ⟨_, _, e⟩
    exact h.same u n' fr.tapes (fr.lock n') (fr.key n) (fr.locks n)
end Pingo.Game.Locks
