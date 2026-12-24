import Block.Proof.Core.Base
/-! # What no call changes: other sessions, noted guesses and a published key -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {α β Z : Type} {V : Z → Type} (O : Table) (Q : Caps)

theorem leaves_seq {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} (p : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_seq p h
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Z V α) := h
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem fix_leaves {P : α → Prop} {p : Prog Oracle Oracle.Answer α} (h : Leaves P p) : ∀ a ∈ (fixed O p).support, P a := by
  induction p with
  | ret a => intro b hb; cases (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw d k ih => intro b hb; obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb; exact ih c (h c) b hc
  | ask x k ih => exact ih _ (h _)
/-- A property of the results and one that the signer keeps. -/
theorem srv_leaves (s : Pair) {P : α → Prop} {I : MoulinTracked.Signer.State → Prop}
    (hI : ∀ x σ, I σ → Leaves (fun r => I r.2) (MoulinTracked.Signer.answer Q.signer s x σ)) {p : Boxed α} (h : Leaves P p) :
    ∀ σ, I σ → ∀ r ∈ (srv O Q s p σ).support, P r.1 ∧ I r.2 := by
  induction p with
  | ret a => intro σ i b hb; cases (PMF.mem_support_pure_iff _ _).1 hb; exact ⟨h, i⟩
  | draw d k ih => intro σ i b hb; obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb; exact ih c (h c) σ i b hc
  | ask x k ih =>
    intro σ i b hb
    rw [show srv O Q s (.ask x k) σ = _ from fix_bind O (MoulinTracked.Signer.answer Q.signer s x σ) _] at hb
    obtain ⟨c, hc, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c.1 (h c.1) c.2 (fix_leaves O (hI x σ i) c hc) b hb

attribute [local irreducible] pick pickOn digest
/-- A published key stays. -/
theorem key_stays (C : IdealSigner.Caps) (s : Pair) (k) (x : MoulinTracked.Signer.Call) (σ : MoulinTracked.Signer.State)
    (h : σ.key = k ∧ σ.published = true) : Leaves (fun r => r.2.key = k ∧ r.2.published = true) (MoulinTracked.Signer.answer C s x σ) := by
  cases x <;> simp only [MoulinTracked.Signer.answer]
  case oracle z => exact leaves_map _ fun _ => h
  case mask => split_ifs; exacts [leaves_seq _ fun _ => h, h]
  case seed => split; exacts [leaves_seq _ fun _ => h, h]
  case sums => split; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => h, h]
  case publish => split; exacts [absurd (h.2.symm.trans ‹_›) (by simp), h]
  case draw => split_ifs; exacts [leaves_seq _ fun _ => h, h]
  case block =>
    split
    · split_ifs; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => h, h]
    · exact h
  case commit =>
    split
    · split_ifs
      · refine leaves_seq _ fun _ => ?_
        refine leaves_seq _ fun _ => ?_
        exact leaves_pure ⟨h.1, h.2⟩
      · exact h
    · exact h
  case test => refine leaves_pure ?_; split <;> exact h
  case release => refine leaves_pure ?_; split; exacts [by split_ifs <;> exact h, h]

/-- The call starts no session under another name, and it keeps the guesses. -/
def Only (sid : ℕ) (σ σ' : Public × Notes) : Prop :=
  (∀ j, j ≠ sid → σ'.1.keying j = σ.1.keying j ∧ σ'.1.batch j = σ.1.batch j) ∧ ∀ g ∈ σ.2.guesses, g ∈ σ'.2.guesses
theorem only (x : Call) (p : Public) (n : Notes) : Leaves (fun r => Only x.sid (p, n) r.2) (simulate Q x (p, n)) := by
  have same (i) : Only i (p, n) (p, n) := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩
  cases x <;> simp only [simulate, Call.sid]
  case oracle z => exact leaves_map _ fun _ => same _
  case keying sid old =>
    have k (x) : Only sid (p, n) (p.start sid old, { n with keying := x }) :=
      ⟨fun j h => ⟨update_of_ne h .., rfl⟩, fun _ h => h⟩
    split_ifs <;> first | exact same _ | (repeat (first | exact k _ | refine leaves_seq _ fun _ => ?_))
  case seed sid D sd τ =>
    split
    · rename_i gen _
      have k (x) : Only sid (p, n) (p.stage sid gen x, if gen then n else n.guess (D - (n.keying sid).ref)) :=
        ⟨fun j h => ⟨update_of_ne h .., rfl⟩, fun _ h => by split_ifs; exacts [h, List.mem_cons_of_mem _ h]⟩
      refine leaves_seq _ fun _ => ?_
      split; exacts [leaves_seq _ fun _ => k _, k _]
    · exact same _
  case opened sid X b t τ =>
    split
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨fun j h => ?_, fun _ h => h⟩
      simp only [Public.finish]
      split <;> exact ⟨update_of_ne h .., rfl⟩
    · exact same _
  case coin sid => split_ifs; exacts [leaves_seq _ fun _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩, same _]
  case batch sid old k a pub =>
    split_ifs
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨fun j h => ⟨rfl, update_of_ne h ..⟩, fun _ h => h⟩
    · exact same _
  case loaded sid D dw τ =>
    split
    · exact leaves_seq _ fun _ => ⟨fun j h => ⟨rfl, update_of_ne h ..⟩, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact same _
  case commit =>
    split
    · split_ifs; exacts [leaves_seq _ fun _ => leaves_pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩, same _]
    · exact same _
  case test =>
    split
    · refine leaves_seq _ fun _ => ?_
      split; exacts [leaves_seq _ fun _ => leaves_pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩,
        leaves_pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩]
    · exact same _
  case mask => split; exacts [leaves_seq _ fun _ => leaves_pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩, same _]
  case respond =>
    split
    · split_ifs <;> exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩
    · exact same _
variable {O Q}
theorem both_only {x : Call} {J : Joint} {r} (h : r ∈ (both O Q x J).support) : Only x.sid (J.p, J.n) (r.2.p, r.2.n) ∧ r.2.s = J.s := by
  obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨(srv_leaves O Q J.s (I := fun _ => True) (fun _ _ _ => leaves_true _) (only Q x J.p J.n) J.box trivial c hc).1, rfl⟩
/-- A found key stays found. -/
theorem found_stays {x : Call} {J : Joint} (F : J.Facts O Q) (h : J.Found) {r} (hr : r ∈ (both O Q x J).support) : r.2.Found := by
  obtain ⟨k, hk, g, hg, v⟩ := h
  have made : J.p.made = true := by
    by_contra n
    rw [(F.blank (by simpa using n)).2.2.1] at hk; cases hk
  obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨a, b⟩ := srv_leaves O Q J.s (key_stays _ J.s (some k)) (only Q x J.p J.n) J.box ⟨hk, F.published made⟩ c hc
  exact ⟨k, b.1, g, a.2 g hg, v⟩
end Block.Core
