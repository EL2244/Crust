import Ogive.Proof.Three.MarksOnce
/-! # What the books hold of a keeper of the clerk -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Three.Front Clerk MarksStep
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {k k' : Desk Γ}

def Turned (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) : Turn → Prop
  | .listed => β.stages (i, d) = [] ∧ β.gave (i, d) = none ∧ e.coined (i, d) = none
  | .scored done numbers => β.gave (i, d) = none ∧ ∃ y ∈ (β.stages (i, d)).getLast?, y.done = done ∧ y.st.places.map (·.1) = numbers
  | .released c => (β.gave (i, d)).isSome ∧ (i, d) ∉ e.shown ∧ called β i d = c
/-- The pool of a keeper is that of the books, and its counters are not behind. -/
def Pooled (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (pid : Hash) (P : Pool Γ) : Prop :=
  ∃ P' ∈ β.pools pid, P'.S = P.S ∧ P'.J = P.J ∧ P'.toss = P.toss ∧ Sits i P' ∧ e.next (i, pid) ≤ P.next ∧ e.kits (i, pid) ≤ P.more.next
def Blocked (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (y : Hash × ℕ) : Block .three Γ → Prop
  | .committed K => (∃ x, β.sent (i, y) = some (K, x)) ∧ β.opens (i, y) = none
  | .opened K cm sum ct => β.opens (i, y) = some ⟨K, cm, sum, ct⟩ ∧ (i, y) ∉ e.taken
def Lined (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d : Hash) (l : Listed Turn) : Prop :=
  ∃ l' ∈ β.lists (i, d), l'.pid = l.pid ∧ l'.places = l.places ∧ Turned β e i d l.more
structure Kept (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (k : Desk Γ) : Prop where
  pools : ∀ pid P, k.pools pid = some P → pid ∈ k.seen ∧ Pooled β e i pid P
  unseen : ∀ pid, pid ∉ k.seen → e.next (i, pid) = 0 ∧ e.kits (i, pid) = 0
  blocks : ∀ y b, k.blocks y = some b → Blocked β e i y b
  free : ∀ y x, k.free y = some x → e.mark i y = some x
  lists : ∀ d l, k.lists d = some l → Lined β e i d l
theorem upd_some {α γ : Type} [DecidableEq α] {f : α → Option γ} {a b : α} {o : Option γ} {c : γ} (h : update f a o b = some c) : (b = a ∧ o = some c) ∨ (b ≠ a ∧ f b = some c) := by
  by_cases q : b = a
  · subst q; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne q] at h; exact .inr ⟨q, h⟩

/-! ## Changes of the keeper -/
theorem Kept.setPool (h : Kept β e i k) {pid P} (s : pid ∈ k.seen) (n : Pooled β e i pid P) : Kept β e i (k.setPool pid P) := by
  constructor <;> simp only [Keeper.setPool]
  · intro _ _ a; rcases upd_some a with ⟨rfl, q⟩ | ⟨-, q⟩; exacts [by cases q; exact ⟨s, n⟩, h.pools _ _ q]
  exacts [h.unseen, h.blocks, h.free, h.lists]
theorem Kept.setBlock (h : Kept β e i k) {y o} (n : ∀ b, o = some b → Blocked β e i y b) : Kept β e i (k.setBlock y o) := by
  constructor <;> simp only [Keeper.setBlock]
  exacts [h.pools, h.unseen, fun _ _ a => (upd_some a).elim (fun q => q.1 ▸ n _ q.2) fun q => h.blocks _ _ q.2, h.free, h.lists]
theorem Kept.setList (h : Kept β e i k) {d o} (n : ∀ l, o = some l → Lined β e i d l) : Kept β e i (k.setList d o) := by
  constructor <;> simp only [Keeper.setList]
  exacts [h.pools, h.unseen, h.blocks, h.free, fun _ _ a => (upd_some a).elim (fun q => q.1 ▸ n _ q.2) fun q => h.lists _ _ q.2]
theorem Kept.close (h : Kept β e i k) (d) : Kept β e i (k.setList d none) := h.setList nofun
theorem Kept.spend (h : Kept β e i k) (y) : Kept β e i (k.setBlock y none) := h.setBlock nofun
theorem Kept.drop (h : Kept β e i k) (pid) : Kept β e i (k.drop pid) := by
  constructor <;> simp only [Keeper.drop]
  · exact fun _ _ a => (upd_some a).elim (fun q => nomatch q.2) fun q => h.pools _ _ q.2
  · exact h.unseen
  · intro _ _ a; split_ifs at a; exact h.blocks _ _ a
  · intro _ _ a; split_ifs at a; exact h.free _ _ a
  · exact fun _ _ a => h.lists _ _ (Option.filter_eq_some_iff.1 a).1
theorem Kept.keep (h : Kept β e i k) {pid P} (n : ∃ P' ∈ β.pools pid, P'.S = P.S ∧ P'.J = P.J ∧ P'.toss = P.toss ∧ Sits i P') : Kept β e i (k.keep pid P) := by
  unfold Keeper.keep; split_ifs with c
  · exact h
  · obtain ⟨P', a, b, c', d, s⟩ := n
    constructor <;> dsimp only
    · intro pid' Q q
      rcases upd_some q with ⟨r, q⟩ | ⟨-, q⟩
      · cases q; rw [r]
        exact ⟨List.mem_cons_self, P', a, b, c', d, s, by rw [(h.unseen _ c).1]; exact Nat.zero_le _, by rw [(h.unseen _ c).2]; exact Nat.zero_le _⟩
      · exact ⟨List.mem_cons_of_mem _ (h.pools _ _ q).1, (h.pools _ _ q).2⟩
    exacts [fun _ q => h.unseen _ fun r => q (List.mem_cons_of_mem _ r), h.blocks, h.free, h.lists]

/-! ## Changes of the books -/
/-- The books change at most at the pool p, the block b and the list d of the party, where the keeper is told anew, and in the marks. -/
structure Around (β β' : Books Γ) (e e' : Extra Γ) (i : Γ.Party) (p : Hash → Prop) (b : Hash × ℕ → Prop) (d : Hash → Prop) : Prop where
  pools : ∀ pid P, β.pools pid = some P → β'.pools pid = some P
  counters : ∀ pid, ¬ p pid → e'.next (i, pid) = e.next (i, pid) ∧ e'.kits (i, pid) = e.kits (i, pid)
  blocks : ∀ y, ¬ b y → β'.sent (i, y) = β.sent (i, y) ∧ β'.opens (i, y) = β.opens (i, y) ∧ ((i, y) ∈ e'.taken → (i, y) ∈ e.taken)
  lists : ∀ x, ¬ d x → β'.lists (i, x) = β.lists (i, x) ∧ β'.stages (i, x) = β.stages (i, x) ∧ β'.gave (i, x) = β.gave (i, x) ∧
    ((i, x) ∈ e'.shown → (i, x) ∈ e.shown) ∧ e'.coined (i, x) = e.coined (i, x)
theorem Kept.around (h : Kept β e i k) {p b d} (a : Around β β' e e' i p b d) (seen : k'.seen = k.seen) (unseen : ∀ pid, p pid → pid ∈ k.seen)
    (pools : ∀ pid P, k'.pools pid = some P → if p pid then Pooled β' e' i pid P else k.pools pid = some P)
    (blocks : ∀ y x, k'.blocks y = some x → if b y then Blocked β' e' i y x else k.blocks y = some x)
    (free : ∀ y x, k'.free y = some x → e'.mark i y = some x)
    (lists : ∀ y x, k'.lists y = some x → if d y then Lined β' e' i y x else k.lists y = some x) : Kept β' e' i k' := by
  refine ⟨fun pid P q => ?_, fun pid q => ?_, fun y x q => ?_, free, fun y x q => ?_⟩
  · have := pools pid P q
    split_ifs at this with c
    · exact ⟨seen ▸ unseen _ c, this⟩
    · obtain ⟨s, P', m, r⟩ := h.pools _ _ this
      exact ⟨seen ▸ s, P', a.pools _ _ m, by rw [(a.counters _ c).1, (a.counters _ c).2]; exact r⟩
  · rw [seen] at q
    have c : ¬ p pid := fun c => q (unseen _ c)
    rw [(a.counters _ c).1, (a.counters _ c).2]; exact h.unseen _ q
  · have := blocks y x q
    split_ifs at this with c
    · exact this
    · have o := h.blocks _ _ this
      obtain ⟨s, t, u⟩ := a.blocks _ c
      cases x with
      | committed K => unfold Blocked; rw [s, t]; exact o
      | opened K cm sum ct => exact ⟨t ▸ o.1, fun r => o.2 (u r)⟩
  · have := lists y x q
    split_ifs at this with c
    · exact this
    · obtain ⟨l, m, p1, p2, o⟩ := h.lists _ _ this
      obtain ⟨s, t, u, w, cn⟩ := a.lists _ c
      refine ⟨l, s ▸ m, p1, p2, ?_⟩
      cases z : x.more <;> rw [z] at o <;> unfold Turned at o ⊢
      · rw [t, u, cn]; exact o
      · rw [t, u]; exact o
      · rw [u, called_congr u t]; exact ⟨o.1, fun r => o.2.1 (w r), o.2.2⟩
/-- Nothing of the party changes. -/
theorem Kept.still (h : Kept β e i k) (a : Around β β' e e' i ⊥ ⊥ ⊥) (m : e'.mark i = e.mark i) : Kept β' e' i k :=
  h.around a rfl (fun _ c => c.elim) (fun _ _ q => by rw [if_neg (fun c => c.elim)]; exact q) (fun _ _ q => by rw [if_neg (fun c => c.elim)]; exact q)
    (fun _ _ q => m ▸ h.free _ _ q) fun _ _ q => by rw [if_neg (fun c => c.elim)]; exact q
/-- The party that a call concerns. -/
def party : Op Γ → Option Γ.Party
  | .commit i .. | .open i .. | .take i .. | .list i .. | .coin i .. | .score i .. | .release i .. | .shows i .. => some i
  | _ => none
theorem pair_ne {α : Type} {i j : Γ.Party} (h : some j ≠ some i) (x y : α) : (i, x) ≠ (j, y) := fun q => h (congrArg (some ·.1) q).symm
/-- A call for another party changes nothing of this one. -/
theorem Kept.other {a x₀ x r} (h : Kept β e i k) (o : party x ≠ some i) (p : Pre β e x) (n : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Kept β' e' i k := by
  have ne {j : Γ.Party} (o : some j ≠ some i) : i ≠ j := fun q => o (congrArg some q.symm)
  cases n with
  | dead d => exact absurd fine d
  | idle _ => exact h
  | toss pid S J named toss =>
    refine h.still ⟨fun pid' P q => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩ rfl
    have : pid' ≠ pid := fun c => by rw [c, p.2.1] at q; cases q
    simp only [update_of_ne this, q]
  | _ =>
    refine h.still ⟨fun _ _ q => q, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ ?_ <;>
      simp only [noteOpen, noteList, noteStage, noteGave, unsealed, Extra.free, Extra.unmark, List.mem_cons, true_and, and_self, imp_self, and_true] <;>
      simp only [update_of_ne (pair_ne o _ _), update_of_ne (ne o), pair_ne o _ _, false_or, imp_self]
end Ogive.Three.Proof.OrderStep
