import MoulinUnaided.Proof.Whole.Channels.LateNetSame
import MoulinUnaided.Whole.Digest.Seeded
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It}
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b : DigestLayer.Book G It} {t : Moulin.Engine.Task G} {ρ : Sid} {s : List Hashed}

variable (S) in
def Whole (x : Option It × Option Piece) : Prop := x.1.isSome → x.2 = none ∨ ∃ m, x.1 = some (S.note m)
variable (hS : Splits A B) (hO : S.Ok B) (hs : A.Apart s) (hn : ¬ b.Nonced) (hρ : ∃ name, ρ.1 = named B t name)
include hS hO hs hρ
theorem after_eq {l l' : List (Option It × Option Piece)} {old old' m m'} (h : ∀ x ∈ l, Whole S x)
    (h' : ∀ x ∈ l', Whole S x) (hm : rests A ρ.1 (l.map (Prod.map .inr id) ++ before t ρ old m) ⊆ s)
    (hm' : rests A ρ.1 (l'.map (Prod.map .inr id) ++ before t ρ old' m') ⊆ s)
    (h0 : m ≠ []) (h0' : m' ≠ [])
    (e : links A B ρ.1 t (l.map (Prod.map .inr id) ++ before t ρ old m) = links A B ρ.1 t (l'.map (Prod.map .inr id) ++ before t ρ old' m')) :
    l.map (·.1) = l'.map (·.1) ∧ links A B ρ.1 t (before t ρ old m) = links A B ρ.1 t (before t ρ old' m') := by
  have apart {n n' x o f r o'} : link A B ρ.1 t n (.inr x, o) ≠ link A B ρ.1 t n' (valued t ρ f r, o') := by
    simp only [link, valued, Sum.getRight?_inl, Option.join_none, Option.bind_none]
    split <;> split_ifs <;> simp [near]
  induction l generalizing l' with
  | nil =>
    obtain _ | ⟨x', l'⟩ := l'; · exact ⟨rfl, e⟩
    obtain _ | ⟨r, m⟩ := m; · exact (h0 rfl).elim
    exact (apart (List.cons.inj e).1.symm).elim
  | cons x l ih =>
    obtain _ | ⟨x', l'⟩ := l'
    · obtain _ | ⟨r, m'⟩ := m'; · exact (h0' rfl).elim
      exact (apart (List.cons.inj e).1).elim
    obtain ⟨e1, e2⟩ := List.cons.inj e
    obtain ⟨i1, i2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => h' y (List.mem_cons_of_mem _ hy))
      (List.subset_of_cons_subset hm) (List.subset_of_cons_subset hm') e2
    refine ⟨congrArg₂ List.cons ?_ i1, i2⟩
    have hl := congrArg List.length e2
    rw [length_links, length_links] at hl
    have a := h x List.mem_cons_self
    have a' := h' x' List.mem_cons_self
    have hx := hm List.mem_cons_self
    have hx' := hm' List.mem_cons_self
    obtain ⟨x, o⟩ := x
    obtain ⟨x', o'⟩ := x'
    simp only [link, Prod.map_apply, Sum.getRight?_inr, Option.join_some, id] at e1
    erw [← hl] at e1 hx'
    rcases h1 : x.bind B.wave with _ | w <;> rcases h2 : x'.bind B.wave with _ | w' <;> simp only [h1, h2] at e1
    · split_ifs at e1 with ht
      · obtain ⟨e3, e4⟩ := Link.split.inj e1
        rcases x with _ | x <;> rcases x' with _ | x'
        · rfl
        · cases e3
        · cases e3
        · rcases a rfl with a | ⟨m, a⟩ <;> cases a
          · rcases a' rfl with a' | ⟨m', a'⟩ <;> cases a'
            · exact Sum.inr.inj (part_eq hS hs hρ ht hx hx' e3 e4)
            · exact congrArg some (hO.2 _ _ _ (Option.some.inj (Sum.inr.inj e3)))
          · exact congrArg some (hO.2 _ _ _ (Option.some.inj (Sum.inr.inj e3)).symm).symm
      · exact Sum.inr.inj (Link.view.inj e1)
    · split_ifs at e1
    · split_ifs at e1
    · obtain ⟨y, rfl, h3⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨y', rfl, h4⟩ := Option.bind_eq_some_iff.1 h2
      exact congrArg some (hS.2 y y' (by simp [h3]) (by rw [h3, h4, Prod.ext (Link.wave.inj e1).1 (Link.wave.inj e1).2]))
variable (A S b) in
omit hS hO hs hρ in
structure Holds (a : Hold G It) : Prop where
  run : ∃ c, b.rid c = some a.rid ∧ ∃ y ∈ b.runs[c]?, a.d.1 = y.task
  some : a.d.2 ≠ []
  right : b.Right A a.d.1 a.rid a.old a.d.2
  named : ∀ x ∈ a.after, Whole S x
include hn in
omit hρ in
theorem same_of_chain {a a' : Hold G It} (h : Holds A S b a) (h' : Holds A S b a') (ht : a.d.1 = a'.d.1)
    (hρ : ∃ name, a.rid.1 = named B a.d.1 name) (hm : rests A a.rid.1 a.parts ⊆ s) (hm' : rests A a'.rid.1 a'.parts ⊆ s)
    (e : a.chain A B = a'.chain A B) : a.Same a' := by
  obtain ⟨old, ⟨t, m⟩, ρ, l⟩ := a
  obtain ⟨old', ⟨t', m'⟩, ρ', l'⟩ := a'
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  cases ht
  obtain ⟨e1, e2⟩ := after_eq hS hO hs hρ h.named h'.named hm hm' h.some h'.some e
  obtain ⟨e3, e4⟩ := before_eq hS hs hn hρ h.right h'.right (List.Subset.trans (rests_append ..) hm)
    (List.Subset.trans (rests_append ..) hm') e2
  refine ⟨?_, e1⟩
  dsimp only at e3 e4 ⊢
  split_ifs with ho
  · rw [e3 (.inr ho)]
  · by_cases hh : Reshares t
    · obtain ⟨_ | _ | _⟩ := t <;> first | exact congrArg (Prod.mk _) e4 | cases hh
    · rw [e3 (.inl hh)]
end MoulinUnaided.Whole.DigestLayer.Seeded
