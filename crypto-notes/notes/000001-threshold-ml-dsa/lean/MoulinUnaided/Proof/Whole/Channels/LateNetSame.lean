import MoulinUnaided.Proof.Whole.Channels.LateDigUnwind
import MoulinUnaided.Proof.Whole.Channels.LateNetSound
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long}
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b b' : Book G It} {t : Moulin.Engine.Task G} {ρ : Sid} {s : List Hashed}

def Book.Nonced (b : Book G It) : Prop :=
  ¬ (b.runs.map fun y => (y.seat, y.nonce)).Nodup ∨ ∃ y ∈ b.runs, (y.seat, y.nonce) ∈ b.listed
def Book.Wrote (b : Book G It) (t : Moulin.Engine.Task G) (ρ : Sid) (f : Party G → ℕ ⊕ ℕ) : Prop := ∃ ns, ρ.2 = (parties t).map ns ∧ ∀ j,
  if j ∈ t.old ∪ t.new then (∃ c, f j = .inl c ∧ ∃ y ∈ b.runs[c]?, y.seat = j ∧ y.nonce = ns j) ∨
    f j = .inr (ns j).val ∧ (j, ns j) ∈ b.listed else f j = .inr 0
theorem Book.Wrote.mono (le : b.Le b') {f} (h : b.Wrote t ρ f) : b'.Wrote t ρ f := by
  obtain ⟨ns, e, h⟩ := h
  refine ⟨ns, e, fun j => ?_⟩
  have := h j
  split_ifs at this ⊢
  exacts [this.imp (fun ⟨c, e, y, hy, h⟩ => ⟨c, e, y, prefix_get le.runs hy, h⟩) fun h => ⟨h.1, le.listed h.2⟩, this]
theorem Book.Wrote.eq (hn : ¬ b.Nonced) {f f'} (h : b.Wrote t ρ f) (h' : b.Wrote t ρ f') : f = f' := funext fun j => by
  obtain ⟨ns, e, h⟩ := h
  obtain ⟨ns', e', h'⟩ := h'
  have h := h j
  have h' := h' j
  split_ifs at h h' with hj
  swap; · rw [h, h']
  rw [← List.map_inj_left.1 (e.symm.trans e') j (mem_seats.2 hj)] at h'
  obtain ⟨h1, h2⟩ := not_or.1 hn
  rcases h with ⟨c, e, y, hy, rfl, h⟩ | h <;> rcases h' with ⟨c', e', y', hy', h3, h'⟩ | h'
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 hy'
    have := List.nodup_iff_injective_getElem.1 (not_not.1 h1) (a₁ := ⟨c, by simpa using l⟩) (a₂ := ⟨c', by simpa using l'⟩)
      (by simp only [List.getElem_map, h3, h, h'])
    rw [e, e', Fin.mk.inj this]
  · exact (h2 ⟨y, List.mem_of_getElem? hy, h ▸ h'.2⟩).elim
  · exact (h2 ⟨y', List.mem_of_getElem? hy', h3 ▸ h' ▸ h.2⟩).elim
  · rw [h.1, h'.1]
variable (A) in
def Book.Right (b : Book G It) (t : Moulin.Engine.Task G) (ρ : Sid) (old : Bool) : List (Common G) → Prop
  | [] => True
  | r :: l => (if l = [] then r.body.vals = digits (A.of (A.sid ρ)) ∧ b.Wrote t ρ r.nonces else r.nonces = fun _ => .inr 0) ∧
    (¬ Reshares t → r.handle = 0) ∧ (Reshares t → old → r.handle = A.of (.rest (A.rest ρ.1 l.length (valued t ρ (l = []) r)))) ∧ Right b t ρ old l
theorem Book.Right.mono (le : b.Le b') {old old' : Bool} (ho : old' → old) {m} (h : b.Right A t ρ old m) : b'.Right A t ρ old' m := by
  induction m with
  | nil => trivial
  | cons r l ih =>
    refine ⟨?_, h.2.1, fun a a' => h.2.2.1 a (ho a'), ih h.2.2.2⟩
    have := h.1
    split_ifs at this ⊢
    exacts [⟨this.1, this.2.mono le⟩, this]
theorem unvalue {f : Prop} {r r' : Common G} (h : (valued t ρ f r : Part G It) = valued t ρ f r') (h1 : r.handle = r'.handle)
    (h2 : r.nonces = r'.nonces) (h3 : f → r.body.vals = r'.body.vals) : r = r' := by
  obtain ⟨⟨_, _, _, v, _⟩, _, _, _⟩ := r
  obtain ⟨⟨_, _, _, v', _⟩, _, _, _⟩ := r'
  simp only [valued, Sum.inl.injEq, Common.mk.injEq, Body.mk.injEq] at h h1 h2 h3 ⊢
  by_cases hf : f <;> simp_all
theorem near_unvalue {n : ℕ} {r r' : Common G} (h : near B t n (valued t ρ (n = 0) r) = near B t n (valued t ρ (n = 0) r'))
    (h1 : r.handle = r'.handle) (h2 : r.nonces = r'.nonces) (h3 : n = 0 → r.body.vals = r'.body.vals) : r.near t n = r'.near t n := by
  simp only [near, valued, Sum.inl.injEq] at h
  match n with
  | 0 | 1 | 2 | 3 | n + 4 => simp_all [Common.near]
theorem link_valued (n f r o) : link A B ρ.1 t n (valued t ρ f r, o) = if Reshares t then
    .split (near B t n (valued t ρ f r)) (o.getD (A.of (.rest (A.rest ρ.1 n (valued t ρ f r))))) else .view (valued t ρ f r) := rfl
theorem length_before (old m) : (before (It := It) t ρ old m).length = m.length := by induction m <;> simp [before, *]
theorem length_links (s l) : (links A B s t l).length = l.length := by induction l <;> simp [links, *]
theorem rests_append (s l m) : rests A s m ⊆ rests A s (l ++ m) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => exact List.subset_cons_of_subset _ ih
variable (hS : Splits A B) (hs : A.Apart s) (hn : ¬ b.Nonced) (hρ : ∃ name, ρ.1 = named B t name)
include hS hs hρ
theorem part_eq {n x x'} (ht : Reshares t) (hx : .rest (A.rest ρ.1 n x) ∈ s) (hx' : .rest (A.rest ρ.1 n x') ∈ s)
    (h : near B t n x = near B t n x') (h' : A.of (.rest (A.rest ρ.1 n x)) = A.of (.rest (A.rest ρ.1 n x'))) : x = x' :=
  let ⟨name, e⟩ := hρ; hS.1 t name n x x' ht h (e ▸ Hashed.rest.inj (hs _ hx _ hx' h'))
include hn in
theorem before_eq {old old' : Bool} {m m'} (h : b.Right A t ρ old m) (h' : b.Right A t ρ old' m') (hm : rests A ρ.1 (before t ρ old m) ⊆ s)
    (hm' : rests A ρ.1 (before t ρ old' m') ⊆ s) (e : links A B ρ.1 t (before t ρ old m) = links A B ρ.1 t (before t ρ old' m')) :
    (¬ Reshares t ∨ old ∧ old' → m = m') ∧ nearAll t m = nearAll t m' := by
  have hl : m.length = m'.length := by simpa [length_links, length_before] using congrArg List.length e
  induction m generalizing m' with
  | nil => cases List.length_eq_zero_iff.1 hl.symm; exact ⟨fun _ => rfl, rfl⟩
  | cons r l ih =>
    obtain _ | ⟨r', l'⟩ := m'; · cases hl
    replace hl := Nat.succ.inj hl
    obtain ⟨e1, e2⟩ := List.cons.inj e
    obtain ⟨i1, i2⟩ := ih h.2.2.2 h'.2.2.2 (List.subset_of_cons_subset hm) (List.subset_of_cons_subset hm') e2 hl
    have f : (l' = []) = (l = []) := by rw [← List.length_eq_zero_iff, ← hl, List.length_eq_zero_iff]
    obtain ⟨a1, a2, a3, -⟩ := h
    obtain ⟨a1', a2', a3', -⟩ := h'
    have hx := hm List.mem_cons_self
    have hx' := hm' List.mem_cons_self
    simp only [link_valued, length_before, ← hl] at e1 hx hx'
    simp only [f, ← hl] at e1 a1' a3' hx'
    have c1 : r.nonces = r'.nonces := by split_ifs at a1 a1'; exacts [a1.2.eq hn a1'.2, a1.trans a1'.symm]
    have c2 (h0 : l = []) : r.body.vals = r'.body.vals := by rw [if_pos h0] at a1 a1'; exact a1.1.trans a1'.1.symm
    by_cases ht : Reshares t
    · rw [if_pos ht, if_pos ht] at e1
      obtain ⟨e3, e4⟩ := Link.split.inj e1
      have c3 : r.handle = r'.handle := by
        cases old <;> cases old' <;> simp only [Bool.false_eq_true, if_false, if_true, Option.getD_some, Option.getD_none] at e4
        exacts [e4, e4.trans (a3' ht rfl).symm, (a3 ht rfl).trans e4, (a3 ht rfl).trans (e4.trans (a3' ht rfl).symm)]
      refine ⟨fun ho => ?_, ?_⟩
      · obtain ⟨rfl, rfl⟩ := ho.resolve_left (not_not.2 ht)
        rw [i1 (.inr ⟨rfl, rfl⟩), unvalue (part_eq hS hs hρ ht hx hx' e3 e4) c3 c1 c2]
      · rw [nearAll, nearAll, i2, ← hl, near_unvalue (B := B) (ρ := ρ) (by simpa only [List.length_eq_zero_iff] using e3) c3 c1
          fun h0 => c2 (List.length_eq_zero_iff.1 h0)]
    · rw [if_neg ht, if_neg ht] at e1
      cases i1 (.inl ht)
      cases unvalue (It := It) (Link.view.inj e1) ((a2 ht).trans (a2' ht).symm) c1 c2
      exact ⟨fun _ => rfl, rfl⟩
theorem after_eq {l l' : List (Option It × Option Piece)} {old old' m m'} (h : ∀ x ∈ l, x.1.isSome → x.2 = none)
    (h' : ∀ x ∈ l', x.1.isSome → x.2 = none) (hm : rests A ρ.1 (l.map (Prod.map .inr id) ++ before t ρ old m) ⊆ s)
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
        · cases a rfl; cases a' rfl; exact Sum.inr.inj (part_eq hS hs hρ ht hx hx' e3 e4)
      · exact Sum.inr.inj (Link.view.inj e1)
    · split_ifs at e1
    · split_ifs at e1
    · obtain ⟨y, rfl, h3⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨y', rfl, h4⟩ := Option.bind_eq_some_iff.1 h2
      exact congrArg some (hS.2 y y' (by simp [h3]) (by rw [h3, h4, Prod.ext (Link.wave.inj e1).1 (Link.wave.inj e1).2]))
variable (A b) in
omit hS hs hρ in
structure Book.Holds (a : Hold G It) : Prop where
  run : ∃ c, b.rid c = some a.rid ∧ ∃ y ∈ b.runs[c]?, a.d.1 = y.task
  some : a.d.2 ≠ []
  right : b.Right A a.d.1 a.rid a.old a.d.2
  named : ∀ x ∈ a.after, x.1.isSome → x.2 = none
include hn in
omit hρ in
theorem same_of_chain {a a' : Hold G It} (h : b.Holds A a) (h' : b.Holds A a') (ht : a.d.1 = a'.d.1)
    (hρ : ∃ name, a.rid.1 = named B a.d.1 name) (hm : rests A a.rid.1 a.parts ⊆ s) (hm' : rests A a'.rid.1 a'.parts ⊆ s)
    (e : a.chain A B = a'.chain A B) : a.Same a' := by
  obtain ⟨old, ⟨t, m⟩, ρ, l⟩ := a
  obtain ⟨old', ⟨t', m'⟩, ρ', l'⟩ := a'
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  cases ht
  obtain ⟨e1, e2⟩ := after_eq hS hs hρ h.named h'.named hm hm' h.some h'.some e
  obtain ⟨e3, e4⟩ := before_eq hS hs hn hρ h.right h'.right (List.Subset.trans (rests_append ..) hm)
    (List.Subset.trans (rests_append ..) hm') e2
  refine ⟨?_, e1⟩
  dsimp only at e3 e4 ⊢
  split_ifs with ho
  · rw [e3 (.inr ho)]
  · by_cases hh : Reshares t
    · obtain ⟨_ | _ | _⟩ := t <;> first | exact congrArg (Prod.mk _) e4 | cases hh
    · rw [e3 (.inl hh)]
end MoulinUnaided.Whole.DigestLayer
