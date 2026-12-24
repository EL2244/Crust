import LargeFew.Proof.Wire.Ends.Lift
import LargeFew.Proof.Use.Back

/-! # Steps of the book under the true answers and under a given seed -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
variable {p : Profile} {α β : Type} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p}

variable (Cs) in
/-- What holds under all gates. -/
def Good (B : Book p) : Prop := B.Local Cs ∧ (B.key = none → ∀ j, B.newest j = none ∧ B.coins j = ∅ ∧ ∀ n, B.lists j n = none)
theorem Good.first : Good Cs ({} : Book p) := ⟨.first, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
theorem Good.keyed (h : Good Cs B) {j n v} (e : B.lists j n = some v) : ∃ k, B.key = some k :=
  Option.ne_none_iff_exists'.1 fun z => by simp [(h.2 z j).2.2 n] at e
theorem next_key {G B'} (q : Book.Next C Cs Q G B B') (e : B.key ≠ none) : B'.key = B.key := by
  cases q with
  | quiet q => exact q.rest.2.2.2.1
  | key z => exact (e z).elim
  | _ => dsimp only [Book.marked, Book.listed, Book.completed, Book.voided, Book.stepped, Book.numbered, Book.asked, Book.put, Book.send, Book.note, Book.setMarks]
theorem leaves_and {Z : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_mono {Z : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem Good.step (h : Good Cs B) (gate : Prop) (x : Call p) : Leaves (fun r => Good Cs r.2) (B.step C Cs Q gate x) := by
  by_cases e : B.key = none
  · refine leaves_mono (leaves_and (Book.step_next gate x B) (P' := fun r => ∀ j, r.2.newest j = none ∧ r.2.coins j = ∅ ∧ ∀ n, r.2.lists j n = none) ?_)
      fun r z => ⟨h.1.next z.1, fun _ => z.2⟩
    unfold Book.step; rw [e]; dsimp only; split
    · split_ifs; exacts [h.2 e, fun _ => h.2 e]
    · exact h.2 e
  · exact leaves_mono (Book.step_next gate x B) fun r z => ⟨h.1.next z, fun u => (e ((next_key z e).symm.trans u)).elim⟩

def Seeding : Bytes ⊕ Ask p → Prop | .inr .seed | .inr (.complete ..) => True | _ => False
/-- The code asks for no seed. -/
def Unseeded : Code p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Unseeded (k b)
  | .ask x k => ¬ Seeding x ∧ ∀ r, Unseeded (k r)
theorem Unseeded.bind {c : Code p α} {f : α → Code p β} (h : Unseeded c) (hf : ∀ a, Unseeded (f a)) : Unseeded (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem unseeded_pure (a : α) : Unseeded (pure a : Code p α) := trivial
theorem unseeded_each {n : ℕ} {f : Fin n → Code p α} (h : ∀ i, Unseeded (f i)) : Unseeded (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem unseeded_mapM {γ : Type} {f : γ → Code p α} (h : ∀ i, Unseeded (f i)) (l : List γ) : Unseeded (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
attribute [local irreducible] each Unseeded in
theorem unseeded_pick (k l e i) : Unseeded (pick (p := p) k l e i) := by
  have hh (x) : Unseeded (hash (p := p) x) := by unfold hash call Unseeded; exact ⟨id, fun _ => unseeded_pure _⟩
  have pl : Unseeded (vault (p := p) (.plus e l i)) := by unfold vault call Unseeded; exact ⟨id, fun _ => unseeded_pure _⟩
  unfold pick
  refine pl.bind fun y => Unseeded.bind ((hh _).bind fun _ => (hh _).bind fun _ => unseeded_pure _) fun mu => ?_
  exact (unseeded_each fun _ => (hh _).bind fun _ => (hh _).bind fun _ => unseeded_pure _).bind fun _ => unseeded_pure _
def IsList : Call p → Prop | .list .. => True | _ => False
theorem unseeded_step (gate : Prop) {x : Call p} (hx : ¬ IsList x) : Unseeded (B.step C Cs Q gate x) := by
  unfold Book.step
  split
  case h_2 => split; · split_ifs; exacts [trivial, ⟨id, fun _ => trivial⟩]
              · trivial
  case h_1 k e =>
  by_cases s : Book.Still x
  · obtain ⟨o, a, -⟩ := Book.act_quiet C Cs Q (B := B) gate k s
    rw [a]; trivial
  cases x with
  | nonce | kit | commit => simp only [Book.act]; split_ifs <;> first | trivial | exact ⟨id, fun _ => trivial⟩
  | plus => exact ⟨id, fun _ => trivial⟩
  | list => exact (hx trivial).elim
  | step j n numbers count said =>
    simp only [Book.act]
    rcases B.lists j n with _ | o
    · trivial
    simp only [Option.elim]
    split
    · split_ifs
      · exact (unseeded_mapM (unseeded_pick _ _ _) _).bind fun _ => by split_ifs <;> trivial
      · trivial
    · trivial
  | number n i π =>
    simp only [Book.act]
    rcases B.records n with _ | r
    · trivial
    simp only [Option.elim]; split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  | ask v =>
    simp only [Book.act]
    rcases B.records v.list.coin with _ | r
    · trivial
    simp only [Option.elim]
    rcases r.numbers r.asked with _ | y
    · trivial
    dsimp only; split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  | _ => exact (s trivial).elim
theorem Unseeded.law {c : Code p α} (h : Unseeded c) (e : Word) (V : Vault p) : lawWith (whole g key e) c V = lawWith (truly g key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw q k ih => simp only [lawWith, fun b => ih b (h b)]
  | ask x k ih =>
    simp only [lawWith, fun b => ih b (h.2 b)]
    congr 1
    rcases x with x | x
    · rfl
    · cases x <;> first | rfl | exact (h.1 trivial).elim
variable (C Cs) in
/-- Reply and book after a List that is allowed. -/
def afterList (B : Book p) (j : p.Signer) (l : Listing p) (named : Seeds p) (e : Word) : Book p :=
  if (B.marked j l).Agreed Cs (base l) then (if B.barred l = none then B.completed Cs j l e named else B.voided j l e) else B.listed j l e
theorem list_whole {j n msg root pairs named k} (hk : B.key = some k) (t : B.Lists j (B.listing j n msg root pairs)) (gate e V) :
    lawWith (whole g key e) (B.step C Cs Q gate (.list j n msg root pairs named)) V =
      .pure ((some e, afterList Cs B j (B.listing j n msg root pairs) named e), V) := by
  simp only [Book.step, hk, Book.act_list, if_pos t, afterList]
  split_ifs <;> simp only [lawWith_map, vault, lawWith_call, whole, PMF.pure_map]
theorem list_truly {j n msg root pairs named k} (hk : B.key = some k) (t : B.Lists j (B.listing j n msg root pairs)) (gate V) :
    lawWith (truly g key) (B.step C Cs Q gate (.list j n msg root pairs named)) V =
      (unif Word).map fun e => ((some e, afterList Cs B j (B.listing j n msg root pairs) named e), V) := by
  simp only [Book.step, hk, Book.act_list, if_pos t, afterList]
  split_ifs <;> simp only [lawWith_map, vault, lawWith_call, truly, Vault.answer, PMF.monad_map_eq_map, PMF.map_comp] <;> rfl
theorem list_refused {j n msg root pairs named} (t : ¬ (B.key ≠ none ∧ B.Lists j (B.listing j n msg root pairs))) (gate) :
    B.step C Cs Q gate (.list j n msg root pairs named) = pure (none, B) := by
  rcases hk : B.key with _ | k
  · simp only [Book.step, hk]; rfl
  · simp only [Book.step, hk, Book.act_list, if_neg fun z => t ⟨by simp [hk], z⟩]

end LargeFew.Wire.Ends
