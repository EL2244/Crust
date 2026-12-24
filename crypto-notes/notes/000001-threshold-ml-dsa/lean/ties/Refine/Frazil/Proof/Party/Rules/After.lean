import Refine.Frazil.Proof.Party.Rules.Store
/-! # Memory at a later time -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Common (Bytes)

theorem sub_trans {α : Type} {R S T : α → α → Prop} (h : ∀ x y z, R x y → S y z → T x z) {a b c : List α}
    (h1 : List.SublistForall₂ R a b) (h2 : List.SublistForall₂ S b c) : List.SublistForall₂ T a c := by
  induction h2 generalizing a with
  | nil => cases h1; exact .nil
  | cons hs _ ih =>
    cases h1 with
    | nil => exact .nil
    | cons hr h1 => exact .cons (h _ _ _ hr hs) (ih h1)
    | cons_right h1 => exact .cons_right (ih h1)
  | cons_right _ ih => exact .cons_right (ih h1)
theorem sub_mono {α : Type} {R T : α → α → Prop} (h : ∀ x y, R x y → T x y) {a b : List α} (h1 : List.SublistForall₂ R a b) :
    List.SublistForall₂ T a b := by
  induction h1 with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih
  | cons_right _ ih => exact .cons_right ih
theorem sub_of_sublist {α : Type} {R : α → α → Prop} (h : ∀ x, R x x) {a b : List α} (s : a.Sublist b) : List.SublistForall₂ R a b := by
  induction s with
  | slnil => exact .nil
  | cons _ _ ih => exact .cons_right ih
  | cons_cons _ _ ih => exact .cons (h _) ih
theorem sub_length {α : Type} {R : α → α → Prop} {a b : List α} (h1 : List.SublistForall₂ R a b) : a.length ≤ b.length := by
  induction h1 <;> simp <;> omega
theorem sub_mem {α : Type} {R : α → α → Prop} {a b : List α} (h1 : List.SublistForall₂ R a b) : ∀ x ∈ a, ∃ y ∈ b, R x y := by
  induction h1 with
  | nil => simp
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨y, hy, r⟩ := ih x hx; exact ⟨y, .tail _ hy, r⟩
  | cons_right _ ih => intro x hx; obtain ⟨y, hy, r⟩ := ih x hx; exact ⟨y, .tail _ hy, r⟩
theorem sub_map {α β : Type} {R : α → α → Prop} (f : α → β) (h : ∀ x y, R x y → f x = f y) {a b : List α} (h1 : List.SublistForall₂ R a b) :
    (a.map f).Sublist (b.map f) := by
  induction h1 with
  | nil => simp
  | cons hr _ ih => simpa [h _ _ hr] using ih
  | cons_right _ ih => exact ih.cons _

abbrev Rel := Mark → Mark → Prop
/-- Later, with the same numbers of places. -/
def After (A K : Rel) (h' h : Held) : Prop := Later A K h' h ∧ h'.attempts.val.length = h.attempts.val.length ∧
  h'.kits.val.length = h.kits.val.length ∧ h'.coins.val.length = h.coins.val.length
def Fol (A K : Rel) (s s' : Store) : Prop := List.SublistForall₂ (After A K) s' s
/-- A move by R and then one by S is a move by T. -/
def Comp (R S T : Rel) : Prop := ∀ a b c, (b = a ∨ R a b) → (c = b ∨ S b c) → (c = a ∨ T a c)
variable {A K A' K' A'' K'' : Rel}

theorem After.refl (h : Held) : After A K h h :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ a e => ⟨a, e, rfl, .inl rfl⟩, fun _ k e => ⟨k, e, rfl, .inl rfl⟩, fun _ e => e⟩, rfl, rfl, rfl⟩
theorem Later.trans (cA : Comp A A' A'') (cK : Comp K K' K'') {h h' h'' : Held} (x : Later A' K' h'' h') (y : Later A K h' h) :
    Later A'' K'' h'' h := by
  obtain ⟨a1, a2, a3, a4⟩ := x.names
  obtain ⟨b1, b2, b3, b4⟩ := y.names
  refine ⟨⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩, x.signers.trans y.signers, fun i a e => ?_, fun i k e => ?_, fun i e => y.coins i (x.coins i e)⟩
  · obtain ⟨b, e1, e2, e3⟩ := x.attempts i a e
    obtain ⟨c, f1, f2, f3⟩ := y.attempts i b e1
    exact ⟨c, f1, by rw [e2, f2], cA _ _ _ f3 e3⟩
  · obtain ⟨b, e1, e2, e3⟩ := x.kits i k e
    obtain ⟨c, f1, f2, f3⟩ := y.kits i b e1
    exact ⟨c, f1, e2.trans f2, cK _ _ _ f3 e3⟩
theorem Fol.refl (s : Store) : Fol A K s s := sub_of_sublist After.refl (.refl _)
theorem Fol.sublist {s s' : Store} (h : s'.Sublist s) : Fol A K s s' := sub_of_sublist After.refl h
theorem Fol.trans' (cA : Comp A A' A'') (cK : Comp K K' K'') {s s' s'' : Store} (x : Fol A K s s') (y : Fol A' K' s' s'') : Fol A'' K'' s s'' :=
  sub_trans (fun _ _ _ a b => ⟨a.1.trans cA cK b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.trans b.2.2.2⟩) y x
theorem Fol.trans (cA : Comp A A A) (cK : Comp K K K) {s s' s'' : Store} (x : Fol A K s s') (y : Fol A K s' s'') : Fol A K s s'' :=
  x.trans' cA cK y
theorem Later.mono (hA : ∀ a b, A a b → A' a b) (hK : ∀ a b, K a b → K' a b) {h h' : Held} (x : Later A K h' h) : Later A' K' h' h :=
  ⟨x.names, x.signers, fun i a e => (x.attempts i a e).imp fun _ y => ⟨y.1, y.2.1, y.2.2.imp_right (hA _ _)⟩,
    fun i a e => (x.kits i a e).imp fun _ y => ⟨y.1, y.2.1, y.2.2.imp_right (hK _ _)⟩, x.coins⟩
theorem Fol.mono (hA : ∀ a b, A a b → A' a b) (hK : ∀ a b, K a b → K' a b) {s s' : Store} (x : Fol A K s s') : Fol A' K' s s' :=
  sub_mono (fun _ _ h => ⟨h.1.mono hA hK, h.2⟩) x
theorem Fol.follows {m m' : Memory} (x : Fol A K m.store m'.store) : Follows A K m m' := sub_mono (fun _ _ h => h.1) x
theorem Fol.length_le {s s' : Store} (x : Fol A K s s') : s'.length ≤ s.length := sub_length x
theorem Fol.apart {s s' : Store} (x : Fol A K s s') (a : Apart s) : Apart s' :=
  List.Nodup.sublist (sub_map (·.digest) (fun _ _ h => h.1.names.1) x) a
theorem comp_never : Comp (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := fun _ _ _ x y => by
  simp only [or_false] at *; exact y.trans x
theorem comp_move {c : Prop} {a b : Mark} (n : a ≠ b) : Comp (move c a b) (move c a b) (move c a b) := by
  rintro x y z (rfl | ⟨hc, rfl, rfl⟩) (rfl | ⟨hd, e, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨hd, e, rfl⟩
  · exact .inr ⟨hc, rfl, rfl⟩
  · exact absurd e.symm n

theorem Fol.fit {p : Profile} {s s' : Store} (x : Fol A K s s') (hA : ∀ a b, A a b → a ≠ .Sent ∧ b ≠ .Sent) (f : FitStock p s) :
    FitStock p s' := by
  refine ⟨x.length_le.trans f.1, fun h' hh => ?_⟩
  obtain ⟨h, hm, l, e1, e2, e3⟩ := sub_mem x h' hh
  have g := f.2 h hm
  obtain ⟨-, -, n3, n4⟩ := l.names
  refine ⟨n3 ▸ g.turn, ⟨e1 ▸ g.attempts.1, fun a ha => ?_⟩, ⟨e2 ▸ g.kits.1, fun k hk => ?_⟩, e3 ▸ g.coins, n4 ▸ g.steps,
    l.signers ▸ g.signers⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨b, f1, f2, f3⟩ := l.attempts i a hi
    have r := g.attempts.2 b (List.mem_of_getElem? f1)
    have w : a.mark = .Sent ↔ b.mark = .Sent := by
      rcases f3 with e | e
      · rw [e]
      · exact iff_of_false (hA _ _ e).2 (hA _ _ e).1
    refine ⟨by rw [f2]; exact r.data, by rw [f2]; exact r.kit, ?_⟩
    have rw' := r.w
    have : a.w = b.w := by rw [f2]
    rw [this]
    simpa only [w] using rw'
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk
    obtain ⟨b, f1, f2, -⟩ := l.kits i k hi
    exact f2 ▸ g.kits.2 b (List.mem_of_getElem? f1)

theorem fol_modify (s : Store) (b : ℕ) {f : Held → Held} (hf : ∀ h ∈ s[b]?, After A K (f h) h) : Fol A K s (s.modify b f) := by
  induction s generalizing b with
  | nil => simpa using Fol.refl []
  | cons h s ih =>
    cases b with
    | zero => exact .cons (hf h rfl) (Fol.refl s)
    | succ b => exact .cons (After.refl h) (ih b fun x hx => hf x (by simpa using hx))
theorem fol_change (s : Store) (g : Bytes) {f : Held → Held} (hf : ∀ h ∈ s.held g, After A K (f h) h) : Fol A K s (s.change g f) := by
  unfold Store.change
  rcases e : s.batch g with _ | b
  · exact .refl s
  · exact fol_modify s b fun h hh => hf h (by simpa [Store.held, e] using hh)
theorem after_attemptTo (k : Option Mark) (i : ℕ) (h : Held)
    (hk : ∀ a, h.attempts.val[i]? = some (some a) → ∀ c ∈ k, c = a.mark ∨ A a.mark c) : After A K (attemptTo k i h) h := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun j a e => ?_, fun _ k e => ⟨k, e, rfl, .inl rfl⟩, fun _ e => e⟩, by simp [attemptTo], rfl, rfl⟩
  simp only [attemptTo, alter_val, List.getElem?_modify] at e
  by_cases c : i = j
  · subst c
    rcases e' : h.attempts.val[i]? with _ | _ | b <;> rcases k with _ | k <;> simp [e'] at e
    subst e
    exact ⟨b, rfl, rfl, hk b e' k rfl⟩
  · exact ⟨a, by simpa [c] using e, rfl, .inl rfl⟩
theorem after_kitTo (k : Option Mark) (i : ℕ) (h : Held)
    (hk : ∀ a, h.kits.val[i]? = some (some a) → ∀ c ∈ k, c = a.2 ∨ K a.2 c) : After A K (kitTo k i h) h := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ a e => ⟨a, e, rfl, .inl rfl⟩, fun j a e => ?_, fun _ e => e⟩, rfl, by simp [kitTo], rfl⟩
  simp only [kitTo, alter_val, List.getElem?_modify] at e
  by_cases c : i = j
  · subst c
    rcases e' : h.kits.val[i]? with _ | _ | b <;> rcases k with _ | k <;> simp [e'] at e
    subst e
    exact ⟨b, rfl, rfl, hk b e' k rfl⟩
  · exact ⟨a, by simpa [c] using e, rfl, .inl rfl⟩
theorem after_coinSpent (i : ℕ) (h : Held) : After A K (coinSpent i h) h := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ a e => ⟨a, e, rfl, .inl rfl⟩, fun _ a e => ⟨a, e, rfl, .inl rfl⟩, fun j e => ?_⟩, rfl, rfl,
    by simp [coinSpent]⟩
  simp only [coinSpent, alter_val, List.getElem?_modify] at e
  by_cases c : i = j <;> simp [c] at e
  exact e
theorem fol_markAttempt (s : Store) (x : Ident) (k : Option Mark) (hk : ∀ a ∈ s.attemptMark x, ∀ c ∈ k, c = a ∨ A a c) :
    Fol A K s (s.markAttempt x k) :=
  fol_change s _ fun h hh => after_attemptTo k _ h fun a e => hk _ (by
    rw [attemptMark_eq, show s.held x.1 = some h from hh]; simp [e])
theorem fol_markKit (s : Store) (x : Ident) (k : Option Mark) (hk : ∀ a ∈ s.kitMark x, ∀ c ∈ k, c = a ∨ K a c) :
    Fol A K s (s.markKit x k) :=
  fol_change s _ fun h hh => after_kitTo k _ h fun a e => hk _ (by
    rw [kitMark_eq, show s.held x.1 = some h from hh]; simp [e])
theorem fol_coin (s : Store) (g i) : Fol A K s (s.change g (coinSpent i)) := fol_change s _ fun h _ => after_coinSpent i h
theorem fol_sweep (s : Store) : Fol A K s s.sweep := .sublist List.filter_sublist
theorem fol_spend (s : Store) (b kind i : ℕ) : Fol A K s (s.spend b kind i) := by
  unfold Store.spend
  split
  · exact fol_modify s b fun h _ => after_attemptTo none i h (by simp)
  · exact fol_modify s b fun h _ => after_kitTo none i h (by simp)
  · exact fol_modify s b fun h _ => after_coinSpent i h
  · exact .sublist (List.eraseIdx_sublist ..)
theorem fol_fold {α : Type} (cA : Comp A A A) (cK : Comp K K K) (T : Store → α → Store) (I : Store → List α → Prop)
    (hI : ∀ s a L, I s (a :: L) → Fol A K s (T s a) ∧ I (T s a) L) (L : List α) (s : Store) (h : I s L) : Fol A K s (L.foldl T s) := by
  induction L generalizing s with
  | nil => exact .refl s
  | cons a L ih => exact (hI s a L h).1.trans cA cK (ih _ (hI s a L h).2)

end Refine.Frazil.Holder
