import RobustTables.Proof.Luck.FramesRun

/-! # What a move calls, and what it leaves of the record of batches -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Frame
section General
variable {Q α β : Type} {R : Q → Type}
/-- On each path all calls meet `ok`, and the result meets `post`. -/
def Walks (ok : Q → Prop) (post : α → Prop) : Prog Q R α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Walks ok post (k b)
  | .ask x k => ok x ∧ ∀ r, Walks ok post (k r)
variable {ok : Q → Prop} {post : α → Prop} {post' : β → Prop}
namespace Walks
theorem pure {a : α} (h : post a) : Walks ok post (Pure.pure a : Prog Q R α) := h
theorem mono {ok' : Q → Prop} {post₁ : α → Prop} {c : Prog Q R α} (h : Walks ok post c) (i : ∀ x, ok x → ok' x) (j : ∀ a, post a → post₁ a) :
    Walks ok' post₁ c := by
  induction c with
  | ret a => exact j a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Walks ok post c) (hf : ∀ a, post a → Walks ok post' (f a)) : Walks ok post' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {c : Prog Q R α} {f : α → Prog Q R β} (h : Walks ok (fun _ => True) c) (hf : ∀ a, Walks ok post' (f a)) : Walks ok post' (c >>= f) :=
  h.bind fun a _ => hf a
theorem map {c : Prog Q R α} {f : α → β} (h : Walks ok (fun _ => True) c) (hf : ∀ a, post' (f a)) : Walks ok post' (f <$> c) :=
  h.seq (f := fun a => Pure.pure (f a)) hf
theorem call {x : Q} (h : ok x) : Walks ok (fun _ => True) (Common.call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) : Walks ok (fun _ => True) (Common.sample l : Prog Q R α) := fun _ => trivial
theorem ite {c : Prop} {_ : Decidable c} {x y : Prog Q R α} (h : c → Walks ok post x) (h' : ¬ c → Walks ok post y) : Walks ok post (if c then x else y) := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Walks ok (fun _ => True) (f i)) : Walks ok (fun _ => True) (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => trivial
theorem mapM {l : List β} {f : β → Prog Q R α} (h : ∀ b ∈ l, Walks ok (fun _ => True) (f b)) : Walks ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).seq fun _ => (ih fun b hb => h b (by simp [hb])).seq fun _ => trivial
theorem forM {l : List β} {f : β → Prog Q R Unit} (h : ∀ b ∈ l, Walks ok (fun _ => True) (f b)) : Walks ok (fun _ => True) (l.forM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact (h b (by simp)).seq fun _ => ih fun b hb => h b (by simp [hb])
theorem any (c : Prog Q R α) : Walks (fun _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
/-- Code for the first family of calls makes no call of the second. -/
theorem lift {Z : Type} {V : Z → Type} {ok : Q ⊕ Z → Prop} (h : ∀ x, ok (.inl x)) (c : Prog Q R α) :
    Walks ok (fun _ => True) (RobustTables.lift (V := V) c) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
theorem calls {K : Q → Prop} {c : Prog Q R α} (h : Walks (fun x => ¬ K x) post c) : Law.Calls (fun x => decide (K x)) c 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r)⟩
theorem ends {σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {c : Prog Q R α} (w : Walks ok post c) (s : σ) : ∀ r ∈ (lawWith h c s).support, post r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (w b) s r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (w.2 _) _ r hb
end Walks
end General

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- The move names the points in `n`, chooses sets in `c`, and calls leaves and roots of cheaters in `e` alone. -/
def Allowed (n : Option Item → Prop) (c : Name → Finset Name → Prop) (e : X.Early → Prop) : Bytes ⊕ X.Move → Prop
  | .inr (.name y ..) => n y | .inr (.pass _ b K) => c b K | .inr (.ask z) => Mine C z → e z | _ => True
/-- What such moves leave of the record of batches. -/
def Leaves' (n : Option Item → Prop) (c : Name → Finset Name → Prop) (F F' : X.Front) : Prop :=
  (∀ y, ¬ n y → F'.names y = F.names y) ∧ ∀ b, F'.chosen b = F.chosen b ∨ ∃ K, c b K ∧ F'.chosen b = some K
/-- The cells that such moves do not call. -/
def Shut (e : X.Early → Prop) (z : Cell X) : Prop := ∃ y, z = fore y ∧ Mine C y ∧ ¬ e y
variable {C} {n : Option Item → Prop} {c : Name → Finset Name → Prop} {e : X.Early → Prop}
theorem same {F F' : X.Front} (a : F'.names = F.names) (b : F'.chosen = F.chosen) : Leaves' n c F F' := ⟨fun _ _ => by rw [a], fun _ => .inl (by rw [b])⟩
theorem open_inl (x) : ¬ Shut C e (.inl x : Cell X) := by rintro ⟨y, h, -⟩; cases h
theorem walks_early {z : X.Early} (h : Mine C z → e z) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (early z) :=
  .call (R := Cell.Val) (x := fore z) (by rintro ⟨y, a, m, b⟩; cases a; exact b (h m))
theorem walks_keys (a : Name) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (keysOf (X := X) a) :=
  .call (R := Cell.Val) (x := .inr (.inr a)) (by rintro ⟨y, a, -⟩; cases a)
theorem walks_truth (F V a j) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (truth (X := X) C' F V a j) := (walks_keys a).map fun _ => trivial
theorem walks_sums (F V a K s j) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (trueSums (X := X) C' F V a K s j) :=
  (walks_keys a).seq fun _ => (walks_early (z := .blend a K s) False.elim).seq fun _ => trivial
theorem walks_remake (A a j y) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (remake (X := X) early A a j y) := by
  unfold remake
  refine (walks_early (z := .noise ..) False.elim).seq fun _ => Walks.seq (Walks.each fun _ => ?_) fun _ => .pure trivial
  exact .ite (fun _ => walks_early (z := .pad ..) False.elim) fun _ => .pure trivial
theorem walks_move (x : Bytes ⊕ X.Move) (s : X.State) (h : Allowed C n c e x) :
    Walks (fun z => ¬ Shut C e z) (fun r => Leaves' n c s.1 r.2.1) (host C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have lifted {α : Type} (y : X.Rear α) : Walks (fun z => ¬ Shut C e z) (fun _ => True) (lift (V := Ahead.Val) y) := .lift open_inl y
  rcases x with z | x
  · exact (lifted _).map fun _ => same rfl rfl
  cases x with
  | ask z => exact (walks_early h).map fun _ => same rfl rfl
  | keys a => exact (walks_keys a).map fun _ => same rfl rfl
  | shown y => exact same rfl rfl
  | name y m k =>
    refine .pure ?_
    simp only [Front.note]; split
    · exact ⟨fun y' ny => update_of_ne (by rintro rfl; exact ny h) _ _, fun _ => .inl rfl⟩
    · exact same rfl rfl
  | spoil b => refine .pure ?_; simp only [Front.note]; split <;> exact same rfl rfl
  | ready j b => refine .pure ?_; simp only [Front.note]; split <;> exact same rfl rfl
  | dismiss j b => exact same rfl rfl
  | pass j b K =>
    refine .pure ?_
    simp only [Front.note]; split
    · refine ⟨fun _ _ => rfl, fun b' => ?_⟩
      by_cases e : b' = b
      · subst e; exact .inr ⟨K, h, update_self ..⟩
      · exact .inl (update_of_ne e _ _)
    · exact same rfl rfl
  | lock j b =>
    refine .ite (fun m => ?_) fun _ => same rfl rfl
    have hj : j ∉ C := (mem_sdiff.1 m.1).2
    refine Walks.seq (Walks.mapM fun a _ => ?_) fun _ => Walks.seq (walks_early (z := .root ..) fun m => (hj m).elim) fun _ => .pure (same rfl rfl)
    refine (walks_truth C' F V a j).seq fun _ => (walks_remake _ _ _ _).seq fun _ => (Walks.sample _).seq fun _ => ?_
    exact Walks.seq (walks_early (z := .leaf ..) fun m => (hj m).elim) fun _ => .pure trivial
  | hold j y => exact .ite (fun _ => (lifted _).map fun _ => same rfl rfl) fun _ => same rfl rfl
  | commit j a =>
    refine .ite (fun _ => (lifted _).seq fun y => .pure ?_) fun _ => same rfl rfl
    split <;> exact same rfl rfl
  | audit j a => exact .ite (fun _ => (walks_truth C' F V a j).map fun _ => same rfl rfl) fun _ => same rfl rfl
  | sums j a s => exact .ite (fun _ => (walks_sums C' F V a _ s j).map fun _ => same rfl rfl) fun _ => same rfl rfl
  | single j a => exact .ite (fun _ => (walks_keys a).map fun _ => same rfl rfl) fun _ => same rfl rfl
  | judge j y =>
    cases y with
    | sums a K s y => exact ((walks_sums C' F V a K s j).map fun _ => trivial).map fun _ => same rfl rfl
    | keys a y => exact ((walks_keys a).map fun _ => trivial).map fun _ => same rfl rfl
  | late x =>
    cases x with
    | call y named => cases y <;> first | exact (lifted _).map fun _ => same rfl rfl | exact same rfl rfl
    | _ => exact (lifted _).map fun _ => same rfl rfl
end Frame

end RobustTables.Luck
