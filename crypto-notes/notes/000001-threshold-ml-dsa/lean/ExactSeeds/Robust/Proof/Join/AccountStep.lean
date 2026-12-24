import ExactSeeds.Robust.Proof.Join.BatchMove
/-! # Programs on the oracle of accounts, in both games -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)
open RobustTools (Checks Accounting veil)
open Batching

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
variable (J) in
/-- Programs that call the oracle of accounts only. -/
abbrev Mine := Prog (Empty ⊕ J.Hash) (Two (fun _ => Unit) Setup.Hash.Ans)
/-- A call of the oracle of accounts. -/
abbrev mine (z : J.Hash) : Mine J z.Ans := call (R := Two (fun _ : Empty => Unit) Setup.Hash.Ans) (.inr z)
/-- Such a call as a call of honest code. -/
def lift : (x : Empty ⊕ J.Hash) → J.Code (Two (fun _ => Unit) Setup.Hash.Ans x)
  | .inl e => e.elim
  | .inr z => oracle' z
theorem mine_lift (z : J.Hash) : (mine z).via lift = oracle' z := via_call _ _

theorem law_keeps {Q σ Z : Type} {R : Q → Type} {V : Z → Type} (g : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (y : Z) (t)
    (z : σ) : lawWith g ((keeps (Z := Empty) (V := fun _ => Unit) ν (.inr y) t).via (·.elim)) z = (kept' ν y t).map (·, z) := by
  unfold keeps kept'
  cases e : t y with
  | some v => simp only [e, via_pure, lawWith_pure, PMF.pure_map]
  | none => simp only [e, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

/-- A program on the oracle of accounts, run by honest code and run on a table of its own. -/
theorem mine_both {Q σ α : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ)) (z : σ) (w : J.Inner' h × Flags J) (p : Mine J α)
    (T : Tapes J) : Coupled (fun r r' => r'.1.1 = r.1 ∧ (r'.1.2 = fun y => r.2.1 (.inr y)) ∧
      ((fun y => r.2.1 (.inl y)) = fun y => T (.inl y)) ∧ r.2.2 = w ∧ r'.2 = z) 1 0 (lawWith (lowest J h) (p.via lift) (T, w))
      (lawWith g ((p.serve (keeps J.uniform) fun y => T (.inr y)).via (·.elim)) z) := by
  induction p using Prog.induction_do generalizing T with
  | hp a => exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | hs _ l k ih => exact coupled_then (Coupled.refl l) fun b b' e => by subst e; exact ih b T
  | hc x k ih =>
    rcases x with x | y
    · exact x.elim
    rw [via_bind, via_call, serve_seq, serve_call, via_bind, lawWith_seq, lawWith_seq, law_keeps, lift, oracle', lawWith_call, lowest_hash,
      PMF.bind_map, PMF.bind_map]
    refine coupled_then (kept_accounts y T) ?_
    rintro ⟨v, T₁⟩ ⟨v', t⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    subst e1 e2
    exact (ih _ T₁).mono (fun r r' ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3.trans e3, a4⟩) le_rfl le_rfl

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x))
theorem talk_via {C : Checks} {Dg : Type} (S : C.Statement) (o : ℕ → Dg → C.Part → Prog Q R (Dg × C.Coins))
    (next : C.Talk → Prog Q R C.Part) (n d t) : (Checks.talk S o next n d t).via f =
      Checks.talk S (fun r d e => (o r d e).via f) (fun t => (next t).via f) n d t := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih => simp only [Checks.talk, via_bind, via_ite, via_pure, ih]
theorem account_via (o : (z : J.Hash) → Prog Q R z.Ans) (pk books n j l prove) : (account o pk books n j l prove).via f =
    account (fun z => (o z).via f) pk books n j l fun g S => (prove g S).via f := by
  unfold account
  simp only [via_ite, via_bind, via_pure]
  congr 1
  refine congrArg _ (funext fun st => ?_)
  split
  · rfl
  · rw [via_bind]
    refine congrArg _ (funext fun t => ?_)
    split
    · rw [via_bind]; rfl
    · rfl
end Via

/-- An account changes the messages kept and the digests signed, and no other note. -/
theorem account_notes {Q : Type} {R : Q → Type} (o : (z : J.Hash) → Prog Q R z.Ans) (pk books n j l prove) :
    Leaves (fun y => ∃ p g, y.2 = { n with proved := p, signed := g }) (account o pk books n j l prove) := by
  unfold account
  dsimp only
  split_ifs
  · refine leaves_seq (leaves_all (P := fun _ => True) _ fun _ => trivial) fun st _ => ?_
    split
    · exact ⟨_, _, rfl⟩
    · refine leaves_seq (leaves_all (P := fun _ => True) _ fun _ => trivial) fun t _ => ?_
      split
      · exact leaves_seq (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-! ## Books that agree up to points -/

/-- Two lists of books agree up to the points in results. -/
abbrev Twins : List J.Book → List J.Book → Prop := List.Forall₂ fun B B' => B'.x = B.x ∧ B'.run = B.run ∧ B'.rid = B.rid ∧ B'.said = B.said ∧
  B'.out.map hollowOut = B.out.map hollowOut ∧ B'.req = B.req
variable {books books' : List J.Book}
/-- What reads no point reads the same in both lists. -/
theorem twins_get (t : Twins books books') {β : Type} (f : J.Book → β) (hf : ∀ B B' : J.Book, B'.x = B.x → B'.rid = B.rid → B'.said = B.said →
    B'.out.map hollowOut = B.out.map hollowOut → B'.req = B.req → f B' = f B) : books'.map f = books.map f := by
  induction t with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, hf _ _ r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2]
theorem twins_at (t : Twins books books') {β : Type} (f : J.Book → β) (hf : ∀ B B' : J.Book, B'.x = B.x → B'.rid = B.rid → B'.said = B.said →
    B'.out.map hollowOut = B.out.map hollowOut → B'.req = B.req → f B' = f B) (b : ℕ) : books'[b]?.map f = books[b]?.map f := by
  rw [← List.getElem?_map, ← List.getElem?_map, twins_get t f hf]
theorem hollow_digest {o o' : Option J.E.Result} (e : o'.map hollowOut = o.map hollowOut) :
    o'.map (J.digest ·.digest) = o.map (J.digest ·.digest) := by
  simpa [Option.map_map, Function.comp_def, hollowOut] using congrArg (Option.map fun o => J.digest o.digest) e
theorem twins_mem (t : Twins books books') (n : Notes (G := G)) : (mem books' n : G.Mem noRule) = mem books n := by
  have e (b : ℕ) : books'[b]?.bind (·.out.map (J.digest ·.digest)) = books[b]?.bind (·.out.map (J.digest ·.digest)) := by
    have := twins_at t (·.out.map (J.digest ·.digest)) (fun _ _ _ _ _ q _ => hollow_digest q) b
    revert this
    cases books'[b]? <;> cases books[b]? <;> simp
  simp only [mem, e, twins_get t (·.req) fun _ _ _ _ _ _ q => q]
theorem twins_label (t : Twins books books') : label books' = label books := by
  funext g
  have e : byDigest books' g = byDigest books g := by
    unfold byDigest
    induction t with
    | nil => rfl
    | cons r _ ih => rw [List.findIdx?_cons, List.findIdx?_cons, ih, hollow_digest r.2.2.2.2.1]
  simp only [label, e]
  cases byDigest books g with
  | none => rfl
  | some b =>
    have := twins_at t (·.rid) (fun _ _ _ q _ _ _ => q) b
    revert this
    simp only [Option.bind_some]
    cases books'[b]? <;> cases books[b]? <;> simp +contextual
theorem twins_unfold (t : Twins books books') : unfold books' = unfold books := by
  funext hd
  have e (c w n) (b : ℕ) : books'[b]?.elim 0 (·.described hd c w n) = books[b]?.elim 0 (·.described hd c w n) := by
    have := twins_at t (·.described hd c w n) (fun B B' q1 q2 q3 q4 _ => ?_) b
    · revert this
      cases books'[b]? <;> cases books[b]? <;> simp
    · simp only [Book.described, q1, q2, q3]
      revert q4
      cases B'.out <;> cases B.out <;> simp
  simp only [unfold, twins_label t, e]
theorem twins_account (t : Twins books books') {Q : Type} {R : Q → Type} (o : (z : J.Hash) → Prog Q R z.Ans) (pk n j l prove) :
    account o pk books' n j l prove = account o pk books n j l prove := by
  unfold account
  rw [twins_mem t, twins_unfold t]
end One
end ExactSeeds.Robust.Join.Proof.Counting
