import LargeTables.Proof.Wire.Ends.Outcomes

/-! # The laws of List and step 2 under any answers -/
noncomputable section
namespace LargeTables.Wire.Ends.Laws
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Plus Position lookUp)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed listed)
variable {p : Profile} {g : Bytes → Out} {C : Finset p.Party} {Q : ℕ} {key : Key}

/-- The tests of List. -/
def Listable (B : Book p) (j : p.Party) (l : Listing p) : Prop := #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧
  l.items.Nodup ∧ (∀ y ∈ l.all, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit
variable (C) in
/-- Reply and book after List, where a complete list shows κ. -/
def afterList (B : Book p) (j : p.Party) (l : Listing p) (κ : p.Toss) : Option (Option p.Toss) × Book p :=
  if (listed B j l).Agreed C (baseOf l) then (some (some κ), { (listed B j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed })
  else (some none, listed B j l)
variable (C) in
/-- Reply and book after the picks of step 2, where a complete step shows D. -/
def afterNumber (B : Book p) (j : p.Party) (n : Name) (l : Listing p) (t : p.Toss) (D : Position → Chal → Long) (picks : List (Option Chal)) :
    Option (Open p × Option (List Long)) × Book p :=
  if none ∈ picks then (none, B.leave j n fun _ => False) else
    let o : Open p := ⟨tossed l t, picks.filterMap id⟩; let B' := B.send j n o; let d := (l.positions.zip o.chals).map fun x => D x.1 x.2
    (B'.records n).elim (some (o, none), B') fun r => if B'.Agreed C o.view then
      (some (o, some d), B'.note n { r with numbers := o.chals.zip d, true := t = r.toss }) else (some (o, none), B')
variable {τ : Type} {h : (z : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply z × τ)} {B : Book p}
theorem step_none (hk : B.key = none) {x : Call p} (hx : x ≠ .key) : Book.step C Q x B = pure (x.refuse, B) := by
  cases x <;> first | exact (hx rfl).elim | simp only [Book.step, hk]
theorem law_list {j l κ t} (hk : B.key ≠ none) (hc : h (.inr (.complete l)) t = .pure (κ, t)) :
    lawWith h (Book.step C Q (.list j l) B) t = .pure (if Listable B j l then afterList C B j l κ else (none, B), t) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, hk, act, afterList]
  by_cases u : Listable B j l
  · rw [if_pos u]; erw [if_pos u]
    by_cases w : (listed B j l).Agreed C (baseOf l)
    · rw [if_pos w]; erw [if_pos w]; rw [lawWith_map, law_vault, hc]; exact PMF.pure_map ..
    · rw [if_neg w]; erw [if_neg w]; rfl
  · rw [if_neg u]; erw [if_neg u]; rfl
theorem law_numbers {D : Position → Chal → Long} {t : τ} (hD : ∀ x c, h (.inr (.number x.attempt x.kit c)) t = .pure (D x c, t)) (xs : List (Position × Chal)) :
    lawWith h (xs.mapM (β := Long) fun x => vault (.number x.1.attempt x.1.kit x.2)) t = .pure (xs.map fun x => D x.1 x.2, t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons, lawWith_seq, law_vault, hD, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
/-- Step 2 on an open list that has no coin yet. -/
theorem law_number (hg : ∀ z t, h (.inl z) t = .pure (g z, t)) (get : τ → Shifts p) (put : τ → Shifts p → τ) (h₁ : ∀ t, put t (get t) = t)
    (h₂ : ∀ t T, get (put t T) = T) (h₃ : ∀ t T T', put (put t T) T' = put t T')
    (hp : ∀ κ l i t, h (.inr (.plus κ l i)) t = (lookUp (get t) (κ, l, i)).map fun r => (r.1, put t r.2)) {j n o toss} {t : τ} {D : Position → Chal → Long}
    (hD : ∀ T x c, h (.inr (.number x.attempt x.kit c)) (put t T) = .pure (D x c, put t T)) (hk : B.key = some key.pub) (ho : B.lists j n = some o)
    (ht : o.view.toss = none) : lawWith h (Book.step C Q (.number j n toss) B) t =
      (picking g key o.view.list toss (List.range o.view.list.positions.length) (get t)).map fun r => (afterNumber C B j n o.view.list toss D r.1, put t r.2) := by
  simp only [Book.step, hk, act, ho, Option.elim, if_pos ht]
  rw [lawWith_seq, law_picks hg get put h₁ h₂ h₃ hp, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_apply, afterNumber]
  split_ifs with a b
  · rfl
  · generalize Book.records _ n = ρ
    cases ρ with
    | none => rfl
    | some r' => dsimp only [Option.elim]; rw [lawWith_seq, law_numbers (hD r.2), PMF.pure_bind]; rfl
  · generalize Book.records _ n = ρ
    cases ρ <;> rfl
theorem step_number_refused {j n toss} (e : ∀ o, B.lists j n = some o → o.view.toss ≠ none) : Book.step C Q (.number j n toss) B = pure (none, B) := by
  cases hk : B.key with
  | none => exact step_none hk nofun
  | some k =>
    simp only [Book.step, hk, act]
    cases ho : B.lists j n with
    | none => rfl
    | some o => simp only [Option.elim, if_neg (e o ho)]
variable (C) in
/-- The book after a request of step 3 that is answered. -/
def afterRelease (B : Book p) (j : p.Party) (n : Name) (o : Open p) : Book p :=
  let B := B.send j n o
  let B := (B.records n).elim B fun r => if B.Agreed C o.view ∧ r.true ∧ o.view.numbers = r.numbers.map (·.2) then B.note n { r with ready := o.view.sent } else B
  if p.chain then B else B.leave j n fun _ => False
theorem step_release (hk : B.key ≠ none) {j n numbers count o} (e : B.next j n numbers count = some o) :
    Book.step C Q (.release j n numbers count) B = pure (some o, afterRelease C B j n o) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk; simp only [Book.step, hk, act, e]; rfl

end LargeTables.Wire.Ends.Laws
