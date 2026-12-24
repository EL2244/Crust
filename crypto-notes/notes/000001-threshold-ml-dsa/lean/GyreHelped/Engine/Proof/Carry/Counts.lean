import GyreHelped.Engine.Proof.Steps
import Common.Tools.Calls
/-! # The simulator's counts

The simulator `toBare` asks the bare layer for at most `n` hand-offs, since it counts them and stops at `n`, and for at most
`Q_G` values of `G`, since it passes on only the adversary's own calls of `G`: the game's host inside it makes no call of the
bare layer at all, and an honest signer's call of `G` in a run that is not planted is answered from the simulator's own table. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## Budgets of calls -/

section Budget
variable {Q₀ : Type} {R₀ : Q₀ → Type} {α β σ : Type} {o : Q₀ → Bool}
/-- On every path the program makes at most `m` marked calls, and its result meets `P` with the count that is left. -/
def Budget (o : Q₀ → Bool) : Prog Q₀ R₀ α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, m, P => P a m
  | .draw _ k, m, P => ∀ b, Budget o (k b) m P
  | .ask x k, m, P => (o x).toNat ≤ m ∧ ∀ r, Budget o (k r) (m - (o x).toNat) P
theorem Budget.bind {c : Prog Q₀ R₀ α} {m : ℕ} {P : α → ℕ → Prop} {P' : β → ℕ → Prop} {f : α → Prog Q₀ R₀ β}
    (h : Budget o c m P) (hf : ∀ a n, P a n → Budget o (f a) n P') : Budget o (c >>= f) m P' := by
  induction c generalizing m with
  | ret a => exact hf a m h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Budget.calls {c : Prog Q₀ R₀ α} {m : ℕ} {P : α → ℕ → Prop} (h : Budget o c m P) : c.Calls o m := by
  induction c generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Budget.mono {c : Prog Q₀ R₀ α} {m : ℕ} {P P' : α → ℕ → Prop} (h : Budget o c m P)
    (hP : ∀ a k, P a k → P' a k) : Budget o c m P' := by
  induction c generalizing m with
  | ret a => exact hP a m h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Budget.pure {a : α} {m : ℕ} {P : α → ℕ → Prop} (h : P a m) : Budget o (Pure.pure a : Prog Q₀ R₀ α) m P := h
theorem Budget.map {c : Prog Q₀ R₀ α} {f : α → β} {m : ℕ} {P : β → ℕ → Prop} (h : Budget o c m fun a k => P (f a) k) :
    Budget o (f <$> c) m P := h.bind fun _ _ h => h
/-- One marked call. -/
theorem Budget.call {x : Q₀} {m : ℕ} {P : R₀ x → ℕ → Prop} (hm : (o x).toNat ≤ m) (h : ∀ r, P r (m - (o x).toNat)) :
    Budget o (call x : Prog Q₀ R₀ (R₀ x)) m P := ⟨hm, fun r => h r⟩
/-- A program with no marked call keeps the count, and its results meet `P`. -/
theorem Budget.of_calls {c : Prog Q₀ R₀ α} (hc : c.Calls o 0) {P : α → Prop} (hP : Leaves P c) (m : ℕ) :
    Budget o c m fun a k => P a ∧ k = m := by
  induction c with
  | ret a => exact ⟨hP, rfl⟩
  | draw l k ih => exact fun b => ih b (hc b) (hP b)
  | ask x k ih =>
    have e : (o x).toNat = 0 := Nat.le_zero.1 hc.1
    refine ⟨by omega, fun r => ?_⟩
    rw [e, Nat.sub_zero]
    exact ih r (by simpa [e] using hc.2 r) (hP r)
/-- A host whose answers keep an invariant of the state and of the count that is left. -/
theorem Budget.serve {X : Type} {Y : X → Type} {h : (x : X) → σ → Prog Q₀ R₀ (Y x × σ)} {I : σ → ℕ → Prop}
    (hh : ∀ x s m, I s m → Budget o (h x s) m fun y n => I y.2 n) (c : Prog X Y α) {s : σ} {m : ℕ} (hs : I s m) :
    Budget o (c.serve h s) m fun y n => I y.2 n := by
  induction c generalizing s m with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact (hh x s m hs).bind fun y n hy => ih y.1 hy
end Budget

section Closure
variable {Q₀ : Type} {R₀ : Q₀ → Type} {α β : Type} {o : Q₀ → Bool}
theorem z_pure (a : α) : (pure a : Prog Q₀ R₀ α).Calls o 0 := trivial
theorem z_bind {c : Prog Q₀ R₀ α} {f : α → Prog Q₀ R₀ β} (hc : c.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (c >>= f).Calls o 0 := hc.bind_le hf (by simp)
theorem z_map {c : Prog Q₀ R₀ α} {f : α → β} (hc : c.Calls o 0) : (f <$> c).Calls o 0 := hc.map
theorem z_foldlM {γ : Type} {f : γ → α → Prog Q₀ R₀ γ} (hf : ∀ k a, (f k a).Calls o 0) (l : List α) (k : γ) :
    (l.foldlM f k).Calls o 0 := by
  induction l generalizing k with
  | nil => trivial
  | cons a l ih => exact z_bind (hf k a) fun k' => ih k'
theorem leaves_pure' {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q₀ R₀ α) := h
theorem leaves_bind' {P : β → Prop} (c : Prog Q₀ R₀ α) {f : α → Prog Q₀ R₀ β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem leaves_map' {c : Prog Q₀ R₀ α} {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  leaves_bind' c fun a => leaves_pure' (h a)
end Closure

/-! ## The game's host makes no call of the outer world -/

section NoOuter
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type} {α β : Type}
/-- The host's program makes no call of the outer world. -/
abbrev NoOuter (c : Act p L Q R α) : Prop := c.Calls Sum.isLeft 0
theorem NoOuter.ask' (x : Oracle p L) : NoOuter (ask x : Act p L Q R x.Reply) := Prog.Calls.call_zero rfl 0
theorem NoOuter.sample' (l : PMF α) : NoOuter (sample l : Act p L Q R α) := Prog.Calls.sample l 0
theorem NoOuter.each' {n : ℕ} {f : Fin n → Act p L Q R α} (hf : ∀ i, NoOuter (f i)) : NoOuter (each n f) := by
  simpa using Prog.Calls.each (a := 0) hf
theorem NoOuter.mapM' (l : List α) {f : α → Act p L Q R β} (hf : ∀ a, NoOuter (f a)) : NoOuter (l.mapM f) := by
  induction l with
  | nil => exact z_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact z_bind (hf a) fun _ => z_bind ih fun _ => z_pure _
theorem NoOuter.digest' (H : Bytes → Out) (pk : PK) (m : Bytes) :
    NoOuter (digest (fun x => (pure (H x) : Act p L Q R Out)) pk m) := by
  simpa using Prog.Calls.digest (o := Sum.isLeft) (k := 0) (fun x => z_pure (H x)) pk m
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L)
theorem shareOf_noOuter (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    NoOuter (shareOf (Q := Q) (R := R) a j named) := by
  unfold shareOf
  refine z_bind (NoOuter.each' fun b => ?_) fun _ => z_pure _
  split
  · split
    · exact z_pure _
    · exact NoOuter.ask' _
  · exact z_pure _
/-- The game's host calls its private oracles alone. -/
theorem answerWith_noOuter (ω : Table p L) (mv : Move p L) (s : State p L) :
    NoOuter (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv <;> simp only [answerWith, procStep, stepPlan]
  all_goals
    repeat' (first
      | exact z_pure _
      | exact NoOuter.ask' _
      | exact NoOuter.sample' _
      | with_reducible_and_instances exact NoOuter.digest' _ _ _
      | exact shareOf_noOuter _ _ _
      | refine z_map ?_
      | refine z_bind ?_ fun _ => ?_
      | refine NoOuter.mapM' _ fun _ => ?_
      | refine NoOuter.each' fun _ => ?_
      | split)
end NoOuter

/-! ## The simulator -/

variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The bare layer's calls of `G`, among the simulator's calls. -/
def bareOracle : BareQ H expandA p L ⊕ Oracle p L → Bool :=
  Sum.elim (Sum.elim (fun _ => false) Bare.Ask.isOracle) fun _ => false
/-- The bare layer's hand-offs, among the simulator's calls. -/
def bareHandoff : BareQ H expandA p L ⊕ Oracle p L → Bool :=
  Sum.elim (Sum.elim (fun _ => false) Bare.Ask.isHandoff) fun _ => false
theorem bareOracle_le (x : BareQ H expandA p L ⊕ Oracle p L) (h : bareOracle H expandA x = true) : x.isLeft = true := by
  rcases x with (_ | _) | _ <;> simp_all [bareOracle]
theorem bareHandoff_le (x : BareQ H expandA p L ⊕ Oracle p L) (h : bareHandoff H expandA x = true) : x.isLeft = true := by
  rcases x with (_ | _) | _ <;> simp_all [bareHandoff]

/-- The simulator's own host makes no call of the bare layer. -/
theorem simHost_noOuter (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    NoOuter (simHost H expandA sl g pk ω mv z) := by
  refine z_map ?_
  have := Prog.Calls.serve (o := Sum.isLeft) (o' := Sum.isLeft) (k := 1) (h := simCall H expandA) (fun x c => ?_)
    (answerWith_noOuter H expandA sl (planting g pk ω) ω mv z.s) z.gcache
  · simpa using this
  rcases x with x | x
  · simp only [simCall]
    simpa using (Prog.Calls.call (o := Sum.isLeft) (R := Two (BareR H expandA p L) Oracle.Reply) (.inl x)).map
  · cases x with
    | g y =>
      simp only [simCall]
      split
      · exact z_pure _
      · exact z_map (NoOuter.ask' _)
    | _ => simp only [simCall]; exact z_map (Prog.Calls.call_zero rfl 0)

/-- The simulator's own host keeps the count of hand-offs. -/
theorem simHost_leaves (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    Leaves (fun y => y.2.asked = z.asked) (simHost H expandA sl g pk ω mv z) :=
  leaves_map' fun _ => rfl

attribute [local irreducible] simHost in
/-- The simulator's answer to a move calls `G` of the bare layer only for the adversary's own call of `G`. -/
theorem simAnswer_oracle (g n : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    (simAnswer H expandA sl g n pk ω mv z).Calls (bareOracle H expandA) (1 * (mv matches .oracle _).toNat) := by
  have hs : ∀ mv z, (simHost H expandA sl g pk ω mv z).Calls (bareOracle H expandA) 0 := fun mv z =>
    (simHost_noOuter H expandA sl g pk ω mv z).of_le (bareOracle_le H expandA)
  have hsh : ∀ a j named, (shareOf (Q := BareQ H expandA p L) (R := BareR H expandA p L) a j named).Calls
      (bareOracle H expandA) 0 := fun a j named => (shareOf_noOuter _ _ _).of_le (bareOracle_le H expandA)
  have hd : ∀ pk m, (digest (fun x => (pure (H x) : Act p L (BareQ H expandA p L) (BareR H expandA p L) Out)) pk m).Calls
      (bareOracle H expandA) 0 := fun pk m => (NoOuter.digest' H pk m).of_le (bareOracle_le H expandA)
  cases mv with
  | oracle y =>
    simp only [simAnswer]
    split
    · exact (z_pure _).mono (Nat.zero_le _)
    · exact (Prog.Calls.call _).map.mono (by simp [bareOracle, Bare.Ask.isOracle])
  | _ =>
    simp only [simAnswer, Nat.mul_zero, Bool.toNat_false]
    all_goals
      repeat' (first
        | exact z_pure _
        | exact hs _ _
        | exact hsh _ _ _
        | exact hd _ _
        | exact Prog.Calls.call_zero rfl 0
        | refine z_map ?_
        | refine z_bind ?_ fun _ => ?_
        | refine z_foldlM (fun _ _ => ?_) _ _
        | split)

/-- What the count of hand-offs keeps: the simulator has asked at most `n`, and what is left of the budget covers the rest. -/
def Left (n : ℕ) (z : SimState p L) (m : ℕ) : Prop := z.asked ≤ n ∧ n - z.asked ≤ m

attribute [local irreducible] simHost in
/-- The simulator asks for a hand-off only while it has asked fewer than `n`, and counts each one. -/
theorem simAnswer_handoff (g n : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L)
    (m : ℕ) (hz : Left n z m) :
    Budget (bareHandoff H expandA) (simAnswer H expandA sl g n pk ω mv z) m fun y k => Left n y.2 k := by
  have hs : ∀ mv z, (simHost H expandA sl g pk ω mv z).Calls (bareHandoff H expandA) 0 := fun mv z =>
    (simHost_noOuter H expandA sl g pk ω mv z).of_le (bareHandoff_le H expandA)
  have hsh : ∀ a j named, (shareOf (Q := BareQ H expandA p L) (R := BareR H expandA p L) a j named).Calls
      (bareHandoff H expandA) 0 := fun a j named => (shareOf_noOuter _ _ _).of_le (bareHandoff_le H expandA)
  have hd : ∀ pk m, (digest (fun x => (pure (H x) : Act p L (BareQ H expandA p L) (BareR H expandA p L) Out)) pk m).Calls
      (bareHandoff H expandA) 0 := fun pk m => (NoOuter.digest' H pk m).of_le (bareHandoff_le H expandA)
  have keep : ∀ c : Act p L (BareQ H expandA p L) (BareR H expandA p L) (mv.Reply × SimState p L),
      c.Calls (bareHandoff H expandA) 0 → Leaves (fun y => y.2.asked = z.asked) c →
      Budget (bareHandoff H expandA) c m fun y k => Left n y.2 k := fun c hc hl =>
    (Budget.of_calls hc hl m).mono fun y k h => by rw [h.2]; exact ⟨h.1 ▸ hz.1, h.1 ▸ hz.2⟩
  cases mv with
  | accept i lab named =>
    simp only [simAnswer]
    refine (Budget.of_calls (hs _ z) (simHost_leaves H expandA sl g pk ω _ z) m).bind
      fun y k₁ hy => ?_
    obtain ⟨ok, z'⟩ := y
    obtain ⟨e1, rfl⟩ := hy
    simp only at e1 ⊢
    have fold : ∀ (l : List (Name p)) (k₀ m₀ : ℕ), k₀ ≤ n ∧ n - k₀ ≤ m₀ →
        Budget (bareHandoff H expandA) (l.foldlM (fun k a => if k < n then
          (fun _ => k + 1) <$> bare (p := p) (L := L) H expandA (.handoff a ((a.pub.map (·.2)).getD 0) lab.req.signers (fun _ => 0) 0)
          else pure k) k₀) m₀ fun k' k => k' ≤ n ∧ n - k' ≤ k := by
      intro l
      induction l with
      | nil => exact fun k₀ m₀ h => h
      | cons a l ih =>
        intro k₀ m₀ h
        simp only [List.foldlM_cons]
        split
        · refine Budget.bind (P := fun k' k => k' = k₀ + 1 ∧ k = m₀ - 1) (Budget.map (Budget.call ?_ fun _ => ?_))
            fun k' k hk => ih k' k ?_
          · simp [bareHandoff, Bare.Ask.isHandoff]; omega
          · simp [bareHandoff, Bare.Ask.isHandoff]
          · obtain ⟨rfl, rfl⟩ := hk; omega
        · exact ih k₀ m₀ h
    have h0 : z.asked ≤ n ∧ n - z.asked ≤ k₁ := hz
    split
    · split
      · exact (fold _ _ _ h0).bind fun a k h => h
      · refine Budget.bind (P := fun _ k => k = k₁) (Budget.call (by simp [bareHandoff, Bare.Ask.isHandoff])
          fun _ => by simp [bareHandoff, Bare.Ask.isHandoff]) fun _ k hk => ?_
        subst hk
        exact (fold _ _ _ h0).bind fun a k h => h
    · exact ⟨e1 ▸ hz.1, e1 ▸ hz.2⟩
  | _ =>
    refine keep _ ?_ ?_
    all_goals simp only [simAnswer]
    all_goals
      repeat' (first
        | exact z_pure _
        | exact hs _ _
        | exact hsh _ _ _
        | exact hd _ _
        | exact Prog.Calls.call_zero rfl 0
        | exact simHost_leaves H expandA sl g pk ω _ _
        | exact leaves_pure' rfl
        | refine leaves_bind' _ fun _ => ?_
        | refine leaves_map' fun _ => ?_
        | refine z_map ?_
        | refine z_bind ?_ fun _ => ?_
        | rfl
        | split)

/-! ## The counts -/

/-- Private oracles beside a program add no call of the outer world. -/
theorem aside_calls {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (o : Z → Bool)
    {c : Prog (Z ⊕ Z') (Two V V') α} {m : ℕ} (h : c.Calls (Sum.elim o fun _ => false) m) : (aside ν c).Calls o m := by
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (k := 1) (fun x T => ?_) h _
  rcases x with x | x
  · simp only [keeps]
    simpa using (Prog.Calls.call (o := o) (R := V) x).map
  · simp only [keeps, Sum.elim_inr, Bool.toNat_false, Nat.mul_zero]
    split
    · exact z_pure _
    · exact z_map (Prog.Calls.sample _ _)

/-- **The simulator's counts**: `toBare` asks for at most `n` hand-offs and at most `Q_G` values of `G`. -/
theorem counts : Counts := by
  intro p L sl H expandA 𝒜 g n Qc QG Qb Rk _ hb pk
  refine ⟨Prog.Calls.sample_bind fun ω => Prog.Calls.bind_le (a := n) (b := 0) ?_ (fun x => ?_) (by simp),
    Prog.Calls.sample_bind fun ω => Prog.Calls.bind_le (a := QG) (b := 0) ?_ (fun x => ?_) (by simp)⟩
  rotate_left
  · obtain ⟨y, _⟩ := x; exact z_pure _
  rotate_left
  · obtain ⟨y, _⟩ := x; exact z_pure _
  · refine aside_calls _ _ ?_
    have := (Budget.serve (I := Left n) (fun mv z m hz => simAnswer_handoff H expandA sl g n pk ω mv z m hz) 𝒜
      (s := ⟨State.empty, false, 0, fun _ => none⟩) (m := n) ⟨Nat.zero_le _, by simp⟩).calls
    exact this.of_le fun x hx => by rcases x with (_ | _) | _ <;> simp_all [bareHandoff]
  · refine aside_calls _ _ ?_
    have := Prog.Calls.serve (k := 1) (fun mv z => simAnswer_oracle H expandA sl g n pk ω mv z) hb.2.1
      (⟨State.empty, false, 0, fun _ => none⟩ : SimState p L)
    rw [one_mul] at this
    exact this.of_le fun x hx => by rcases x with (_ | _) | _ <;> simp_all [bareOracle]
end GyreHelped.Engine
