import MoulinCores.Statement.Wire.Pledged
import MoulinCores.Proof.Wire.PledgedAhead
import MoulinCores.Proof.Wire.Goes
import MoulinCores.Proof.Joined.Second

/-! # A rounding at the pledge: the book and the vault run ahead -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} {α β : Type} {C : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair}

/-! ## Code beside a vault that runs ahead -/
variable (p) in
abbrev Answers := (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
def hostBy (g : Answers p) : (x : Bytes ⊕ Ask p) → Vault p → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr z, V => if Ask.Ahead z then sample (g z V) else pure (z.refuse, V)
/-- Each answer on the way commutes with `f`, and each result meets `Φ`. -/
def Walks (g : Answers p) (f : Vault p → Vault p) (Φ : α → Vault p → Prop) : Code p α → Vault p → Prop
  | .ret a, V => Φ a V
  | .draw _ k, V => ∀ b, Walks g f Φ (k b) V
  | .ask (.inl _) k, V => ∀ r, Walks g f Φ (k r) V
  | .ask (.inr z) k, V => if Ask.Ahead z then g z (f V) = (g z V).map (fun o => (o.1, f o.2)) ∧ ∀ o ∈ (g z V).support, Walks g f Φ (k o.1) o.2
      else Walks g f Φ (k z.refuse) V
variable {g : Answers p} {f : Vault p → Vault p} {V : Vault p}
theorem Walks.run {Φ : α → Vault p → Prop} {c : Code p α} (h : Walks g f Φ c V) :
    (c.serve (hostBy (R := R) g) (f V)).Same ((fun o => (o.1, f o.2)) <$> c.serve (hostBy g) V) ∧
      Ends (fun o => Φ o.1 o.2) (c.serve (hostBy (R := R) g) V) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => exact ⟨.refl _, h⟩
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact ⟨.right _ fun b => (ih b (h b)).1, fun b _ => (ih b (h b)).2⟩
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | x
    · simp only [hostBy, bind_map_left]
      exact ⟨.right _ fun b => (ih b (h b)).1, fun b => (ih b (h b)).2⟩
    · have h : Walks g f Φ (.ask (.inr x) k) V := h
      rw [Walks] at h
      simp only [hostBy]
      split_ifs at h ⊢
      · rw [h.1]
        exact ⟨Prog.Same.trans (.sample_map _ _ _) (.sample_right _ fun o ho => (ih _ (h.2 o ho)).1), fun o ho => (ih _ (h.2 o ho)).2⟩
      · exact ih _ h
theorem seq_iff {Φ : β → Vault p → Prop} (c : Code p α) (k : α → Code p β) (V : Vault p) :
    Walks g f Φ (c >>= k) V ↔ Walks g f (fun a V => Walks g f Φ (k a) V) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact forall_congr' fun b => ih b V
  | ask x k' ih =>
    rcases x with x | x
    · exact forall_congr' fun r => ih r V
    · show Walks g f Φ (.ask (.inr x) fun r => k' r >>= k) V ↔ _
      rw [Walks, Walks]
      split_ifs
      · exact and_congr_right' (forall₂_congr fun o _ => ih _ _)
      · exact ih _ _
theorem map_iff {Φ : β → Vault p → Prop} (c : Code p α) (k : α → β) (V : Vault p) :
    Walks g f Φ (k <$> c) V ↔ Walks g f (fun a V => Φ (k a) V) c V := seq_iff c _ V
theorem pure_iff {Φ : α → Vault p → Prop} (a : α) (V : Vault p) : Walks g f Φ (pure a) V ↔ Φ a V := Iff.rfl
theorem hash_iff {Φ : Out → Vault p → Prop} (x : Bytes) (V : Vault p) : Walks g f Φ (hash x) V ↔ ∀ r, Φ r V := Iff.rfl
theorem vault_iff {x : Ask p} {Φ : x.Reply → Vault p → Prop} : Walks g f Φ (vault x) V ↔ if Ask.Ahead x then
    g x (f V) = (g x V).map (fun o => (o.1, f o.2)) ∧ ∀ o ∈ (g x V).support, Φ o.1 o.2 else Φ x.refuse V := by
  show Walks g f Φ (.ask (.inr x) .ret) V ↔ _
  rw [Walks]; rfl
theorem Walks.ahead {x : Ask p} {Φ : x.Reply → Vault p → Prop} (hx : Ask.Ahead x = true) (e : g x (f V) = (g x V).map fun o => (o.1, f o.2))
    (h : ∀ o ∈ (g x V).support, Φ o.1 o.2) : Walks g f Φ (vault x) V := vault_iff.2 (by rw [if_pos hx]; exact ⟨e, h⟩)
theorem Walks.late {x : Ask p} {Φ : x.Reply → Vault p → Prop} (hx : Ask.Ahead x = false) (h : Φ x.refuse V) : Walks g f Φ (vault x) V :=
  vault_iff.2 (by rw [if_neg (by simp [hx])]; exact h)
theorem ite_iff {Φ : α → Vault p → Prop} (c : Prop) [Decidable c] (a b : Code p α) (V : Vault p) :
    Walks g f Φ (if c then a else b) V ↔ (c → Walks g f Φ a V) ∧ (¬ c → Walks g f Φ b V) := by
  split_ifs with h <;> simp [h]
theorem Walks.and {Φ : α → Vault p → Prop} {P : α → Prop} {c : Code p α} (h : Walks g f Φ c V) (l : Common.Leaves P c) :
    Walks g f (fun a V => Φ a V ∧ P a) c V := by
  induction c generalizing V with
  | ret a => exact ⟨h, l⟩
  | draw _ k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r) (l r)
    · rw [Walks] at h ⊢
      split_ifs at h ⊢
      exacts [⟨h.1, fun o ho => ih _ (h.2 o ho) (l _)⟩, ih _ h (l _)]
theorem Walks.mono {Φ Φ' : α → Vault p → Prop} {c : Code p α} (h : Walks g f Φ c V) (i : ∀ a V, Φ a V → Φ' a V) : Walks g f Φ' c V := by
  rw [← bind_pure c]; rw [seq_iff]
  induction c generalizing V with
  | ret a => exact i _ _ h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · rw [Walks] at h ⊢
      split_ifs at h ⊢
      exacts [⟨h.1, fun o ho => ih _ (h.2 o ho)⟩, ih _ h]

/-! ## The state that runs ahead -/
variable (p) in
abbrev Open := Name → Option (Pledge p)
/-- The `J` at which the translator rounds. -/
def grid (y : Pledge p) : Vec 6 ℕ := if p.OnGrid y.1 then y.1 else 0
def rounded (V : Vault p) (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named) : Try p :=
  let t := V.tries a; let core i := V.cores (t.plan.block i)
  { t with
    point := fun i => (core i).residue i + 16 * p.moved J i
    arc := fun i => t.dither i + υ i - p.lift (core i).named v J (core i).residue (core i).coins i }
/-- The vault with the open pledges `φ` rounded. -/
def fore (φ : Open p) (V : Vault p) : Vault p := { V with tries := fun a => (φ a).elim (V.tries a) fun y => rounded V a (grid y) y.2.1 y.2.2 }
variable (p) in
/-- The signers that have entered ahead, their noises and terms, and the values `R` that the real last entries left out. -/
structure Patch where (late : Name → Finset p.Party) (tape : Name → p.Party → Pair × Vec 6 Fq) (off : Name → Vec 6 Fq)
def grown (K : Patch p) (a : Name) (t : Try p) : Try p := { t with
  entered := t.entered ∪ K.late a, noise := t.noise + ∑ j ∈ K.late a, (K.tape a j).1, terms := t.terms + ∑ j ∈ K.late a, (K.tape a j).2 - K.off a }
/-- The vault with these entries. -/
def grow (K : Patch p) (V : Vault p) : Vault p := { V with tries := fun a => grown K a (V.tries a) }
def noisy (K : Patch p) (y : Name → p.Party → Vec 5 Fq) : Name → p.Party → Vec 5 Fq := fun a j => if j ∈ K.late a then y a j + modq (K.tape a j).1.1 else y a j
/-- The signers that are behind on a pledged attempt. -/
def lag (π : Open p) (V : Vault p) (a : Name) : Finset p.Party := if π a = none then ∅ else (V.tries a).plan.honest \ (V.tries a).entered
def up (P : Set Name) (S : Name → Finset p.Party) (B : Book p) : Book p := { B with rounded := B.rounded ∪ P, entered := fun a => B.entered a ∪ S a }
def lead (J : Vec 6 ℕ) : High := fun l => (J l / 2 ^ (p.r - 4) : ℕ)
def ahead (P : Set Name) (S : Name → Finset p.Party) (φ : Open p) (W : Desk R) : Desk R :=
  { W with book := up P S W.book, lead := fun a => (φ a).elim (W.lead a) fun y => lead (p := p) (grid y) }
/-- The pledges that are still open. -/
def pending (π : Open p) (B : Book p) : Open p := fun a => if a ∈ B.rounded then none else π a

theorem fore_tries (φ : Open p) (V : Vault p) (a) : ∃ x w, (fore φ V).tries a = { V.tries a with point := x, arc := w } := by
  unfold fore; dsimp only; cases φ a <;> exact ⟨_, _, rfl⟩
theorem fore_none {φ : Open p} {a} (h : φ a = none) (V : Vault p) : (fore φ V).tries a = V.tries a := by simp only [fore, h, Option.elim]
theorem fore_update {φ : Open p} {a} (h : φ a = none) (V : Vault p) (t) :
    fore φ { V with tries := update V.tries a t } = { fore φ V with tries := update (fore φ V).tries a t } := by
  unfold fore; congr 1; funext b
  by_cases e : b = a
  · subst e; simp [h]
  · simp only [update_of_ne e, rounded]
theorem grown_none {K : Patch p} {a} (h : K.late a = ∅ ∧ K.off a = 0) (t : Try p) : grown K a t = t := by simp [grown, h.1, h.2]
theorem grow_update {K : Patch p} {a} (h : K.late a = ∅ ∧ K.off a = 0) (V : Vault p) (t) :
    grow K { V with tries := update V.tries a t } = { grow K V with tries := update (grow K V).tries a t } := by
  unfold grow; congr 1; funext b
  by_cases e : b = a
  · subst e; simp only [update_self, grown_none h]
  · simp only [update_of_ne e]
theorem fore_block {φ : Open p} {V : Vault p} {b} (h : ∀ a, φ a ≠ none → ∀ i, (V.tries a).plan.block i ≠ b) (z) :
    fore φ { V with cores := update V.cores b z } = { fore φ V with cores := update V.cores b z } := by
  unfold fore; congr 1; funext a
  dsimp only
  cases e : φ a
  · rfl
  · simp only [Option.elim, rounded, update_of_ne (h a (by simp [e]) _)]

/-! ## The invariants -/
variable (C) in
/-- Facts on the book alone. -/
structure Tidy (B : Book p) : Prop where
  keyed : B.key ≠ none → B.keyed
  held : ∀ j y, B.held j y ≠ none → y ∈ B.made
  status : ∀ j n, B.status j n ≠ .idle → ∃ r, B.requests[n]? = some r ∧ j ∈ p.signers r.crew \ C ∧ ∀ y, r.Carries y → y ∈ B.made
  started : ∀ a ∈ B.started, ∃ r, B.requests[a.1]? = some r ∧ r.program = .attempts ∧ a.2 < r.size ∧ ∀ j ∈ p.signers r.crew \ C, B.status j a.1 ≠ .idle
  entered : ∀ a, ∀ j ∈ B.entered a, a ∈ B.started ∧ B.status j a.1 ≠ .idle
  rounded : ∀ a ∈ B.rounded, a ∈ B.started ∧ ∃ r, B.requests[a.1]? = some r ∧ B.entered a = p.signers r.crew \ C
  phase : ∀ j a, B.phase j a ≠ none → a ∈ B.rounded
variable (C) in
/-- The vault against the book. -/
def Tied (B : Book p) (V : Vault p) : Prop := ∀ a ∈ B.started, ∀ r, B.requests[a.1]? = some r → let t := V.tries a
  t.plan.honest = p.signers r.crew \ C ∧ t.plan.nonce = r.nonce a.2 ∧ t.entered = B.entered a ∧ ∀ i, .block (t.plan.block i) ∈ B.made
variable (C) in
structure Inv (π : Open p) (B : Book p) (V : Vault p) : Prop where
  (tidy : Tidy C B) (tied : Tied C B V)
  pledged : ∀ a, π a ≠ none → B.key ≠ none ∧ a ∈ B.started
/-- What the entries of a pledged attempt read stays. -/
def Still (π : Open p) (V V' : Vault p) : Prop := ∀ a, π a ≠ none → let t := V.tries a
  V'.tries a = t ∧ (∀ i, V'.cores (t.plan.block i) = V.cores (t.plan.block i)) ∧ ∀ j ∈ t.plan.honest, V'.nonces t.plan.nonce = V.nonces t.plan.nonce
/-- The attempt of the message that a call sends. -/
def sender : (x : Call p) → x.Reply → Option Name
  | .act n (.top i ..), some _ | .act n (.open i ..), some _ | .act n (.release i _), some _ => some (n, i)
  | _, _ => none
/-- What a step changes in the book. -/
structure Grew (B B' : Book p) (x : Call p) : Prop where
  key : B.key ≠ none → B'.key ≠ none
  requests : ∀ (n : ℕ) r, B.requests[n]? = some r → B'.requests[n]? = some r
  made : B.made ⊆ B'.made
  started : B.started ⊆ B'.started ∧ ((∀ n i, x ≠ .act n (.start i)) → B'.started = B.started)
  entered : (∀ n i j E δ, x ≠ .act n (.enter i j E δ)) → B'.entered = B.entered
  rounded : ∀ a : Name, (∀ J υ v, x ≠ .act a.1 (.round a.2 J υ v)) → (a ∈ B'.rounded ↔ a ∈ B.rounded)
variable (C) in
def Booked (B : Book p) (x : Call p) (o : x.Reply × Book p) : Prop := Tidy C o.2 ∧ Grew B o.2 x ∧ ∀ a, sender x o.1 = some a → a ∈ o.2.rounded
/-- The call is no rounding of a pledged attempt, no pass of a batch with an open pledge, and no entry that was made ahead. -/
def Usual (π : Open p) (S : Name → Finset p.Party) (B : Book p) : Call p → Prop
  | .act n (.round i ..) => π (n, i) = none
  | .act n (.pass ..) => ∀ i, π (n, i) ≠ none → (n, i) ∈ B.rounded
  | .act n (.enter i j ..) => j ∉ S (n, i)
  | _ => True
variable {π : Open p} {B B' : Book p} {S : Name → Finset p.Party}
theorem set_phase {j a s} (h : B.phase j a ≠ none ∨ s = none) (l b) (e : update B.phase j (update (B.phase j) a s) l b ≠ none) : B.phase l b ≠ none := by
  by_cases x : l = j
  · subst x
    rw [update_self] at e
    by_cases y : b = a
    · subst y; rw [update_self] at e; exact h.resolve_right e
    · rwa [update_of_ne y] at e
  · rwa [update_of_ne x] at e
theorem set_status {j n s l m} (e : update B.status j (update (B.status j) n s) l m ≠ .idle) : l = j ∧ m = n ∨ B.status l m ≠ .idle := by
  by_cases x : l = j
  · subst x
    rw [update_self] at e
    by_cases y : m = n
    · exact .inl ⟨rfl, y⟩
    · rw [update_of_ne y] at e; exact .inr e
  · rw [update_of_ne x] at e; exact .inr e

theorem ite_map {Q : Type} {A : Q → Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {a b : Prog Q A β} {a' b' : Prog Q A α} {k : α → β} (e : c ↔ c')
    (ha : c' → a = k <$> a') (hb : ¬ c' → b = k <$> b') : (if c then a else b) = k <$> if c' then a' else b' := by
  by_cases h : c'
  · rw [if_pos h, if_pos (e.2 h), ha h]
  · rw [if_neg h, if_neg (mt e.1 h), hb h]
theorem when_map {P : Set Name} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {a a' : Code p (β × Book p)} (e : c ↔ c')
    (h : a = (fun o => (o.1, up P S o.2)) <$> a') : (if c then (fun o => (some o.1, o.2)) <$> a else pure (none, up P S B)) =
      (fun o => (o.1, up P S o.2)) <$> if c' then (fun o => (some o.1, o.2)) <$> a' else pure (none, B) :=
  ite_map e (fun _ => by rw [h, Functor.map_map, Functor.map_map]) fun _ => rfl
theorem up_ite (P : Set Name) (S : Name → Finset p.Party) (c : Prop) {_ : Decidable c} (B B' : Book p) : up P S (if c then B else B') = if c then up P S B else up P S B' := apply_ite ..
/-- The book does not read the further roundings. -/
theorem step_up {x : Call p} (u : Usual π S B x) (hS : ∀ a, π a = none → S a = ∅) : Book.step C N x (up {a | π a ≠ none} S B) =
    (fun o => (o.1, up {a | π a ≠ none} S o.2)) <$> Book.step C N x B := by
  cases x with
  | key => exact ite_map .rfl (fun _ => rfl) fun _ => rfl
  | propose | restart => rfl
  | drop j y =>
    simp only [Book.step, map_pure, show (up {a | π a ≠ none} S B).held = B.held from rfl]
    rcases B.held j y with _ | _ | _ | _ | _ | _ <;> rfl
  | act n x =>
    simp only [Book.step, show (up {a | π a ≠ none} S B).key = B.key from rfl, show (up {a | π a ≠ none} S B).requests = B.requests from rfl]
    rcases B.key with _ | k
    · rfl
    rcases B.requests[n]? with _ | r
    · rfl
    have ph : (up {a | π a ≠ none} S B).phase = B.phase := rfl
    cases x with
    | pass j points =>
      have e : (r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded ∪ {a | π a ≠ none}) ↔ (r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded) :=
        forall₃_congr fun _ i _ => ⟨fun h => h.elim id (u i), .inl⟩
      exact ite_map (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' e))))) (fun _ => rfl) fun _ => rfl
    | round i J υ v =>
      have e : (n, i) ∈ B.rounded ∪ {a | π a ≠ none} ↔ (n, i) ∈ B.rounded := ⟨fun h => h.elim id (· u |>.elim), .inl⟩
      have e' : B.entered (n, i) ∪ S (n, i) = p.signers r.crew \ C ↔ B.entered (n, i) = p.signers r.crew \ C := by rw [hS _ u, union_empty]
      refine ite_map (and_congr_right' (and_congr e' (and_congr_left' e.not))) (fun _ => ?_) fun _ => rfl
      simp only [Functor.map_map, up, Set.insert_union]
    | enter i j E δ =>
      have e : j ∈ B.entered (n, i) ∪ S (n, i) ↔ j ∈ B.entered (n, i) := by rw [mem_union]; exact or_iff_left u
      refine ite_map (and_congr_right' (and_congr_right' e.not)) (fun _ => ?_) fun _ => rfl
      simp only [Functor.map_map, up]
      congr 4; funext o; congr 2; funext a
      by_cases z : a = (n, i)
      · subst z; simp only [update_self, insert_union]
      · simp only [update_of_ne z]
    | hear i j w =>
      simp only [Book.act, ph]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩ <;> try rfl
      simp only [_root_.map_bind, map_pure, up_ite]; rfl
    | tell i j ψ D =>
      simp only [Book.act, ph]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩
      exacts [rfl, rfl, rfl, rfl, congrArg (fun b => pure (some (), b)) (by simp only [up_ite]; rfl), rfl]
    | top i j m =>
      exact when_map .rfl (ite_map .rfl (fun _ => rfl) fun _ => rfl)
    | «open» i j kit =>
      simp only [Book.act, ph]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩ <;> try rfl
      refine when_map .rfl ?_
      rw [_root_.map_bind]
      exact congrArg _ (funext fun ψ => ite_map .rfl (fun _ => rfl) fun _ => rfl)
    | release i j =>
      simp only [Book.act, ph]
      rcases B.phase j (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩ <;> try rfl
      refine when_map .rfl (ite_map .rfl (fun _ => ?_) fun _ => rfl)
      simp only [_root_.map_bind, map_pure, up_ite]; rfl
    | ask i =>
      simp only [Book.act, show (up {a | π a ≠ none} S B).agreed = B.agreed from rfl]
      rcases B.agreed (n, i) with _ | v
      exacts [rfl, ite_map .rfl (fun _ => rfl) fun _ => rfl]
    | close => rfl
    | _ => exact ite_map .rfl (fun _ => rfl) fun _ => rfl

end MoulinCores.Wire.Pledges
