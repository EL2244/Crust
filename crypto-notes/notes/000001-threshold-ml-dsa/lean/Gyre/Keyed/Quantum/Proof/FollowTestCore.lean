import Gyre.Keyed.Quantum.Proof.FollowTools
/-! # The test of a process on fixed tables -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (m : Mem p π) (bk : Book p.N π) (c : Record p π) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (w : Party p → Option (Parcel π)) (s : Sigs p π) (a : Party p → Option (π.kem.CT × Key))

/-- Code that draws nothing, keeps the book, and returns `a`. -/
def Quiet (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (bk : Book p.N π) (c : Code p π α) (v : α) : Prop :=
  ∀ l, ∃ l', walk T z ν inlaid m c bk l = pure (v, bk, l') ∧ l <:+ l' ∧ ∀ e ∈ l', e ∈ l ∨ e.2 = T.hash e.1
section Quiet
variable {T z ν inlaid m bk}
theorem Quiet.of_gives {c : Code p π α} {v A} (h : Gives T z ν inlaid m bk c v A) : Quiet T z ν inlaid m bk c v := fun l =>
  match h l with | ⟨l', e, s, _, f⟩ => ⟨l', e, s, f⟩
theorem Quiet.pure (v : α) : Quiet T z ν inlaid m bk (pure v) v := Quiet.of_gives (.pure v)
theorem Quiet.bind {c : Code p π α} {f : α → Code p π β} {v v'} (h : Quiet T z ν inlaid m bk c v) (h' : Quiet T z ν inlaid m bk (f v) v') :
    Quiet T z ν inlaid m bk (c >>= f) v' := fun l => by
  obtain ⟨l₁, e₁, s₁, b₁⟩ := h l
  obtain ⟨l₂, e₂, s₂, b₂⟩ := h' l₁
  refine ⟨l₂, ?_, s₁.trans s₂, fun e he => (b₂ e he).elim (b₁ e) .inr⟩
  unfold walk at *; rw [serve_seq, e₁]; exact e₂
theorem Quiet.map {c : Code p π α} (f : α → β) {v} (h : Quiet T z ν inlaid m bk c v) : Quiet T z ν inlaid m bk (f <$> c) (f v) :=
  h.bind (f := fun a => Pure.pure (f a)) (.pure _)
theorem Quiet.congr {c : Code p π α} {v v'} (h : Quiet T z ν inlaid m bk c v) (e : v = v') : Quiet T z ν inlaid m bk c v' := e ▸ h
theorem Quiet.each {n : ℕ} {f : Fin n → Code p π α} {v : Fin n → α} (h : ∀ i, Quiet T z ν inlaid m bk (f i) (v i)) :
    Quiet T z ν inlaid m bk (Common.each n f) v := by
  induction n with
  | zero => exact (Quiet.pure _).congr (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ]
    exact ((h 0).bind ((ih fun i => h i.succ).bind (f := fun u => Pure.pure (Fin.cons (v 0) u : Fin (n + 1) → α)) (.pure _))).congr
      (Fin.cons_self_tail v)
theorem Quiet.walk {c : Code p π α} {v} (h : Quiet T z ν inlaid m bk c v) (l) :
    ∃ l', (l <:+ l' ∧ ∀ e ∈ l', e ∈ l ∨ e.2 = T.hash e.1) ∧ ∀ (β : Type) (f : α → Code p π β), walk T z ν inlaid m (c >>= f) bk l = walk T z ν inlaid m (f v) bk l' := by
  obtain ⟨l', e, s, s'⟩ := h l
  exact ⟨l', ⟨s, s'⟩, fun β f => by unfold Lifted.walk at *; rw [serve_seq, e]; rfl⟩
end Quiet
def keysV (i : Party p) : Option Key := (w i).elim none fun e => unmaskV T z ν inlaid m x b i e (a i)
def lateV : Finset (Party p) :=
  {i | keysV T z ν inlaid m x b w a i = none ∧ (w i).isSome ∧ (x.party, i) ∉ b.objections ∧ ¬ (i ∈ x.objected ∧ (a i).isSome)}
def pointsV (i : Party p) : Rows p Fq := match keysV T z ν inlaid m x b w a i, w i with
  | some k, some e => spread (rows x.job b.M) (rd T z ν inlaid m (.stream k b.sid i x.party)) + embed (rows x.job b.M) e.item
  | _, _ => if i = x.party then x.mine else 0
def passV : Prop := ∀ i ∈ D, ((keysV T z ν inlaid m x b w a i).isSome ∨ i = x.party) ∧ ∀ k ∈ h i,
  ∑ e, point x.party ^ e.val • coefficients (listed b.M) i k.sums e = total ((h i).elim 0 fun k => gammaV T b.sid i k.digests) (pointsV T z ν inlaid m x b w a i)
def matV : Option Digest := match x.job with | .keygen => none | .sign .. => some (T.hash (.matrix (mat x.key.1 x.key.2.1)))
def seenOut : Proc p π := { x with keys := keysV T z ν inlaid m x b w a, points := pointsV T z ν inlaid m x b w a, seen := some (⟨D, [], T.hash (.first b.sid D h (matV T mat x))⟩ : Seen p) }
/-- The outcome of a test that signs nothing. -/
def quietOut : Sent p π × Proc p π :=
  if ¬ signedV T z enc bk b.sid h s then ({}, x)
  else if ¬ (openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1)) then ({}, { x with halted := true })
  else if passV T z ν inlaid m x b D h w a then ({}, seenOut T z ν inlaid mat m x b D h w a)
  else ({}, { x with keys := keysV T z ν inlaid m x b w a, halted := true })
theorem test_quiet (hx : x.party ∉ p.C)
    (hq : ¬ (signedV T z enc bk b.sid h s ∧ openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1) ∧
      (lateV T z ν inlaid m x b w a).Nonempty)) :
    Quiet T z ν inlaid m bk (test enc mat c x b D h w s a) (quietOut T z ν inlaid enc mat m bk x b D h w s a) := by
  unfold test
  refine (Quiet.of_gives (gives_signed enc _ _ _)).bind ?_
  dsimp only
  by_cases hs : signedV T z enc bk b.sid h s
  swap
  · simp only [hs, not_false_eq_true, if_true, quietOut]; exact .pure _
  simp only [hs, not_true_eq_false, if_false, quietOut]
  refine (Quiet.of_gives (gives_opened _ _ _ _ _ _)).bind ?_
  dsimp only
  by_cases ho : openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1)
  swap
  · simp only [ho, not_false_eq_true, if_true]; exact .pure _
  simp only [ho, not_true_eq_false, if_false, and_self]
  refine (Quiet.each (v := keysV T z ν inlaid m x b w a) fun i => ?_).bind ?_
  · unfold keysV; cases w i with
    | none => exact .pure _
    | some e => exact .of_gives (gives_unmask hx _ _ _ _)
  have hl : ¬ (lateV T z ν inlaid m x b w a).Nonempty := fun n => hq ⟨hs, ho.1, ho.2, n⟩
  unfold lateV at hl
  simp only [hl, if_false]
  refine (Quiet.each (v := pointsV T z ν inlaid m x b w a) fun i => ?_).bind ?_
  · unfold pointsV; cases keysV T z ν inlaid m x b w a i <;> cases w i
    all_goals first | exact .pure _ | exact (Quiet.of_gives (Gives.ask _)).map _
  by_cases hp : passV T z ν inlaid m x b D h w a
  · rw [if_pos hp]; unfold passV at hp; rw [if_pos hp]
    unfold seenOut matV
    cases x.job with
    | keygen => exact (Quiet.pure _).bind ((Quiet.of_gives (Gives.hash _)).map _)
    | sign => exact ((Quiet.of_gives (Gives.hash _)).map _).bind ((Quiet.of_gives (Gives.hash _)).map _)
  · rw [if_neg hp]; unfold passV at hp; rw [if_neg hp]; exact .pure _

/-! ## Signatures of objections -/
section Signs
variable (j : Party p) (u : Use)
def signedAfter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p π) (b : Book p.N π) : Book p.N π :=
  ((List.finRange n).filter fun k => P k).foldl (fun b k => { b with signed := (j, enc (u, T.hash (X k))) :: b.signed }) b
def loggedAfter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p π) (l : Log p π) : Log p π :=
  ((List.finRange n).filter fun k => P k).foldl (fun l k => (X k, T.hash (X k)) :: l) l
def sigsP {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p π) : Shut (Fin n → Option π.sig.Sig) :=
  Common.each n fun k => if P k then π.sig.sign (z.id j).2 (enc (u, T.hash (X k))) else pure none
theorem signedAfter_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] (X : Fin (n + 1) → Node p π) (b : Book p.N π) :
    signedAfter T enc j u P X b = signedAfter T enc j u (fun k => P k.succ) (fun k => X k.succ)
      (if P 0 then { b with signed := (j, enc (u, T.hash (X 0))) :: b.signed } else b) := by
  unfold signedAfter; rw [List.finRange_succ, List.filter_cons, List.filter_map]
  by_cases h : P 0 <;> simp [Function.comp_def, List.foldl_map, h]
theorem loggedAfter_succ {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] (X : Fin (n + 1) → Node p π) (l : Log p π) :
    loggedAfter T P X l = loggedAfter T (fun k => P k.succ) (fun k => X k.succ) (if P 0 then (X 0, T.hash (X 0)) :: l else l) := by
  unfold loggedAfter; rw [List.finRange_succ, List.filter_cons, List.filter_map]
  by_cases h : P 0 <;> simp [Function.comp_def, List.foldl_map, h]
theorem walk_signs (hj : j ∉ p.C) {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p π) (f : (Fin n → Option π.sig.Sig) → Code p π β)
    (b : Book p.N π) (l : Log p π) : walk T z ν inlaid m (Common.each n (fun k => if P k then signOn enc j u (X k) else pure none) >>= f) b l =
      sigsP T z enc j u P X >>= fun σ => walk T z ν inlaid m (f σ) (signedAfter T enc j u P X b) (loggedAfter T P X l) := by
  induction n generalizing b l with
  | zero => rfl
  | succ n ih =>
    rw [each_succ, sigsP, each_succ]
    simp only [LawfulMonad.bind_assoc]
    by_cases h0 : P 0
    · simp only [if_pos h0]
      rw [walk_signOn enc hj]
      refine congrArg _ (funext fun σ => ?_)
      rw [ih (fun k => P k.succ) (fun k => X k.succ), signedAfter_succ, loggedAfter_succ, if_pos h0, if_pos h0]
      simp only [pure_bind]; rfl
    · simp only [if_neg h0, pure_bind]
      rw [ih (fun k => P k.succ) (fun k => X k.succ), signedAfter_succ, loggedAfter_succ, if_neg h0, if_neg h0]
      rfl
theorem test_late (hx : x.party ∉ p.C) (hs : signedV T z enc bk b.sid h s)
    (ho : openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1)) (hl : (lateV T z ν inlaid m x b w a).Nonempty) (l) :
    ∃ l', l <:+ l' ∧ (∀ e ∈ l', e ∈ l ∨ e.2 = T.hash e.1) ∧ walk T z ν inlaid m (test enc mat c x b D h w s a) bk l =
      sigsP T z enc x.party .objection (· ∈ lateV T z ν inlaid m x b w a) (fun i => .objection (c.keys x.party).2 (c.keys i).1) >>= fun σ =>
        pure (({ sigs := σ }, { x with objected := x.objected ∪ lateV T z ν inlaid m x b w a }),
          signedAfter T enc x.party .objection (· ∈ lateV T z ν inlaid m x b w a) (fun i => .objection (c.keys x.party).2 (c.keys i).1) bk,
          loggedAfter T (· ∈ lateV T z ν inlaid m x b w a) (fun i => .objection (c.keys x.party).2 (c.keys i).1) l') := by
  unfold test
  obtain ⟨l₁, ⟨a₁, b₁⟩, e₁⟩ := (Quiet.of_gives (gives_signed enc b.sid h s (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk))).walk l
  obtain ⟨l₂, ⟨a₂, b₂⟩, e₂⟩ := (Quiet.of_gives (gives_opened x.party (rows x.job b.M) b D h w (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk))).walk l₁
  obtain ⟨l₃, ⟨a₃, b₃⟩, e₃⟩ := (Quiet.each (f := fun i => (w i).elim (pure none) fun e => unmask x b i e (a i)) (v := keysV T z ν inlaid m x b w a)
    (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (bk := bk) fun i => by
      unfold keysV; cases w i with
      | none => exact .pure _
      | some e => exact .of_gives (gives_unmask hx _ _ _ _)).walk l₂
  refine ⟨l₃, a₁.trans (a₂.trans a₃), fun e he => (b₃ e he).elim (fun h => (b₂ e h).elim (b₁ e) .inr) .inr, ?_⟩
  rw [e₁]; dsimp only; rw [if_neg (not_not.2 hs), e₂]; dsimp only; rw [if_neg (not_not.2 ho), e₃]
  unfold lateV at hl ⊢
  rw [if_pos hl, walk_signs T z ν inlaid enc m x.party .objection hx]
  rfl
end Signs
end Gyre.Keyed.Typed.Lifted
