import Gyre.Records.Quantum.Proof.FollowTools
/-! # The test of a process on fixed tables -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (m : Mem p π) (bk : Book p.N π) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (w : Party p → Option (Parcel π)) (s : Sigs p π) (a : Party p → Option (π.kem.CT × Key))

def keysV (i : Party p) : Option Key := (w i).elim none fun e => unmaskV T z ν inlaid m x b i e (a i)
def lateV : Finset (Party p) :=
  {i | keysV T z ν inlaid m x b w a i = none ∧ (w i).isSome ∧ (x.party, i) ∉ b.objections ∧ ¬ (i ∈ x.objected ∧ (a i).isSome)}
def pointsV (i : Party p) : Rows p Fq := match keysV T z ν inlaid m x b w a i, w i with
  | some k, some e => spread (x.duty.rows b.M) (rd T z ν inlaid m (.stream k b.sid (x.num i) (x.num x.party))) + embed (x.duty.rows b.M) e.item
  | _, _ => if i = x.party then x.mine else 0
def passV : Prop := ∀ i ∈ D, ((keysV T z ν inlaid m x b w a i).isSome ∨ i = x.party) ∧ ∀ k ∈ h i,
  ∑ e, x.duty.who.com.point x.party ^ e.val • coefficients x.duty.who.com (listed b.M) i k.sums e =
    total (gammasV T x.duty.who.com b.sid h i) (pointsV T z ν inlaid m x b w a i)
def matV : Option Digest := match x.duty.job with | .keygen _ => none | _ => some (T.hash (.matrix (mat x.duty.key.1 x.duty.key.2.1)))
def seenOut : Proc p π := { x with
  keys := keysV T z ν inlaid m x b w a, points := pointsV T z ν inlaid m x b w a
  seen := some (⟨D, [], T.hash (.first b.sid (numbers x.duty.who.com D) (lines x.duty.who.com h (matV T mat x)))⟩ : Seen p) }
/-- The public checks of a test that come after the signatures. -/
def formV : Prop := openedV T x.duty.who.com x.party (x.duty.rows b.M) b D h w ∧ h x.party = x.own.map (·.1)
/-- The headers and parcels that a test hashes. -/
def testA : Set (Node p π) := {y | (∃ i, ∃ k ∈ h i, y = .head b.sid (x.num i) (k.lines x.duty.who.com)) ∨ ∃ i, y = .parcel (w i)}
/-- The outcome of a test that signs nothing. -/
def quietOut : Sent p π × Proc p π :=
  if ¬ signedV T z enc bk x.duty.who b.sid h s then ({}, x)
  else if ¬ formV T x b D h w then ({}, { x with halted := true })
  else if passV T z ν inlaid m x b D h w a then ({}, seenOut T z ν inlaid mat m x b D h w a)
  else ({}, { x with keys := keysV T z ν inlaid m x b w a, halted := true })
theorem gives_keys : Gives T z ν inlaid m bk (each p.N fun i => (w i).elim (pure none) fun e => unmask x b i e (a i))
    (keysV T z ν inlaid m x b w a) ∅ :=
  (Gives.each fun i => .elim (w i) (.pure none) fun e _ => gives_unmask x b i e (a i)).mono rfl (by simp)
theorem test_quiet (hq : ¬ (signedV T z enc bk x.duty.who b.sid h s ∧ formV T x b D h w ∧ (lateV T z ν inlaid m x b w a).Nonempty)) :
    Gives T z ν inlaid m bk (test enc mat x b D h w s a) (quietOut T z ν inlaid enc mat m bk x b D h w s a)
      {y | signedV T z enc bk x.duty.who b.sid h s ∧ y ∈ testA x b h w} := by
  unfold test quietOut
  refine .next (gives_signed enc _ _ _ _) ?_
  by_cases hs : signedV T z enc bk x.duty.who b.sid h s
  swap
  · simp only [if_pos hs]; exact .done rfl fun _ e => hs e.1.1
  simp only [if_neg (not_not.2 hs)]
  refine .next (gives_opened _ _ _ _ _ _ _) (Gives.mono (A := ∅) ?_ rfl fun _ e => e.1.1.2.elim e.1.2 fun q => e.2 (.inl q))
  dsimp only
  by_cases ho : formV T x b D h w
  swap
  · rw [if_pos ho, if_pos (by exact ho)]; exact .pure _
  rw [if_neg (not_not.2 ho), if_neg (not_not.2 (by exact ho))]
  refine .next (gives_keys T z ν inlaid m bk x b w a) ?_
  rw [if_neg (by exact fun n => hq ⟨hs, ho, n⟩)]
  refine .next (Gives.each (a := pointsV T z ν inlaid m x b w a) (A := fun _ => ∅) fun i => ?_) ?_
  · unfold pointsV; cases keysV T z ν inlaid m x b w a i <;> cases w i
    all_goals first | exact .pure _ | exact (Gives.ask _).map _
  by_cases hp : passV T z ν inlaid m x b D h w a
  · rw [if_pos hp, if_pos (by exact hp)]
    unfold seenOut matV
    cases x.duty.job with
    | keygen => exact ((Gives.pure _).bind ((Gives.hash _).map _)).mono rfl (by simp)
    | _ => exact (((Gives.hash _).map _).bind ((Gives.hash _).map _)).mono rfl (by simp)
  · rw [if_neg hp, if_neg (by exact hp)]; exact .done rfl (by simp)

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
/-- The objections of a test. -/
def objectionTo (i : Party p) : Node p π := .objection (x.duty.who.keys x.party) (x.duty.who.vk i)
theorem test_late (hx : x.party ∉ p.C) (hs : signedV T z enc bk x.duty.who b.sid h s) (ho : formV T x b D h w)
    (hl : (lateV T z ν inlaid m x b w a).Nonempty) (l) :
    ∃ l', l <:+ l' ∧ walk T z ν inlaid m (test enc mat x b D h w s a) bk l =
      sigsP T z enc x.party .objection (· ∈ lateV T z ν inlaid m x b w a) (objectionTo x) >>= fun σ =>
        pure (({ sigs := σ }, { x with objected := x.objected ∪ lateV T z ν inlaid m x b w a }),
          signedAfter T enc x.party .objection (· ∈ lateV T z ν inlaid m x b w a) (objectionTo x) bk,
          loggedAfter T (· ∈ lateV T z ν inlaid m x b w a) (objectionTo x) l') := by
  unfold test
  obtain ⟨l₁, a₁, e₁⟩ := (gives_signed enc x.duty.who b.sid h s (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk)).walk l
  obtain ⟨l₂, a₂, e₂⟩ := (gives_opened x.duty.who.com x.party (x.duty.rows b.M) b D h w
    (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk)).walk l₁
  obtain ⟨l₃, a₃, e₃⟩ := (gives_keys T z ν inlaid m bk x b w a).walk l₂
  refine ⟨l₃, a₁.1.trans (a₂.1.trans a₃.1), ?_⟩
  rw [e₁, if_neg (not_not.2 hs), e₂]; dsimp only; rw [if_neg (not_not.2 (by exact ho)), e₃, if_pos (by exact hl)]
  exact walk_signs T z ν inlaid enc m x.party .objection hx ..
end Signs
end Gyre.Records.Typed.Lifted
