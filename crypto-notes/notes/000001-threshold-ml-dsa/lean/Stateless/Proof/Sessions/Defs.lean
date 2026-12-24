import Stateless.Statement.Sessions
import Common.Tools.Law
/-! # Objects for the proof that sessions show true values alone

The proof compares the game of sessions with the game of listed values under the simulator. This file holds what both
sides are compared through.

* The true values of every attempt, and what the game of listed values shows of each (`trueShown`).
* The host of the game of listed values with all its draws read from one table drawn at the start (`lstep`), and the
  simulator with its item tags read from one table (`simulatorE`). Both draw nothing.
* The run of a program that draws nothing under a host that draws nothing (`evalPure`).
* A comparison of two runs whose hosts draw nothing, which may part once the first run can no longer win (`mean_doom`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-! ## True values -/
section Truth
variable (H : Bytes → Out) (A : Mat) (s : Pair) (F : Pieces) (mu : Bytes)

/-- The attempt passes (T1) and (T2) on its true view. -/
def LowPass (i : Item) : Prop :=
  let v := trueView H A s F mu i; PassesLow (image A s) (cOf H mu v.1) v.1 v.2.1
/-- The attempt is the first of its nonce that passes (T1) and (T2). -/
def IsStar (i : Item) : Prop := NoneBefore H A s F mu i ∧ LowPass H A s F mu i
/-- No attempt of the nonce signs. -/
def NonceFails (ν : Index) : Prop := ∀ a, ¬ Signs H A s F mu (ν, a)
/-- Every nonce below `ν` fails. -/
def LowerFail (ν : Index) : Prop := ∀ ν' < ν, NonceFails H A s F mu ν'
/-- What the game of listed values shows of an attempt once it is settled in order: `w₁` and `ψ'`, `ψ` of the first
attempt that passes (T1) and (T2), and the lacking piece of the attempt that signs. -/
def trueShown (J : Party) (i : Item) : Listed.Shown :=
  let v := trueView H A s F mu i
  ((v.1, v.2.1), if IsStar H A s F mu i then some v.2.2 else none,
    if Signs H A s F mu i ∧ LowerFail H A s F mu i.1 then
      some (dither ((F (label mu) i.1).1 J), (F (label mu) i.1).2 i.2 J) else none)
/-- A fact that holds of the true values. -/
def TrueFact : Fact → Prop
  | .rounded _ => True
  | .failedAttempt i => ¬ LowPass H A s F mu i
  | .failedNonce ν => NonceFails H A s F mu ν
end Truth


/-! ## Labels -/

theorem label_ofFn (l : Dig) : label (List.ofFn l) = l := by
  funext i
  simp only [label]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem ofFn_label_of_length {mu : Bytes} (h : mu.length = 64) : List.ofFn (label mu) = mu := by
  apply List.ext_getElem
  · rw [List.length_ofFn, h]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [label]
    rw [List.getD_eq_getElem _ _ h2]

theorem length_muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : (muOf H pk msg).length = 64 := by
  simp only [muOf, take, List.length_take, List.length_ofFn]; rfl

theorem ofFn_label_muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : List.ofFn (label (muOf H pk msg)) = muOf H pk msg :=
  ofFn_label_of_length (length_muOf H pk msg)

/-! ## The game of listed values, with its draws read from a table -/

/-- A nonce index, or 0 past the last one. -/
def idx (ν : ℕ) : Index := if h : ν < 1024 then ⟨ν, h⟩ else 0

theorem idx_of_lt {ν : ℕ} (h : ν < 1024) : ((idx ν : Index) : ℕ) = ν := by simp [idx, h]

/-- The host of the game of listed values, with the lacking piece of nonce `ν` of `μ` and of its attempt `a` read from
`own (label μ) ν`. It is the host with true attempts, whose draws are made at the start. -/
def lstep (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)
    (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) : (x : Listed.Ask) → Listed.State → x.Reply × Listed.State
  | .nonce msg ν X, st =>
    let mu := muOf H pk msg
    let st := { st with approved := msg :: st.approved }
    if ν < 1024 ∧ st.nonces (mu, ν) = none then
      let x := (own (label mu) (idx ν)).1
      (some (gOf (update X J x)), { st with nonces := update st.nonces (mu, ν) (some ⟨update X J x, 0, none, none⟩) })
    else (none, st)
  | .attempt msg ν P, st =>
    let mu := muOf H pk msg
    let st := { st with approved := msg :: st.approved }
    match st.nonces (mu, ν) with
    | some r =>
      if st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow mu ν then
        let late := r.found.isSome ∨ st.SignedBelow mu ν
        let o := settle H A s J r.X (update P J ((own (label mu) (idx ν)).2 (idx r.count))) mu
        let v := o.1.1
        let first := r.found = none ∧ PassesLow t (cOf H mu v.1) v.1 v.2.1
        let found := if first then some (decide (∀ i, InResponseWindow (v.2.2 i))) else r.found
        (some ((v.1, v.2.1), if first then some v.2.2 else none, if late then none else o.1.2), { st with
          nonces := update st.nonces (mu, ν) (some ⟨r.X, r.count + 1, some st.settled, found⟩),
          settled := st.settled + 1,
          given := (if late ∨ o.1.2 = none then [] else o.2.toList.map (mu, ·)) ++ st.given,
          stopped := st.stopped || false })
      else (none, st)
    | none => (none, st)

/-- The item tags of one label and item in the table `Hd`. -/
def hdAt (Hd : Dig → Party → Item → Poly → Tag) (l : Dig) (i : Item) : Party → Poly → Tag := fun W p => Hd l W i p
/-- The item tags of the table `Hd` as `J` holds them: on polynomial `p` of item `i`, the tag at `maskAt i p`. -/
def hdRead (Hd : Dig → Party → Item → Poly → Tag) : Bytes → Party → Item → Poly → Tag :=
  fun mu W i p => Hd (label mu) W (maskAt i p) p
/-- The item tags of the simulator's state, as a function of `μ`, the verifier and the item. -/
def heldOf (st : SimState) : Bytes → Party → Item → Poly → Tag :=
  fun mu W i p => (st.held (label mu) (maskAt i p)).getD 0 W p
/-- A session's item tags once it starts: each item of its label whose masks it reads and that has none takes those of `v`. -/
def addHeld (S : Session) (l : Dig) (st : SimState) (v : Item → Party → Poly → Tag) : SimState :=
  { st with held := update st.held l fun i => if S.Reads i ∧ st.held l i = none then some (v i) else st.held l i }

section Eager
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (n : Named) (U : Party → Poly → Fin 256 → Tag)
  (Hd : Dig → Party → Item → Poly → Tag)
set_option synthInstance.maxSize 2048 in
/-- The simulator's requests for values, with the item tags of each label read from `Hd`. -/
def needValuesE : Ask → SimState → Prog Listed.Ask Listed.Ask.Reply SimState
  | .nonces S, st =>
    if S.Distinct then
      (List.finRange 1024).foldlM (fun st ν => if (S.items ν).isSome then needNonce H pk n S.msg st ν else pure st) st
    else pure st
  | .attempts S, st =>
    if Starts H pk J st.book S then do
      let st ← (List.finRange 1024).foldlM (needAttempts H pk n S) st
      pure (addHeld S (S.label H pk) st (hdAt Hd (S.label H pk)))
    else pure st
  | _, st => pure st
/-- The simulator with the item tags of each label read from `Hd`. -/
def simulatorE (x : Ask) (st : SimState) : Prog Listed.Ask Listed.Ask.Reply (x.Reply × SimState) := do
  let st ← needValuesE H pk J n Hd x st
  let r := respond H A pk t J (listedValues H A J n U st) (heldOf st) x st.book
  pure (r.1, { st with book := r.2 })
end Eager

/-! ## Runs with no draws -/
section Pure
variable {Q α β τ : Type} {R : Q → Type}

/-- The run of a program under a host with no draws, where a draw takes a fixed value of its support. -/
def evalPure (g : (x : Q) → τ → R x × τ) : Prog Q R α → τ → α × τ
  | .ret a, t => (a, t)
  | .draw p k, t => evalPure g (k (Classical.choose p.support_nonempty)) t
  | .ask x k, t => evalPure g (k (g x t).1) (g x t).2

theorem evalPure_bind (g : (x : Q) → τ → R x × τ) (p : Prog Q R α) (f : α → Prog Q R β) (t : τ) :
    evalPure g (p >>= f) t = evalPure g (f (evalPure g p t).1) (evalPure g p t).2 := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact ih _ t
  | ask x k ih => exact ih _ _

theorem evalPure_pure (g : (x : Q) → τ → R x × τ) (a : α) (t : τ) : evalPure g (pure a) t = (a, t) := rfl

theorem evalPure_call (g : (x : Q) → τ → R x × τ) (x : Q) (t : τ) : evalPure g (call x) t = g x t := rfl

theorem evalPure_foldlM {γ : Type} (g : (x : Q) → τ → R x × τ) (f : β → γ → Prog Q R β) (l : List γ) (b : β) (t : τ) :
    evalPure g (l.foldlM f b) t = l.foldl (fun u c => evalPure g (f u.1 c) u.2) (b, t) := by
  induction l generalizing b t with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldlM_cons, evalPure_bind, ih]; rfl

theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)

theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Q R α) := trivial

theorem noDraw_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial

theorem noDraw_foldlM {γ : Type} {f : β → γ → Prog Q R β} (hf : ∀ b c, NoDraw (f b c)) (l : List γ) (b : β) :
    NoDraw (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons c l ih => rw [List.foldlM_cons]; exact noDraw_bind (hf b c) fun b' => ih b'

/-- A program with no draws runs under a host with no draws to one value. -/
theorem lawWith_evalPure (g : (x : Q) → τ → R x × τ) {p : Prog Q R α} (hp : NoDraw p) (t : τ) :
    lawWith (fun x t => PMF.pure (g x t)) p t = PMF.pure (evalPure g p t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact hp.elim
  | ask x k ih => show (PMF.pure (g x t)).bind _ = _; rw [PMF.pure_bind]; exact ih _ (hp _) _
end Pure

/-! ## Two runs that may part once the first cannot win -/
section Doom
variable {Q α σ τ : Type} {R : Q → Type}

/-- Two hosts with no draws, whose states an invariant relates. Each step from a live state of the first gives one answer
on both sides and keeps the invariant, or leads the first to a doomed state, which it never leaves. A test of the end that is
zero on doomed states, and lies below a test of the second run on related live states, has a mean below that test's. -/
theorem mean_doom (h : (x : Q) → σ → R x × σ) (h' : (x : Q) → τ → R x × τ) {Inv : σ → τ → Prop} {Doom : σ → Prop}
    (step : ∀ x s t, Inv s t → ¬ Doom s → Doom (h x s).2 ∨ ((h x s).1 = (h' x t).1 ∧ Inv (h x s).2 (h' x t).2))
    (stays : ∀ x s, Doom s → Doom (h x s).2)
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (hF : ∀ r, Doom r.2 → F r = 0)
    (hFF : ∀ a s t, Inv s t → ¬ Doom s → F (a, s) ≤ F' (a, t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    mean (lawWith (fun x s => PMF.pure (h x s)) p s) F ≤ mean (lawWith (fun x t => PMF.pure (h' x t)) p t) F' := by
  have dead : ∀ (p : Prog Q R α) s, Doom s → mean (lawWith (fun x s => PMF.pure (h x s)) p s) F = 0 := by
    intro p s hd
    have e := lawWith_inv (h := fun x s => PMF.pure (h x s)) (Inv := Doom)
      (fun x s hs r hr => by rw [PMF.mem_support_pure_iff] at hr; subst hr; exact stays x s hs) p hd
    rw [mean_congr _ fun r hr => hF r (e r hr)]; exact mean_const _ _
  induction p generalizing s t with
  | ret a =>
    show mean (PMF.pure (a, s)) F ≤ mean (PMF.pure (a, t)) F'
    rw [mean_pure, mean_pure]
    by_cases hd : Doom s
    · rw [hF _ hd]; exact zero_le
    · exact hFF a s t hs hd
  | draw l k ih =>
    show mean (l.bind fun b => lawWith _ (k b) s) F ≤ mean (l.bind fun b => lawWith _ (k b) t) F'
    rw [mean_bind, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    show mean ((PMF.pure (h x s)).bind fun r => lawWith _ (k r.1) r.2) F ≤
      mean ((PMF.pure (h' x t)).bind fun r => lawWith _ (k r.1) r.2) F'
    rw [PMF.pure_bind, PMF.pure_bind]
    by_cases hd : Doom s
    · rw [dead _ _ (stays x s hd)]; exact zero_le
    rcases step x s t hs hd with d | ⟨e, i⟩
    · rw [dead _ _ d]; exact zero_le
    · rw [← e]; exact ih _ i
end Doom
end Stateless.Sessions
