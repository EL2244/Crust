import Sylvanite.Witness.ClientGames
import Sylvanite.Spec.Final.Batch
import Sylvanite.Spec.Final.Unlink
/-!
Attacks on uniqueness and UNLINK with two sessions, and on the batch game with two sessions or one, for
any scheme: each game played by the attacker is a short explicit experiment.
-/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {M : Model Q R}

namespace Scheme
variable (S : Scheme Q R Leak) (mk : Comp Q R (Option (K × Bytes))) (t : Bytes)

/-! ### Uniqueness -/

/-- Starts two sessions on the same inputs and answers them with `reply` and `reply'`. -/
def answerTwice (xs : List Bytes) (reply reply' : K → Bytes → Comp Q R Bytes) : Env M Leak Unit := do
  let some (k, pk) ← alone (hon mk) | pure ()
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  let o ← call (RG := Cli.Ans Leak) (.start 0 t xs)
  let o' ← call (RG := Cli.Ans Leak) (.start 0 t xs)
  let (some req, some req') := (o.2, o'.2) | pure ()
  let r ← alone (hon (reply k req))
  let r' ← alone (hon (reply' k req'))
  let _ ← call (RG := Cli.Ans Leak) (.finish 0 r)
  let _ ← call (RG := Cli.Ans Leak) (.finish 1 r')
  pure ()

/-- Some input has two different outputs. -/
def TwoValues (xs ys xs' ys' : List Bytes) : Prop :=
  ∃ x y y', (x, y) ∈ xs.zip ys ∧ (x, y') ∈ xs'.zip ys' ∧ y ≠ y'

open Classical in
noncomputable def twoValues (xs : List Bytes) (_ : K) (y : List Bytes × List Bytes) : Comp Q R Bool :=
  pure (decide (TwoValues xs y.2 xs y.1))

open Classical in
noncomputable def clashed : List Accepted → Bool
  | [a, b] => decide (a.ref = b.ref ∧ a.tag = b.tag ∧ TwoValues a.inputs a.outputs b.inputs b.outputs)
  | _ => false

theorem serve_answerTwice {lim : ℕ∞} (hl : 2 ≤ lim) (xs reply reply') :
    (fun o => clashed o.2.accepted) <$> serve (S.clients lim) (answerTwice (M := M) mk t xs reply reply') {}
      = hon (S.pairExp mk t xs xs reply reply' (twoValues xs) true) := by
  have h0 : ¬ lim ≤ (0 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  have h1 : ¬ lim ≤ (0 + 1 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  simp only [answerTwice, pairExp, loaded, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  simp only [ite_self, if_true, serve_bind, serve_call, serve_pure, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  congr 1; funext o'
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  rcases o' with ⟨l', _ | ⟨req', st'⟩⟩
  · rfl
  simp only [Option.map_some, serve_bind, serve_map, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind, serve_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext r
  congr 1; funext r'
  simp only [clients, List.cons_append, List.nil_append, List.getElem?_cons_zero, h0, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y
  rcases y with ⟨⟨l₁, y⟩, s₁⟩
  have h2 : ¬ lim ≤ (0 + if y.isSome then 0 else 1 : ℕ) := by split_ifs; exacts [h0, h1]
  simp only [List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, h2, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y'
  rcases y' with ⟨⟨l₂, y'⟩, s₂⟩
  rcases y with _ | y <;> rcases y' with _ | y'
  iterate 3 rfl
  exact congrArg Comp.pure (by simp [clashed])

theorem pairExp_le_uniqAdv {lim : ℕ∞} (hl : 2 ≤ lim) (xs reply reply') :
    M.run (hon (S.pairExp mk t xs xs reply reply' (twoValues xs) true)) true
      ≤ S.uniqAdv lim (answerTwice (M := M) mk t xs reply reply') := by
  rw [← serve_answerTwice S mk t hl, run_map', ← pr_true_eq, Privacy.Pr_map, uniqAdv]
  refine Privacy.Pr_mono _ fun o _ h => ?_
  generalize o.2.accepted = l at h
  unfold clashed at h
  split at h
  · rename_i a b
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨a, by simp, b, by simp, h1, h2, h3⟩
  · cases h

/-! ### The batch game -/

/-- Two worlds that swap the inputs of two sessions. It asks for the output of `x₀[i]`. -/
def answerSwap (x₀ x₁ : List Bytes) (i : ℕ) (reply reply' : K → Bytes → Comp Q R Bytes)
    (judge : K → Option Bytes → Comp Q R Bool) : M.Adv Batch (Batch.Ans Leak) Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let (_, some ref) ← call (RG := Batch.Ans Leak) (.load (.full pk none)) | pure false
  let o ← call (RG := Batch.Ans Leak) (.start ref t fun w => (0, if w = 1 then x₁ else x₀))
  let o' ← call (RG := Batch.Ans Leak) (.start ref t fun w => (0, if w = 1 then x₀ else x₁))
  let (some req, some req') := (o.2, o'.2) | pure false
  let r ← alone (hon (reply k req))
  let r' ← alone (hon (reply' k req'))
  let v ← call (RG := Batch.Ans Leak) (.finish 0 r)
  let v' ← call (RG := Batch.Ans Leak) (.finish 1 r')
  if v.2 && v'.2 then do
    let y ← call (RG := Batch.Ans Leak) (.reveal fun w => (if w = 1 then 1 else 0, i))
    alone (hon (judge k y))
  else pure false

theorem batch_answerSwap {lim : ℕ∞} (hl : 2 ≤ lim) {x₀ x₁} (hx : SameLengths x₀ x₁) {i} (hi : i < x₀.length)
    (reply reply' judge) (b : Bool) :
    S.withBatch lim 2 b.toNat (answerSwap (M := M) mk t x₀ x₁ i reply reply' judge)
      = M.run (hon (S.pairExp mk t x₀ x₁ reply reply' (fun k y => judge k y.1[i]?) b)) := by
  have h0 : ¬ lim ≤ (0 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  have h1 : ¬ lim ≤ (0 + 1 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  have hb : (b.toNat = 1) = (b = true) := by cases b <;> simp
  rw [withBatch, withClients]; congr 1
  simp only [answerSwap, pairExp, loaded, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [wrap_bind, wrap_call, batch, loadRef, Functor.map_map, serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  have hf : FairStart 2 [some (S.cref ck)] (S.cref ck) fun w => (0, if w = 1 then x₁ else x₀) := by
    intro w hw; refine ⟨rfl, ?_⟩; interval_cases w; exacts [rfl, hx.symm]
  have hf' : FairStart 2 [some (S.cref ck)] (S.cref ck) fun w => (0, if w = 1 then x₀ else x₁) := by
    intro w hw; refine ⟨rfl, ?_⟩; interval_cases w; exacts [rfl, hx]
  simp only [hf, hf', hb, wrap_bind, wrap_call, batch, not_true, if_false, serve_bind, serve_map, serve_call, serve_pure, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  congr 1; funext o'
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  rcases o' with ⟨l', _ | ⟨req', st'⟩⟩
  · rfl
  simp only [Option.map_some, wrap_bind, wrap_alone, wrap_call, batch, serve_bind, serve_map, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind, serve_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext r
  congr 1; funext r'
  simp only [clients, List.cons_append, List.nil_append, List.getElem?_cons_zero, h0, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y
  rcases y with ⟨⟨l₁, y⟩, s₁⟩
  have h2 : ¬ lim ≤ (0 + if y.isSome then 0 else 1 : ℕ) := by split_ifs; exacts [h0, h1]
  simp only [List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, h2, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y'
  rcases y' with ⟨⟨l₂, y'⟩, s₂⟩
  rcases y with _ | y
  · rfl
  rcases y' with _ | y'
  · rfl
  simp only [Option.isSome_some, Bool.and_self, if_true, wrap_bind, wrap_call, batch, pure_def, pure_bind', wrap_alone]
  rw [if_pos]
  · cases b <;> simp [inOrder, Functor.map_map]
  · intro w hw
    interval_cases w <;> simp [Ledger.place, hi]

/-- Two worlds that differ in the inputs of one session: `x₀[i]` is at position `j` of `x₁`. -/
def answerMoved (x₀ x₁ : List Bytes) (i j : ℕ) (reply : K → Bytes → Comp Q R Bytes)
    (judge : K → Option Bytes → Comp Q R Bool) : M.Adv Batch (Batch.Ans Leak) Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let (_, some ref) ← call (RG := Batch.Ans Leak) (.load (.full pk none)) | pure false
  let (_, some req) ← call (RG := Batch.Ans Leak) (.start ref t fun w => (0, if w = 1 then x₁ else x₀))
    | pure false
  let r ← alone (hon (reply k req))
  let v ← call (RG := Batch.Ans Leak) (.finish 0 r)
  if v.2 then do
    let y ← call (RG := Batch.Ans Leak) (.reveal fun w => (0, if w = 1 then j else i))
    alone (hon (judge k y))
  else pure false

/-- One session, and a judgement on its outputs. -/
def oneExp (xs : List Bytes) (reply : K → Bytes → Comp Q R Bytes)
    (judge : K → List Bytes → Comp Q R Bool) : Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let (_, some (req, st)) ← S.blind ck t xs | pure false
  let r ← reply k req
  let y ← S.finalize st r
  y.1.2.elim (pure false) (judge k)

theorem batch_answerMoved {lim : ℕ∞} (hl : lim ≠ 0) {x₀ x₁} (hx : SameLengths x₀ x₁) {i j}
    (hi : i < x₀.length) (hj : x₁[j]? = x₀[i]?) (reply judge) (b : Bool) :
    S.withBatch lim 2 b.toNat (answerMoved (M := M) mk t x₀ x₁ i j reply judge)
      = M.run (hon (S.oneExp mk t (if b then x₁ else x₀) reply fun k y => judge k y[if b then j else i]?)) := by
  have hb : (b.toNat = 1) = (b = true) := by cases b <;> simp
  rw [withBatch, withClients]; congr 1
  simp only [answerMoved, oneExp, loaded, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [wrap_bind, wrap_call, batch, loadRef, Functor.map_map, serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  have hf : FairStart 2 [some (S.cref ck)] (S.cref ck) fun w => (0, if w = 1 then x₁ else x₀) := by
    intro w hw; refine ⟨rfl, ?_⟩; interval_cases w; exacts [rfl, hx.symm]
  simp only [hf, hb, wrap_bind, wrap_call, batch, not_true, if_false, serve_bind, serve_map, serve_call, serve_pure, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  simp only [Option.map_some, wrap_bind, wrap_alone, wrap_call, batch, serve_bind, serve_map, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind, serve_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext r
  simp only [clients, List.getElem?_cons_zero, Nat.cast_zero, nonpos_iff_eq_zero, hl, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y
  rcases y with ⟨⟨l₁, _ | y⟩, s₁⟩
  · rfl
  simp only [Option.isSome_some, if_true, wrap_bind, wrap_call, batch, pure_def, pure_bind', wrap_alone]
  rw [if_pos]
  · cases b <;> simp [Functor.map_map]
  · intro w hw
    interval_cases w <;> simp [Ledger.place, hi, hj]

/-! ### UNLINK -/

/-- Two sessions with `n` inputs each; the challenge is on place `i` of each. It names the second
session if `judge` accepts the token shown first. -/
def answerUnlink (c : Bytes) (n i : ℕ) (reply reply' : K → Bytes → Comp Q R Bytes)
    (judge : K → Token → Comp Q R Bool) : M.Adv Unlink (Unlink.Ans Leak) ℕ := do
  let some (k, pk) ← alone (hon mk) | pure 0
  let (_, some _) ← call (RG := Unlink.Ans Leak) (.load (.full pk none)) | pure 0
  let o ← call (RG := Unlink.Ans Leak) (.start 0 t c)
  let o' ← call (RG := Unlink.Ans Leak) (.start 0 t c)
  let (some req, some req') := (o.2, o'.2) | pure 0
  let r ← alone (hon (reply k req))
  let r' ← alone (hon (reply' k req'))
  let v ← call (RG := Unlink.Ans Leak) (.finish 0 r)
  let v' ← call (RG := Unlink.Ans Leak) (.finish 1 r')
  if v.2 && v'.2 then do
    let ts ← call (RG := Unlink.Ans Leak) (.challenge i [n + i])
    (fun b => if b then n + i else i) <$> alone (hon (judge k (ts.headD default)))
  else pure 0

noncomputable def unlinkExp (D : PMF Bytes) (n i : ℕ) (reply reply' : K → Bytes → Comp Q R Bytes)
    (judge : K → Token → Comp Q R Bool) : Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let xs ← coin (draws D n)
  let o ← S.blind ck t xs
  let xs' ← coin (draws D n)
  let o' ← S.blind ck t xs'
  let (some (req, st), some (req', st')) := (o.2, o'.2) | pure false
  let r ← reply k req
  let r' ← reply' k req'
  let y ← S.finalize st r
  let y' ← S.finalize st' r'
  let (some y, some y') := (y.1.2, y'.1.2) | pure false
  let p ← coin (pick i [n + i])
  (fun b => decide (p.1 = if b then n + i else i)) <$> judge k (Issued.token
    { sessions := [(default, xs), (default, xs')]
      outs := Function.update (Function.update (fun _ => none) 0 (some y)) 1 (some y') } n p.1)

theorem token_head {h h' : Head} (xs xs' refs outs n p) :
    Issued.token { refs := refs, sessions := [(h, xs), (h', xs')], outs := outs } n p =
      Issued.token { sessions := [(default, xs), (default, xs')], outs := outs } n p := by
  simp only [Issued.token]
  rcases p / n with _ | _ | m <;> rfl

theorem unlinkProb_answerUnlink {lim : ℕ∞} (hl : 2 ≤ lim) (D c) {i} (hi : i < S.nOut) (reply reply' judge) :
    S.unlinkProb lim (fun _ => D) 2 (answerUnlink (M := M) mk t c S.nOut i reply reply' judge)
      = M.run (hon (S.unlinkExp mk t D S.nOut i reply reply' judge)) true := by
  have h0 : ¬ lim ≤ (0 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  have h1 : ¬ lim ≤ (0 + 1 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  rw [unlinkProb, withClients]; congr 2
  simp only [answerUnlink, unlinkExp, loaded, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [wrap_bind, wrap_call, unlink, loadRef, Functor.map_map, serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  simp only [wrap_bind, wrap_call, unlink, serve_bind, serve_map, serve_call, serve_coin, hon_coin, serve_pure, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext xs
  congr 1; funext o
  congr 1; funext xs'
  congr 1; funext o'
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  rcases o' with ⟨l', _ | ⟨req', st'⟩⟩
  · rfl
  simp only [Option.map_some, wrap_bind, wrap_alone, wrap_call, unlink, serve_bind, serve_map, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind, serve_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext r
  congr 1; funext r'
  simp only [clients, List.cons_append, List.nil_append, List.getElem?_cons_zero, h0, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y
  rcases y with ⟨⟨l₁, y⟩, s₁⟩
  have h2 : ¬ lim ≤ (0 + if y.isSome then 0 else 1 : ℕ) := by split_ifs; exacts [h0, h1]
  simp only [List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, h2, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y'
  rcases y' with ⟨⟨l₂, y'⟩, s₂⟩
  rcases y with _ | y
  · cases y' <;> rfl
  rcases y' with _ | y'
  · rfl
  simp only [Option.isSome_some, Bool.and_self, if_true, wrap_bind, wrap_call, unlink]
  have e0 : i / S.nOut = 0 := Nat.div_eq_of_lt hi
  have e1 : (S.nOut + i) / S.nOut = 1 := by rw [Nat.add_div_left _ (by omega), e0]
  rw [if_neg (not_not.2 ?_)]
  · simp [Functor.map_map, token_head]
  · refine ⟨rfl, le_rfl, by simp; omega, ?_⟩
    simp [Issued.Open, Issued.head, e0, e1]

end Scheme
end Sylvanite.Final
