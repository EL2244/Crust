import MoulinHelped.Sealed.OnBytes.Witness.RunSizes
import MoulinHelped.Sealed.OnBytes.Witness.RunAsks
import MoulinHelped.Proof.LinkCoreAll
/-! # The steps of one process in the run on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinHelped.Witness (servedW servedLog EveryL)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type}

/-- The bytes of reply n + 1. -/
def replyBytes (key : KeyInfo) (b : Sit → Message Tri) (n : ℕ) (j : Sit) : Bytes :=
  framed (tb key) (rd key n) b j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192
theorem reads_cut (Q : Quiet g h T) (ht : a.t = tb key) (hd : a.depth = n) (hr : ¬ ready a.memory) (c : Bytes) {x y} (hc : unframe c = (x, y)) : ∃ row,
    let z := eval (asks g j) (a.reads j N.form l (.reply (c ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
    (∀ u, n = 0 → N.wire.nonces (tb key) x = some u → y = [] → z = .first u ⟨0, x, row⟩) ∧
    ∀ r v, n ≠ 0 → N.wire.common (tb key) n a.rid 0 x = some r → N.wire.own (tb key) n j (lastEntry j a.memory) y = some v →
      z = .reply r v.1 v.2 (if n ≤ 1 then none else some 0) ⟨0, x, row⟩ (y ++ zeros (if n ≤ 1 then 0 else 48)) := by
  have s3 : ((univ : Finset Sit).sort (· ≤ ·)).length = 3 := by rw [length_sort]; rfl
  generalize hm : (if n ≤ 1 then 0 else 48) = m
  have ln : (c ++ zeros m ++ zeros 192).length = c.length + m + 192 := by simp only [zeros, List.length_append, List.length_replicate]
  have e1 : (c ++ zeros m ++ zeros 192).take c.length = c := by rw [List.append_assoc, List.take_left]
  have e2 : ((c ++ zeros m ++ zeros 192).drop c.length).take m = zeros m := by
    rw [List.append_assoc, List.drop_left, List.take_left' (show (zeros m).length = m from List.length_replicate ..)]
  have e3 : (c ++ zeros m ++ zeros 192).drop (c.length + m) = zeros 192 := List.drop_left' (by simp only [zeros, List.length_append, List.length_replicate])
  have e4 (i : ℕ) : ((List.range 3).map (block 64 (zeros 192))).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (List.range 3)[i]? <;> simp [block_zero]
  have e5 : (if m = 0 then none else some (0 : Mark)) = if n ≤ 1 then none else some 0 := by subst hm; split_ifs <;> simp_all
  refine ⟨(List.range 3).map (block 64 (zeros 192)), ?_⟩
  simp only [Proc.reads, if_neg hr, ht, hd, taggers_all, hm, s3, ln]
  rw [if_neg (by omega), show c.length + m + 192 - 64 * 3 - m = c.length by omega, e1, e2, e3, hc]
  simp only [e4, block_zero, e5, show N.form.wire = N.wire from rfl]
  refine ⟨fun u z a b => ?_, fun r v z a b => ?_⟩
  · rw [if_pos z, eval_pure, a, b]; rfl
  · rw [if_neg z]
    by_cases u : n = 2
    · rw [if_pos u, eval_bind, ev_want, show asks g j (.pub (.audit _ _)) = (0 : Stream) from Q.audit .., eval_pure, a, b]; rfl
    · rw [if_neg u, eval_bind, eval_pure, eval_pure, a, b]; rfl
/-- A later reply is read as the values of the messages b. -/
theorem reads_reply (Q : Quiet g h T) (R : Reads N key) (ht : a.t = tb key) (hd : a.depth = n) (hr : ¬ ready a.memory) (h1 : 1 ≤ n) (h19 : n < 19)
    {b : Sit → Message Tri} (he : lastEntry j a.memory = (b j).entry j) : ∃ r c row own, ByteMove.Two.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] ∧
    eval (asks g j) (a.reads j N.form l (.reply (replyBytes key b n j))) =
      .reply r (handOf (tb key) (rd key n) b j) 0 (if n ≤ 1 then none else some 0) ⟨0, c, row⟩ own := by
  obtain ⟨row, -, e⟩ := reads_cut (N := N) (j := j) (l := l) Q ht hd hr _ (R.frame n b j h19)
  obtain ⟨r, er, fits, rq⟩ := R.common n b a.rid h1 h19
  exact ⟨r, _, row, _, fits, rq, e r (handOf (tb key) (rd key n) b j, 0) (by omega) er (by rw [he]; exact R.own n b j h1 h19)⟩
variable (key j) in
/-- The sealed answer to reply n + 1 holds the body of b. -/
def Holds (n : ℕ) (b : Message Tri) (w : Closed) : Prop :=
  ∃ u, w.1.flatMap List.ofFn ++ w.2.1.flatMap List.ofFn ++ w.2.2 = zeros 144 ++ body (linkAt (tb key) (n + 1) j) b u 0
/-- A reply whose hash and sum pass reaches the inner step. -/
theorem reply_eq (Q : Quiet g h T) (home : key.committee = 0) (ht : a.t = tb key) (hd : a.depth = n) (hp : a.past.length + 1 = n) (lv : a.live = true) {r : Broadcast Tri} {handed c row own}
    (rq : r.request.1 = []) {y : Out Tri × Memory Tri}
    (e : eval (needed N g j a.rid a.th (faceOf a.memory 0)) (Sessions.step (V := Unit) N.form.level j l 0 a.memory 0 (.inr (.reply r handed 0))) = y) :
    let a' := { a with th := 0, past := r :: a.past, memory := y.2 }
    let z := eval (asks g j) (a.reply j N.form l r handed 0 (if n ≤ 1 then none else some 0) ⟨0, c, row⟩ own)
    (∀ b, y.1.1 = .sent b → n < 18 → Covers N j (faceOf y.2 0) b → (n = 2 → ∀ c : Fin 64, (b.seeds c).isSome ↔ c.val < 4) →
      ∃ w, z = some (.sealed w, a') ∧ Holds key j n b w) ∧ (y.1.1 = .quiet → z = eval (asks g j) (a'.deposit j N.form)) := by
  intro a' z
  have h1 : 1 ≤ n := by omega
  obtain ⟨tags, ei, tz⟩ := inner_eq (N := N) (j := j) (l := l) (a := a) Q 0 a.th 0 0 (.inr (.reply r handed 0))
  rw [e] at ei tz
  have go : z = eval (asks g j) (match y.1.1 with
      | .sent b => do
        let last := j ∉ a'.t.holders ∧ commits a'.memory
        let z ← want (.close .view 0 (taggers a'.t a'.depth) last (a'.bytes j N.form b (← want (.seeds a'.source a'.first)) tags))
        pure (some (.sealed z, { a' with live := ¬ last }))
      | .complaint i => a'.drop (.complaint i)
      | _ => a'.deposit j N.form) := by
    simp only [z]
    unfold Proc.reply
    rw [eval_bind, ev_want, asks_hash Q, if_neg (fun u => u rfl)]
    dsimp only
    by_cases u : n = 1
    · rw [if_pos (hd.trans u), if_pos u.le, eval_bind, eval_pure, if_neg (by simp [rq]), eval_bind, ev_want, asks_hash Q, eval_bind, coins_zero Q, eval_bind, ei]
      obtain ⟨⟨w, _⟩, _⟩ := y; cases w <;> rfl
    · rw [if_neg (hd ▸ u), if_neg (by omega), eval_bind, Option.elim_some, ev_want, asks_due Q, if_neg (by simp [rq]), eval_bind, ev_want, asks_hash Q, eval_bind,
        coins_zero Q, eval_bind, ei]
      obtain ⟨⟨w, _⟩, _⟩ := y; cases w <;> rfl
  refine ⟨fun b u lt cv sd => ?_, fun u => ?_⟩
  · have nl : ¬ (j ∉ a'.t.holders ∧ commits a'.memory = true) := fun u => u.1 (by rw [show a'.t = tb key from ht]; exact mem_univ _)
    rw [go, u]
    simp only [eval_bind, eval_pure, nl, not_false_eq_true, decide_true]
    refine ⟨_, congrArg (fun x => some (_, { a' with live := x })) lv.symm, ?_⟩
    obtain ⟨u, eu⟩ := code_eq (N := N) (j := j) (past := r :: a.past) home (by simp) (by rw [List.length_cons]; omega) b (asks g j (.seeds a.source a.first)) (tz b u cv)
      fun v => sd (by rw [List.length_cons] at v; omega)
    rw [List.length_cons, hp] at eu
    refine ⟨u, ?_⟩
    rw [← eu, ev_want, decide_eq_false nl, show taggers a'.t a'.depth = univ by rw [show a'.t = tb key from ht, taggers_all]]
    refine (asks_close Q ..).trans (congrArg (zeros 144 ++ ·) ?_)
    unfold Proc.bytes
    rw [show a'.t = tb key from ht]; rfl
  · rw [go, u]
end MoulinHelped.Sealed.OnBytes.Run
