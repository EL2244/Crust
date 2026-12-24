import MoulinMajority.Sealed.OnBytes.Witness.RunSizes
import MoulinMajority.Sealed.Witness.Batch
import MoulinMajority.Proof.LinkCoreAll
/-! # The steps of one process in the run on bytes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinMajority.ByteMove.Run.Sign (wf Wv)
open MoulinMajority.Witness (tb servedW servedLog EveryL)
open MoulinMajority.Sealed.Seen (eval_mem eval_mapM eval_send eval_asked served_same)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {h : Oracles} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {β : Type}

variable (g j) in
/-- The answers to party j, whose pair keys and hedge are 0. -/
def asks (x : Want Tri) : x.Ans := eval g (x.real j (fun _ => 0) 0)
variable (N g j) in
def needed (rid old : Dig) (f : Face Tri) (x : Need Tri) : x.Ans := eval (asks g j) (needs j N.form rid old f x)
theorem ev_want (w : (x : Want Tri) → x.Ans) (x : Want Tri) : eval w (want x) = w x := rfl
theorem asks_hash (Q : Quiet g h T) (x) : asks g j (.hash x) = (0 : Dig) := Q.hash _
theorem total_zero : ∀ l : List Sit, total (l.map fun _ => (0 : Mark)) = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, total, List.foldr_cons, show List.foldr _ 0 _ = total _ from rfl, total_zero l]; rfl
theorem asks_due (Q : Quiet g h T) (v s) : asks g j (.due v s 0) = true := by
  unfold asks Want.real
  rw [eval_map, eval_mapM]
  exact decide_eq_true ((total_zero _).symm.trans (congrArg total (List.map_congr_left fun i _ => (Q.mark 0 .view i j v).symm)))
variable (N j) in
/-- The tags on the message b cover bytes. -/
def Covers (f : Face Tri) (b : Message Tri) : Prop := j ∈ f.echo → ∀ i ≠ j, Spelt (N.wire.said f j (b.entry i))
theorem inner_eq (Q : Quiet g h T) (c old new k x) : let y := Hop.eval (needed N g j a.rid old (faceOf a.memory k)) (Sessions.step N.form.level j l c a.memory k x)
    ∃ tags, eval (asks g j) (a.inner j N.form l c old new k x) = ((y.1.1, tags), y.2) ∧ ∀ b, y.1.1 = .sent b → Covers N j (faceOf y.2 k) b → ∀ i ≠ j, tags i = 0 := by
  intro y
  unfold Proc.inner
  rw [eval_bind, eval_via]
  rw [show Hop.eval (fun z => Hop.eval (asks g j) (needs j N.form a.rid old (faceOf a.memory k) z)) (Sessions.step N.form.level j l c a.memory k x) = y from rfl]
  clear_value y
  dsimp only
  split
  · rename_i b e
    split_ifs with u
    · refine ⟨_, (eval_bind ..).trans rfl, fun b' e' cv i ne => ?_⟩
      cases e.symm.trans e'
      obtain ⟨p, q, s, c, d⟩ := cv u i ne
      rw [eval_each]
      show g (.inr (.keyed 0 (.echo j i new (N.wire.said (faceOf y.2 k) j (b.entry i))))) = _
      rw [s]; exact Q.echo _ _ _ _ _ _ c d
    · exact ⟨_, (eval_bind ..).trans rfl, fun _ _ _ _ _ => rfl⟩
  · exact ⟨_, (eval_bind ..).trans rfl, fun _ _ _ _ _ => rfl⟩
theorem asks_close (Q : Quiet g h T) (v m) : let z := asks g j (.close .view v univ false m)
    z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2 = zeros 144 ++ m := by
  have two : (others (univ : Finset Sit) j).length = 2 := by rw [others, length_sort, card_erase_of_mem (mem_univ j)]; rfl
  have a : eval g ((others univ j).mapM fun i => at' (.keyed ((fun _ => 0) i) (.mark .view j i v))) = List.replicate 2 (0 : Mark) := by
    rw [eval_mapM, ← two, ← List.map_const']; exact List.map_congr_left fun i _ => Q.mark ..
  unfold asks Want.real
  simp only [eval_bind, a, Bool.false_eq_true, if_false, eval_pure]
  rw [show eval g (at' (.cover ..)) = (0 : Stream) from Q.cover .., show under 0 (List.replicate 48 0 ++ m) = List.replicate 48 0 ++ m from
    List.ext_getElem (by simp [under]) fun k _ _ => by
      refine Fin.ext ?_
      simp only [under, List.getElem_mapIdx, ByteMove.Run.Walk.nth_zero, Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.xor_zero], ← List.append_assoc]
  exact congrArg (· ++ m) (by decide +kernel)
/-- The tests on an inner reply pass. -/
theorem heard (Q : Quiet g h T) {O P : Type} {R : P → Type} {t late} {x : MoulinMajority.Run Tri O O P R β} {r handed k s b rid old f} (hw : x.wait = some k)
    (hl : x.log.head? = some (s, b)) (e) (he : e = if s.spread then handed false else r.list) (own : s.lists → e x.party = b.entry x.party)
    (ok : ∀ i ∈ s.echo.erase x.party, Spelt (N.wire.said f i (e i))) :
    eval (needed N g j rid old f) (hear t late x r handed 0) = some (.inr (k r e)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← he, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun i m u => ?_]
  · rfl
  obtain ⟨y, z, e', c, d⟩ := ok i m
  have : needed N g j rid old f (.check t i late x.transcript.past (e i) 0) = true := by
    show decide ((0 : Mac) = g (.inr (.keyed 0 (.echo i j old (N.wire.said f i (e i)))))) = true
    rw [e', Q.echo _ _ _ _ _ _ c d]; exact decide_eq_true rfl
  simp only [eval_call, Pi.zero_apply] at u
  rw [this] at u; cases u
theorem proceed_eq (Q : Quiet g h T) {rid old f t} (x : Phase Tri) (p) : eval (needed N g j rid old f) (proceed t x p) =
    eval (needed N g j rid old f) (send t true x (servedW h p).2) := by
  rw [proceed, eval_bind, eval_asked, show (fun z => needed N g j rid old f (.ora z)) = h from funext Q.ora]
theorem block_zero (m k p : ℕ) : block m (zeros k) p = 0 := by
  funext i; simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem taggers_all (d) : taggers (tb key) d = univ := by unfold taggers; split_ifs <;> rfl
theorem coins_zero (Q : Quiet g h T) (salt) : eval (asks g j) (a.coins j salt) = 0 := by
  unfold Proc.coins; split_ifs
  · rw [eval_bind, eval_map, eval_each]; funext i c; rw [eval_map]; exact Q.dither ..
  · rfl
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
    {b : Sit → Message Tri} (he : lastEntry j a.memory = (b j).entry j) : ∃ r c row own, ByteMove.Run.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] ∧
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
      ∃ w, z = some (.sealed w, a') ∧ Holds key j n b w) ∧ (y.1.1 = .quiet → ready y.2 → z = some (.nothing, a')) := by
  intro a' z
  have h1 : 1 ≤ n := by omega
  obtain ⟨tags, ei, tz⟩ := inner_eq (N := N) (j := j) (l := l) (a := a) Q 0 a.th 0 0 (.inr (.reply r handed 0))
  rw [e] at ei tz
  have go : z = eval (asks g j) (match y.1.1 with
      | .sent b => do
        let last := j ∉ a'.t.signers ∧ commits a'.memory
        let z ← want (.close .view 0 (taggers a'.t a'.depth) last (a'.bytes j N.form b (← want (.seeds a'.source a'.first)) tags))
        pure (some (.sealed z, { a' with live := ¬ last }))
      | .complaint i => a'.drop (.complaint i)
      | _ => if ready a'.memory then pure (some (.nothing, a')) else a'.drop .nothing) := by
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
  refine ⟨fun b u lt cv sd => ?_, fun u v => ?_⟩
  · have nl : ¬ (j ∉ a'.t.signers ∧ commits a'.memory = true) := fun u => u.1 (by rw [show a'.t = tb key from ht]; exact mem_univ _)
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
  · rw [go, u]; dsimp only; rw [if_pos v]; rfl
end MoulinMajority.Sealed.OnBytes.Run
