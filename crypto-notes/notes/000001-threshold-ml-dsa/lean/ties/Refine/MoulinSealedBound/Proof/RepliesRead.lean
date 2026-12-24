import Refine.MoulinSealedBound.Proof.BatchDefs
/-! # A reply that passes the outer tests, as the process reads and takes it -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Moulin.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Moulin.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {y inner : Bytes} {row : List Dig}
theorem flat_len (row : List Dig) : (row.flatMap List.ofFn).length = 64 * row.length := by
  induction row with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]; omega
theorem block_row : ∀ (row : List Dig) (p : ℕ) (h : p < row.length), block 64 (row.flatMap List.ofFn) p = row[p]
  | x :: l, 0, _ => funext fun k => by
    simp only [block, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  | x :: l, p + 1, h => by
    rw [List.getElem_cons_succ, ← block_row l p (by simpa using h)]
    funext k
    simp only [block, List.flatMap_cons]
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]; congr 1; simp; omega
theorem rows_back (row : List Dig) : (List.range row.length).map (block 64 (row.flatMap List.ofFn)) = row :=
  List.ext_getElem (by simp) fun p h h' => by rw [List.getElem_map, List.getElem_range, block_row row p h']
/-- The list of hashes as the process reads it. -/
def listing (a : Proc G) (inner : Bytes) (row : List Dig) : Listing G :=
  ⟨fun j => row.getD (((taggers a.t a.depth).sort (· ≤ ·)).idxOf j) 0, (unframe inner).1, row⟩
/-- The stream of the audit. -/
def auditFor (F : Fixed G V) (a : Proc G) (c : Bytes) : MoulinMajority.Stream := if a.depth = 2 then F.point (.audit a.rid (F.D.wire.word a.t c)) else 0
theorem reads_passes (h : F.Passes a y inner row) (hr : ready a.memory = false) (l : Shares G) : F.runs (a.reads F.i F.D l (.reply y)) =
    let c := unframe inner
    if a.depth = 0 then (match F.D.wire.nonces a.t c.1, c.2 with | some u, [] => .first u (listing a inner row) | _, _ => .drop) else
    match F.D.wire.common a.t a.depth a.rid (F.auditFor a c.1) c.1, F.D.wire.own a.t a.depth F.i (lastEntry F.i a.memory) c.2 with
    | some r, some x => .reply r x.1 x.2 (F.dueAt a) (listing a inner row) (c.2 ++ (F.dueAt a).elim [] List.ofFn)
    | _, _ => .drop := by
  have hs : ((taggers a.t a.depth).sort (· ≤ ·)).length = row.length := by rw [Finset.length_sort, h.count]
  have hm : ((F.dueAt a).elim [] List.ofFn).length = if a.depth ≤ 1 then 0 else 48 := by unfold dueAt; split <;> simp
  have hd : (if (if a.depth ≤ 1 then 0 else 48) = 0 then none else some (block 48 ((F.dueAt a).elim [] List.ofFn) 0)) = F.dueAt a := by
    unfold dueAt; split
    · rfl
    · rw [if_neg (by omega)]; exact congrArg some (funext fun k => by
        simp only [block, Option.elim, Nat.mul_zero, Nat.zero_add]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  have ln := congrArg List.length h.whole
  simp only [List.length_append, flat_len, hm] at ln
  generalize hM : (if a.depth ≤ 1 then 0 else 48) = m at hm hd ln
  have e0 : y.length - 64 * row.length - m = inner.length := by omega
  have e1 : y.take inner.length = inner := by rw [h.whole, List.append_assoc, List.take_left]
  have e2 : (y.drop inner.length).take m = (F.dueAt a).elim [] List.ofFn := by rw [h.whole, List.append_assoc, List.drop_left, ← hm, List.take_left]
  have e3 : y.drop (inner.length + m) = row.flatMap List.ofFn := by rw [h.whole, ← hm, ← List.length_append, List.drop_left]
  simp only [Proc.reads, hr, Bool.false_eq_true, if_false, hM, hs, e0, e1, e2, e3, rows_back, hd]
  rw [if_neg (by omega)]
  split
  · rfl
  · have e4 : y.take (y.length - 64 * ((taggers a.t a.depth).sort (· ≤ ·)).length - if a.depth ≤ 1 then 0 else 48) = inner := by rw [hs, hM, e0, e1]
    rw [e4]; unfold auditFor; split <;> rfl
/-- The next hash, and the inner step on a reply. -/
def nextHash (F : Fixed G V) (a : Proc G) (inner : Bytes) (row : List Dig) : Dig := F.point (.hash (.view a.th (unframe inner).1 row))
def stepped (F : Fixed G V) (a : Proc G) (r : Broadcast G) (h : Bool → Party G → Vals) (tags : Party G → Sessions.Mac) : Sessions.Out G × Memory G :=
  Hop.eval (F.answers a.rid a.th (faceOf a.memory 0))
    (Sessions.step (V := V) F.D.level F.i F.store.1 (F.runs (a.coins F.i r.sid)) a.memory 0 (.inr (.reply r h tags)))
theorem runs_reply (h : F.Passes a y inner row) (d0 : a.depth ≠ 0) (r : Broadcast G) (hr : r.request.1 = []) (u tags) :
    F.runs (a.reply F.i F.D F.store.1 r u tags (F.dueAt a) (listing a inner row) ((unframe inner).2 ++ (F.dueAt a).elim [] List.ofFn)) =
    let th := F.nextHash a inner row; let z := F.stepped a r u tags; let b : Proc G := { a with th := th, past := r :: a.past, memory := z.2 }
    match z.1.1 with
    | .sent m => let last := F.i ∉ a.t.signers ∧ commits z.2
      some (.sealed (F.asks (.close .view th (taggers b.t b.depth) last
        (b.bytes F.i F.D m (F.asks (.seeds a.source a.first)) (F.tagsFor th (faceOf z.2 0) (.sent m))))), { b with live := ¬ last })
    | .complaint j => some (.complaint j, { b with live := false })
    | _ => some (.nothing, if ready z.2 then b else { b with live := false }) := by
  have due : F.runs (if a.depth = 1 then pure (F.dueAt a).isNone else (F.dueAt a).elim (pure false) fun y => want (.due a.th (taggers a.t a.depth) y)) = true := by
    unfold dueAt; split
    · next e => rw [if_pos e.le]; rfl
    · rw [if_neg (by omega)]; show F.asks _ = _; rw [asks_due]; simp
  unfold Proc.reply
  have jp {β : Type} (c : Prop) [Decidable c] (p q : Steps G Bool) (f : Bool → Steps G β) :
      F.runs (if c then p >>= f else q >>= f) = F.runs (f (F.runs (if c then p else q))) := by split <;> exact runs_bind ..
  rw [runs_bind, runs_want, asks_hash, runs_ite]
  refine (if_neg fun u => u h.own).trans ((jp _ _ _ _).trans ?_)
  rw [due]
  refine (runs_ite ..).trans ((if_neg (by simp [hr])).trans ?_)
  rw [runs_bind, runs_bind, runs_bind, runs_inner]
  unfold stepped
  generalize Hop.eval (F.answers a.rid a.th (faceOf a.memory 0)) _ = z
  obtain ⟨⟨w, v⟩, m⟩ := z
  cases w <;> first | rfl | (dsimp only; split <;> rfl)
end Fixed
end Refine.MoulinSealedBound
