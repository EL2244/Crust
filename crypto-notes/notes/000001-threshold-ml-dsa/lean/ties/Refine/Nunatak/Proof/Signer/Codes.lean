import Refine.Nunatak.Proof.Signer.CodesBody
/-! # The next body and the transcript as bytes -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
variable {S : Setup} {I : In} {P : Got} {st : St}
namespace Form

/-! ## The model's next body is normal -/

theorem leaves_bind {α β : Type} {Q : α → Prop} {Q' : β → Prop} {p : Ask gfField etaMac α} {f : α → Ask gfField etaMac β}
    (h : Leaves Q p) (hf : ∀ a, Q a → Leaves Q' (f a)) : Leaves Q' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_true {α : Type} (p : Ask gfField etaMac α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_mono {α : Type} {Q Q' : α → Prop} {p : Ask gfField etaMac α} (h : Leaves Q p) (i : ∀ a, Q a → Q' a) :
    Leaves Q' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_ite {α : Type} {Q : α → Prop} {c : Prop} [Decidable c] {p q : Ask gfField etaMac α} (hp : Leaves Q p)
    (hq : Leaves Q q) : Leaves Q (if c then p else q) := by split <;> assumption
theorem leaves_val {α : Type} {Q : α → Prop} {p : Ask gfField etaMac α} (h : Leaves Q p) (ans) : Q (val ans p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _)
  | ask x k ih => exact ih _ (h _)
theorem filter_range (a b n : ℕ) : (List.range n).filter (fun o => a ≤ o ∧ o ≤ b) = List.range' a (min n (b + 1) - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : a ≤ n ∧ n ≤ b
    · rw [List.filter_cons_of_pos (by simpa using h), show min (n + 1) (b + 1) - a = min n (b + 1) - a + 1 by omega,
        List.range'_concat, List.filter_nil]
      congr 2; omega
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.append_nil]
      congr 1; omega
theorem foldl_snoc {α β : Type} (g : List α → β → α) (os : List β) (init : List α) : ∃ l,
    os.foldl (fun acc o => acc ++ [g acc o]) init = init ++ l ∧ List.Forall₂ (fun h o => ∃ s, h = g s o) l os := by
  induction os generalizing init with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons o os ih =>
    obtain ⟨l, e, h⟩ := ih (init ++ [g init o])
    exact ⟨g init o :: l, by simpa using e, .cons ⟨init, rfl⟩ h⟩
theorem myHalf_normal (o : ℕ) : NormalHalf I.rq.plan o (I.myHalf P st o) := fun k c n => by
  have e : sideAt I.rq.plan o = if o < I.nonceOpenings then .nonce else .commit := rfl
  rw [e] at n
  unfold Inputs.myHalf
  by_cases a : o < I.nonceOpenings
  · simp only [a, if_true] at n ⊢
    split_ifs with x y
    exacts [rfl, absurd ⟨Nat.not_le.1 x, y⟩ n, rfl]
  · simp only [a, if_false] at n ⊢
    exact if_pos (Nat.not_lt.1 fun x => n ⟨x, c.isLt⟩)
theorem nextHalves_normal : (nextHalves I P st).length ≤ 31 ∧
    ∀ i, ∀ h ∈ (nextHalves I P st)[i]?, NormalHalf I.rq.plan (mineN st + i) h := by
  obtain ⟨l, e, f⟩ := foldl_snoc (fun acc o => I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o)
    ((List.range I.total).filter fun o => mineN st ≤ o ∧ o ≤ theirsN st) []
  rw [show nextHalves I P st = l from e]
  rw [filter_range] at f
  have n := f.length_eq
  rw [List.length_range'] at n
  refine ⟨by have := total_le (I := I); omega, fun i h hh => ?_⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  obtain ⟨s, w⟩ := (List.forall₂_iff_get.1 f).2 i lt (by simpa [n] using lt)
  simp only [List.get_eq_getElem, List.getElem_range', one_mul] at w
  exact w ▸ myHalf_normal _
theorem firstTables_sum : (I.firstTables P st).1.sum = signerSlots I.rq.plan := by
  have := Facts.lane_shape _ _ (Facts.families_shaped (I.loc P st) I.me 0 0 0).2.2.1 I.rq.plan.fresh
    I.rq.plan.attempts.length 0 (by norm_num)
  refine (congrArg List.sum this).trans ?_
  rw [Facts.laneShape_sum, Facts.signerShape_sums.1, Facts.signerShape_sums.2, signerSlots]; omega
theorem nextBody_normal : Leaves (fun b => Normal I.rq.plan (atMine I st) b ∧ b.halves.length ≤ 31 ∧
    (b.level.isSome → levelsOut st < 5)) (I.nextBody P st) := by
  obtain ⟨h₁, h₂⟩ := nextHalves_normal (I := I) (P := P) (st := st)
  refine leaves_bind (leaves_true _) fun gs _ => leaves_bind (leaves_true _) fun first _ => leaves_bind
    (Q := fun o => ∀ v ∈ o, levelsOut st < 5 ∧ ∀ i : Fin 128, levelCount I.rq.plan (levelsOut st) ≤ i.val → v i = 0) ?_
    fun level h => ?_
  · split
    · rename_i e
      refine leaves_bind (Q := fun v => ∀ i : Fin 128, levelCount I.rq.plan (levelsOut st) ≤ i.val → v i = 0)
        (leaves_bind (leaves_true _) fun w _ i hi => if_neg ?_) fun v hv => by rintro _ ⟨⟩; exact ⟨e.1, hv⟩
      rw [firstTables_sum]
      simp only [Nat.mod_eq_of_lt e.1]; exact Nat.not_lt.2 hi
    · rintro _ ⟨⟩
  · have n (t) (c) : Normal I.rq.plan (atMine I st) ⟨first, nextHalves I P st, c, level, t⟩ ∧
        (nextHalves I P st).length ≤ 31 ∧ (level.isSome → levelsOut st < 5) :=
      ⟨⟨h₁.trans_lt (by norm_num), h₂, fun v hv => (h v hv).2⟩, h₁, fun u =>
        (h _ (Option.some_get u).symm).1⟩
    exact leaves_ite (fun _ => n _ _) (n _ _)

/-! ## Transcripts -/

/-- The bytes of bodies in turn, a for the first sender's place and a' for the other's. -/
def walk (p : Plan) : At → At → List (Body gfField) → Bytes
  | _, _, [] => []
  | a, a', b :: bs => bodyBytes gfEnc p a b ++ walk p a' (a.next b) bs
theorem foldl_walk (p : Plan) (l : List (Body gfField)) (k : ℕ) (acc : Bytes) (a a' : At) :
    ((l.zipIdx k).foldl (fun (acc : Bytes × At × At) x =>
      if x.2 % 2 = 0 then (acc.1 ++ bodyBytes gfEnc p acc.2.1 x.1, acc.2.1.next x.1, acc.2.2)
      else (acc.1 ++ bodyBytes gfEnc p acc.2.2 x.1, acc.2.1, acc.2.2.next x.1)) (acc, a, a')).1 =
      acc ++ if k % 2 = 0 then walk p a a' l else walk p a' a l := by
  induction l generalizing k acc a a' with
  | nil => simp [walk]
  | cons b l ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    by_cases e : k % 2 = 0
    · simp only [e, if_true, ih, walk, show ¬ (k + 1) % 2 = 0 by omega, if_false, List.append_assoc]
    · simp only [e, if_false, ih, walk, show (k + 1) % 2 = 0 by omega, if_true, List.append_assoc]
theorem transcriptBytes_eq (p : Plan) (c) (T : List B64 × List (Body gfField)) :
    transcriptBytes gfEnc p c c T = T.1.flatMap b64Bytes ++ walk p ⟨0, 0, c⟩ ⟨0, 0, c⟩ T.2 := by
  unfold transcriptBytes; rw [foldl_walk]; rfl
theorem foldl_next (l : List (Body gfField)) (a : At) : l.foldl At.next a =
    ⟨a.halves + (l.flatMap (·.halves)).length, a.levels + (l.filterMap (·.level)).length, a.count⟩ := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    cases e : b.level <;> simp [At.next, e, Nat.add_assoc, Nat.add_comm]
/-- A body after the list l stands at the place a₁. -/
def Next (p : Plan) (a a' : At) (l : List (Body gfField)) (a₁ : At) : Prop := ∀ b,
  walk p a a' (l ++ [b]) = walk p a a' l ++ bodyBytes gfEnc p a₁ b ∧ (InTurn p a a' l → Normal p a₁ b → InTurn p a a' (l ++ [b]))
theorem Next.cons {p a a' l a₁} (x y) (h : Next p (a.next x) (a'.next y) l a₁) : Next p a a' (x :: y :: l) a₁ := fun b =>
  ⟨by simp only [List.cons_append, walk, (h b).1, List.append_assoc], fun i n => ⟨i.1, i.2.1, (h b).2 i.2.2 n⟩⟩
theorem next_first (p : Plan) {xs bs : List (Body gfField)} (e : xs.length = bs.length) (a a' : At) :
    (∀ b, interleave (xs ++ [b]) bs = interleave xs bs ++ [b]) ∧ Next p a a' (interleave xs bs) (xs.foldl At.next a) := by
  induction xs generalizing bs a a' with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 e.symm
    exact ⟨fun _ => rfl, fun b => ⟨by simp [interleave, walk], fun _ n => ⟨n, trivial⟩⟩⟩
  | cons x xs ih =>
    obtain _ | ⟨y, bs⟩ := bs
    · cases e
    · obtain ⟨u, v⟩ := ih (Nat.succ.inj e) (a.next x) (a'.next y)
      exact ⟨fun b => congrArg (x :: y :: ·) (u b), v.cons x y⟩
theorem next_second (p : Plan) {xs bs : List (Body gfField)} (e : xs.length = bs.length + 1) (a a' : At) :
    (∀ b, interleave xs (bs ++ [b]) = interleave xs bs ++ [b]) ∧ Next p a a' (interleave xs bs) (bs.foldl At.next a') := by
  induction bs generalizing xs a a' with
  | nil =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 e
    exact ⟨fun _ => rfl, fun b => ⟨by simp [interleave, walk], fun i n => ⟨i.1, n, trivial⟩⟩⟩
  | cons y bs ih =>
    obtain _ | ⟨x, xs⟩ := xs
    · cases e
    · obtain ⟨u, v⟩ := ih (Nat.succ.inj e) (a.next x) (a'.next y)
      exact ⟨fun b => congrArg (x :: y :: ·) (u b), v.cons x y⟩
abbrev start (I : In) : At := ⟨0, 0, levelCount I.rq.plan⟩
theorem atTheirs_eq : st.theirs.foldl At.next (start I) = atTheirs I st := by
  rw [foldl_next]; simp [atTheirs, theirsN, halvesOf, levelsIn]
theorem atMine_eq : st.mine.foldl At.next (start I) = atMine I st := by
  rw [foldl_next]; simp [atMine, mineN, halvesOf, levelsOut]
theorem turn_take (gs) (turn : st.mine.length + I.me.val = st.theirs.length + 1) :
    (∀ b, (I.transcript gs st.mine (st.theirs ++ [b])).2 = (I.transcript gs st.mine st.theirs).2 ++ [b]) ∧
      Next I.rq.plan (start I) (start I) (I.transcript gs st.mine st.theirs).2 (atTheirs I st) := by
  rw [← atTheirs_eq]
  unfold Inputs.transcript
  by_cases e : I.me = 0
  · simp only [e, if_true]; exact next_second _ (by simpa [e] using turn) _ _
  · simp only [e, if_false]; exact next_first _ (by have := I.me.isLt; have : I.me.val ≠ 0 := fun x => e (Fin.ext x); omega) _ _
theorem turn_send (gs) (turn : st.mine.length + I.me.val = st.theirs.length) :
    (∀ b, (I.transcript gs (st.mine ++ [b]) st.theirs).2 = (I.transcript gs st.mine st.theirs).2 ++ [b]) ∧
      Next I.rq.plan (start I) (start I) (I.transcript gs st.mine st.theirs).2 (atMine I st) := by
  rw [← atMine_eq]
  unfold Inputs.transcript
  by_cases e : I.me = 0
  · simp only [e, if_true]; exact next_first _ (by simpa [e] using turn) _ _
  · simp only [e, if_false]; exact next_second _ (by have := I.me.isLt; have : I.me.val ≠ 0 := fun x => e (Fin.ext x); omega) _ _
theorem bytes_snoc {a} (h : Next I.rq.plan (start I) (start I)
    (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 a) (b) :
    transcriptBytes gfEnc I.rq.plan (levelCount I.rq.plan) (levelCount I.rq.plan)
      ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
        (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [b]) =
      told S I P st ++ bodyBytes gfEnc I.rq.plan a b := by
  rw [told, transcriptBytes_eq, transcriptBytes_eq, (h b).1, List.append_assoc]
theorem bodyBytes_ne_nil (p a) (b : Body gfField) : bodyBytes gfEnc p a b ≠ [] :=
  List.ne_nil_of_length_pos (by rw [bodyBytes_length]; omega)
end Form
open Form

theorem normals : Normals := fun ans _ _ _ ok =>
  ⟨(leaves_val nextBody_normal ans).1, fun k h => (levelCount_le ok k h).trans (by norm_num)⟩
theorem nextBody_length (ok : I.rq.plan.Ok) :
    (bodyBytes gfEnc I.rq.plan (atMine I st) (val S.ans (I.nextBody P st))).length + 32 ≤ 2 ^ 19 :=
  bodyBytes_short ok (leaves_val nextBody_normal S.ans).2.1 fun u => levelCount_le ok _ ((leaves_val nextBody_normal S.ans).2.2 u)
theorem coded : Coded := by
  refine ⟨fun a b h => by rw [← toB64_b64Bytes a, h, toB64_b64Bytes], b64Bytes_length, fun _ _ _ => rfl, fun I P st ok =>
    leaves_mono nextBody_normal fun b ⟨n, h, v⟩ => ?_⟩
  have short := bodyBytes_short (a := atMine I st) ok h fun u => levelCount_le ok _ (v u)
  refine ⟨?_, ?_, short.trans (by norm_num)⟩
  · exact (bodyAt_normal ok.1 ok.2.2.1 (levelCount_all ok _)).2 ⟨n, rfl⟩
  · unfold encAt
    rw [bodyBytes_length, bodyBytes_length]; simp [Body.shape]
/-- The transcript grows by the bytes of each body, in turn. -/
theorem told_take (b) (turn : st.mine.length + I.me.val = st.theirs.length + 1) :
    told S I P { st with theirs := st.theirs ++ [b] } = told S I P st ++ bodyBytes gfEnc I.rq.plan (atTheirs I st) b := by
  obtain ⟨u, v⟩ := turn_take (val S.ans (I.digests P)) turn
  rw [← bytes_snoc v, ← u]; rfl
theorem told_send (b) (turn : st.mine.length + I.me.val = st.theirs.length) :
    told S I P { st with mine := st.mine ++ [b] } = told S I P st ++ bodyBytes gfEnc I.rq.plan (atMine I st) b := by
  obtain ⟨u, v⟩ := turn_send (val S.ans (I.digests P)) turn
  rw [← bytes_snoc v, ← u]; rfl
theorem normal_take {b} (n : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2) (hb : Normal I.rq.plan (atTheirs I st) b)
    (turn : st.mine.length + I.me.val = st.theirs.length + 1) :
    (I.transcript 0 st.mine (st.theirs ++ [b])).2 = (I.transcript 0 st.mine st.theirs).2 ++ [b] ∧
      NormalRun I.rq.plan ((I.transcript 0 st.mine st.theirs).2 ++ [b]) :=
  ⟨(turn_take 0 turn).1 b, ((turn_take 0 turn).2 b).2 n hb⟩
theorem normal_send {b} (n : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2) (hb : Normal I.rq.plan (atMine I st) b)
    (turn : st.mine.length + I.me.val = st.theirs.length) :
    (I.transcript 0 (st.mine ++ [b]) st.theirs).2 = (I.transcript 0 st.mine st.theirs).2 ++ [b] ∧
      NormalRun I.rq.plan ((I.transcript 0 st.mine st.theirs).2 ++ [b]) :=
  ⟨(turn_send 0 turn).1 b, ((turn_send 0 turn).2 b).2 n hb⟩
/-- The data under the MAC of an end: the transcript, then the body up to its flag of the end, which is set. -/
theorem end_theirs (b) (_e : b.fin = none) (turn : st.mine.length + I.me.val = st.theirs.length + 1) :
    let T := I.transcript (val S.ans (I.digests P)) st.mine st.theirs
    exchangeMacInput gfEnc I.rq.plan (levelCount I.rq.plan) (levelCount I.rq.plan) I.other T b true =
      (labelOf "end" I.other, told S I P st ++ (bodyBytes gfEnc I.rq.plan (atTheirs I st) b).dropLast ++ [1]) := by
  simp only [exchangeMacInput, if_true, bytes_snoc (turn_take _ turn).2, List.dropLast_append_of_ne_nil (bodyBytes_ne_nil _ _ _)]
theorem end_mine (b) (_e : b.fin = none) (turn : st.mine.length + I.me.val = st.theirs.length) :
    let T := I.transcript (val S.ans (I.digests P)) st.mine st.theirs
    exchangeMacInput gfEnc I.rq.plan (levelCount I.rq.plan) (levelCount I.rq.plan) I.me T b true =
      (labelOf "end" I.me, told S I P st ++ (bodyBytes gfEnc I.rq.plan (atMine I st) b).dropLast ++ [1]) := by
  simp only [exchangeMacInput, if_true, bytes_snoc (turn_send _ turn).2, List.dropLast_append_of_ne_nil (bodyBytes_ne_nil _ _ _)]

end Refine.Nunatak.Engine.Exchange
