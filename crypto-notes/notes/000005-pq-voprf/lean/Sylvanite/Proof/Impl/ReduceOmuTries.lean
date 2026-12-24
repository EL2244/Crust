import Sylvanite.Proof.Defs.Lemmas.Code.ReduceOmuTries
import Sylvanite.Proof.Impl.ReduceDriveCost
import Sylvanite.Proof.Impl.ReduceTableSteps
import Sylvanite.Spec.Cost.Omu
import Sylvanite.Proof.Math.Cost.RateCode
/-! The driver's loop of KeyGen attempts is `Cost.tries`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Impl Leak _root_.Sylvanite.Comp

@[simp] theorem asked_append (t u : Trace) : asked (t ++ u) = asked t ++ asked u := List.filterMap_append
@[simp] theorem asked_call (t) : asked (Tr.call t) = asked t := by
  rw [Tr.call, asked_append]; exact List.append_nil _
theorem asked_seq {α} (t : Trace) (a : α) (u) : asked (Tr.seq t (.ok a) u) = asked t ++ asked (u a) := by
  rw [Tr.seq, Tr.after_ok, asked_append]

theorem ok_of_isSome {α} {m : Result α} (h : (Option.ofResult m).isSome) : ∃ a, m = .ok a := by
  unfold Option.ofResult at h; split at h
  · exact ⟨_, Result.match.isOk.1 ‹_›⟩
  · cases h

theorem _root_.Sylvanite.Comp.Bound.mem_run {Q α σ} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α} {n p}
    (h : c.Bound w n p) (g : ∀ q, σ → PMF (R q × σ)) (s : σ) : ∀ o ∈ (c.run g s).support, p o.1 := by
  induction c generalizing n s with
  | pure a => intro o ho; simp at ho; subst ho; exact h
  | query q k ih =>
    intro o ho
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (h.2 _) _ o hx
  | sample d k ih =>
    intro o ho
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ (h _) _ o hx

variable (cf : omu.Conf) (cx : params_ctx.Ctx)

noncomputable def tryCode (w : Slice U64) : Code Bool :=
  code (fun O => @publish.try_key (Hasher.oracle O) cx w)
    fun O => @Of.sylvanite_reduce.publish.try_key.tr (Hasher.oracle O) oracleTr cx w

noncomputable def vecOf (ws : List Word) : alloc.vec.Vec U64 := (toVec (u64s ws)).getD (alloc.vec.Vec.new _)

/-- The code's attempt, as a program on strings. -/
noncomputable def attempt (ws : List Word) : Comp Bytes (fun _ => Block) Bool :=
  if ws.length = num(digestWords) then (·.getD false) <$> bare ((tryCode cx (vecOf ws).deref).tree Env.fuel [])
  else .pure false

/-- Attempts return, within bounds. -/
structure TryOk (N h b : ℕ) : Prop where
  total : ∀ w : Slice U64, w.length = num(digestWords) → (tryCode cx w).Total
  fits : ∀ w : Slice U64, w.length = num(digestWords) → (tryCode cx w).Fits N h b
  few : h ≤ 2 ^ 33

theorem try_seq (w) : (tryCode cx w).Seq := Seq.of.sylvanite_reduce.publish.try_key cx w

theorem vecOf_spec {ws : List Word} (h : ws.length < 2 ^ 31) :
    toVec (u64s ws) = some (vecOf ws) ∧ (vecOf ws).val = u64s ws := by
  obtain ⟨v, e, e'⟩ := toVec_some (l := u64s ws) (by simpa using h)
  rw [vecOf, e]; exact ⟨rfl, e'⟩

abbrev noMsg : RMsg := alloc.vec.Vec.new _
theorem toMsg_nil : toMsg [] = some noMsg := by
  obtain ⟨v, e, e'⟩ := toVec_some (l := ([] : List (alloc.vec.Vec U8))) (by simp)
  exact e.trans (congrArg some (alloc.vec.Vec.ext _ _ (by simpa using e')))
@[simp] theorem ofMsg_nil : ofMsg noMsg = [] := by simp [ofMsg]

/-- What follows an attempt. -/
def afterTry (st : keys.Start) (left i : U32) (b : Bool) : omu.Phase × act.Act :=
  if b then (.Undone st, .Undo) else if left > 1#u32 then (.Marked st i, .Mark) else (.Dead, .Return noMsg)

variable {cx} {N h b : ℕ} (hT : TryOk cx N h b)

theorem pred_spec (left : U32) : ∃ i : U32, left > 1#u32 → (left - 1#u32 : Result U32) = .ok i ∧ i.val = left.val - 1 := by
  by_cases hl : left > 1#u32
  · obtain ⟨i, e, e'⟩ := WP.spec_imp_exists (U32.sub_spec (x := left) (y := 1#u32) (by scalar_tac))
    exact ⟨i, fun _ => ⟨e, by scalar_tac⟩⟩
  · exact ⟨left, fun h => absurd h hl⟩

include hT in
theorem seeded_code {st} {left i : U32} (hi : left > 1#u32 → (left - 1#u32 : Result U32) = .ok i) (o m) {w : alloc.vec.Vec U64}
    (hw : w.length = num(digestWords)) (O) :
    ((omuProgram cf cx).code (.Seeded st left) o m w O).asked = (tryCode cx w.deref O).asked ∧
    ((omuProgram cf cx).code (.Seeded st left) o m w O).val = (tryCode cx w.deref O).val.map (afterTry st left i) ∧
    ((omuProgram cf cx).code (.Seeded st left) o m w O).steps ≤ (tryCode cx w.deref O).steps + 9 := by
  have := hT.total w.deref (by simpa [Slice.length] using hw) O
  obtain ⟨r, e⟩ : ∃ r, @publish.try_key (Hasher.oracle O) cx w.deref = .ok r := ok_of_isSome this
  simp only [tryCode, Program.code, code, Run.of, omuProgram, omu.step, omu.seeded,
    Of.sylvanite_reduce.omu.step.tr, Of.sylvanite_reduce.omu.seeded.tr, e, asked_arm, asked_call,
    asked_seq, bind_tc_ok]
  cases r
  · by_cases hl : left > 1#u32
    · simp [hl, hi hl, asked_seq, Option.ofResult, Tr.arm, Tr.call, Tr.seq, asked, afterTry]
    · simp [hl, Option.ofResult, Tr.arm, Tr.call, Tr.seq, asked, afterTry]
  · simp [Option.ofResult, Tr.arm, Tr.call, Tr.seq, asked, afterTry]

include hT in
theorem attempt_bound (ws) : (attempt cx ws).QBound h := by
  unfold attempt; split
  · have l : (vecOf ws).deref.length = num(digestWords) := by
      simp [Slice.length, (vecOf_spec (ws := ws) (by omega)).2, *]
    refine Comp.Cost.map (Comp.Cost.subst (w := Sum.elim (0 * ·) fun _ => 1) ?_ (tree_bound (try_seq cx _)
      (hT.total _ l) (P := fun _ => True) (fun O => (hT.fits _ l O).2.1.trans (hT.few.trans (by decide)))
      (fun O => by simpa using (hT.fits _ l O).2.1) fun _ => trivial).cost) _
    rintro (_ | _); exacts [.pure _ _, Comp.Cost.ask _]
  · exact .pure _ _

include hT in
theorem attempt_eval {ws : List Word} (l : ws.length = num(digestWords)) (O) {r}
    (e : @publish.try_key (Hasher.oracle O) cx (vecOf ws).deref = .ok r) :
    (attempt cx ws).eval O = PMF.pure r := by
  have l' : (vecOf ws).deref.length = num(digestWords) := by
    simp [Slice.length, (vecOf_spec (ws := ws) (by omega)).2, *]
  rw [attempt, if_pos l, eval_map, eval_bare, tree_eval (try_seq cx _) (hT.total _ l')
    ((hT.fits _ l' O).2.1.trans (hT.few.trans (by decide))), PMF.pure_map, tryCode, code_val e]; rfl

variable {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}
  (Gx : ∀ x, RX x) {S : Suite} (G : S.SymQ → S.P.F) (Y : Parts S)
  (hY : ∀ s : Slice U8, publish.is_public s ⦃ r => r = Y.shared (bytesV s.val) ⦄)

include hT hY in
/-- A routed attempt. -/
theorem run_seeded {st} {left i : U32} (hi : left > 1#u32 → (left - 1#u32 : Result U32) = .ok i) {ws : List Word}
    (l : ws.length = num(digestWords)) (n t) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (n + 1) (.Seeded st left) true (0#u8, []) ws).run
      (semG Gx) t = ((route Y (attempt cx ws) : U S _).run (semG G) t).bind fun o =>
        ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) n (afterTry st left i o.1)).run
          (semG Gx) o.2 := by
  obtain ⟨e1, e2⟩ := vecOf_spec (ws := ws) (by omega)
  have l1 : (vecOf ws).length = num(digestWords) := by simp [e2, l]
  have l2 : (vecOf ws).deref.length = num(digestWords) := by simpa [Slice.length] using l1
  have k := seeded_code cf hT (st := st) hi 0#u8 noMsg l1
  have tb := fun {u v W P} => tree_bound (u := u) (v := v) (W := W) (P := P) (try_seq cx _) (hT.total _ l2)
    (n := Env.fuel) fun O => (hT.fits _ l2 O).2.1.trans (hT.few.trans (by decide))
  rw [Env.go_succ _ _ toMsg_nil e1, run_bind, runG_tick, PMF.pure_bind, run_andThen, tableEnv_run,
    run_lift_route Gx G (g' := fun b => if Y.shared b then op (.hash b) else op (.priv b)),
    bare_tree_map _ (fun O => (k O).1) fun O => (k O).2.1, attempt, if_pos l, route]
  · simp only [subst_map, run_map, PMF.bind_map]
    refine bind_congr_support _ fun o ho => ?_
    have : o.1.isSome := (((tb (u := 0) (v := fun _ => 0) (W := 0) (P := (·.isSome)) (fun _ => by simp)
      (hT.total _ l2)).subst (w' := fun _ => 0) (by rintro (_ | _) <;> exact (Comp.Cost.zero _).mono (Nat.zero_le _))).subst
        (w' := fun _ => 0) fun _ => Comp.Cost.zero _).mem_run _ _ o ho
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 this
    simp only [Function.comp, e]; rfl
  · intro x hx t
    obtain ⟨s, e, rfl, -⟩ := toSlice_some hx
    obtain ⟨r, er, rfl⟩ := WP.spec_imp_exists (hY s)
    simp only [hashVia, e, omuProgram, er, run_bind]
    refine (congrArg (PMF.bind · _) (run_ask ..)).trans ((PMF.pure_bind ..).trans ?_)
    cases Y.shared (bytesV s.val) <;> exact (run_ask ..).trans (run_ask ..).symm
  · refine (tree_bound (P := fun _ => True) ((omuProgram cf cx).seq _ _ _ _) (fun O => ?_) (fun O => ?_)
      (fun O => ?_) fun _ => trivial).cost
    · rw [(k O).2.1, Option.isSome_map]; exact hT.total _ l2 O
    · rw [(k O).1]; exact (hT.fits _ l2 O).2.1.trans (hT.few.trans (by decide))
    · rw [(k O).1, List.sum_eq_zero (by simpa using (hT.fits _ l2 O).2.2.2)]; simp

include hT hY in
/-- **The loop.** `K` follows the first call of the machine, and `k` a successful attempt. -/
theorem out_tries {st} {K : Option (omu.Phase × List Bytes) → Upper X RX (Option Bool)} {k : U S Bool} {n₀}
    (hU : ∀ n ≥ n₀, ∀ t, Upper.out Gx ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n
      (.Undone st) false (0#u8, []) [] >>= K) t = (Upper.out G k t).map some)
    (hD : ∀ t, Upper.out Gx (K (some (.Dead, []))) t = PMF.pure (some false)) :
    ∀ (j : ℕ) (left : U32), left.val = j + 1 → ∀ n ≥ n₀ + 2 * (j + 1), ∀ t,
      Upper.out Gx ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) n
        (.Marked st left, .Mark) >>= K) t = (Upper.out G (tries Y (attempt cx) k (j + 1)) t).map some := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro left hl n hn t
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i, hi⟩ := pred_spec left
  obtain ⟨e1, -⟩ := vecOf_spec (ws := []) (by simp)
  have e : ∀ t, ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (n + 2) (.Marked st left) false
      (0#u8, []) []).run (semG Gx) t = _ := fun t =>
    runG_go (P := omuProgram cf cx) (s := omu.Phase.Marked st left) (m := (0#u8, [])) Gx (r := (omu.Phase.Seeded st left, act.Act.Draw num(digestWords)#usize true)) toMsg_nil e1 rfl (hw_bind _) t
  have m1 : ∀ t, ((tableEnv (omuProgram cf cx) dec enc).mark).run (semG Gx) t =
      PMF.pure (some (), { t with saved := t.pub, priv := [] }) := fun t => PMF.pure_bind ..
  have u1 : ∀ t, ((tableEnv (omuProgram cf cx) dec enc).undo).run (semG Gx) t =
      PMF.pure (some (), { t with pub := t.saved }) := fun t => PMF.pure_bind ..
  rw [tries]
  simp only [Upper.out_bind, Env.next, run_andThen, m1, PMF.pure_bind, Option.elim, e, run_bind, words_eq,
    run_draw, PMF.bind_map, PMF.bind_bind, PMF.map_bind, Function.comp_def]
  rw [op, run_ask]
  simp only [semG, sem, PMF.pure_bind]
  refine bind_congr_support _ fun ws hws => ?_
  have l : ws.length = num(digestWords) := length_words hws
  rw [run_seeded cf hT Gx G Y hY (fun h => (hi h).1) l, PMF.bind_bind]
  congr 1; funext ⟨r, t'⟩
  rw [← Upper.out_bind]
  cases r
  · by_cases h1 : left > 1#u32
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by scalar_tac⟩
      simp only [afterTry, h1, if_true, Bool.false_eq_true, if_false]
      exact ih j (by omega) i (by have := (hi h1).2; omega) n (by omega) _
    · obtain rfl : j = 0 := by scalar_tac
      simp only [afterTry, h1, Bool.false_eq_true, if_false, Env.next, Upper.out_bind, run_map, runG_tick,
        PMF.pure_map, PMF.pure_bind, ofMsg_nil, hD, tries]
      simp [Upper.out, PMF.pure_map]
  · simp only [afterTry, if_true, Env.next, Upper.out_bind, run_andThen, u1, PMF.pure_bind, Option.elim]
    rw [← Upper.out_bind, hU n (by omega), op, run_ask]
    simp only [semG, sem, PMF.pure_bind]

end Sylvanite.Cost
