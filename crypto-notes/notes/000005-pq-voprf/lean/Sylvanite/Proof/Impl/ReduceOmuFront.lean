import Sylvanite.Proof.Impl.ReduceOmuLaw
/-! The cost of the first steps and of the loop of attempts, for any weight within `Rates`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
set_option linter.unusedSectionVars false

namespace Sylvanite.Impl
open Cost Final Leak _root_.Sylvanite.Comp
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {wf : Ctx.WF cx C} {cf : omu.Conf}
  {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}

variable (cx cf) in
/-- The key is built in `N` steps without hashing. -/
structure FrontOk (x : List Word) (n N : ℕ) : Prop where
  words : (Of.sylvanite_reduce.omu.key_words.tr cf cx).length ≤ N ∧
    asked (Of.sylvanite_reduce.omu.key_words.tr cf cx) = []
  key : ∀ xv w : Slice U64, xv.val = u64s x → w.length = n →
    (Of.sylvanite_reduce.omu.key.tr cf cx xv w).length ≤ N ∧ asked (Of.sylvanite_reduce.omu.key.tr cf cx xv w) = []

variable (cx cf dec enc) in
/-- `u` for a step or a word, `α` for a hashed byte, `β` for a hash call, `μ` for a mark or an undo. -/
structure Rates (w : TOp ⊕ X → ℕ) (u α β μ : ℕ) : Prop where
  tick : ∀ n, w (.inl (.tick n)) ≤ u * n
  word : w (.inl .word) ≤ u
  mark : w (.inl .mark) ≤ μ
  undo : w (.inl .undo) ≤ μ
  run : ∀ {f : Code (omu.Phase × act.Act)} {N h b}, f.Seq → f.Total → f.Fits N h b → h ≤ Env.fuel →
    ∀ {p : Option _ → Prop}, (∀ O, p (f O).val) → ∀ r,
    ((tableEnv (omuProgram cf cx) dec enc).run r f).Bound w (u * N + α * b + β * h) p

theorem rates_time : Rates cx cf dec enc (wU opCost) 1 697 8276 4210 :=
  ⟨fun _ => (one_mul _).ge, le_rfl, show 2 ≤ 4210 by decide, le_rfl, fun hs ht hf hh _ hp r =>
    (run_time hs ht hf hh Table.is_public_steps hp r).mono (by omega) fun _ h => h⟩
theorem rates_fit : Rates cx cf dec enc (Sum.elim opUse fun _ => 0) 0 0 0 1 :=
  ⟨fun _ => Nat.zero_le _, le_rfl, le_rfl, le_rfl, fun hs ht hf hh _ hp r =>
    (run_fit hs ht hf hh Table.is_public_steps hp r).mono (by omega) fun _ h => h⟩
theorem rates_calls : Rates cx cf dec enc (Sum.elim (fun _ => 0) fun _ => 1) 0 0 0 0 :=
  ⟨fun _ => Nat.zero_le _, le_rfl, le_rfl, le_rfl, fun hs ht hf hh _ hp r =>
    (run_free hs ht hf hh Table.is_public_steps hp r (fun _ => rfl) (fun _ => rfl) fun _ => rfl).mono
      (by omega) fun _ h => h⟩

variable {w : TOp ⊕ X → ℕ} {u α β μ : ℕ} (R : Rates cx cf dec enc w u α β μ)
  {K : Option (omu.Phase × List Bytes) → Upper X RX (Option Bool)} {p : Option Bool → Prop}
include R

theorem Rates.draw (n) : (draw n : Upper X RX _).Bound w (u * n) (·.length = n) := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    exact ((Bound.ask _).mono R.word fun _ h => h).bind (m := u * n)
      (fun _ _ => ih.map _ fun _ h => by simp [h]) (by rw [Nat.mul_succ]; omega)

theorem Rates.mark' : ((tableEnv (omuProgram cf cx) dec enc).mark).Bound w μ (· = some ()) :=
  ⟨R.mark, fun _ => rfl⟩
theorem Rates.undo' : ((tableEnv (omuProgram cf cx) dec enc).undo).Bound w μ (· = some ()) :=
  ⟨R.undo, fun _ => rfl⟩

/-- One step whose result satisfies `q`. -/
theorem Rates.step {s r ws n N h b Φ} (hw : ws.length < 2 ^ 31) {q : omu.Phase × act.Act → Prop}
    (hq : ∀ O, ∃ x, ((omuProgram cf cx).code s 0#u8 noMsg (vecOf ws) O).val = some x ∧ q x)
    (hf : ((omuProgram cf cx).code s 0#u8 noMsg (vecOf ws)).Fits N h b) (hh : h ≤ Env.fuel)
    (hk : ∀ x, q x → ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) n x >>= K).Bound w Φ p) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) (n + 1) s r (0#u8, []) ws >>= K).Bound w
      (u * ws.length + (u * N + α * b + β * h) + Φ) p := by
  rw [Env.go_succ _ _ toMsg_nil (vecOf_spec hw).1, bind_assoc]
  refine ((Bound.ask _).mono (R.tick _) fun _ h => h).bind (fun _ _ => ?_)
    (m := u * N + α * b + β * h + Φ) (by simp [size]; omega)
  rw [Env.andThen, bind_assoc]
  refine (R.run ((omuProgram cf cx).seq _ _ _ _) (fun O => by obtain ⟨x, e, -⟩ := hq O; rw [e]; rfl) hf hh
    (p := fun o => ∃ x, o = some x ∧ q x) hq r).bind ?_ le_rfl
  rintro _ ⟨x, rfl, h⟩; exact hk x h

theorem Rates.tries {N h b st Φ n₀} (hT : TryOk cx N h b)
    (hU : ∀ n ≥ n₀, ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false
      (0#u8, []) [] >>= K).Bound w Φ p) (hD : (K (some (.Dead, []))).Bound w Φ p) :
    ∀ (j : ℕ) (left : U32), left.val = j + 1 → ∀ n ≥ n₀ + 2 * (j + 1),
      ((tableEnv (omuProgram cf cx) dec enc).next (omuProgram cf cx) n (.Marked st left, .Mark) >>= K).Bound w
        ((j + 1) * (2 * μ + u * (N + num(2 * digestWords + 12)) + α * b + β * h) + Φ) p := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro left hl n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i, hi⟩ := pred_spec left
  set c := 2 * μ + u * (N + num(2 * digestWords + 12)) + α * b + β * h
  simp only [Env.next, Env.andThen, bind_assoc]
  refine R.mark'.bind
    (m := u * (N + num(2 * digestWords + 12)) + α * b + β * h + (μ + j * c + Φ)) ?_ (by rw [Nat.succ_mul]; omega)
  rintro _ rfl
  refine (R.step (ws := []) (N := 3) (h := 0) (b := 0) (by simp)
    (q := (· = (.Seeded st left, .Draw num(digestWords)#usize true))) (fun O => ⟨_, code_val (hw_bind _), rfl⟩)
    (fun O => ⟨le_rfl, le_rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩) (Nat.zero_le _)
    (Φ := u * num(digestWords) + (u * num(digestWords) + (u * (N + 9) + α * b + β * h) + (μ + j * c + Φ))) ?_).mono
    (by simp only [List.length_nil]; nlinarith) fun _ h => h
  rintro _ rfl
  simp only [Env.next, Cost.words_eq, bind_assoc]
  refine (R.draw _).bind (fun ws l => ?_) le_rfl
  have l : ws.length = num(digestWords) := l
  have l1 : (vecOf ws).length = num(digestWords) := by simp [(vecOf_spec (ws := ws) (by omega)).2, l]
  have l2 : (vecOf ws).deref.length = num(digestWords) := by simpa [Slice.length] using l1
  have k := seeded_code cf hT (st := st) (fun h => (hi h).1) 0#u8 noMsg l1
  refine l ▸ R.step (by omega) (q := fun x => ∃ r, x = afterTry st left i r) (fun O => ?_) (fun O => ?_)
    (hT.few.trans (by decide)) ?_
  · obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (hT.total _ l2 O)
    exact ⟨_, by rw [(k O).2.1, e]; rfl, r, rfl⟩
  · rw [(k O).1]; exact ⟨(k O).2.2.trans (Nat.add_le_add_right (hT.fits _ l2 O).1 _), (hT.fits _ l2 O).2⟩
  · rintro _ ⟨_ | _, rfl⟩
    · by_cases h1 : left > 1#u32
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by scalar_tac⟩
        simp only [afterTry, h1, if_true, Bool.false_eq_true, if_false]
        exact (ih j (by omega) i (by have := (hi h1).2; omega) n (by omega)).mono (by omega) fun _ h => h
      · simp only [afterTry, h1, Bool.false_eq_true, if_false, Env.next, ofMsg_nil, bind_map_left]
        exact ((Bound.ask _).mono (R.tick _) fun _ h => h).bind (fun _ _ => hD) (by simp [size])
    · simp only [afterTry, if_true, Env.next, Env.andThen, bind_assoc]
      refine R.undo'.bind
        (m := Φ) ?_ (by omega)
      rintro _ rfl; exact hU n (by omega)

/-- **From the start.** -/
theorem Rates.front {x n g N₀ N h b Φ} (hK : KeyOk wf cf x n g) (hF : FrontOk cx cf x n N₀) (hT : TryOk cx N h b)
    (hU : ∀ st k₀ k₁ M mat, Reduce.StartRep wf st k₀ k₁ M mat → ∀ n ≥ 2 ^ 24,
      ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) n (.Undone st) false
        (0#u8, []) [] >>= K).Bound w Φ p) (hD : (K (some (.Dead, []))).Bound w Φ p) :
    ((tableEnv (omuProgram cf cx) dec enc).go (omuProgram cf cx) Env.fuel .Fresh false (0#u8, []) x >>= K).Bound w
      (u * (x.length + 2 * n + 2 * N₀ + 9) + 256 * (2 * μ + u * (N + num(2 * digestWords + 12)) + α * b + β * h) + Φ) p := by
  obtain ⟨e1, e2⟩ := vecOf_spec hK.short.1
  obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists hK.words
  set c := 256 * (2 * μ + u * (N + num(2 * digestWords + 12)) + α * b + β * h) + Φ with hc
  rw [show Env.fuel = (Env.fuel - 2 + 1) + 1 by decide]
  refine (R.step (N := N₀ + 4) (h := 0) (b := 0) hK.short.1
    (q := (· = (.Given (vecOf x), .Draw i false))) (fun O => ⟨_, code_val (by simp [omu.step, ei]), rfl⟩)
    (fun O => ?_) (Nat.zero_le _) (Φ := u * n + (u * n + (u * (N₀ + 5) + α * 0 + β * 0) + c)) ?_).mono
    (by nlinarith) fun _ h => h
  · have := hF.words
    simp [Program.code, code, Run.of, Of.sylvanite_reduce.omu.step.tr, ei, asked_seq, this.2]
    simp [Tr.arm, Tr.seq, Tr.call]; omega
  rintro _ rfl
  simp only [Env.next, Cost.words_eq, bind_assoc, hi]
  refine (R.draw _).bind (fun ws l => ?_) le_rfl
  have l : ws.length = n := l
  obtain ⟨e3, e4⟩ := vecOf_spec (ws := ws) (l ▸ hK.short.2)
  have l' : (vecOf ws).deref.length = n := by simp [Slice.length, e4, l]
  obtain ⟨st, es, hs⟩ := WP.spec_imp_exists (hK.key (vecOf x).deref (vecOf ws).deref (by simp [e2]) l')
  refine l ▸ R.step (l ▸ hK.short.2) (q := (· = (.Marked st params.MAX_KEYGEN_ATTEMPTS, .Mark)))
    (fun O => ⟨_, code_val (by simp [omu.step, es]), rfl⟩) (fun O => ?_) (Nat.zero_le _) ?_
  · have := hF.key (vecOf x).deref _ (by simp [e2]) l'
    simp [Program.code, code, Run.of, Of.sylvanite_reduce.omu.step.tr, es, asked_seq, this.2]
    simp [Tr.arm, Tr.seq, Tr.call]; omega
  rintro _ rfl
  exact R.tries hT (hU st _ _ _ _ hs) hD 255 _ (by simp [params.MAX_KEYGEN_ATTEMPTS]) _ (by decide)

end Sylvanite.Impl
