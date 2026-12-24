import GyreHelped.Approved.Statement
import GyreHelped.Engine.Proof.OneLabel
/-! # Approvals that name the signers: the proof

The host is the callers over the engine's parties. Along a play each answer in round 1 has its approval, and its attempt has
`T` signers, since the take met the rules. So a signed message is approved. -/
noncomputable section
namespace GyreHelped.Approved
open Classical Finset Function Common GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}
theorem calls_mono {α : Type} {o : Q → Bool} : ∀ {a : Prog Q R α} {n m : ℕ}, a.Calls o n → n ≤ m → a.Calls o m
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, l => fun b => calls_mono (h b) l
  | .ask _ _, _, _, h, l => ⟨h.1.trans l, fun r => calls_mono (h.2 r) (Nat.sub_le_sub_right l _)⟩
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

theorem procStep_msg1 (plant : Plant p L) (mv : Move p L) (n : PId) (s : State p L) :
    Leaves (fun y => y.2.msg1 = s.msg1) (procStep (Q := Q) (R := R) E sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · split
      · exact leaves_map _ (leaves_all _ fun _ => rfl)
      · exact rfl
    · exact rfl
  · split
    · split
      · refine leaves_map _ (leaves_all _ fun _ => ?_)
        dsimp only
        split
        · split_ifs <;> rfl
        · split_ifs <;> rfl
        · rfl
      · split
        · split_ifs <;> exact rfl
        · exact rfl
    · exact rfl

/-- A move sets a message of round 1 only as round 1, on a taken attempt. -/
theorem answer_msg1 (mv : Move p L) (s : State p L) :
    Leaves (fun y => ∀ a j m, y.2.msg1 a j = some m → s.msg1 a j = some m ∨ (mv = .round1 a j m ∧ (s.took a j).isSome))
      (answer (Q := Q) (R := R) H E sl ω mv s) := by
  have same {α : Type} {x : Act p L Q R (α × State p L)} (h : Leaves (fun y => y.2.msg1 = s.msg1) x) :
      Leaves (fun y => ∀ a j m, y.2.msg1 a j = some m → s.msg1 a j = some m ∨ (mv = .round1 a j m ∧ (s.took a j).isSome)) x :=
    leaves_mono h fun y e a j m h => .inl (e ▸ h)
  cases mv with
  | round1 a j msg =>
    simp only [answer, answerWith]
    split
    · rename_i named _ ht _
      split_ifs
      · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => fun a' j' m h => ?_
        dsimp only at h
        by_cases ha : a' = a
        · subst ha
          rw [update_self] at h
          by_cases hj : j' = j
          · subst hj
            rw [update_self] at h
            obtain rfl := Option.some.inj h
            exact .inr ⟨rfl, by rw [ht]; rfl⟩
          · rw [update_of_ne hj] at h; exact .inl h
        · rw [update_of_ne ha] at h; exact .inl h
      · exact fun _ _ _ h => .inl h
    · exact fun _ _ _ h => .inl h
  | coin x => exact same (leaves_map _ (leaves_all _ fun _ => rfl))
  | oracle x => exact same (leaves_map _ (leaves_all _ fun _ => rfl))
  | deal | take | send | shown | echo | pass | lists | sealed | toss =>
    refine same ?_
    simp only [answer, answerWith]
    exact procStep_msg1 E sl ω _ _ _ _
  | start | keygen | join | nonce | accept | receive =>
    refine same ?_
    simp only [answer, answerWith]
    repeat' first | exact rfl | split
  | handoff | round2 | round3 =>
    refine same ?_
    simp only [answer, answerWith]
    repeat' first | exact rfl | refine leaves_bind_all _ fun _ => ?_ | split

/-- Each answer in round 1 has its approval and `T` signers. -/
def Inv (u : List (Word p) × State p L) : Prop :=
  LabelInv u.2 ∧ ∀ a j m, u.2.msg1 a j = some m → (j, a.1.rid.run, a.1.req.signers, m) ∈ u.1 ∧ #a.1.req.signers = p.T

theorem leaves_both {α : Type} {A B : α → Prop} : ∀ {x : Prog Q R α}, Leaves A x → Leaves B x → Leaves (fun a => A a ∧ B a) x
  | .ret _, a, b => ⟨a, b⟩
  | .draw _ _, a, b => fun v => leaves_both (a v) (b v)
  | .ask _ _, a, b => fun v => leaves_both (a v) (b v)

theorem Inv.more {l : List (Word p)} {s : State p L} (h : Inv (l, s)) (w : Word p) : Inv (w :: l, s) :=
  ⟨h.1, fun a j m e => ⟨List.mem_cons_of_mem _ (h.2 a j m e).1, (h.2 a j m e).2⟩⟩
theorem answer_inv (mv : Move p L) {l : List (Word p)} {s : State p L} (h : Inv (l, s)) (hr : refusal l mv = none) :
    Leaves (fun y => Inv (l, y.2)) (answer (Q := Q) (R := R) H E sl ω mv s) := by
  refine leaves_mono (leaves_both (answer_labelInv H E sl _ ω mv s h.1) (answer_msg1 H E sl ω mv s)) fun y hy => ⟨hy.1, fun a j m e => ?_⟩
  rcases hy.2 a j m e with e | ⟨rfl, ht⟩
  · exact h.2 a j m e
  · refine ⟨by_contra fun hn => by simp [refusal, hn] at hr, ?_⟩
    obtain ⟨nm, ht⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 ht
    have h1 := List.find?_some hz
    have h2 := (h.1.takes z.1 z.2.1 z.2.2 (List.mem_of_find?_eq_some hz)).1
    simp only [decide_eq_true_eq] at h1
    exact h1.2 ▸ h2.2.2.1
/-- Moves that the callers pass keep the invariant. -/
theorem passed_inv {α : Type} {l : List (Word p)} (a : Prog (Move p L) Move.Reply α) (h : a.Calls (fun mv => (refusal l mv).isSome) 0)
    {s : State p L} (i : Inv (l, s)) : Leaves (fun y => Inv (l, y.2)) (a.serve (answer (Q := Q) (R := R) H E sl ω) s) := by
  induction a generalizing s with
  | ret => exact i
  | draw _ k ih => exact fun b => ih b (h b) i
  | ask mv k ih =>
    have e : refusal l mv = none := by simpa using h.1
    exact leaves_bind (leaves_mono (answer_inv H E sl ω mv i e) fun y hy => ih y.1 (calls_mono (h.2 y.1) (Nat.sub_le _ _)) hy)

theorem host_inv (x : Move p L ⊕ Word p) (u : List (Word p) × State p L) (h : Inv u) :
    Leaves (fun y => Inv y.2) (host (Q := Q) (R := R) H E sl ω x u) := by
  cases x with
  | inr w => exact h.more w
  | inl mv =>
    simp only [host]
    split
    · exact h
    · exact leaves_map _ (answer_inv H E sl ω mv h ‹_›)

theorem serve_inv {Q' σ α : Type} {R' : Q' → Type} {I : σ → Prop} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (hh : ∀ x s, I s → Leaves (fun y => I y.2) (h x s)) : ∀ (a : Prog Q' R' α) s, I s → Leaves (fun y => I y.2) (a.serve h s)
  | .ret _, _, i => i
  | .draw _ k, s, i => fun b => serve_inv hh (k b) s i
  | .ask x k, s, i => leaves_bind (leaves_mono (hh x s i) fun y hy => serve_inv hh (k y.1) y.2 hy)

theorem serve_fst {Q' σ α : Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q') → σ → Prog Q R (R' x × σ)) :
    ∀ (a : Prog Q' R' α) s, Leaves P a → Leaves (fun y => P y.1) (a.serve h s)
  | .ret _, _, i => i
  | .draw _ k, s, i => fun b => serve_fst h (k b) s (i b)
  | .ask _ k, _, i => leaves_bind_all _ fun y => serve_fst h (k y.1) y.2 (i y.1)

/-- The engine's parties under the callers are the host. -/
theorem joined (𝒜 : Adversary p L) : (toEngine 𝒜).serve (answer (Q := Q) (R := R) H E sl ω) State.empty =
    (fun y => (y.1, y.2.2)) <$> 𝒜.serve (host H E sl ω) ([], State.empty) := by
  have e : (fun x (u : List (Word p) × State p L) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (callers x u.1).serve (answer (Q := Q) (R := R) H E sl ω) u.2) = host H E sl ω := by
    funext x u
    cases x with
    | inr w => rfl
    | inl mv =>
      simp only [callers, host]
      split
      · rfl
      · simp only [serve_map, serve_call, Functor.map_map]
  rw [toEngine, serve_map, serve_serve_pair, e, Functor.map_map]

theorem signed_approved {u : List (Word p) × State p L} (h : Inv u) {r : Run p} {m : Bytes} (hs : u.2.Signed r m) :
    Approved u.1 r m := by
  obtain ⟨a, rfl, ⟨j, hj⟩, hs⟩ := hs
  exact ⟨a.1.req.signers, (h.2 a j m (hs j hj)).2, fun i hi => (h.2 a i m (hs i hi)).1⟩

theorem callers_calls {α : Type} {o : Move p L ⊕ Word p → Bool} {o' : Move p L → Bool} (e : ∀ mv, o' mv = o (.inl mv)) :
    ∀ (a : Prog (Move p L ⊕ Word p) (Two Move.Reply fun _ => Unit) α) l n, a.Calls o n → (Prod.fst <$> a.serve callers l).Calls o' n
  | .ret _, _, _, _ => trivial
  | .draw _ k, l, n, h => fun b => callers_calls e (k b) l n (h b)
  | .ask (.inr w) k, l, n, h => calls_mono (callers_calls e (k ()) (w :: l) _ (h.2 ())) (Nat.sub_le _ _)
  | .ask (.inl mv) k, l, n, h => by
    simp only [Prog.serve, callers]
    split
    · rename_i v _
      exact calls_mono (callers_calls e (k v) l _ (h.2 v)) (Nat.sub_le _ _)
    · exact ⟨e mv ▸ h.1, fun v => e mv ▸ callers_calls e (k v) l _ (h.2 v)⟩

theorem reduces : Reduces := by
  intro p L sl H E 𝒜 count n
  refine ⟨?_, fun Qc QG Qb Rk b => ⟨callers_calls (fun mv => by cases mv <;> rfl) _ _ _ b.1,
    callers_calls (fun mv => by cases mv <;> rfl) _ _ _ b.2.1, callers_calls (fun mv => by cases mv <;> rfl) _ _ _ b.2.2.1,
    callers_calls (fun mv => by cases mv <;> first | rfl | (rename_i x _; cases x <;> rfl)) _ _ _ b.2.2.2⟩⟩
  let X : (Layer.W H E).Prog (Prop × Table p L × (Run p × Bytes × Sig) × List (Word p) × State p L) := do
    let ω ← sample (unif (Table p L))
    let y ← aside Oracle.law (𝒜.serve (host H E sl ω) ([], State.empty))
    let pk := keyOf E ω y.2.2 y.1.1
    pure (← accepts (Layer.W H E).hash 55 (PK.of pk.1 pk.2) y.1.2.1 y.1.2.2, ω, y)
  have i0 : Inv (([] : List (Word p)), (State.empty : State p L)) := ⟨LabelInv.empty, fun _ _ _ h => by simp [State.empty] at h⟩
  have hA (ω : Table p L) : Leaves (fun y => Inv y.2)
      (aside Oracle.law (𝒜.serve (host (Q := Empty) (R := fun _ => Unit) H E sl ω) ([], State.empty))) :=
    leaves_map Prod.fst (serve_fst _ _ _ (serve_inv (host_inv H E sl ω) 𝒜 _ i0))
  have hX : Leaves (fun z => Inv z.2.2.2) X :=
    leaves_bind_all _ fun ω => leaves_bind (leaves_mono (hA ω) fun y hy => leaves_bind_all _ fun _ => hy)
  have e1 : game H E sl count n 𝒜 = (fun z => z.1 ∧ z.2.2.1.1 ∈ z.2.2.2.2.born ∧ ¬ Approved z.2.2.2.1 z.2.2.1.1 z.2.2.1.2.1 ∧
      z.2.2.2.2.born.length ≤ count ∧ ∀ r' ∈ z.2.2.2.2.born, (z.2.2.2.2.lanes r').length ≤ n) <$> X := by
    simp only [game, X, map_bind, map_pure]
  have e2 : Engine.game H E sl count n (toEngine 𝒜) = (fun z => z.1 ∧ z.2.2.1.1 ∈ z.2.2.2.2.born ∧
      ¬ z.2.2.2.2.Signed z.2.2.1.1 z.2.2.1.2.1 ∧
      z.2.2.2.2.born.length ≤ count ∧ ∀ r' ∈ z.2.2.2.2.born, (z.2.2.2.2.lanes r').length ≤ n) <$> X := by
    simp only [Engine.game, play, joined, aside, serve_map, X, map_bind, map_pure, bind_assoc, pure_bind, bind_map_left,
      Functor.map_map]
  rw [e1, e2]
  refine Env.pr_mono_map (Layer.W H E).env _ fun z hz h => ⟨h.1, h.2.1, fun hs => h.2.2.1 (signed_approved ?_ hs), h.2.2.2⟩
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  exact lawWith_leaves hX t w hw
end GyreHelped.Approved
