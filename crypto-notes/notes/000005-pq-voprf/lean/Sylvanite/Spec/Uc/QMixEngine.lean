import Sylvanite.Spec.Uc.QMixPeel
import Sylvanite.Spec.Uc.QFree
import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Spec.Math.Uc.QMixWorld
/-!
The engine for mixed keys. It reads inputs that name another key from an oracle of their own and
hands everything else to the simulator for honest keys, whose outer oracle is external here.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
variable {Q O Leak Q' C : Type} {R : Q → Type} {R' : Q' → Type} {RC : C → Type} {S : Scheme Q R Leak}
  [Fintype O] [Nonempty O] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] (K : Kit S O) {M : Reg Q} (X : Final.QSim R R' M Leak)

/-- The oracle for foreign inputs and the outer oracle; and these with the further calls. -/
abbrev RT (R : Q → Type) (R' : Q' → Type) : Q ⊕ Q' → Type := SumR R R'
abbrev RE (R : Q → Type) (R' : Q' → Type) (RC : C → Type) : (Q ⊕ Q') ⊕ C → Type := SumR (RT R R') RC
instance (x : Q ⊕ Q') : Nonempty (RT R R' x) := by cases x <;> infer_instance
instance (x : (Q ⊕ Q') ⊕ C) : Nonempty (RE R R' RC x) := by cases x <;> infer_instance

open Classical in
@[reducible] noncomputable def openReg : Reg ((Q ⊕ Q') ⊕ (Q ⊕ Point)) where
  W := X.reg.W
  D := (M.D.disjSum X.reg.D.toLeft).disjSum (regOf (Q := Q) X).D
  init := X.reg.init

/-- A query of `X`. -/
noncomputable def openQuery (bytes : O → Bytes) (cs : List ℕ) (b : Purse O) (q : Query (SimR R') X.reg) :
    Query (Wide (RT R R') R O) (openReg X) where
  at' w := (q.at' w).map (Sum.elim (fun c => .inl (.inr c)) fun p => .inr (.inr (site b p)))
  σ H := q.σ (shown bytes cs b (fun | .inl c => H (.inl (.inr c)) | .inr _ => none) fun x => H (.inr x))
  dom w x h := by
    rcases e : q.at' w with _ | c | p <;> simp [e] at h <;> subst h
    · simpa using q.dom w _ e
    · simp only [Finset.inr_mem_disjSum, Finset.mem_biUnion]
      refine ⟨p, by simpa using q.dom w _ e, ?_⟩
      unfold site; split <;> simp
  reads ω ω' w h := q.reads _ _ w fun c e => by
    rcases c with c | p
    · exact h (.inl (.inr c)) (by simp [e])
    · simp only [shown, h (.inr (.inr (site b p))) (by simp [e])]
  keeps ω w := by rw [q.keeps]

/-- The environment's query on the basis states that read a foreign input or none. -/
noncomputable def foreignQuery (f : Q → Bool) (q : Query R M) : Query (Wide (RT R R') R O) (openReg X) where
  at' w := ((q.at' (X.e w).1).filter f).map fun c => .inl (.inl c)
  σ H := (X.e.trans ((q.onB (·.all f) fun c => H (.inl (.inl c))).prodCongr (.refl _))).trans X.e.symm
  dom w c h := by
    obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using q.dom _ _ (Option.filter_eq_some_iff.1 e).1
  reads H H' w h := congrArg (fun a => X.e.symm (a, (X.e w).2)) (q.onB_reads _ fun hp c e =>
    h _ (by rw [e] at hp; rw [show q.at' (X.e w).1 = _ from e]; simpa using hp))
  keeps H w := by simp [q.at_onB]

variable (RC) (blank : O)

noncomputable abbrev WO := wideWorld R (RT R R') (RE R R' RC) (openReg X) K.bytes blank

noncomputable def effect (x : (WO RC K X blank).M.E) : SimProg (WO RC K X blank) ((WO RC K X blank).M.RE x) :=
  alone (Comp.ask (Q := (WO RC K X blank).M.E ⊕ _) (R := SumR (WO RC K X blank).M.RE (XR R O)) (.inl x))

/-- A call of `X`'s program. -/
noncomputable def openOp (cs : List ℕ) : ∀ x : Op (SimR R') X.reg ⊕ (Q' ⊕ Triple), Purse O →
    SimProg (WO RC K X blank) (SumR OpR (SimR R') x × Purse O)
  | .inl (.act I), b => (·, b) <$> effect RC K X blank (.inl (.act I))
  | .inl (.query q), b => (·, b) <$> effect RC K X blank (.inl (.query (openQuery X K.bytes cs b q)))
  | .inr (.inl q), b => (·, b) <$> effect RC K X blank (.inr (.inl (.inr q)))
  | .inr (.inr p), b => purchase (S := S) p b

noncomputable def openRun {α} (c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ))
    (s : X.σ × Purse O) : SimProg (WO RC K X blank) (α × X.σ × Purse O) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (c s.1).sim (openOp RC K X blank (X.corrupt s.1)) s.2

noncomputable def openWake (s : X.σ × Purse O) : SimProg (WO RC K X blank) (X.σ × Purse O) :=
  Prod.snd <$> openRun RC K X blank (fun t => ((), ·) <$> X.wake t) s

/-- `X` under the core. -/
noncomputable def openEng : ∀ q : ((qrom R M).E ⊕ Q) ⊕ Final.SimQ, X.σ × Purse O →
    SimProg (WO RC K X blank) (SumR (SumR (qrom R M).RE R) (Final.SimQ.Ans Leak) q × X.σ × Purse O)
  | .inl (.inl (.act I)), s => openWake RC K X blank s >>= fun t =>
      (·, t) <$> effect RC K X blank (.inl (.act (I.onLeft X.e)))
  | .inl (.inl (.query q)), s => openRun RC K X blank (fun t => ((), ·) <$> X.query q t) s
  | .inl (.inr q), s => openRun RC K X blank (X.call (.inl q)) s
  | .inr q, s => openRun RC K X blank (X.call (.inr q)) s

noncomputable def openRegroup : ∀ x : ((WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple,
    Prog (Wide (RT R R') R O) (openReg X) (((Q ⊕ Q') ⊕ C) ⊕ YQ Q) (SumR (RE R R' RC) (YR R O))
      (SumR (SumR (WO RC K X blank).M.RE (XR R O)) (fun _ => Option O) x)
  | .inl (.inl (.inl o)) => Comp.ask (Q := Op _ (openReg X) ⊕ _) (R := SumR OpR (SumR (RE R R' RC) (YR R O))) (.inl o)
  | .inl (.inl (.inr c)) => Comp.ask (Q := Op _ (openReg X) ⊕ _) (R := SumR OpR (SumR (RE R R' RC) (YR R O)))
      (.inr (.inl c))
  | .inl (.inr q) => Comp.ask (Q := Op _ (openReg X) ⊕ _) (R := SumR OpR (SumR (RE R R' RC) (YR R O)))
      (.inr (.inr (.inl q)))
  | .inr p => Comp.ask (Q := Op _ (openReg X) ⊕ _) (R := SumR OpR (SumR (RE R R' RC) (YR R O)))
      (.inr (.inr (.inr p)))

/-- The honest references, and the state of the simulator for honest keys. -/
abbrev OpenSt (_ : Kit S O) (X : Final.QSim R R' M Leak) := List Bytes × Core S × X.σ × Purse O

variable (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

noncomputable def openAsk (q : Query R M) (s : OpenSt K X) : SimProg (WO RC K X blank) (OpenSt K X) := do
  let t ← openWake RC K X blank s.2.2
  effect RC K X blank (.inl (.query (foreignQuery X (fgn s.1) q)))
  (fun o => (s.1, s.2.1, o.2)) <$>
    openRun RC K X blank (fun t => ((), ·) <$> X.query (q.part fun c => !fgn s.1 c) t) t

noncomputable def openCall : ∀ q : (Q ⊕ SimQ) ⊕ Note, OpenSt K X → SimProg (WO RC K X blank)
    (SumR (SumR R (SimQ.Ans Leak)) (fun _ => Unit) q × OpenSt K X)
  | .inl (.inl q), s => if fgn s.1 q then (·, s) <$> effect RC K X blank (.inr (.inl (.inl q))) else
      (fun o => (o.1, s.1, s.2.1, o.2)) <$> openRun RC K X blank (X.call (.inl q)) s.2.2
  | .inl (.inr q), s => Prod.map id (s.1, ·) <$> callOn K (openEng RC K X blank) q s.2
  | .inr (.names l), s => pure ((), l, s.2)
  | .inr (.accepted pk), s => (fun _ => ((), s)) <$> effect RC K X blank (.inr (.inr (ld pk)))

theorem open_closed (A) : Closed (WO RC K X blank) fun c =>
    Prog.Commutes A (c.subst (openRegroup RC K X blank)) where
  pure _ := .pure _
  bind h h' := by rw [Comp.subst_bind]; exact h.bind h'
  sample p _ h := .sample p _ h
  read _ := .call _ _ fun _ => .pure _

theorem open_op {A} (o : Op (Wide (RT R R') R O) (openReg X)) (h : Op.Commutes (M := openReg X) A o) :
    Prog.Commutes (M := openReg X) A ((effect RC K X blank (.inl o)).subst (openRegroup RC K X blank)) :=
  Prog.Commutes.op (M := openReg X) (K := A) o _ h fun _ => .pure _

theorem open_run {α} {A} {c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)}
    (h : ∀ t, (c t).Commutes A) (s) :
    Prog.Commutes (M := openReg X) A ((openRun RC K X blank c s).subst (openRegroup RC K X blank)) := by
  have hP := open_closed RC K X blank A
  refine hP.map ?_ _
  generalize s.2 = t
  have := h s.1
  generalize c s.1 = c at this
  induction this generalizing t with
  | pure a => exact .pure _
  | sample p k _ ih => exact hP.sample p fun b => ih b t
  | call y k _ ih =>
    refine hP.bind ?_ fun o => ih _ _
    rcases y with q | p
    · exact hP.map (.call _ _ fun _ => .pure _) _
    · dsimp only [openOp]; unfold purchase; dsimp only
      repeat' first
        | exact hP.map (hP.read _) _
        | exact hP.pure _
        | exact hP.map (.call _ _ fun _ => .pure _) _
        | split
  | op o k h _ ih =>
    refine hP.bind ?_ fun o => ih _ _
    cases o with
    | act I => exact hP.map (open_op RC K X blank (.act I) h) _
    | query q =>
      refine hP.map (open_op RC K X blank (.query _) (And.intro (fun H => h.1 _) fun v w e => ?_)) _
      simp only [openQuery, h.2 v w e]

/-- The engine. -/
noncomputable def opened : Open R O (RT R R') (RE R R' RC) M Leak where
  Z := X.Z
  reg := openReg X
  e := X.e
  z₀ := X.z₀
  init_eq := X.init_eq
  σ := OpenSt K X
  init := ([], {}, X.init, {})
  wake s := ((fun t => (s.1, s.2.1, t)) <$> openWake RC K X blank s.2.2).subst (openRegroup RC K X blank)
  query q s := (openAsk RC K X blank fgn q s).subst (openRegroup RC K X blank)
  call q s := (openCall RC K X blank fgn ld q s).subst (openRegroup RC K X blank)
  wake_local _ A := (open_closed RC K X blank _).map ((open_closed RC K X blank _).map
    (open_run RC K X blank (fun t => (X.wake_local t A).map _) _) _) _
  query_local q s A h := by
    have hP := open_closed RC K X blank (onLeft X.e A)
    refine hP.bind (hP.map (open_run RC K X blank (fun t => (X.wake_local t A).map _) _) _) fun t =>
      hP.bind (open_op RC K X blank (.query _) ⟨fun H v w => ?_, fun v w e => ?_⟩) fun _ =>
      hP.map (open_run RC K X blank (fun t => (X.query_local _ t A (Query.part_comm h _)).map _) _) _
    · simp [foreignQuery, onLeft, Query.onB_comm h]
    · have := h.2 _ _ fun e' => e (ite_eq_right_iff.2 fun _ => e')
      simp only [foreignQuery, this]
  call_local q s A := by
    have hP := open_closed RC K X blank (onLeft X.e A)
    have r := fun q s => open_run RC K X blank (fun t => X.call_local q t A) s
    rcases q with (q | q) | l | pk
    · dsimp only [openCall]; split
      exacts [hP.map (.call _ _ fun _ => .pure _) _, hP.map (r _ _) _]
    · exact hP.map (hP.callOn K (fun _ _ => r _ _) (fun _ _ _ => r _ _) _ _) _
    · exact .pure _
    · exact hP.map (.call _ _ fun _ => .pure _) _

end Sylvanite.Final.Uc.Wrap
