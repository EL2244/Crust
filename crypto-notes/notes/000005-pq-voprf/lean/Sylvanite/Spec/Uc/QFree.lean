import Sylvanite.Spec.Uc.QSim
import Sylvanite.Spec.Math.Quantum.OpenDefs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-!
Hash inputs of other protocols. `QSim.global` sends them to the global oracle and the others to a
given simulator. `envFree` is the environment that answers them itself.
-/
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} {M : Reg Q}

open Classical in
/-- The query on the basis states whose input has the property `P`, and nothing elsewhere. -/
noncomputable def Query.within (q : Query R M) (P : Option Q → Prop) : Query R M where
  at' w := if P (q.at' w) then q.at' w else none
  σ H := Equiv.Perm.ofSubtype ((q.σ H).subtypePerm (p := fun w => P (q.at' w)) fun w => by rw [q.keeps])
  dom w x h := by split_ifs at h; exact q.dom w x h
  reads H H' w h := by
    by_cases e : P (q.at' w)
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => P (q.at' w)) _ e,
        Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => P (q.at' w)) _ e]
      exact q.reads H H' w fun x hx => h x (by rw [if_pos e, hx])
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => P (q.at' w)) _ e,
        Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => P (q.at' w)) _ e]
  keeps H w := by
    by_cases e : P (q.at' w)
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => P (q.at' w)) _ e]; simp [q.keeps]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => P (q.at' w)) _ e]

open Classical in
theorem Query.within_σ (q : Query R M) (P : Option Q → Prop) (H w) :
    (q.within P).σ H w = if P (q.at' w) then q.σ H w else w := by
  dsimp only [Query.within]
  split_ifs with e
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => P (q.at' w)) _ e]; rfl
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => P (q.at' w)) _ e]

theorem Query.commutes_within {q : Query R M} {K} (h : (Op.query q).Commutes K) (P) :
    (Op.query (q.within P)).Commutes K := by
  classical
  refine ⟨fun H v w => ?_, fun v w e => by simp only [Query.within, h.2 v w e]⟩
  have k : ∀ w, q.at' ((q.within P).σ H w) = q.at' w := fun w => by
    rw [within_σ]; split_ifs; exacts [q.keeps H w, rfl]
  by_cases e : q.at' v = q.at' w
  · rw [within_σ, within_σ, e]; split_ifs; exacts [h.1 H v w, rfl]
  · rw [of_not_not (mt (h.2 v w) e), of_not_not (mt (h.2 _ _) (by rwa [k, k]))]

/-- The same register with further inputs in its domain. -/
@[reducible] def Reg.widen [DecidableEq Q] (M : Reg Q) (D : Finset Q) : Reg Q where
  W := M.W
  D := M.D ∪ D
  init := M.init

variable [DecidableEq Q] {Y : Type} {RY : Y → Type} (D : Finset Q)

def Query.widen (q : Query R M) : Query R (M.widen D) :=
  ⟨q.at', q.σ, fun w x h => Finset.mem_union_left _ (q.dom w x h), q.reads, q.keeps⟩

def widenStep : ∀ x : Op R M ⊕ Y, Prog R (M.widen D) Y RY (SumR OpR RY x)
  | .inl (.act I) => Comp.ask (Q := Op R (M.widen D) ⊕ Y) (R := SumR OpR RY) (.inl (.act I))
  | .inl (.query q) => Comp.ask (Q := Op R (M.widen D) ⊕ Y) (R := SumR OpR RY) (.inl (.query (q.widen D)))
  | .inr y => Comp.ask (Q := Op R (M.widen D) ⊕ Y) (R := SumR OpR RY) (.inr y)

theorem Prog.Commutes.widen {α K} {c : Prog R M Y RY α} (h : c.Commutes K) :
    Prog.Commutes (M := M.widen D) K (c.subst (widenStep D)) := by
  induction h with
  | pure a => exact .pure _
  | op o k h _ ih => cases o <;> exact .op _ _ h ih
  | call y k _ ih => exact .call _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

end Sylvanite.Quantum

namespace Sylvanite.Final.Uc
open Quantum Model
variable {Q O Leak α : Type} {R : Q → Type} {M : Reg Q} [DecidableEq Q] (free : Q → Prop)

/-- The input is free. -/
def Free (o : Option Q) : Prop := ∃ q, o = some q ∧ free q

variable (X : QSim R O M Leak)

abbrev QSim.wide : Reg (Q ⊕ Point) := X.reg.widen (M.D.map ⟨.inl, Sum.inl_injective⟩)

/-- A query of the environment, made to the global oracle. -/
def QSim.forward (q : Query R M) : Query (XR R O) X.wide where
  at' w := (q.at' (X.e w).1).map .inl
  σ H := X.e.symm.permCongr ((q.σ fun x => H (.inl x)).prodCongr (.refl _))
  dom w x h := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (q.dom _ _ e))
  reads H H' w h := by
    simp [Prod.map, q.reads (fun x => H (.inl x)) (fun x => H' (.inl x)) (X.e w).1 fun x e =>
      h (.inl x) (by rw [e]; rfl)]
  keeps H w := by simp [q.keeps]

open Classical in
noncomputable def QSim.global : QSim R O M Leak :=
  { X with
    reg := X.wide
    wake := fun s => (X.wake s).subst (widenStep _)
    query := fun q s => (X.wake s).subst (widenStep _) >>= fun s =>
      Comp.ask (Q := Op _ X.wide ⊕ _) (R := SumR OpR (YR R O))
        (.inl (.query (X.forward (q.within (Free free))))) >>= fun _ =>
      (X.query (q.within (¬ Free free ·)) s).subst (widenStep _)
    call := fun
      | .inl q, s => if free q then
          (·, s) <$> Comp.ask (Q := Op _ X.wide ⊕ _) (R := SumR OpR (YR R O)) (.inr (.inl (.inl q)))
        else (X.call (.inl q) s).subst (widenStep _)
      | .inr q, s => (X.call (.inr q) s).subst (widenStep _)
    wake_local := fun s K => (X.wake_local s K).widen _
    query_local := fun q s K h => ((X.wake_local s K).widen _).bind fun s => by
      refine .op _ _ ⟨fun H v w => ?_, fun v w e => ?_⟩ fun _ =>
        (X.query_local _ s K (Query.commutes_within h _)).widen _
      · simp [QSim.forward, onLeft, (Query.commutes_within h _).1]
      · simp only [onLeft, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at e
        exact congrArg (Option.map _) ((Query.commutes_within h _).2 _ _ e.2)
    call_local := by
      rintro (q | q) s K
      · dsimp only; split_ifs
        exacts [.call _ _ fun _ => .pure _, (X.call_local _ s K).widen _]
      · exact (X.call_local _ s K).widen _ }

/-- The calls `hash` become queries of the adversary. -/
def unhash {M : Model Q R} {free : Q → Prop} : ∀ q : (M.E ⊕ Q) ⊕ Call free,
    Env M (fun _ => False) Leak (SumR (SumR M.RE R) (Call.Ans R Leak) q)
  | .inl q => alone (Comp.ask q)
  | .inr (.hash q _) => alone (hon (Comp.ask q))
  | .inr (.key src) => call (RG := Call.Ans R Leak) (.key src)
  | .inr (.corrupt i) => call (RG := Call.Ans R Leak) (.corrupt i)
  | .inr (.upkeep i) => call (RG := Call.Ans R Leak) (.upkeep i)
  | .inr (.eval i t r) => call (RG := Call.Ans R Leak) (.eval i t r)
  | .inr (.value i t x) => call (RG := Call.Ans R Leak) (.value i t x)
  | .inr (.check i t x y) => call (RG := Call.Ans R Leak) (.check i t x y)
  | .inr (.cli q) => call (RG := Call.Ans R Leak) (.cli q)

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {G : Type} {RG : G → Type}

open Classical in
/-- Free inputs are answered from a table. -/
noncomputable def ownFree : ∀ x : (Op R M ⊕ Q) ⊕ G, Log Q R →
    Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) (SumR (SumR OpR R) RG x × Log Q R)
  | .inl (.inl (.query q)), L => do
    let (H, L) ← Comp.coin ((readAll Comp.ask M.D.toList).run (ro (unif R)) L)
    let _ ← Comp.ask (R := SumR (SumR OpR R) RG) (.inl (.inl (.act (.perm ((q.within (Free free)).σ H)))))
    (·, L) <$> Comp.ask (R := SumR (SumR OpR R) RG) (.inl (.inl (.query (q.within (¬ Free free ·)))))
  | .inl (.inr q), L => if free q then Comp.coin (ro (unif R) q L) else
      (·, L) <$> Comp.ask (R := SumR (SumR OpR R) RG) (.inl (.inr q))
  | x, L => (·, L) <$> Comp.ask x

noncomputable def localFree (A : (qrom R M).Adv G RG α) : (qrom R M).Adv G RG α :=
  Prod.fst <$> Comp.sim (ownFree free) A []

noncomputable def envFree {free : Q → Prop} (Z : Env (qrom R M) free Leak α) :
    Env (qrom R M) (fun _ => False) Leak α := localFree free (Z.subst unhash)

end Sylvanite.Final.Uc
