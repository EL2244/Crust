import Sylvanite.Spec.Uc.QCosts
import Sylvanite.Proof.Math.Uc.QMixFitted
import Sylvanite.Proof.Math.Uc.QMixAlt
import Sylvanite.Spec.Math.Uc.QDevRenDefs
import Sylvanite.Proof.Math.Uc.QFreeIdeal
import Sylvanite.Spec.Math.Uc.QHonestMain
import Sylvanite.Proof.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Proof.Math.Uc.QNumbers
import Sylvanite.Proof.Math.Uc.TieLazy
/-!
Lemmas for the simulator for mixed keys beside the strings of other protocols: engines that do not use the global hash
function, and counts of corruptions under `envFree`.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure

section Mute
variable {Q O Ω Ω' C C' Leak : Type} {R : Q → Type} {RΩ : Ω → Type} {RΩ' : Ω' → Type} {RC : C → Type}
  {RC' : C' → Type} {M : Reg Q}

/-- Counts classical reads of the global hash function. -/
def wString : YQ Q → ℕ
  | .inl (.inl _) => 1
  | _ => 0

/-- The engine does not use the global hash function. -/
structure Open.Mute (V : Open R O RΩ RC M Leak) : Prop where
  dom : ∀ q, .inr (.inl q) ∉ V.reg.D
  wake : ∀ s, (V.wake s).Cost (weight 0 (Sum.elim (fun _ => 0) wString)) 0
  query : ∀ q s, (V.query q s).Cost (weight 0 (Sum.elim (fun _ => 0) wString)) 0
  call : ∀ q s, (V.call q s).Cost (weight 0 (Sum.elim (fun _ => 0) wString)) 0

theorem beside_mute [∀ q, Nonempty (RΩ q)] [∀ q, Nonempty (RΩ' q)] [∀ x, Nonempty (XR R O x)]
    [DecidableEq Ω'] [DecidableEq Q] {M' : Reg (Ω ⊕ (Q ⊕ Point))} (Ψ : Phys RΩ RΩ' M'.left C RC C' RC') (x s) :
    ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s).Cost (weight 0 (Sum.elim (fun _ => 0) wString))
      (weight 0 (Sum.elim (fun _ => 0) wString) x) := by
  have lift : ∀ {β} (c : Prog RΩ' Ψ.reg C' RC' β), (Ψ.lift (RP := XR R O) (RG := YR R O) c).Cost
      (weight 0 (Sum.elim (fun _ => 0) wString)) 0 := fun c =>
    Cost.subst (w := fun _ => 0) (by rintro ((_ | _) | _) <;> exact Cost.ask _) (Cost.zero c)
  rcases x with (I | q) | c | y
  exacts [(Cost.ask _).map _, ((lift _).bind (m := 0) fun _ => (Cost.ask _).map _).map _, lift _,
    (Cost.ask _).map _]

theorem Open.Mute.comp [∀ q, Nonempty (RΩ q)] [∀ q, Nonempty (RΩ' q)] [∀ x, Nonempty (XR R O x)]
    [DecidableEq Ω'] [DecidableEq Q] {V : Open R O RΩ RC M Leak} (h : V.Mute)
    (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC') :
    Open.Mute (V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak) :=
  ⟨fun q e => h.dom q (by simpa using Finset.inr_mem_disjSum.1 e),
    fun s => Cost.sim (beside_mute Ψ) (h.wake _) _, fun q s => Cost.sim (beside_mute Ψ) (h.query _ _) _,
    fun q s => (Cost.sim (beside_mute Ψ) (h.call _ _) _).map _⟩

variable {Q' : Type} {R' : Q' → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] (K : Wrap.Kit S O)
  (blank : O) (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

namespace Wrap
theorem opened_mute (X : Final.QSim R R' M Leak) : (opened RC K X blank fgn ld).Mute := by
  let w : ((WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ := fun
    | .inl (.inr x) => wString (.inl x)
    | _ => 0
  have re : ∀ {α} {c : SimProg (WO RC K X blank) α}, c.Cost w 0 → (c.subst (openRegroup RC K X blank)).Cost
      (weight 0 (Sum.elim (fun _ => 0) wString)) 0 := fun h => h.subst (by
    rintro ((((_ | _) | _) | _) | _) <;> exact Cost.ask (R := SumR OpR (SumR (RE R R' RC) (YR R O))) _)
  have one : ∀ x, w x = 0 → Cost w (ask x : SimProg (WO RC K X blank) _) 0 := fun x e => e ▸ Cost.ask x
  have pk : ∀ b p, (peek (W := WO RC K X blank) b p).Cost w 0 := fun b p => one (.inl (.inr (.inr _))) rfl
  have run : ∀ {α} (c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)) s,
      (openRun RC K X blank c s).Cost w 0 := fun c s => by
    refine (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _).map _
    rintro ((I | q) | q | p) b
    iterate 3 exact (one _ rfl).map _
    dsimp only [openOp]; unfold purchase; dsimp only
    repeat' first
      | exact (pk _ _).map _
      | exact .pure _ _
      | exact (one _ rfl).map _
      | split
  have lo : ∀ q s, (lowOn (S := S) (openEng RC K X blank) q s).Cost w 0 := fun q s => by
    cases q <;> dsimp only [lowOn]
    any_goals first | exact run _ _ | exact (run _ _).map _ | exact .pure _ _
    exact (run _ _).bind (m := 0) fun _ => (pk _ _).bind (m := 0) fun _ => (run _ _).map _
  have co : ∀ q s, (coreOn K (openEng RC K X blank) q s).Cost w 0 := fun q s => by
    refine (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _).map _
    rintro (((I | q) | q) | q) s
    exacts [((run _ _).map _).bind (m := 0) fun _ => (one _ rfl).map _,
      run (fun t => ((), ·) <$> X.query q t) _, run _ _, lo _ _]
  have pe : ∀ i t l s, (permitsOn (openEng RC K X blank) i t l s).Cost w 0 := fun i t l => by
    induction l with
    | nil => exact fun _ => .pure _ _
    | cons n l ih => exact fun _ => (run _ _).bind (m := 0) fun _ => ih _
  refine ⟨fun q e => by simpa using Finset.inr_mem_disjSum.1 e, fun s => re (((run _ _).map _).map _),
    fun q s => re (((run _ _).map _).bind (m := 0) fun _ => (one _ rfl).bind (m := 0) fun _ => (run _ _).map _),
    fun q s => re ?_⟩
  · rcases q with (q | q) | l | pk
    · dsimp only [openCall]; split
      exacts [(one _ rfl).map _, (run _ _).map _]
    · refine Cost.map ?_ _
      cases q <;> dsimp only [callOn]
      any_goals first | exact co _ _ | exact (run _ _).map _
      refine (co _ _).bind (m := 0) fun _ => ?_
      split
      exacts [(pe _ _ _ _).map _, .pure _ _]
    · exact .pure _ _
    · exact (one _ rfl).map _
end Wrap

attribute [local instance] xrNe in
theorem final_avoids {T N Z : Type} {RZ : Z → Type} [DecidableEq T] [DecidableEq N] [DecidableEq Z]
    [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [∀ c, Nonempty (RΩ c)] (D : Dummy S) (u)
    {V : Open R O RΩ RC M Leak} (h : V.Mute)
    (Ψ : Phys RΩ (Foreign.R2 O RZ : Foreign.Q2 T N Z → Type) V.reg.left C RC (Foreign.Q2 T N Z) (Foreign.R2 O RZ))
    (name : N → Point) (free : Q → Prop) : (Mix.final D u V Ψ name).Avoids free := by
  have down : ∀ {α} {p : Prog (SumR RΩ (XR R O)) V.reg (C ⊕ YQ Q) (SumR RC (YR R O)) α},
      p.Cost (weight 0 (Sum.elim (fun _ => 0) wString)) 0 → ∀ s L,
      ((p.sim (Ψ.beside (YQ Q) (YR R O)).step s).sim ((own O T R RZ name).phys Ψ.wide .inl
        fun x => ask (R := YR R O) (.inl x)).step L).Cost (wFree free) 0 := fun hp s L => by
    refine Cost.sim (w := weight 0 (Sum.elim (fun _ => 0) wString)) ?_ (Cost.sim (beside_mute Ψ) hp _) _
    rintro ((I | q) | ((t | n) | z) | (y | y) | y) L
    · exact (Cost.ask _).map _
    · exact .sample _ _ _ fun _ => .query (w := wFree free) _ _ 0 fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
    · exact .query (w := wFree free) _ _ 0 fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
    · exact ((Cost.ask _).mono (by simp only [wFree]; split_ifs <;> simp [weight, wString])).map _
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).map _
  have fr : ∀ {α} (c : Comp _ _ α) t, (c.sim V.call t).Cost (weight 0 (Sum.elim (fun _ => 0) wString)) 0 :=
    fun c t => Cost.sim (w := fun _ => 0) h.call (Cost.zero c) t
  refine ⟨fun q e _ => ?_, fun s => down ((fr ..).bind (m := 0) fun _ => (h.wake _).map _) _ _,
    fun q s => down ((fr ..).bind (m := 0) fun _ => (h.query ..).map _) _ _, fun q s => Cost.map ?_ _⟩
  · obtain ⟨x, hx, e⟩ := Finset.mem_biUnion.1 e
    rcases x with ((t | n) | z) | x <;> simp [own] at e
    subst e
    exact h.dom q (by simpa using Finset.inr_mem_disjSum.1 hx)
  · erw [sim_map]
    exact (down ((fr (Mix.fronted D u q s.1.1.1) s.1.1.2).map fun o => (o.1.1, o.1.2, o.2)) s.1.2 s.2).map _
end Mute

section Free
variable {Q Leak α : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {free : Q → Prop} (S : Scheme Q R Leak) {Z : Env (qrom R M) free Leak α} {m : ℕ}

theorem corrupts_envFree (h : Calls Z wCorrupts m) : Calls (envFree Z) wCorrupts m := by
  refine (Cost.sim ?_ (Cost.subst (w' := Sum.elim (fun _ => 0) wCorrupts) ?_ h) _).map _
  · rintro (((I | q) | q) | g) L
    · exact (Cost.ask _).map _
    · exact .sample _ _ _ fun o => Cost.query _ _ 0 fun _ => (Cost.ask _).map _
    · simp only [ownFree]; split_ifs
      exacts [Cost.coin .., (Cost.ask _).map _]
    · exact (Cost.ask _).map _
  · rintro (q | q)
    · exact Cost.ask _
    · cases q <;> exact Cost.ask _

end Free

theorem wCorrupt_eq {free : Bytes → Prop} : Call.wCorrupt (free := free) = wCorrupts := by
  funext q; cases q <;> rfl

end Sylvanite.Final.Uc
