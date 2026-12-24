import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Quantum.OpenDefs
import Sylvanite.Proof.Math.Uc.QMixBookBase
/-! Engines that leave a set of points alone and name no function there. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O Ω Ω' C C' Leak : Type} {R : Q → Type} {RΩ : Ω → Type} {RΩ' : Ω' → Type} {RC : C → Type}
  {RC' : C' → Type} {M : Reg Q} (Nm : Point → Prop)

open Classical in
/-- Counts classical reads of points in `Nm`. -/
noncomputable def wYQ : YQ Q → ℕ
  | .inl (.inr p) => if Nm p then 1 else 0
  | _ => 0

structure Open.Plain (V : Open R O RΩ RC M Leak) : Prop where
  dom : ∀ p, Nm p → .inr (.inr p) ∉ V.reg.D
  wake : ∀ s, (V.wake s).Cost (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm))) 0
  query : ∀ q s, (V.query q s).Cost (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm))) 0
  call : ∀ q s, (V.call q s).Cost (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm))) 0
  labels : ∀ j r s, (V.call (.inl (.inr (.finish j r))) s).Ends fun o => ∀ ls ∈ o.1.2, ∀ l ∈ ls, Mix.Off Nm l

theorem _root_.Sylvanite.Comp.Ends.sim_fst {A B σ α} {RA : A → Type} {RB : B → Type} {P : α → Prop}
    {c : Comp A RA α} (h : c.Ends P) (k : ∀ a, σ → Comp B RB (RA a × σ)) (s) :
    (c.sim k s).Ends fun o => P o.1 := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q f _ ih => exact Ends.bind' _ fun o => ih _ _
  | sample p f _ ih => exact .sample _ _ fun b => ih b s

theorem _root_.Sylvanite.Comp.Ends.subst' {A B α} {RA : A → Type} {RB : B → Type} {P : α → Prop}
    {c : Comp A RA α} (h : c.Ends P) (k : ∀ a, Comp B RB (RA a)) : (c.subst k).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q f _ ih => exact Ends.bind' _ ih
  | sample p f _ ih => exact .sample _ _ ih

theorem _root_.Sylvanite.Comp.Ends.mapOf {A α β} {RA : A → Type} {P : β → Prop} {f : α → β}
    {c : Comp A RA α} (h : c.Ends fun a => P (f a)) : (f <$> c).Ends P := h.bind fun _ ha => .pure _ ha

variable {Nm} in
theorem Open.Plain.comp [∀ q, Nonempty (RΩ q)] [∀ q, Nonempty (RΩ' q)] [∀ x, Nonempty (XR R O x)]
    [DecidableEq Ω'] [DecidableEq Q] {V : Open R O RΩ RC M Leak} (h : V.Plain Nm)
    (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC') :
    Open.Plain Nm (V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak) := by
  have lift : ∀ {β} (c : Prog RΩ' Ψ.reg C' RC' β), (Ψ.lift (RP := XR R O) (RG := YR R O) c).Cost
      (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm))) 0 := fun c =>
    Cost.subst (w := fun _ => 0) (by rintro ((_ | _) | _) <;> exact Cost.ask _) (Cost.zero c)
  have st : ∀ x s, ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s).Cost (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm)))
      (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm)) x) := by
    rintro ((I | q) | c | y) s
    exacts [(Cost.ask _).map _, ((lift _).bind (m := 0) fun _ => (Cost.ask _).map _).map _, lift _,
      (Cost.ask _).map _]
  exact ⟨fun p hp e => h.dom p hp (by simpa using Finset.inr_mem_disjSum.1 e),
    fun s => Cost.sim st (h.wake _) _, fun q s => Cost.sim st (h.query _ _) _,
    fun q s => (Cost.sim st (h.call _ _) _).map _, fun j r s => ((h.labels j r _).sim_fst _ _).mapOf⟩

namespace Wrap
variable {Q' : Type} {R' : Q' → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] (K : Kit S O)
  (X : Final.QSim R R' M Leak) (blank : O) (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

variable {Nm} in
theorem opened_plain (h₁ : ∀ p, ¬ Nm (spare p)) (h₂ : ∀ i a, ¬ Nm (.own i, a)) :
    (opened RC K X blank fgn ld).Plain Nm := by
  let w : ((WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ := fun
    | .inl (.inr x) => wYQ Nm (.inl x)
    | _ => 0
  have re : ∀ {α} {c : SimProg (WO RC K X blank) α}, c.Cost w 0 → (c.subst (openRegroup RC K X blank)).Cost
      (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm))) 0 := fun h => h.subst (by
    rintro ((((_ | _) | _) | _) | _) <;> exact Cost.ask (R := SumR OpR (SumR (RE R R' RC) (YR R O))) _)
  have one : ∀ x, w x = 0 → Cost w (ask x : SimProg (WO RC K X blank) _) 0 := fun x e => e ▸ Cost.ask x
  have pk : ∀ b p, (peek (W := WO RC K X blank) b p).Cost w 0 := fun b p => one (.inl (.inr (.inr _))) (by
    refine if_neg ?_
    split_ifs; exacts [h₁ _, h₂ _ _])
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
  refine ⟨fun p hp e => ?_, fun s => re (((run _ _).map _).map _),
    fun q s => re (((run _ _).map _).bind (m := 0) fun _ => (one _ rfl).bind (m := 0) fun _ => (run _ _).map _),
    fun q s => re ?_, fun j r s => Ends.subst' (Ends.mapOf ?_) _⟩
  · simp only [opened, Finset.inr_mem_disjSum, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq] at e
    obtain ⟨a, -, rfl | rfl⟩ := e
    exacts [h₁ _ hp, h₂ _ _ hp]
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
  · have : (core (M := qrom R M) K (.finish j r) s.2.1).Ends fun o => ∀ ls ∈ o.1.2, ∀ l ∈ ls, Mix.Off Nm l := by
      dsimp only [core]
      split
      · exact .pure _ (by simp [Mix.Off])
      refine Ends.bind' _ fun o => ?_
      split
      swap; · exact .pure _ (by simp [Mix.Off])
      split
      · exact .pure _ (by simp [Mix.Off])
      · exact Ends.bind' _ fun _ => .pure _ (by simp [Mix.Off])
    refine Ends.bind (P := fun o => ∀ ls ∈ o.1.2, ∀ l ∈ ls, Mix.Off Nm l) (this.sim_fst _ _).mapOf fun o ho => ?_
    dsimp only
    split
    exacts [Ends.mapOf ((Ends.triv _).mono fun _ _ => ho), .pure _ ho]

end Wrap
end Sylvanite.Final.Uc
