import Sylvanite.Proof.Math.Quantum.SimMean
import Sylvanite.Proof.Math.Quantum.SimTail
/-! The ideal world of the thin simulator against game R4. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey}
  {mk : Comp (Q₂ C N) (R₂ C N) (Made C N)}

section Ops
variable {Q G : Type} {R : Q → Type} {RG : G → Type} {Leak : Type} {M' : Model Q R}

/-- The weight `w` on operations alone. -/
abbrev onOps (w : M'.E → ℕ) : (M'.E ⊕ Q) ⊕ G → ℕ := Sum.elim (Sum.elim w fun _ => 0) fun _ => 0

theorem ops_hon (w) {β} (c : Comp Q R β) : Cost (onOps w) (alone (hon c) : M'.Adv G RG β) 0 :=
  Cost.liftL (Cost.subst (w := fun _ => 0) (fun q => Cost.ask (Sum.inr q)) (Cost.zero _))

theorem ops_slimRest {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} (w)
    {A : M'.Adv Srv (Srv.Ans Leak) α} {n} (h : Cost (onOps w) A n) (made) :
    Cost (onOps w) (S.slimRest L X E A made) n := by
  have s : ∀ q, Cost (onOps w) (srv (M := M') (Leak := Leak) q) 0 := fun _ => Cost.ask _
  have v : ∀ i t xs, Cost (onOps w) (values (M := M') (Leak := Leak) i t xs) 0 := fun i t xs => by
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih => exact (s _).bind (m := 0) fun _ => ih.map _
  refine (Cost.sim ?_ h _).map _
  rintro (x | q) t
  · exact ((Cost.ask _).map _).mono (by rcases x with _ | _ <;> exact le_rfl)
  cases q <;> simp only [slimCall]
  case key => exact .pure ..
  case corrupt => split_ifs; exacts [(s _).map _, .pure ..]
  case start => exact ops_hon ..
  case finish => exact ops_hon ..
  all_goals cases t.key _; · exact .pure ..
  case inr.upkeep.some => exact (s _).map _
  case inr.value.some => exact (s _).map _
  case inr.eval.some => dsimp only [Option.elim]; split; exacts [(ops_hon ..).map _, (s _).map _]
  case inr.check.some => exact (s _).bind (m := 0) fun _ => (ops_hon ..).map _
  case inr.session.some =>
    refine (ops_hon ..).bind (m := 0) fun o => ?_
    split_ifs; exacts [.pure .., (v ..).map _]
end Ops

variable {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) {n : ℕ}

open Classical in
/-- The ideal world of the thin simulator ends in `W` at least as often as game R4 does with all keys made, distinct
ids and a successful extractor. This holds for slim adversaries with `q < n / 6` superposition queries, and for any
way `mk` to make keys under which `gameOf` has the same value for `ρ` as for full reading. -/
theorem thin_ge_of (hs : Single T.β E) (h₁ : Singles T) {dl cm}
    (hX : (E.qext _ _ _ : QExtractor C N u).Sound (C.suite N).RelCl dl cm) (hρ : ∀ x, (ρ x).Det)
    (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {A : RestS T M α} (hA : ∀ m, Calls (A m) Srv.wFat 0) {q}
    (hq : ∀ m, Cost (fun | .inl (.inl (.query _)) => 1 | _ => 0) (A m) q) (hn : 6 * q < n)
    (W : α → Prop)
    (hl : ∀ O, gameOf T E T.β.read Pt hT d mk A W O = gameOf T E ρ Pt hT d mk A W O) :
    (Ex ((iter mk u).run (ro (unif (R₂ C N))) []) fun o => if Distinct u o.1 ∧ failed u o.1 = [] then
      Ex (PMF.uniformOfFintype _) fun Z => val4Z T (E.qext _ _ _) (parOf Pt d mk)
        (fun m => T.hat (A m)) o.1
        (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) Z o.2 else 0) ≤
    Pr (T.sch.ideal (thinSimOf T E ρ Pt hT d κ n mk).simulator (T.str (newKeys u >>= A))) W := by
  simp only [← val4_eq]
  exact gameM_le κ hρ hPt hA hq hn W ((mean_gameM hs h₁ hX _ W).congr hl)

end Sylvanite.Final.QPrf.TS
