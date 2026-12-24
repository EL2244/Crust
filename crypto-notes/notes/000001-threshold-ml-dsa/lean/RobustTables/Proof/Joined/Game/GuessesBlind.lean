import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.GuessesBlind

/-! # The simulator reads no key of an honest pair -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Sworn.Guessing (serve_then lift_serve lift_via talk_via half lift_half)
namespace Guessing

section Over
variable {Q α : Type} {A : Q → Type} (k k' : (z : Q) → Prog Q A (A z))
variable (J C) in
/-- A reading of calls, beside the service for signatures and the steps of accounts. -/
def beside : (z : (Q ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C)) → J.Over C Q A (Two (Two A (Scheme.Call.Reply J.Y.Γ p.N)) Groups.Act.Ans z)
  | .inl z => lift (half k z)
  | .inr x => act x
theorem lift_beside (c : Prog (Q ⊕ J.Y.Γ.Call p.N) (Two A (Scheme.Call.Reply J.Y.Γ p.N)) α) : (lift c).via (beside J C k) = lift (c.via (half k)) := by
  rw [lift_via, lift, via_via]; rfl
theorem lowered_via {ex : (z : J.Extra C) → Prog Q A z.Val} (h : ∀ r g e, (ex (.inl (.step r g e))).via k = ex (.inl (.step r g e))) (c : J.Over C Q A α) (L b) :
    (lowered ex c L b).via k = lowered ex (c.via (beside J C k)) L b := by
  rw [lowered, lowered, serve_then logged (half k) k, serve_then (feignedActs ex) (beside J C k) (half k)]
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · rw [beside, lift_serve _ fun _ _ => rfl]
      simp only [Groups.ideal, via_map, via_call]
    · rw [beside, act, own, serve_call]
      simp only [Groups.ideal, via_bind, via_pure]
      rw [talk_via (flat C S) (fun r g e => by rw [lift_half, h]) fun _ => rfl]
    · rw [beside, act, own, serve_call]; rfl
  · rintro (z | x) b
    · rw [half, lift_serve _ fun _ _ => rfl]
      simp only [logged, via_map, via_call]
    · rw [half, own, serve_call]
      cases x <;> rfl
variable {k k'}
theorem even_port {c : Prog Q A α} (h : Sworn.Guessing.Even k k' c) : Sworn.Guessing.Even (beside J C k) (beside J C k') (port c) := by
  unfold Sworn.Guessing.Even at *; rw [Knit.port, lift_beside, lift_beside, lift_half, lift_half, h]
theorem even_service (x : J.Y.Γ.Call p.N) : Sworn.Guessing.Even (beside J C k) (beside J C k') (service x) := rfl
theorem even_act (x : Groups.Act (J.accounting C)) : Sworn.Guessing.Even (beside J C k) (beside J C k') (act x) := rfl
/-- The ports do the same under both readings, but for the keys of honest pairs. -/
structure Blinded (k k' : (z : Q) → Prog Q A (A z)) (E : Ports J C Q A) : Prop where
  early : ∀ z, Sworn.Guessing.Even k k' (E.early z)
  late : ∀ z, Sworn.Guessing.Even k k' (E.late z)
  extra : ∀ z, Sworn.Guessing.Even k k' (E.extra (.inl z))
  keys : Sworn.Guessing.Even k k' ((fun (t : PairKeys X) e => if Meets C e then t e else 0) <$> E.extra (.inr ()))
  world : ∀ src runs side, Sworn.Guessing.Even k k' (E.world src runs side)
  told : ∀ j y, Sworn.Guessing.Even k k' (E.told j y)
  holds : ∀ j n l, Sworn.Guessing.Even k k' (E.holds j n l)
  chain : ∀ z, Sworn.Guessing.Even k k' (E.chain z)
theorem Blinded.stated {E : Ports J C Q A} (h : Blinded k k' E) (B : J.Board) (j y) : Sworn.Guessing.Even k k' (Knit.stated E B j y) := by
  rcases y with c | y
  · refine (h.told ..).bind fun _ => .ite (.map _ ?_) (.pure _)
    rcases c with (_ | _) | _ | _
    exacts [(h.early _).map _, .pure _, (h.late _).map _, (h.late _).map _]
  · exact .pure _
theorem Blinded.recorded {E : Ports J C Q A} (h : Blinded k k' E) (B : J.Board) (x : J.R.Turn C) (r : x.Reply) : Sworn.Guessing.Even k k' (Knit.recorded E B x r) := by
  cases x with
  | start j b y => cases r; exacts [.pure _, (h.chain _).map _]
  | reply j b y =>
    cases r with
    | none => exact .pure _
    | some r =>
      simp only [Knit.recorded]
      cases B.records j b
      exacts [.pure _, (h.chain _).map _]
  | root j b y => cases r <;> exact .pure _
  | _ => exact .pure _
theorem Blinded.deed {E : Ports J C Q A} (h : Blinded k k' E) (U : Sets p.Party p.f) (B : J.Board) (O : J.Oath C) (strict) (x : J.Deed C) :
    Sworn.Guessing.Even (beside J C k) (beside J C k') (Knit.deed U E B O strict x) := by
  cases x with
  | move x => exact .pure _
  | ask z => exact (even_port (h.extra z)).map _
  | pairs =>
    have := (even_port (J := J) (C := C) h.keys).map (·, O)
    simp only [Knit.port, lift, via_map, Functor.map_map] at this
    exact this
  | keys => exact (even_service _).map _
  | secret j => exact .ite ((even_service _).map _) (.pure _)
  | fix => exact .pure _
  | prove j y =>
    simp only [Knit.deed, proving]
    cases O.fixed with
    | none => exact .pure _
    | some u =>
      cases O.proved j y with
      | some r => exact .pure _
      | none =>
        refine .ite (.pure _) ((even_port (h.stated B j y)).bind fun S => ?_)
        cases S.filter fun S => decide (Allowed C S) with
        | none => exact .pure _
        | some S =>
          refine (even_port (h.world ..)).bind fun _ => (even_port (h.extra _)).bind fun _ => (even_act _).bind fun t => .bind ?_ fun _ => .pure _
          cases t with
          | none => exact .pure _
          | some t => exact (even_port (h.extra _)).bind fun _ => (even_service _).map _
  | answer l z σ =>
    refine .map _ ?_
    unfold answering
    cases O.fixed with
    | none => exact .pure _
    | some u =>
      exact .ite ((even_port (h.extra _)).bind fun _ => (even_service _).bind fun _ =>
        .ite ((even_port (h.world ..)).bind fun _ => (even_act _).map _) (.pure _)) (.pure _)
  | sign j l d mine ψ =>
    exact .map _ (.ite (.pure _) ((even_port (h.told ..)).bind fun _ => (even_port (h.holds ..)).bind fun _ =>
      .ite ((even_port (h.extra _)).bind fun _ => even_service _) (.pure _)))
  | point g j l d ψ ψ' σ σ' =>
    refine .map _ ?_
    unfold pointing
    cases O.fixed with
    | none => exact .pure _
    | some u =>
      exact .ite ((even_port (h.extra _)).bind fun _ => (even_service _).bind fun _ => (even_service _).bind fun _ =>
        .ite ((even_port (h.world ..)).map _) (.pure _)) (.pure _)
end Over

/-- The pair keys `t` in place of the oracle, among the calls of the simulator. -/
def plantIn (t : PairKeys X) : (z : J.Inner C) → Prog (J.Inner C) Inner.Val (Inner.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => call (R := Inner.Val) (.inr (.inl z))
  | .inl z => call (R := Inner.Val) (.inl z)
variable {t t' : PairKeys X} (same : ∀ e, Meets C e → t e = t' e)
include same
theorem false_blind (B : J.Board) : Blinded (plantIn t) (plantIn t') (falsePorts (C := C) B) := by
  have known : (fun e => if Meets C e then t e else 0) = fun e => if Meets C e then t' e else 0 := funext fun e => if_ctx_congr Iff.rfl (same e) fun _ => rfl
  have play (x : X.Move ⊕ J.R.Turn C) : Sworn.Guessing.Even (plantIn t) (plantIn t') (play x) := rfl
  refine ⟨fun _ => play _, fun _ => play _, fun z => ?_, congrArg Prog.ret known, fun src runs side => ?_, fun j y => ?_, fun _ _ _ => play _, fun _ => play _⟩
  · cases z with
    | pad l e k =>
      show Prog.via _ (if Meets C e ∧ k = t e then _ else _) = Prog.via _ (if Meets C e ∧ k = t' e then _ else _)
      rw [if_congr (and_congr_right fun h => by rw [same e h]) rfl rfl]
      split_ifs <;> rfl
    | _ => rfl
  · show Prog.via _ (_ <$> List.foldlM _ { Ledger.named B.front src side with pair := fun e => if Meets C e then t e else 0 } _) =
      Prog.via _ (_ <$> List.foldlM _ { Ledger.named B.front src side with pair := fun e => if Meets C e then t' e else 0 } _)
    rw [known]
    exact Sworn.Guessing.Even.map _ (Sworn.Guessing.Even.foldlM (fun _ _ => (play _).map _) _ _)
  · cases y <;> exact play _
theorem core_even (U : Sets p.Party p.f) {α : Type} (A : J.Player C α) : Sworn.Guessing.Even (plantIn t) (plantIn t') (core U A) := by
  refine .bind rfl fun b => .bind ?_ fun _ => .pure _
  unfold Sworn.Guessing.Even
  rw [lowered_via _ fun _ _ _ => rfl, lowered_via _ fun _ _ _ => rfl, via_serve, via_serve]
  refine congrArg (fun h => lowered _ (A.serve h _) _ b) (funext₂ fun x s => ?_)
  obtain ⟨s, O⟩ := s
  have play (x : X.Move ⊕ J.R.Turn C) : Sworn.Guessing.Even (plantIn t) (plantIn t') ((fun r => (r, followed s x r)) <$> play x) := rfl
  have rest (x : J.Deed C) := ((false_blind same s.1).deed U s.1 O True x).map fun r => (r.1, s, r.2)
  rcases x with z | x
  · rfl
  · cases x with
    | move x =>
      refine Sworn.Guessing.Even.map _ (even_port ?_)
      rcases x with x | x
      · cases x with
        | name y m n => exact (play _).map _
        | _ => exact Sworn.Guessing.Even.ite (.pure _) ((play _).map _)
      · exact (play _).bind fun r => ((false_blind same s.1).recorded s.1 x r.1).bind fun _ => .pure _
    | _ => exact rest _
omit same
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
/-- Code of the simulator in the game below, with the record of its calls. -/
def simOn {α : Type} (test : X.Test α) (c : Prog (J.Inner C) Inner.Val α) : J.Code C (Prop × Note J C) := do
  let r ← (c.serve noting []).serve (playing U w Q key) (first J C)
  (fun y => (y ∨ r.2.1.2.2, r.1.2)) <$> hashing (test r.1.1 r.2.1.1.2.1.toCore r.2.1.1.2.2)
theorem simRun_plant {α : Type} (A : J.Player C α) (test : X.Test α) (t : PairKeys X) :
    (simRun U w Q key A test).via (plant t) = simOn U w Q key test ((core U A).via (plantIn t)) := by
  rw [simRun, simOn, via_bind, serve_then (playing U w Q key) (plantIn t) (plant t), serve_then noting (plantIn t) (plantIn t)]
  · refine congrArg _ (funext fun r => ?_)
    rw [via_map, hashing, via_via]; rfl
  · rintro (z | z | u) N <;> rfl
  · rintro (x | z | u) s
    · rw [plantIn, serve_call, playing, lift_via]; rfl
    · rfl
    · rfl
end Guessing

end RobustTables.Knitting
