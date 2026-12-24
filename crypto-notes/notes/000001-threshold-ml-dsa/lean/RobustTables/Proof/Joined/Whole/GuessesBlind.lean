import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.GuessesBlind

/-! # The simulator reads no key of an honest pair -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Guessing (serve_then lift_serve lift_via talk_via half lift_half)
namespace Guessing

section Over
variable {Q α : Type} {A : Q → Type} (k k' : (z : Q) → Prog Q A (A z))
variable (J C) in
/-- A reading of calls, beside the service for signatures and the steps of accounts. -/
def beside : (z : (Q ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (accounting J.toJoint C)) → Over J C Q A (Two (Two A (Scheme.Call.Reply J.Y.Γ p.N)) Groups.Act.Ans z)
  | .inl z => lift (half k z)
  | .inr x => act x
theorem lift_beside (c : Prog (Q ⊕ J.Y.Γ.Call p.N) (Two A (Scheme.Call.Reply J.Y.Γ p.N)) α) : (lift c).via (beside C J k) = lift (c.via (half k)) := by
  rw [lift_via, lift, via_via]; rfl
theorem lowered_via {ex : (z : Added J C) → Prog Q A z.Val} (h : ∀ r g e, (ex (.inl (.step r g e))).via k = ex (.inl (.step r g e))) (c : Over J C Q A α) (L b) :
    (lowered ex c L b).via k = lowered ex (c.via (beside C J k)) L b := by
  rw [lowered, lowered, serve_then logged (half k) k, serve_then (feignedActs ex) (beside C J k) (half k)]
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
theorem even_port {c : Prog Q A α} (h : Sworn.Guessing.Even k k' c) : Sworn.Guessing.Even (beside C J k) (beside C J k') (port c) := by
  unfold Sworn.Guessing.Even at *; rw [port, lift_beside, lift_beside, lift_half, lift_half, h]
theorem even_service (x : J.Y.Γ.Call p.N) : Sworn.Guessing.Even (beside C J k) (beside C J k') (service x) := rfl
theorem even_act (x : Groups.Act (accounting J.toJoint C)) : Sworn.Guessing.Even (beside C J k) (beside C J k') (act x) := rfl
/-- The ports do the same under both readings, but for the keys of honest pairs. -/
structure Blinded (k k' : (z : Q) → Prog Q A (A z)) (P : Ports J C Q A) : Prop where
  early : ∀ z, Sworn.Guessing.Even k k' (P.early z)
  late : ∀ z, Sworn.Guessing.Even k k' (P.late z)
  extra : ∀ z, Sworn.Guessing.Even k k' (P.extra (.inl z))
  keys : Sworn.Guessing.Even k k' ((fun (t : PairKeys Y.firm) e => if Meets C e then t e else 0) <$> P.extra (.inr ()))
  world : ∀ src side, Sworn.Guessing.Even k k' (P.world src side)
  told : ∀ j y, Sworn.Guessing.Even k k' (P.told j y)
  holds : ∀ j n l, Sworn.Guessing.Even k k' (P.holds j n l)
  chain : ∀ z, Sworn.Guessing.Even k k' (P.chain z)
theorem Blinded.stated {P : Ports J C Q A} (h : Blinded k k' P) (L : Book' C C' J) (j y) : Sworn.Guessing.Even k k' (Knit.stated P L j y) := by
  rcases y with c | y
  · refine (h.told ..).bind fun _ => .ite (.map _ ?_) (.pure _)
    rcases c with (_ | _) | _ | _
    exacts [(h.early _).map _, .pure _, (h.late _).map _, (h.late _).map _]
  · exact .pure _
theorem Blinded.recorded {P : Ports J C Q A} (h : Blinded k k' P) (L : Book' C C' J) (x : J.R.Turn C) (r : x.Reply) : Sworn.Guessing.Even k k' (Knit.recorded P L x r) := by
  cases x with
  | start j b y => cases r; exacts [.pure _, (h.chain _).map _]
  | reply j b y =>
    cases r with
    | none => exact .pure _
    | some r =>
      simp only [Knit.recorded]
      cases L.records j b
      exacts [.pure _, (h.chain _).map _]
  | root j b y => cases r <;> exact .pure _
  | _ => exact .pure _
theorem Blinded.deed {P : Ports J C Q A} (h : Blinded k k' P) (X : Rules F C C') (many : ℕ) (L : Book' C C' J) (O : Oath J C) (strict) (x : Deed E J) :
    Sworn.Guessing.Even (beside C J k) (beside C J k') (Knit.deed X many P L O strict x) := by
  cases x with
  | move x => exact .pure _
  | ask z => exact (even_port (h.extra z)).map _
  | pairs =>
    have := (even_port (J := J) (C := C) h.keys).map (·, O)
    simp only [port, lift, via_map, Functor.map_map] at this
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
        refine .ite (.pure _) ((even_port (h.stated L j y)).bind fun S => ?_)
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

/-- The pair keys t in place of the oracle, among the calls of the simulator. -/
def plantIn (t : PairKeys Y.firm) : (z : Lower E J) → Prog (Lower E J) Lower.Val (Lower.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => call (R := Lower.Val) (.inr (.inl z))
  | .inl z => call (R := Lower.Val) (.inl z)
theorem even_mapM {Q β γ : Type} {A : Q → Type} {k k' : (z : Q) → Prog Q A (A z)} {f : β → Prog Q A γ} (h : ∀ y, Sworn.Guessing.Even k k' (f y)) (l : List β) :
    Sworn.Guessing.Even k k' (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons y l ih => rw [List.mapM_cons]; exact (h y).bind fun _ => ih.bind fun _ => .pure _
variable {t t' : PairKeys Y.firm} (same : ∀ e, Meets C e → t e = t' e)
theorem even_play (x : Chain.Act E J.R) : Sworn.Guessing.Even (plantIn t) (plantIn t') (play x) := rfl
theorem even_asking (x : Y.firm.Move) (no) : Sworn.Guessing.Even (plantIn (E := E) (J := J) t) (plantIn t') (asking x no) := (even_play _).map _
include same
theorem false_blind (L : Book' C C' J) : Blinded (plantIn t) (plantIn t') (falsePorts (E := E) L) := by
  have known : (fun e => if Meets C e then t e else 0) = fun e => if Meets C e then t' e else 0 := funext fun e => if_ctx_congr Iff.rfl (same e) fun _ => rfl
  refine ⟨fun _ => even_asking .., fun _ => even_asking .., fun z => ?_, congrArg Prog.ret known, fun src side => ?_, fun _ _ => even_play _,
    fun _ _ _ => even_asking .., fun _ => even_play _⟩
  · cases z with
    | pad l e k =>
      show Prog.via _ (if Meets C e ∧ k = t e then _ else _) = Prog.via _ (if Meets C e ∧ k = t' e then _ else _)
      rw [if_congr (and_congr_right fun h => by rw [same e h]) rfl rfl]
      split_ifs <;> rfl
    | _ => rfl
  · show Prog.via _ (List.foldlM _ { named L src side with pair := fun e => if Meets C e then t e else 0 } _ >>= _) =
      Prog.via _ (List.foldlM _ { named L src side with pair := fun e => if Meets C e then t' e else 0 } _ >>= _)
    rw [known]
    exact (Sworn.Guessing.Even.foldlM (fun _ _ => (even_asking ..).map _) _ _).bind fun _ => (even_mapM (fun _ => (even_play _).map _) _).bind fun _ => .pure _
theorem core_even (X : Rules F C C') (many : ℕ) {α : Type} (A : Player E J α) : Sworn.Guessing.Even (plantIn t) (plantIn t') (core X many A) := by
  refine .bind rfl fun b => .bind ?_ fun _ => .pure _
  unfold Sworn.Guessing.Even
  rw [lowered_via _ fun _ _ _ => rfl, lowered_via _ fun _ _ _ => rfl, via_serve, via_serve]
  refine congrArg (fun h => lowered _ (A.serve h _) _ b) (funext₂ fun x s => ?_)
  obtain ⟨L, O⟩ := s
  have one (x : Chain.Act E J.R) : Sworn.Guessing.Even (plantIn t) (plantIn t') ((·, ()) <$> play x) := rfl
  have rest (x : Deed E J) := ((false_blind (E := E) same L).deed X many L O True x).map fun r => (r.1, L, r.2)
  rcases x with z | x
  · rfl
  · cases x with
    | move x =>
      refine Sworn.Guessing.Even.map _ (even_port ?_)
      rcases x with x | x | ⟨j, c⟩
      · cases x with
        | move y => exact Sworn.Guessing.Even.ite (.pure _) ((one _).map _)
        | _ => exact (one _).map _
      · exact (one _).bind fun r => ((false_blind same L).recorded L x r.1).bind fun _ => .pure _
      · exact .pure _
    | _ => exact rest _
omit same
variable (S : Setup E J) (e : Hid E)
/-- Code of the simulator in the game below, with the record of its calls. -/
def simOn (c : Prog (Lower E J) Lower.Val (Bytes × Sig)) : Code E J (Prop × Note C J) := do
  let r ← (c.serve noting []).serve (playing S) (first J e)
  (fun y => (y ∨ r.2.1.1.split, r.1.2)) <$> hashing (forged S.key r.2.1.1.home.held.desk.book r.1.1)
theorem simRun_plant (A : Player E J (Bytes × Sig)) (t : PairKeys Y.firm) : (simRun S e A).via (plant t) = simOn S e ((core S.X S.many A).via (plantIn t)) := by
  rw [simRun, simOn, via_bind, serve_then (playing S) (plantIn t) (plant t), serve_then noting (plantIn t) (plantIn t)]
  · refine congrArg _ (funext fun r => ?_)
    rw [via_map, hashing, via_via]; rfl
  · rintro (z | z | u) N <;> rfl
  · rintro ((z | x) | z | u) s
    · rfl
    · rw [plantIn, serve_call, playing, lift_via]; rfl
    · rfl
    · rfl
end Guessing

end RobustTables.Whole.Knit.Hop
