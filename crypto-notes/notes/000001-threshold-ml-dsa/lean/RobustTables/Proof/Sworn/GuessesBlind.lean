import RobustTables.Proof.Sworn.Plan

/-! # The simulator reads no key of an honest pair -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Guessing

section General
variable {Q Q' Z α β σ : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type}
/-- The code does the same under both readings of its calls. -/
def Even (k k' : (z : Q) → Prog Q A (A z)) (c : Prog Q A α) : Prop := c.via k = c.via k'
variable {k k' : (z : Q) → Prog Q A (A z)}
theorem Even.pure (a : α) : Even k k' (Pure.pure a) := rfl
theorem Even.bind {c : Prog Q A α} {f : α → Prog Q A β} (h : Even k k' c) (h' : ∀ a, Even k k' (f a)) : Even k k' (c >>= f) := by
  unfold Even at *; rw [via_bind, via_bind, h]; exact congrArg _ (funext h')
theorem Even.map {c : Prog Q A α} (f : α → β) (h : Even k k' c) : Even k k' (f <$> c) := by
  unfold Even at *; rw [via_map, via_map, h]
theorem Even.ite {P : Prop} {_ : Decidable P} {c c' : Prog Q A α} (h : Even k k' c) (h' : Even k k' c') : Even k k' (if P then c else c') := by
  split <;> assumption
theorem Even.call {z : Q} (h : k z = k' z) : Even k k' (Common.call z) := by unfold Even; rw [via_call, via_call, h]
theorem Even.foldlM {γ : Type} {f : β → γ → Prog Q A β} (h : ∀ x y, Even k k' (f x y)) (l : List γ) (x : β) : Even k k' (l.foldlM f x) := by
  induction l generalizing x with
  | nil => exact .pure _
  | cons y l ih => rw [List.foldlM_cons]; exact (h x y).bind ih
/-- A reading of the calls below a host is a reading of the calls above it. -/
theorem serve_then (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (K : (z : Q) → Prog Q A (A z)) (k : (z : Q') → Prog Q' A' (A' z))
    (e : ∀ x s, (h x s).via k = (K x).serve h s) (c : Prog Q A α) (s : σ) : (c.serve h s).via k = (c.via K).serve h s := by
  rw [via_serve, serve_via]
  exact congrArg (c.serve · s) (funext₂ e)
theorem lift_serve (h : (x : Q ⊕ Z) → σ → Prog Q A (Two A V x × σ)) (e : ∀ z s, h (.inl z) s = (·, s) <$> call z) (c : Prog Q A α) (s : σ) :
    (lift c).serve h s = (·, s) <$> c := by
  rw [lift, serve_via]
  simp only [serve_call, e]
  rw [serve_still, via_self]
theorem lift_via {Q'' : Type} {A'' : Q'' → Type} (k : (x : Q ⊕ Z) → Prog Q'' A'' (Two A V x)) (c : Prog Q A α) :
    (lift c).via k = c.via fun z => k (.inl z) := by
  rw [lift, via_via]
  simp only [via_call]
theorem talk_via {G : Checks} {Dg : Type} (S : G.Statement) {hash : ℕ → Dg → G.Part → Prog Q A (Dg × G.Coins)} (h : ∀ r g e, (hash r g e).via k = hash r g e)
    {next : G.Talk → Prog Q A G.Part} (hn : ∀ t, (next t).via k = next t) (n g t) : (Checks.talk S hash next n g t).via k = Checks.talk S hash next n g t := by
  induction n generalizing g t with
  | zero => rfl
  | succ n ih => simp only [Checks.talk, via_bind, via_ite, via_pure, h, hn, ih]
end General

section Over
variable {Q α : Type} {A : Q → Type} (k k' : (z : Q) → Prog Q A (A z))
/-- A reading of calls, beside the service for signatures. -/
def half : (z : Q ⊕ Y.Γ.Call p.N) → Prog (Q ⊕ Y.Γ.Call p.N) (Two A (Scheme.Call.Reply Y.Γ p.N)) (Two A (Scheme.Call.Reply Y.Γ p.N) z)
  | .inl z => lift (k z)
  | .inr x => own (V := Scheme.Call.Reply Y.Γ p.N) x
variable (Y C) in
/-- The same beside the steps of accounts. -/
def whole : (z : (Q ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act) → Y.Over C Q A (Two (Two A (Scheme.Call.Reply Y.Γ p.N)) Accounting.Act.Ans z)
  | .inl z => lift (half k z)
  | .inr x => act x
theorem lift_half (c : Prog Q A α) : (lift c).via (half (Y := Y) k) = lift (c.via k) := by
  rw [lift_via, lift, via_via]; rfl
theorem lift_whole (c : Prog (Q ⊕ Y.Γ.Call p.N) (Two A (Scheme.Call.Reply Y.Γ p.N)) α) : (lift c).via (whole Y C k) = lift (c.via (half k)) := by
  rw [lift_via, lift, via_via]; rfl
theorem lowered_via {ex : (z : Y.Extra C) → Prog Q A z.Val} (h : ∀ r g e, (ex (.inl (.step r g e))).via k = ex (.inl (.step r g e))) (c : Y.Over C Q A α) (L b) :
    (lowered ex c L b).via k = lowered ex (c.via (whole Y C k)) L b := by
  rw [lowered, lowered, serve_then logged (half k) k, serve_then (feignedActs ex) (whole Y C k) (half k)]
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩) L
    · rw [whole, lift_serve _ fun _ _ => rfl]
      simp only [Accounting.ideal, via_map, via_call]
    · rw [whole, act, own, serve_call]
      simp only [Accounting.ideal, via_bind, via_pure]
      rw [talk_via S (fun r g e => by rw [lift_half, h]) fun _ => rfl]
    · rw [whole, act, own, serve_call]; rfl
  · rintro (z | x) b
    · rw [half, lift_serve _ fun _ _ => rfl]
      simp only [logged, via_map, via_call]
    · rw [half, own, serve_call]
      cases x <;> rfl
variable {k k'}
theorem Even.port {c : Prog Q A α} (h : Even k k' c) : Even (whole Y C k) (whole Y C k') (port c) := by
  unfold Even at *; rw [Ledger.port, lift_whole, lift_whole, lift_half, lift_half, h]
theorem Even.service (x : Y.Γ.Call p.N) : Even (whole Y C k) (whole Y C k') (service x) := rfl
theorem Even.act (x : (Y.accounting C).Act) : Even (whole Y C k) (whole Y C k') (act x) := rfl
/-- The ports do the same under both readings, but for the keys of honest pairs. -/
structure Blind (k k' : (z : Q) → Prog Q A (A z)) (E : Ports Y C Q A) : Prop where
  early : ∀ z, Even k k' (E.early z)
  late : ∀ z, Even k k' (E.late z)
  extra : ∀ z, Even k k' (E.extra (.inl z))
  keys : Even k k' ((fun (t : PairKeys X) e => if Meets C e then t e else 0) <$> E.extra (.inr ()))
  world : ∀ src side, Even k k' (E.world src side)
  told : ∀ j y, Even k k' (E.told j y)
  holds : ∀ j n l, Even k k' (E.holds j n l)
theorem Blind.deed {E : Ports Y C Q A} (h : Blind k k' E) (C' : Finset p.Party) (F : X.Front) (O : Y.Oath C) (strict) (x : Y.Deed C) :
    Even (whole Y C k) (whole Y C k') (deed C' E F O strict x) := by
  cases x with
  | move x => exact .pure _
  | ask z => exact (h.extra z).port.map _
  | pairs =>
    have := (h.keys.port (Y := Y) (C := C)).map (·, O)
    simp only [Ledger.port, lift, via_map, Functor.map_map] at this
    exact this
  | keys => exact (Even.service _).map _
  | secret j => exact .ite ((Even.service _).map _) (.pure _)
  | fix => exact .pure _
  | prove j y =>
    simp only [Ledger.deed, proving]
    cases O.fixed with
    | none => exact .pure _
    | some u =>
      cases O.proved j y with
      | some r => exact .pure _
      | none =>
        refine .ite (.pure _) ((h.told ..).port.bind fun _ => .ite ((h.world ..).port.bind fun _ => .bind (Even.port ?_) fun _ =>
          (h.extra _).port.bind fun _ => (Even.act _).bind fun t => .bind ?_ fun _ => .pure _) (.pure _))
        · rcases y with (_ | _) | _ | _
          exacts [(h.early _).map _, .pure _, (h.late _).map _, (h.late _).map _]
        · cases t with
          | none => exact .pure _
          | some t => exact (h.extra _).port.bind fun _ => (Even.service _).map _
  | answer l z σ =>
    refine .map _ ?_
    unfold answering
    cases O.fixed with
    | none => exact .pure _
    | some u => exact .ite ((h.extra _).port.bind fun _ => (Even.service _).bind fun _ => .ite ((h.world ..).port.bind fun _ => (Even.act _).map _) (.pure _)) (.pure _)
  | sign j l d mine ψ =>
    exact .map _ (.ite (.pure _) ((h.told ..).port.bind fun _ => (h.holds ..).port.bind fun _ => .ite ((h.extra _).port.bind fun _ => .service _) (.pure _)))
  | point g j l d ψ ψ' σ σ' =>
    refine .map _ ?_
    unfold pointing
    cases O.fixed with
    | none => exact .pure _
    | some u => exact .ite ((h.extra _).port.bind fun _ => (Even.service _).bind fun _ => (Even.service _).bind fun _ => .ite ((h.world ..).port.map _) (.pure _)) (.pure _)
end Over

/-- The pair keys `t` in place of the oracle, among the calls of the simulator. -/
def plantIn (t : PairKeys X) : (z : Y.Inner C) → Prog (Y.Inner C) Inner.Val (Inner.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => call (R := Inner.Val) (.inr (.inl z))
  | .inl z => call (R := Inner.Val) (.inl z)
variable {t t' : PairKeys X} (same : ∀ e, Meets C e → t e = t' e)
include same
theorem false_blind (F : X.Front) : Blind (plantIn t) (plantIn t') (falsePorts (Y := Y) (C := C) F) := by
  have known : (fun e => if Meets C e then t e else 0) = fun e => if Meets C e then t' e else 0 := funext fun e => if_ctx_congr Iff.rfl (same e) fun _ => rfl
  have play (x : X.Move) : Even (plantIn t) (plantIn t') (play (Y := Y) (C := C) x) := rfl
  refine ⟨fun _ => play _, fun _ => play _, fun z => ?_, congrArg Prog.ret known, fun src side => ?_, fun j y => ?_, fun _ _ _ => play _⟩
  · cases z with
    | pad l e k =>
      show Prog.via _ (if Meets C e ∧ k = t e then _ else _) = Prog.via _ (if Meets C e ∧ k = t' e then _ else _)
      rw [if_congr (and_congr_right fun h => by rw [same e h]) rfl rfl]
      split_ifs <;> rfl
    | _ => rfl
  · show Prog.via _ (List.foldlM _ { named F src side with pair := fun e => if Meets C e then t e else 0 } _) =
      Prog.via _ (List.foldlM _ { named F src side with pair := fun e => if Meets C e then t' e else 0 } _)
    rw [known]
    exact Even.foldlM (fun _ _ => (play _).map _) _ _
  · cases y <;> exact play _
theorem core_even (C' : Finset p.Party) {α : Type} (A : Y.Player C α) : Even (plantIn t) (plantIn t') (core C' A) := by
  refine .bind rfl fun b => .bind ?_ fun _ => .pure _
  unfold Even
  rw [lowered_via _ fun _ _ _ => rfl, lowered_via _ fun _ _ _ => rfl, via_serve, via_serve]
  refine congrArg (fun h => lowered _ (A.serve h _) _ b) (funext₂ fun x s => ?_)
  obtain ⟨⟨F, made⟩, O⟩ := s
  have play (x : X.Move) : Even (whole Y C (plantIn t)) (whole Y C (plantIn t')) (port (play (Y := Y) (C := C) x)) := rfl
  have rest (x : Y.Deed C) := ((false_blind same F).deed C' F O True x).map fun r => (r.1, (F, made), r.2)
  rcases x with z | x
  · rfl
  · cases x with
    | move x =>
      refine Even.ite (.pure _) ?_
      cases x <;> exact (play _).map _
    | _ => exact rest _
omit same
variable (C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- Code of the simulator in the game below, with the record of its calls. -/
def simOn {α : Type} (test : X.Look α) (c : Prog (Y.Inner C) Inner.Val α) : Y.Code C (Prop × Note Y C) := do
  let r ← (c.serve noting []).serve (playing C' Q key) ({}, {}, {})
  (·, r.1.2) <$> lift (test r.1.1 r.2.1 r.2.2.1.toCore r.2.2.2)
theorem simRun_plant {α : Type} (A : Y.Player C α) (test : X.Look α) (t : PairKeys X) :
    (simRun C' Q key A test).via (plant t) = simOn C' Q key test ((core C' A).via (plantIn t)) := by
  rw [simRun, simOn, via_bind, serve_then (playing C' Q key) (plantIn t) (plant t), serve_then noting (plantIn t) (plantIn t)]
  · refine congrArg _ (funext fun r => ?_)
    rw [via_map, lift, via_via]; rfl
  · rintro (z | z | u) N <;> rfl
  · rintro ((z | x) | z | u) s
    · rfl
    · rw [plantIn, serve_call, playing, lift_via]; rfl
    · rfl
    · rfl
end Guessing

end RobustTables.Sworn
