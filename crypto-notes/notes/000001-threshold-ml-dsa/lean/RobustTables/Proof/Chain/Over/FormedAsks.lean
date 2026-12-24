import RobustTables.Proof.Chain.Over.Plan

/-! # The translator of batches makes no pass -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {α β : Type}
namespace Form

section General
variable {Q Q' ρ τ : Type} {A : Q → Type} {A' : Q' → Type}
/-- All calls of the program meet ok, and all its results meet P. -/
def Asks (ok : Q → Prop) (P : α → Prop) : Prog Q A α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Asks ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Asks ok P (k r)
/-- No condition. -/
abbrev Any : α → Prop := fun _ => True
namespace Asks
variable {ok : Q → Prop} {P : α → Prop} {J : β → Prop}
theorem pure {a : α} (h : P a) : Asks ok P (Pure.pure a : Prog Q A α) := h
theorem bind {x : Prog Q A β} {f : β → Prog Q A α} (h : Asks ok J x) (hf : ∀ b, J b → Asks ok P (f b)) : Asks ok P (x >>= f) := by
  induction x with
  | ret b => exact hf b h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {x : Prog Q A β} {f : β → Prog Q A α} (h : Asks ok Any x) (hf : ∀ b, Asks ok P (f b)) : Asks ok P (x >>= f) := h.bind fun b _ => hf b
theorem map {x : Prog Q A β} {f : β → α} (h : Asks ok J x) (hf : ∀ b, J b → P (f b)) : Asks ok P (f <$> x) := by
  rw [map_eq_pure_bind]; exact h.bind hf
theorem maps {x : Prog Q A β} {f : β → α} (h : Asks ok Any x) (hf : ∀ b, P (f b)) : Asks ok P (f <$> x) := h.map fun b _ => hf b
theorem ite {c : Prop} [Decidable c] {x y : Prog Q A α} (h : Asks ok P x) (h' : Asks ok P y) : Asks ok P (if c then x else y) := by
  split_ifs <;> assumption
theorem elim {o : Option β} {x : Prog Q A α} {y : β → Prog Q A α} (h : Asks ok P x) (h' : ∀ b, o = some b → Asks ok P (y b)) : Asks ok P (o.elim x y) := by
  cases o; exacts [h, h' _ rfl]
theorem call {z : Q} (h : ok z) : Asks ok Any (Common.call z : Prog Q A _) := ⟨h, fun _ => trivial⟩
theorem sample (μ : PMF α) : Asks ok Any (Common.sample μ : Prog Q A α) := fun _ => trivial
theorem via (x : Prog Q' A' α) {k : (c : Q') → Prog Q A (A' c)} (h : ∀ c, Asks ok Any (k c)) : Asks ok Any (x.via k) := by
  induction x with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask c f ih => exact (h c).seq ih
theorem serve (x : Prog Q' A' α) {k : (c : Q') → ρ → Prog Q A (A' c × ρ)} (h : ∀ c s, Asks ok Any (k c s)) (s : ρ) : Asks ok Any (x.serve k s) := by
  induction x generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask c f ih => exact (h c s).seq fun r => ih r.1 r.2
theorem each {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Asks ok Any (f i)) : Asks ok Any (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => trivial
theorem mapM {l : List β} {f : β → Prog Q A α} (h : ∀ b, Asks ok Any (f b)) : Asks ok Any (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).seq fun _ => ih.seq fun _ => trivial
theorem forM {l : List β} {f : β → Prog Q A Unit} (h : ∀ b, Asks ok Any (f b)) : Asks ok Any (l.forM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact (h b).seq fun _ => ih
/-- The allowed calls are passed on to a larger host, which answers them as the smaller host does. -/
theorem run {x : Prog Q A α} (h : Asks ok P x) {H : (c : Q) → ρ → PMF (A c × ρ)} {H' : (c : Q') → τ → PMF (A' c × τ)} {k : (c : Q) → Prog Q' A' (A c)}
    (emb : ρ → τ) (e : ∀ c, ok c → ∀ w, lawWith H' (k c) (emb w) = (H c w).map fun r => (r.1, emb r.2)) (w : ρ) :
    lawWith H' (x.via k) (emb w) = (lawWith H x w).map fun r => (r.1, emb r.2) := by
  induction x generalizing w with
  | ret a => exact (PMF.pure_map (fun r : α × ρ => (r.1, emb r.2)) (a, w)).symm
  | draw l f ih => exact (congrArg l.bind (funext fun b => ih b (h b) w)).trans (PMF.map_bind ..).symm
  | ask c f ih =>
    show lawWith H' (k c >>= fun r => (f r).via k) (emb w) = ((H c w).bind _).map _
    rw [lawWith_seq, e c h.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
end Asks
end General

/-- The call is no pass. -/
def Allowed : (Bytes ⊕ Y.firm.Move) ⊕ Own Y E → Prop | .inl (.inr (.pass ..)) => False | _ => True
variable {X : Rules F C C'}
theorem asks_relay {x : Y.firm.Move} (h : Allowed (E := E) (.inl (.inr x))) : Asks (Allowed (E := E)) Any (Batch.relay x) :=
  Asks.call (z := Sum.inl (Sum.inr x)) h
theorem asks_own (z : Own Y E) : Asks Allowed Any (own (V := Own.Val) z : Batch.Relay Y E _) := Asks.call (z := Sum.inr z) trivial
theorem asks_inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) : Asks Allowed Any (inner x : Batch.Relay Y E α) :=
  Asks.via x fun _ => asks_own _
theorem asks_ideal (x : MoulinTables.Call p) : Asks (Allowed (E := E)) Any (ideal' (Y := Y) x) := (asks_relay (by exact True.intro)).maps fun _ => trivial
variable (s : Copy Y E)
theorem asks_engine (c : E.Call) : Asks Allowed Any (s.engine X c) := by
  refine Asks.maps (Asks.serve _ ?_ _) fun _ => trivial
  rintro ((u | z) | z) f
  exacts [asks_inner _, asks_inner _, (asks_own _).maps fun _ => trivial]
theorem asks_touch (rid S) : Asks Allowed Any (s.touch rid S) := by
  unfold Copy.touch
  refine .ite trivial ?_
  dsimp only
  refine (Asks.each fun _ => (asks_ideal _).maps fun _ => trivial).seq fun _ => ?_
  refine (Asks.each fun _ => (asks_ideal _).maps fun _ => trivial).seq fun _ => ?_
  refine Asks.seq (Asks.each fun _ => ?_) fun _ => ?_
  · exact asks_ideal _
  · exact fun _ => trivial
theorem asks_remake (A a j) (c : Y.firm.Claimed) : Asks Allowed Any (remake (fun z => Batch.relay (E := E) (.ask z)) A a j c) := by
  unfold remake
  refine (asks_relay (by exact True.intro)).seq fun _ => Asks.seq (Asks.each fun l => ?_) fun _ => trivial
  split_ifs
  exacts [asks_relay (x := .ask (.pad ..)) trivial, trivial]
theorem asks_moved (x : Y.firm.Move) (np : ∀ j b K, x ≠ .pass j b K) : Asks Allowed Any (s.moved x) := by
  have plain (y : Y.firm.Move) (i : Allowed (E := E) (.inl (.inr y))) : Asks Allowed Any ((fun r => (some r, s.note y)) <$> Batch.relay (E := E) y) :=
    (asks_relay i).maps fun _ => trivial
  cases x with
  | ask z =>
    cases z with
    | leaf a j t m => exact Asks.maps (.elim (asks_own _) fun _ _ => trivial) fun _ => trivial
    | root b j l => exact (asks_own _).maps fun _ => trivial
    | _ => exact plain _ trivial
  | pass j b K => exact (np j b K rfl).elim
  | hold j y => exact .ite ((asks_relay (by exact True.intro)).maps fun _ => trivial) trivial
  | commit j a => exact (asks_relay (by exact True.intro)).maps fun r => trivial
  | audit j a => exact (asks_relay (by exact True.intro)).seq fun r => .elim trivial fun y _ => (asks_remake _ _ _ _).maps fun _ => trivial
  | _ => exact plain _ trivial
theorem asks_move (x : Batch.Turn Y E) (rides : Rides x) : Asks Allowed Any (s.move X x) := by
  cases x with
  | hash z => exact asks_engine s _
  | key n => exact .ite trivial ((asks_ideal _).seq fun k => (asks_relay (by exact True.intro)).seq fun _ => trivial)
  | fix k marks beside => exact .ite trivial ((asks_engine s _).maps fun _ => trivial)
  | read rid S => exact .ite ((asks_touch s rid S).maps fun _ => trivial) trivial
  | draw j => exact .ite trivial ((asks_engine s _).maps fun _ => trivial)
  | start j t =>
    exact .ite (.elim trivial fun o _ => (asks_inner _).seq fun rid => (asks_touch s rid o.crew).seq fun s₁ => (asks_engine s₁ _).seq fun r =>
      .ite (((Asks.sample _).maps fun _ => trivial).seq fun _ => by exact True.intro) (by exact True.intro)) trivial
  | post j n z =>
    refine (asks_engine s _).seq fun r => ?_
    split
    · exact .ite ((Asks.mapM fun _ => (Asks.sample _).maps fun _ => trivial).seq fun _ => (asks_own _).seq fun _ => trivial) trivial
    · trivial
  | collect j n =>
    refine .elim trivial fun ⟨rid, o⟩ _ => .ite ((asks_engine s _).seq fun r => ?_) trivial
    split
    · refine Asks.seq (Asks.forM fun a => ?_) fun _ => (asks_relay (by exact True.intro)).seq fun _ => (asks_relay (by exact True.intro)).seq fun _ => trivial
      exact (asks_relay (by exact True.intro)).seq fun _ => (asks_relay (by exact True.intro)).seq fun _ => asks_relay (by exact True.intro)
    · trivial
  | cover a => trivial
  | move y =>
    show Asks _ _ (if Stays y then _ else _)
    split_ifs with e
    exacts [asks_moved s y fun j b K u => by subst u; exact rides, trivial]
end Form

end RobustTables.Chain.Onto
