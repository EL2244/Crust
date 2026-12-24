import OneOracle.Upper
import Adaptive.JBud
import Adaptive.SeedDef
/-! The wrappers above the model, under adaptive corruption: each act is run again at most once, so it is paid for when it is noted. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.RO E2E.AX E2E.AC E2E.AN Quant.Cnt

section
variable {α : Type} {m : α → Nat} {k : Nat}
theorem pot_via {Q A D R S : Type} {st : Sb → S → D → Prog Q A (R × S)} {ψ : S → Nat} {d : D → Nat}
    (h : ∀ s q, RP none' False (fun r => ψ r.2) (d q + ψ s) (st · s q)) {B : Prog D R α} (hB : B.Budget d k) (s : S) :
    RP none' False none' (k + ψ s) fun sb => B.via (st sb) s := by
  induction B generalizing k s with
  | ret x => exact .ret (x, s) (Nat.zero_le _)
  | ask q f ih =>
    exact .more (((h s q).frame (k - d q)).bind fun r => .more (ih r.1 (hB.2 r.1) r.2) (Nat.le_of_eq (Nat.add_comm ..))) (by have := hB.1; omega)
  | coin e f ih => exact .coin e fun b hb => ih b (hB b hb) s
theorem upA_rp {F : Sb → RC α} (h : RP none' False m k F) : RP none' False m k fun sb => upA (F sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [upA]
    refine .ask _ fun a => ?_
    cases a <;> first | exact ih _ | exact .fail
  | coin d _ ih => simp only [upA]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
theorem belowA_rp {F : Sb → RCA α} (h : RP none' False m k F) : RP none' False m k fun sb => belowA (F sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih => simp only [belowA]; exact .ask _ ih
  | coin d _ ih => simp only [belowA]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
variable {L : Kem1} (Z : Seeds L)
theorem tR_rp {F : Sb → Prog (RCmdA L) (RAnsA L) α} (h : RP none' False m k F) : RP none' False m k fun sb => tR Z (F sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih => simp only [tR]; exact .ask _ fun a => ih _
  | coin d _ ih => simp only [tR]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
theorem tT_rp {F : Sb → Prog (CCmdA L) (RAnsA L) α} (h : RP none' False m k F) : RP none' False m k fun sb => tT Z (F sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih => simp only [tT]; exact .ask _ fun a => ih _
  | coin d _ ih => simp only [tT]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
theorem clockedA_rp (xa : Rho → Mat) (T) {A : CAdvA L α} (h : RP none' False none' k fun sb => A ⟨xa, sb⟩) :
    RP none' False none' k fun sb => clockedA T A ⟨xa, sb⟩ :=
  (h.via (f := fun _ => clkA T) (fun _ _ => .const _) _).map _ fun _ => Nat.le_refl _
end

variable (xa : Rho → Mat) {code : Entry → Lang.Proc} (room : Setup → E2E.Head → Nat → Nat → Prop) {C : Nat}
  (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (T : Moulin.Clock) (pad : Orc.Pad)
include hC
theorem redC_rp (x : Shade) (c : Moulin.Cmd XQ) : RP none' False (fun r => C * r.2.acts.length)
    (c.isXof + 2 * C * c.isCall + C * x.acts.length) fun sb => redC code room ⟨xa, sb⟩ pad x c := by
  refine .more ((upA_rp ((RP.of_vp (red_vp xa code room _ _ hC pad x.s c)).frame (C * (c.isCall + x.acts.length)))).map _ fun r =>
    Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left ..)) (by grind)
  rw [List.length_append]
  refine Nat.add_le_add_right ?_ _
  cases c with
  | xof => exact Nat.le_refl 0
  | _ => exact Option.length_toList_le
theorem redF_rp (x : Shade) (p : Id) :
    RP none' False (fun r => C * r.2.acts.length) (C * x.acts.length) fun sb => redF code ⟨xa, sb⟩ pad x p := by
  unfold redF
  refine .ite (.ask _ fun y => ?_) (.ret _ (Nat.le_refl _))
  match y with
  | .a _ => exact .fail
  | .opened none => exact .ret _ (Nat.le_refl _)
  | .opened (some y) =>
    dsimp only
    refine .more ((upA_rp ((RP.of_vp (vp_onto (askR_vp xa pad) (redoAll_budget (N := C) (fun e s i => ?_) _ _ _))).frame
      (C * (x.acts.filter (·.1 ≠ p)).length))).bind fun v => .ite (.ask _ fun _ => .ret _ (Nat.le_add_left ..)) (.ret _ (Nat.le_add_left ..))) ?_
    · obtain ⟨_, h1, h2⟩ := hC e
      exact (Lang.events_budget _ _ h2).mono h1
    · rw [← acts_len x.acts p, Nat.mul_add]; exact Nat.le_refl _
theorem redFS_rp (x : Shade) (p : Id) :
    RP none' False (fun r => C * r.2.acts.length) (C * x.acts.length) fun sb => redFS code ⟨xa, sb⟩ pad x p :=
  ((redF_rp xa hC pad x p).via (f := fun _ => tap) (fun _ _ => .const _) []).map _ fun _ => Nat.le_refl _
omit hC in
/-- The price of a command. -/
abbrev price {D : Type} (cmd : D → Option (Moulin.Cmd XQ)) (C : Nat) (c : Adaptive D) : Nat :=
  c.cost (fun c => ((cmd c).map Cmd.isXof).getD 0) 0 + 2 * C * c.cost (fun c => ((cmd c).map Cmd.isCall).getD 0) 1
theorem redA_rp (x : Shade) (c) : RP none' False (fun r => C * r.2.acts.length) (price some C c + C * x.acts.length)
    fun sb => redA code room ⟨xa, sb⟩ pad x c := by
  cases c with
  | base c => exact .ite ((redC_rp xa room hC pad x c).map _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
  | corrupt p => exact .more (redF_rp xa hC pad x p) (Nat.le_add_left ..)
theorem redS_rp (x : Shade) (c) : RP none' False (fun r => C * r.2.acts.length) (price some C c + C * x.acts.length)
    fun sb => redS code room ⟨xa, sb⟩ pad x c := by
  cases c with
  | base c => exact redA_rp xa room hC pad x (.base c)
  | corrupt p => exact .more (redFS_rp xa hC pad x p) (Nat.le_add_left ..)
theorem redTA_rp (s : Shade × Time) (c) : RP none' False (fun r => C * r.2.1.acts.length) (price Timed.cmd C c + C * s.1.acts.length)
    fun sb => redTA code room T ⟨xa, sb⟩ pad s c := by
  cases c with
  | corrupt p => exact .more ((belowA_rp (redF_rp xa hC pad s.1 p)).map _ fun _ => Nat.le_refl _) (Nat.le_add_left ..)
  | base c =>
    refine .ite (RP.map (m := fun r => C * r.2.1.acts.length) ?_ _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
    unfold redTC
    cases e : inner T s.1.s.w s.2 c with
    | none => exact .ask _ fun _ => .ret _ (Nat.le_add_left ..)
    | some x =>
      refine .more ((belowA_rp (redC_rp xa room hC pad s.1 x)).map _ fun _ => Nat.le_refl _) ?_
      unfold inner at e
      repeat' split at e
      all_goals cases e <;> exact Nat.le_refl _
theorem redTS_rp (s : Shade × Time) (c) : RP none' False (fun r => C * r.2.1.acts.length) (price Timed.cmd C c + C * s.1.acts.length)
    fun sb => redTS code room T ⟨xa, sb⟩ pad s c := by
  cases c with
  | base c => exact redTA_rp xa room hC T pad s (.base c)
  | corrupt p => exact .more ((belowA_rp (redFS_rp xa hC pad s.1 p)).map _ fun _ => Nat.le_refl _) (Nat.le_add_left ..)

variable {W : Num → Com} {z : Size} {ν : Nat} {γ : Rat} {α β : Type}
omit hC in
theorem charged {D : Type} {cmd : D → Option (Moulin.Cmd XQ)} {A : AdvA D α} (h : Moulin.Within cmd W A z ν γ) :
    A.Budget (price cmd C) (z.q + 2 * C * z.n) := h.2.2.2.2.1.add (h.2.2.2.2.2.1.scale (2 * C))
theorem advLate_rp {A : AdvA (Moulin.Cmd XQ) α} (h : Moulin.Within some W A z ν γ) (f : α → Shade → β) :
    RP none' False none' (z.q + 2 * C * z.n) fun sb => advLate code room W A (fun _ _ o x => .ret (f o x)) ⟨xa, sb⟩ :=
  .coin _ fun pad _ => (pot_via (ψ := fun s : Shade => C * s.acts.length) (redA_rp xa room hC pad) (charged h)
    { W := W, W0 := W }).bind fun _ => .ret _ (Nat.le_refl _)
theorem advLT_rp {A : AdvA (Timed XQ) α} (h : Moulin.Within Timed.cmd W A z ν γ) (f : α → Shade → β) :
    RP none' False none' (z.q + 2 * C * z.n) fun sb => advLT code room T W A f ⟨xa, sb⟩ :=
  .coin _ fun pad _ => (pot_via (ψ := fun s : Shade × Time => C * s.1.acts.length) (redTA_rp xa room hC T pad) (charged h)
    ({ W := W, W0 := W }, {})).map _ fun _ => Nat.le_refl _
theorem advD_rp {A : AdvA (Moulin.Cmd XQ) Forgery} (h : Moulin.Within some W A z ν γ) :
    RP none' False none' (z.q + 2 * C * z.n) fun sb => advD code room W A ⟨xa, sb⟩ :=
  .coin _ fun pad _ => tR_rp seedsK ((pot_via (ψ := fun s : Shade => C * s.acts.length) (redS_rp xa room hC pad) (charged h)
    { W := W, W0 := W }).map _ fun _ => Nat.le_refl _)
theorem advTD_rp {A : AdvA (Timed XQ) Forgery} (h : Moulin.Within Timed.cmd W A z ν γ) :
    RP none' False none' (z.q + 2 * C * z.n) fun sb => advTD code room T W A ⟨xa, sb⟩ :=
  .coin _ fun pad _ => tT_rp seedsK ((pot_via (ψ := fun s : Shade × Time => C * s.1.acts.length) (redTS_rp xa room hC T pad) (charged h)
    ({ W := W, W0 := W }, {})).map _ fun _ => Nat.le_refl _)
end Threshold.Moulin.OneOracle
