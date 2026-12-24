import SpongeKem.Def
import OneOracleAdaptive.Upper
import OneOracleAdaptive.Middle
import SpongeKem.UsesB
/-! The wrappers above the model read the table of SampleInBall once for each call of the permutation and each query of the erased code. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Q Skel.Dist Classical E2E E2E.RO E2E.AX Quant.Cnt OneOracle
open Sponge (St isPerm onCmd)

theorem onto_rp {Q A Q' A' α : Type} {m : α → Nat} {k : Nat} (f : Q → Prog Q' A' A) {F : Sb → Prog Q A α} (h : RP none' False m k F) :
    RP none' False m k fun sb => onto f (F sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih => exact (RP.const _).bind ih
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
section
variable (O : Tbl) {k : Nat}
theorem inner_rp {F : Sb → RC Out} (h : RP none' False none' k F) : RP none' False none' k fun sb => conv O (routed O (F sb)) :=
  onto_rp _ ((h.beneath _ _).bind fun _ => RP.const (k := 0) _)
theorem inner_rpA (U : Setup) {F : Sb → RCA Out} (h : RP none' False none' k F) : RP none' False none' k fun sb => convA O (routedA O U (F sb)) :=
  onto_rp _ ((h.beneath _ _).bind fun _ => RP.const (k := 0) _)
end
variable (xa : Rho → Mat)
theorem tblLaw_same (d : Dist Orc.Pad) (sb : Sb) : tblLaw d ⟨xa, sb⟩ = tblLaw d ⟨xa, sb0⟩ := by
  have e : plantT ⟨xa, sb⟩ = plantT ⟨xa, sb0⟩ := by
    funext pad τ ⟨c, x, i⟩
    cases c <;> simp only [plantT, reduceCtorEq, if_false, Orc.known]
  rw [tblLaw, tblLaw, e]
theorem askR_eq (pad : Tbl) (p : XQ) {sb sb' : Sb} (e : sb (keyOf p.2.1) = sb' (keyOf p.2.1)) : askR ⟨xa, sb⟩ pad p = askR ⟨xa, sb'⟩ pad p := by
  simp only [askR, answerT, Orc.answer]
  rw [known_eq xa _ sb, known_eq xa _ sb', e]
theorem askR_vp (pad : Tbl) (p : XQ) : VP any 1 fun sb => askR ⟨xa, sb⟩ pad p :=
  .loc [keyOf p.2.1] (fun _ _ e => askR_eq xa pad p (e _ List.mem_cons_self)) (Nat.le_refl _)
section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) {C : Nat}
  (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n)
include hC
theorem red_vp (pad : Tbl) (s : Shadow) (c : Moulin.Cmd XQ) :
    VP any (c.isXof + C * c.isCall) fun sb => red code room W U ⟨xa, sb⟩ pad s c := by
  have er : ∀ e pub inp msg x y z ws, VP any C fun sb => onto (askR ⟨xa, sb⟩ pad) (erased (code e) pub inp msg x y z ws) :=
    fun e _ _ _ _ _ _ _ => let ⟨_, hn, hc⟩ := hC e; vp_onto (askR_vp xa pad) ((erased_budget hc ..).mono hn)
  cases c with
  | xof p => exact .more ((askR_vp xa pad p).map _) (by simp [Cmd.isXof])
  | make p =>
    refine .more (k' := C) (vp_ite (.ask _ fun a _ => ?_) (.ret _)) (by simp [Cmd.isXof, Cmd.isCall])
    cases a
    case ek e => exact (er ..).map _
    all_goals exact .const _
  | claim p ek => exact .of_eq fun _ => rfl
  | start p e other x y inp coins =>
    refine .more (k' := C) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · exact vp_ite (.after _ fun _ => .after _ fun _ => (er ..).map _) (.ret _)
    · exact .ret _
  | call h e inp msg =>
    refine .more (k' := C) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · exact vp_ite (.after _ fun _ => (er ..).map _) (.ret _)
    · exact .ret _
  | copy h kg => exact .of_eq fun _ => rfl
  | hear p inp =>
    refine .more (k' := C) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · exact .after _ fun _ => (er ..).map _
    · exact .ret _
end
variable {code : Entry → Lang.Proc} (room : Setup → E2E.Head → Nat → Nat → Prop) {C : Nat}
  (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (pad : Tbl)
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
theorem redA_rp (x : Shade) (c) : RP none' False (fun r => C * r.2.acts.length) (price some C c + C * x.acts.length)
    fun sb => redA code room ⟨xa, sb⟩ pad x c := by
  cases c with
  | base c => exact .ite ((redC_rp xa room hC pad x c).map _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
  | corrupt p => exact .more (redF_rp xa hC pad x p) (Nat.le_add_left ..)
omit hC in
theorem xof_rp (W U s p v k) : RP none' False (fun _ => k) k fun sb => red code room W U ⟨xa, setAt sb (keyOf p.2.1) v⟩ pad s (.xof p) :=
  .of_eq fun _ => congrArg (Prog.map _) (askR_eq xa pad p ((setAt_self ..).trans (setAt_self ..).symm))
omit hC in
theorem xof_rpA (x : Shade) (p v) : RP none' False (fun r => C * r.2.acts.length) (C * x.acts.length)
    fun sb => redA code room ⟨xa, setAt sb (keyOf p.2.1) v⟩ pad x (.base (.xof p)) := by
  have h : RP none' False (fun r => C * r.2.acts.length) (C * x.acts.length)
      fun sb => redC code room ⟨xa, setAt sb (keyOf p.2.1) v⟩ pad x (.xof p) := (upA_rp (xof_rp xa room pad _ _ _ p v _)).map _ fun _ => Nat.le_refl _
  unfold redA
  exact .ite (h.map _ fun _ => Nat.le_refl _) (.ret _ (Nat.le_refl _))
variable (W : Num → Com) {L q n : Nat} (T : List (St × St))
theorem padR_rp (U : Setup) (get) {A : Perm.AdvP (Cmd XQ) Threshold.Ans} (hq : A.Budget isPerm q) (h0 : A.Budget (onCmd Cmd.isXof) 0)
    (hn : A.Budget (onCmd Cmd.isCall) n) :
    RP none' False none' (q + C * n) fun sb => padR code room W U ⟨xa, sb⟩ pad (Sponge.Five.joined L .xof get T A) :=
  (joined_rp (ψ := fun _ => 0) (fun s c => .of_vp (red_vp xa code room W U hC pad s c)) (fun s p v => xof_rp xa room pad W U s p v 0)
    hq (paid h0 hn C) T _).map _ fun _ => Nat.le_refl _
theorem padA_rp (get) {A : Perm.AdvP (Adaptive (Cmd XQ)) (Threshold.Ans ⊕ Loot Lang.Store)} (hq : A.Budget isPerm q)
    (h0 : A.Budget (onCmd (·.cost Cmd.isXof 0)) 0) (hn : A.Budget (onCmd (·.cost Cmd.isCall 1)) n) :
    RP none' False none' (q + 2 * C * n) fun sb => padA code room ⟨xa, sb⟩ pad W (Sponge.Five.joined L (.base <| .xof ·) get T A) :=
  (joined_rp (ψ := fun s : Shade => C * s.acts.length) (redA_rp xa room hC pad) (xof_rpA xa room pad) hq (paid h0 hn (2 * C)) T
    { W := W, W0 := W }).bind fun _ => .ret _ (Nat.le_refl _)
end Threshold.Moulin.Ora
