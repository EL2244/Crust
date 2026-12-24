import OneOracle.UpperA
import Moulin.QTwo
import Moulin.QRedDef
import Moulin.TQDef
import Moulin.HRedDef
/-! The wrappers above the model: each query of the adversary or of the erased code reads once, and Pick reads on credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.RO Quant.Cnt

def keyOf (x : Bytes) : Quant.Cnt.Key := fun j => Fin.ofNat 256 (x.getD j 0)
theorem known_eq (xa : Rho → Mat) (pad : Orc.Pad) (sb : Sb) (p : XQ) :
    Orc.known ⟨xa, sb⟩ pad p = Orc.known ⟨xa, fun _ => sb (keyOf p.2.1)⟩ pad p := by
  obtain ⟨d, x, i⟩ := p
  cases d <;> rfl
section
variable {Q A Q' A' α τ : Type}
theorem vp_onto {f : Sb → Q → Prog Q' A' A} (hf : ∀ p, VP any 1 (f · p)) {T : Prog Q A α} {n : Nat} (h : T.Budget (fun _ => 1) n) :
    VP any n fun sb => onto (f sb) T := by
  induction T generalizing n with
  | ret x => exact .ret x
  | ask q k ih => exact .more ((hf q).bind fun a => ih a (h.2 a)) (by have := h.1; dsimp only at this ⊢; omega)
  | coin d k ih => exact .coin d fun b hb => ih b (h b hb)
theorem vp_via {c : Q → Nat} {f : Sb → τ → Q → Prog Q' A' (A × τ)} (hf : ∀ t q, VP any (c q) (f · t q)) {T : Prog Q A α} {n : Nat}
    (h : T.Budget c n) (t : τ) : VP any n fun sb => T.via (f sb) t := by
  induction T generalizing n t with
  | ret x => exact .ret (x, t)
  | ask q k ih => exact .more ((hf t q).bind fun r => ih r.1 (h.2 r.1) r.2) (by have := h.1; omega)
  | coin d k ih => exact .coin d fun b hb => ih b (h b hb) t
theorem vp_ite {p : Prop} [Decidable p] {F G : Sb → Prog Q A α} {n : Nat} (h : VP any n F) (h' : VP any n G) :
    VP any n fun sb => if p then F sb else G sb := by
  split
  · exact h
  · exact h'
theorem perm_eq {X Y : Type} {R : Reg X Y} (π : R.B → R.B) (h) :
    (⟨[()], fun _ b b' => if b' = π b then 1 else 0, h⟩ : Ins R Unit) = Quant.perm π := by
  unfold Quant.perm Quant.insOf
  rw [dif_pos h]
end

variable (xa : Rho → Mat) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) {C : Nat}
  (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (cd : Codec) (cap : Caps) (named : Bool) {q n : Nat}
theorem askR_vp (pad : Orc.Pad) (p : XQ) : VP any 1 fun sb => askR ⟨xa, sb⟩ pad p :=
  .loc [keyOf p.2.1] (fun sb sb' e => by
    simp only [askR, Orc.answer]
    rw [known_eq xa pad sb, known_eq xa pad sb', e _ List.mem_cons_self]) (Nat.le_refl _)
include hC
theorem red_vp (pad : Orc.Pad) (s : Shadow) (c : Moulin.Cmd XQ) :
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

theorem adv_vp {α β : Type} {A : Prog (Moulin.Cmd XQ) Threshold.Ans α} (hq : A.Budget Moulin.Cmd.isXof q) (hn : A.Budget Moulin.Cmd.isCall n)
    (f : α × Shadow → β) : VP any (q + C * n) fun sb =>
      (.coin Orc.padLaw fun pad => (A.via (red code room W U ⟨xa, sb⟩ pad) .init).map f : RC β) :=
  .coin _ fun pad _ => (vp_via (red_vp xa code room W U hC pad) (hq.add (hn.scale C)) _).map _
omit hC in
theorem vp_below {α : Type} {m : Nat} {F : Sb → RC α} (h : VP any m F) : VP any m fun sb => below (F sb) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask _ ih
  | coin d _ ih => exact .coin d ih
  | read c _ ih => exact .read c ih
  | more _ l ih => exact .more ih l
theorem redT_vp (T : Moulin.Clock) (pad : Orc.Pad) (s) (c : Timed XQ) :
    VP any (c.cost Cmd.isXof + C * c.cost Cmd.isCall) fun sb => redT code room W U T ⟨xa, sb⟩ pad s c := by
  unfold redT
  cases e : inner T s.1.w s.2 c with
  | none => exact .const _
  | some x =>
    refine .more ((vp_below (red_vp xa code room W U hC pad s.1 x)).map _) ?_
    unfold inner at e
    repeat' split at e
    all_goals cases e <;> exact Nat.le_refl _
theorem clocked_rp (T : Moulin.Clock) {A : Prog (Timed XQ) Threshold.Ans Forgery} (hq : A.Budget (·.cost Cmd.isXof) q)
    (hn : A.Budget (·.cost Cmd.isCall) n) :
    RP none' False none' (q + C * n) fun sb => clocked T.model (advT code room W U T A) ⟨xa, sb⟩ := by
  have a : RP none' False none' (q + C * n) fun sb => advT code room W U T A ⟨xa, sb⟩ := .of_vp (.coin _ fun pad _ =>
    (vp_via (redT_vp xa code room W U hC T pad) (hq.add (hn.scale C)) _).map _)
  exact (a.via (f := fun _ => clk T.model) (fun _ _ => .const _) _).map _ fun _ => Nat.le_refl _
omit hC in
theorem upper {α β : Type} {B : RAdv K α} {m : Nat} (a : RP none' False none' m fun sb => B ⟨xa, sb⟩) (np nk cm : Nat) (f : _ → β) :
    RP (fun c : E2E.Cmd => 2 * c.isHash) False none' m fun sb =>
      ((SR.simRun K cd U cap np nk cm named B ⟨xa, sb⟩).via SR.implS ([], [])).map f :=
  ((a.via (SR.step_rp xa cd U cap np nk cm named) _).via (f := fun _ => SR.implS) SR.impl_rp _).map _ fun _ => Nat.le_refl _

variable {G : Reg XQ Y} (c : Caps2) (t : RCall → Big) (t' : S2.Sp.IX K → Big)
omit hC in
theorem run_before {α β : Type} {R : S2.Reg' K} (E : Env) (P : Prog (RCmd K) (RAns K) α) (f : α → QP2 R (RCmd K) (RAns K) β) (z) :
    S2.Sp.runE cd U cap c t t' named E (before P f) z = (QP.ofProg (P.via (S2.Sp.stepE cd U cap c t t' named E) z)).bind fun r =>
      S2.Sp.runE cd U cap c t t' named E (f r.1) r.2 := by
  induction P generalizing z with
  | ret x => rfl
  | ask q k ih => simp only [before, S2.Sp.runE, Prog.via, ofProg_bind, QP.bind_assoc, ih]
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b z)
omit hC in
theorem env_rw (pad : Orc.Pad) {Q A α : Type} {g : Q → Nat} {m : Nat} {f : Sb → QP (reg2 G).toReg Q A α} (h : RW g none' m f) :
    RW g none' (m + 1) fun sb => .meas (envIns ⟨xa, sb⟩ pad G) fun _ => f sb := by
  have e : ∀ sb : Sb, envIns ⟨xa, sb⟩ pad G = Quant.perm (R := (reg2 G).toReg) fun b =>
      (Orc.known ⟨xa, fun _ => sb (keyOf (G.pt b).2.1)⟩ pad (G.pt b)).elim b (G.act · b) := fun sb => by
    simp only [← known_eq]
    exact perm_eq (R := (reg2 G).toReg) _ _
  simp only [e]
  have inv : ∀ (f : XQ → Option Y) (b : G.B), G.pt ((f (G.pt b)).elim b (G.act · b)) = G.pt b ∧
      (f (G.pt ((f (G.pt b)).elim b (G.act · b)))).elim ((f (G.pt b)).elim b (G.act · b))
        (G.act · ((f (G.pt b)).elim b (G.act · b))) = b := fun f b => by
    cases z : f (G.pt b) with
    | none => simp only [Option.elim, z, and_self]
    | some y => simp only [Option.elim, G.pt_act, z, G.act_act, and_self]
  exact .call (R := (reg2 G).toReg) (fun b => keyOf (G.pt b).2.1)
    (fun s b => (Orc.known ⟨xa, fun _ => s⟩ pad (G.pt b)).elim b (G.act · b))
    (fun s b => ⟨congrArg (fun p : XQ => keyOf p.2.1) (inv _ b).1, (inv _ b).2⟩) h
theorem run_red (pad : Orc.Pad) {A : Moulin.QAdv G} {m : Nat} (h : A.Budget (fun x => x.isXof + C * x.isCall) 1 m) (s z) :
    RW (fun c : E2E.Cmd => 2 * c.isHash) none' m fun sb =>
      S2.Sp.runE cd U cap c t t' named ⟨xa, sb⟩ (redQ code room W U ⟨xa, sb⟩ pad A s) z := by
  induction A generalizing m s z with
  | ret o => exact .ret _ (Nat.zero_le _)
  | coin d k ih => exact .coin d fun b hb => ih b (h b hb) s z
  | meas I k ih => exact .meas _ fun o => ih o (h o) s z
  | ask x k ih =>
    simp only [redQ, run_before]
    have a := (((RP.of_vp (g := none') (red_vp xa code room W U hC pad s x)).via (stepE_rp xa cd U cap c t t' named) z).frame
      (m - (x.isXof + C * x.isCall)))
    exact .more (RW.bindP a fun r => .more (ih r.1.1 (h.2 _) r.1.2 r.2) (Nat.le_add_left ..)) (by have := h.1; dsimp only at this; omega)
  | qry u k ih =>
    simp only [redQ, S2.Sp.runE]
    exact .more (env_rw xa pad (.qry [] (.meas _ fun _ => ih h.2 s z))) (by have := h.1; omega)
theorem upperQ {A : Moulin.QAdv G} (hq : A.Budget Moulin.Cmd.isXof 1 q) (hn : A.Budget Moulin.Cmd.isCall 0 n) :
    RW (fun c : E2E.Cmd => 2 * c.isHash) none' (q + C * n) fun sb =>
      S2.Sp.simE cd U cap c t t' named (advQ code room W U A) ⟨xa, sb⟩ :=
  RW.bind (m := none') (.coin _ fun pad _ => run_red xa code room W U hC cd cap named c t t' pad (hq.add (hn.scale C)) _ _)
    fun _ => .ret _ (Nat.le_refl _)
omit hC in
theorem run_after {α β γ δ τ Q A : Type} {R : S2.Reg' K} (E : Env) (w : τ → Q → Prog (RCmd K) (RAns K) (A × τ)) (P : Prog Q A α)
    (f : α → QP2 R Q A β) (h₁ : β → γ) (h₂ : γ × τ → δ) (y z) :
    S2.Sp.runE cd U cap c t t' named E ((((QP2.after P f).map h₁).via w y).map h₂) z =
      (QP.ofProg ((P.via w y).via (S2.Sp.stepE cd U cap c t t' named E) z)).bind fun r =>
        S2.Sp.runE cd U cap c t t' named E ((((f r.1.1).map h₁).via w r.1.2).map h₂) r.2 := by
  have a : ∀ {ε : Type} (P : Prog (RCmd K) (RAns K) ε) (f : ε → QP2 R (RCmd K) (RAns K) (γ × τ)) (z),
      S2.Sp.runE cd U cap c t t' named E ((QP2.after P f).map h₂) z = (QP.ofProg (P.via (S2.Sp.stepE cd U cap c t t' named E) z)).bind
        fun r => S2.Sp.runE cd U cap c t t' named E ((f r.1).map h₂) r.2 := fun P f z => by
    induction P generalizing z with
    | ret x => rfl
    | ask q k ih => simp only [QP2.after, QP2.map, S2.Sp.runE, Prog.via, ofProg_bind, QP.bind_assoc, ih]
    | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b z)
  have v : ∀ {ε ζ σ Q' A' : Type} (s : σ → RCmd K → Prog Q' A' (RAns K × σ)) (P : Prog (RCmd K) (RAns K) ε)
      (k : ε → Prog (RCmd K) (RAns K) ζ) (z), (P.bind k).via s z = (P.via s z).bind fun r => (k r.1).via s r.2 := fun s P k z => by
    induction P generalizing z with
    | ret x => rfl
    | ask q g ih => simp only [Prog.bind, Prog.via, passoc, ih]
    | coin d g ih => exact congrArg (Prog.coin d) (funext fun b => ih b z)
  induction P generalizing y z with
  | ret x => rfl
  | ask q k ih => simp only [QP2.after, QP2.map, QP2.via, a, Prog.via, v, ofProg_bind, QP.bind_assoc, ih]
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b y z)
theorem run_redT (T : Moulin.Clock) (pad : Orc.Pad) {A : QP G (Timed XQ) Threshold.Ans Forgery} {m : Nat} {γ δ : Type} (h₁ : _ → γ) (h₂ : _ → δ)
    (h : A.Budget (fun x => x.cost Cmd.isXof + C * x.cost Cmd.isCall) 1 m) (s y z) :
    RW (fun c : E2E.Cmd => 2 * c.isHash) none' m fun sb => S2.Sp.runE cd U cap c t t' named ⟨xa, sb⟩
      (((((threefold ⟨xa, sb⟩ pad A).via (redT code room W U T ⟨xa, sb⟩ pad) s).map h₁).via (clk T.model) y).map h₂) z := by
  induction A generalizing m s y z with
  | ret o => exact .ret _ (Nat.zero_le _)
  | coin d k ih => exact .coin d fun b hb => ih b (h b hb) s y z
  | meas I k ih => exact .meas _ fun o => ih o (h o) s y z
  | ask x k ih =>
    simp only [threefold, QP2.via, run_after]
    have a := ((((RP.of_vp (g := none') (redT_vp xa code room W U hC T pad s x)).via (g' := none') (f := fun _ => clk T.model)
      (fun _ _ => .const _) y).via (stepE_rp xa cd U cap c t t' named) z).frame (m - (x.cost Cmd.isXof + C * x.cost Cmd.isCall)))
    exact .more (RW.bindP a fun r => .more (ih r.1.1.1 (h.2 _) r.1.1.2 r.1.2 r.2) (Nat.le_add_left ..))
      (by have := h.1; dsimp only at this; omega)
  | qry u k ih =>
    simp only [threefold, QP2.via, QP2.map, S2.Sp.runE]
    exact .more (env_rw xa pad (.qry [] (.meas _ fun _ => ih h.2 s y z))) (by have := h.1; omega)
theorem upperTQ (T : Moulin.Clock) {A : QP G (Timed XQ) Threshold.Ans Forgery} (hq : A.Budget (·.cost Cmd.isXof) 1 q)
    (hn : A.Budget (·.cost Cmd.isCall) 0 n) : RW (fun c : E2E.Cmd => 2 * c.isHash) none' (q + C * n) fun sb =>
      S2.Sp.simE cd U cap c t t' named (S2.less (S2.timed2 T.model (advTQ code room W U T A))) ⟨xa, sb⟩ :=
  RW.bind (m := none') (.coin _ fun pad _ => run_redT xa code room W U hC cd cap named c t t' T pad _ _ (hq.add (hn.scale C)) _ _ _)
    fun _ => .ret _ (Nat.le_refl _)
end Threshold.Moulin.OneOracle
