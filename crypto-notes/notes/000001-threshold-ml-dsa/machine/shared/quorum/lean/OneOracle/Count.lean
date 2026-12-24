import OneOracle.Lower
import OneOracle.Upper
import SelfTarget.Still
import Model.PW.Bud
/-! The forgers read the table a bounded number of times. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.PF2 Quant Quant.Cnt
open Lighter (CallS)
variable (xa : Rho → Mat) (H : AnaL) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat)

theorem upH_bud {α : Type} (P : Prog Bytes Y α) : (upH P).Budget cS 0 := by
  induction P with
  | ret x => trivial
  | ask x k ih =>
    unfold upH
    refine ⟨Nat.le_refl 0, fun a => ?_⟩
    dsimp only
    split
    · exact ih _
    · exact budget_fail _ _
  | coin d k ih => exact fun b _ => ih b
theorem try_bud (p : Nat) : (tryPhase p).Budget cS 0 := by
  refine ⟨Nat.le_refl 0, fun a => ?_⟩
  dsimp only
  split
  · refine ⟨Nat.le_refl 0, fun a => ?_⟩
    dsimp only
    split
    · trivial
    · exact budget_fail _ _
  · trivial
attribute [local irreducible] upH tryPhase Prog.fail draws iid MM.FinT.elems in
theorem funW_bud (A t s) (q : Q2) : (funW A ρ t n s q).Budget cS (4096 * q.isMsg) := by
  unfold funW
  repeat' first
    | exact budget_fail _ _
    | exact trivial
    | exact bud_map ((upH_bud _).mono (Nat.zero_le _)) _
    | refine Prog.Budget.mono (n := 0 + 640) ((upH_bud _).bind fun _ => ⟨Nat.le_refl _, fun _ => ?_⟩) (show 0 + 640 ≤ 4096 * 1 by decide)
    | exact Prog.Budget.mono (n := 0 + 0) ((try_bud _).bind fun _ _ _ _ _ => trivial) (Nat.zero_le _)
    | split
    | dsimp only
    | refine ⟨by simp [cS, Q2.isMsg], fun _ => ?_⟩
    | intro _ _
theorem finW_rp {Q A α : Type} (t kr o) {k : Nat} {C : Sb → FS Lighter.Sol → Prog Q A α} (h : ∀ T : FS Lighter.Sol, T.Budget cS 0 →
    RP none' True none' k (C · T)) : RP none' True none' (k + 1) fun sb => C sb (finW ⟨xa, sb⟩ ρ t kr o) :=
  .read (keyAt (Sig.Encode.sigC o.2)) fun s => by
    have e : ∀ sb, finW ⟨xa, setAt sb (keyAt (Sig.Encode.sigC o.2)) s⟩ ρ t kr o = finW ⟨xa, fun _ => s⟩ ρ t kr o := fun sb =>
      (congrArg (fun s => finW ⟨xa, fun _ => s⟩ ρ t kr o) (setAt_self ..))
    simp only [e]
    refine (h _ ?_).set _ s
    unfold finW
    repeat' first | exact budget_fail _ _ | exact bud_map (upH_bud _) _ | split | dsimp only

attribute [local irreducible] Lighter.Layer.serveS Lighter.Layer.serve Lighter.Layer.simLaws
theorem served_rp {α : Type} (M t s) {T : FS α} {k : Nat} (h : T.Budget cS k) :
    RP none' True (fun r => pot r.2.1) (pot s.1 + k) fun sb => served H ⟨xa, sb⟩ M sd m y t s T :=
  (two_rp (fun σ _ => pot σ) (star_rp KL xa _ _ _ _ _ LF.KL_fit _ y) h s.1 s.2).map _ fun _ => Nat.le_refl _
theorem servedQ_rp {α : Type} (t s) {T : FS α} {k : Nat} (h : T.Budget cS k) :
    RP none' True (fun r => pot r.2.2.1) (pot s.2.1 + k) fun sb => servedQ H ⟨xa, sb⟩ ρ sd m y t s T := by
  have w : ∀ a q, (wrapO (cutA (xa ρ)) a q).Budget (Out.cO cS) (cS q) := fun a q => by
    cases q with
    | phase μ l =>
      refine Out.askF_bud (n := 0) (Nat.le_refl _) fun a => ?_
      split
      · exact bud_map ((Out.readF_bud (u := 0) (fun _ => Nat.le_refl 0) _).mono (by omega)) _
      · trivial
    | base b =>
      cases b with
      | hash x =>
        simp only [wrapO]; split
        · trivial
        · exact Out.askO_bud fun _ => trivial
      | sample row f x v =>
        refine Out.askF_bud (n := 0) (Nat.le_refl _) fun a => ?_
        split <;> trivial
      | _ => exact Out.askF_bud (n := 0) (Nat.le_refl _) fun _ => trivial
    | _ => exact Out.askF_bud (n := 0) (Nat.le_refl _) fun _ => trivial
  have p : ∀ z q, RP none' True (fun r => pot r.2.1) (pot z.1 + Out.cO cS q) fun sb => privS H ⟨xa, sb⟩ ρ sd m y t z q := fun z q => by
    cases q with
    | inl x => exact .ask x fun _ => .ret _ (Nat.le_add_right ..)
    | inr q =>
      refine DP.coin (m := fun r => pot r.2.1) (.eqv (DP.map (m' := fun r : _ × Lw.S2 => pot r.2.1)
        ((star_rp KL xa (cutA (xa ρ)) H.ana.toSims (vq (t.getD · 0)) sd (fun _ => 0) LF.KL_fit (.key sd (fun _ => 0) m) y z.1 z.2.1 q).run
          (lazy (MM.univ Y)) z.2.2) (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) fun _ => Nat.le_refl _) fun sb G => ?_)
        fun _ => .ret _ (Nat.le_refl _)
      simp only [Lw.stS, Prog.wrap, E_map]
      exact (Prog.E_run_via _ _ _ z.2.1 z.2.2 fun r : (Lighter.AnsS × Lighter.PS Lighter.Got Lighter.Ph) × Lw.S1 => G (r.1.1, r.1.2, r.2)).symm
  have v : ∀ {β : Type} (P : OP β) (k z), P.Budget (Out.cO cS) k →
      RP none' True (fun r => pot r.2.1) (pot z.1 + k) fun sb => P.via (privS H ⟨xa, sb⟩ ρ sd m y t) z := fun P => by
    induction P with
    | ret x => exact fun _ _ _ => .ret _ (Nat.le_add_right ..)
    | coin d g ih => exact fun k z b => .coin d fun x e => ih x k z (b x e)
    | ask q g ih => exact fun k z b => .more (((p z q).frame (k - Out.cO cS q)).bind fun r => ih r.1 _ r.2 (b.2 _)) (by have := b.1; omega)
  exact (v _ k s.2 (Prog.Budget.via w h _)).map _ fun _ => Nat.le_refl _
attribute [local irreducible] served servedQ funW finW
theorem funB_rp (s q) : RP none' True (fun r => pot r.2.2.2.1) (pot s.2.2.1 + 4096 * Q2.isMsg q) (funB H ⟨xa, ·⟩ ρ sd m y n s q) := by
  have go := fun ot : Option (List Fields.Fq) => (served_rp xa H sd m y (xa ρ) (ot.getD []) s.2.2 (funW_bud ρ n (xa ρ) (ot.getD []) s.2.1 q)).lift.map
    (m' := fun r : A2 × Option (List Fields.Fq) × SW × SL => pot r.2.2.2.1) (fun r => (r.1.1, ot, r.1.2, r.2)) fun _ => Nat.le_refl _
  unfold funB
  dsimp only
  split
  · refine .ask _ fun a => ?_
    cases a with
    | inl _ => exact .dead
    | inr t => exact go (some t)
  · exact go _
theorem funC_rp (s q) : RP none' True (fun r => pot r.2.2.2.2.1) (pot s.2.2.2.1 + 4096 * Q2.isMsg q) (funC H ⟨xa, ·⟩ ρ sd m y n s q) := by
  have go := fun ot : Option (List Fields.Fq) => (servedQ_rp xa H ρ sd m y (ot.getD []) s.2.2 (funW_bud ρ n (xa ρ) (ot.getD []) s.2.1 q)).lift.map
    (m' := fun r : A2 × SC => pot r.2.2.2.2.1) (fun r => (r.1.1, ot, r.1.2, r.2)) fun _ => Nat.le_refl _
  unfold funC
  dsimp only
  split
  · refine .ask _ fun a => ?_
    cases a with
    | inl _ => exact .dead
    | inr t => exact go (some t)
  · exact go _

/-- The layer between the two functionalities does not read the table. -/
theorem low_same (sb : Sb) : PW.low ⟨xa, sb⟩ = PW.low ⟨xa, sb0⟩ := by
  have e : PW.lowJob ⟨xa, sb⟩ = PW.lowJob ⟨xa, sb0⟩ := by
    funext s b B V i w
    cases w <;> rfl
  funext s q
  unfold PW.low
  rw [e]
theorem two_w {R : HReg} {T : Sb → QFH R} {k : Nat} (h : W any False k T) : W any False k fun sb => twoQ ⟨xa, sb⟩ (T sb) := by
  unfold twoQ
  simp only [low_same xa]
  exact h.via (m := 0) (f := fun _ => PW.low ⟨xa, sb0⟩) (fun _ => budget_zero _) _ (fun _ _ => .const _) (fun _ _ _ => retsK_true _) _ _
theorem two_ofProg {R : HReg} (E : Env) (A : AdvH) : (QP.ofProg (PW.twoOf E A) : QF R) = twoQ E (.ofProg A) := by
  unfold twoQ PW.twoOf
  simp only [Prog.map, ofProg_bind]
  rw [ofProg_via' _ (fun _ => [])]
  rfl
theorem two_msg {R : HReg} (E : Env) {T : QFH R} {b : Nat} (h : T.Budget QH.isMsg 0 b) : (twoQ E T).Budget Q2.isMsg 0 b :=
  (QP.Budget.via _ (fun s x => (PW.bud.1 E s x).2) h _).map _
attribute [local irreducible] funB funC xaLaw draws unifT simQ advF progQ twoQ PW.twoOf
theorem bodyC {R : HReg} {T : Sb → Adv2} {k b : Nat} (h : W any False k fun sb => (.ofProg (T sb) : QF R)) (hb : ∀ sb, (T sb).Budget Q2.isMsg b) (t) :
    W any True (k + 4096 * b + 1) fun sb => (.ofProg (((((T sb).via (funB H ⟨xa, sb⟩ ρ sd m y n)
      (none, sW0, .init, ⟨[], [], 1, 0, fun _ => .done⟩)).bind fun r => (liftB (served H ⟨xa, sb⟩ (xa ρ) sd m y (r.2.1.getD []) r.2.2.2
        (finW ⟨xa, sb⟩ ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1))).map fun x => toSol x.1).via (feed (subL t)) none).map Prod.fst) : QP R Bytes Y Sol) := by
  have w := last₂ h (fun sb => QP.Budget.ofProg ((hb sb).scale 4096)) (fun _ => []) (fun s => pot s.2.2.1) (funB_rp xa H ρ sd m y n) (k := 1)
    (fun r => finW_rp xa ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1 fun T e => ((served_rp xa H sd m y (xa ρ) (r.2.1.getD []) r.2.2.2 e).lift.map
      (m' := none') (fun x => toSol x.1) fun _ => Nat.zero_le _)) (feed (subL t)) Prod.fst (none, sW0, .init, ⟨[], [], 1, 0, fun _ => .done⟩) none
  have e : ∀ {β : Type} (P : Prog Bytes Y (Sol × β)), (QP.ofProg (P.map Prod.fst) : QP R Bytes Y Sol) = (QP.ofProg P).map Prod.fst :=
    fun P => ofProg_bind ..
  simp only [← ofProg_via', ← ofProg_bind, ← e] at w
  exact w
/-- The solver for a family T of callers of the functionality with challenges. -/
theorem reads2 {R : HReg} {T : Nat → Env → Adv2} {k b : Nat} (d : Dist Nat) (h : ∀ j xa, W any False k fun sb => (.ofProg (T j ⟨xa, sb⟩) : QF R))
    (hb : ∀ j E, (T j E).Budget Q2.isMsg b) (M t) : W any True (k + 4096 * b + 1) fun sb =>
      (.ofProg (solveOf (fun sb M => .coin d fun j => ko2 H n (T j) sb M) sb M t) : QP R Bytes Y Sol) :=
  .coin _ fun j _ => .coin _ fun xa _ => .coin _ fun sd _ => .coin _ fun m _ => .coin _ fun y _ =>
    bodyC (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) H (FKey.rho ⟨fun _ => 0, sd⟩) sd m y n
      (h j (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M)) (fun _ => hb j _) t
variable {R : HReg} (U : Setup) (cap : Caps) {α : Type} (fin : α → E2E.World → Prog VQ VA Bool) {a b c : Nat}
theorem readsC {A : E2E.Adv α} (h : ∀ j E, (advF U cap false A fin j E).Budget QH.isHash a ∧ (advF U cap false A fin j E).Budget QH.isMsg b)
    (hr : ∀ xa, RP (fun c : E2E.Cmd => 2 * c.isHash) False none' c fun sb => A ⟨xa, sb⟩) (M t) :
    W any True (c + 2 * a + 4096 * b + 1) fun sb => (.ofProg (solveOf (forger U cap H false A fin) sb M t) : QP R Bytes Y Sol) := by
  refine reads2 H cap.blk (T := fun j E => PW.twoOf E (advF U cap false A fin j E)) _ (fun j xa => ?_)
    (fun j _ => (two_bud PW.bud _ (h j _).1 (h j _).2).2) M t
  simp only [two_ofProg]
  exact two_w xa ((RW.ofProg (middle xa U cap false j fin (hr _))).toW (cq := 0) fun _ => QP.Budget.ofProg ((h j _).1.scale 2))
theorem readsS {A : E2E.QM.QAdv R α} (hf : ∀ a b g o s, Prog.Budget (PG.cv a b g) (fin o s) g) (h : E2E.QM.Within A a b)
    (hr : ∀ xa, RW (fun c : E2E.Cmd => 2 * c.isHash) none' c fun sb => A ⟨xa, sb⟩) (xa M t) :
    W any True (c + 2 * (a + 384 * b + 3) + 4096 * (8 * b) + 1) fun sb => stmQ (forgerQ U cap H false A fin) ⟨xa, sb⟩ M t := by
  refine .coin _ fun j _ => .coin _ fun xa _ => .coin _ fun sd _ => .coin _ fun m _ => .coin _ fun y _ => ?_
  have w := last₂ (two_w (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) ((middleQ (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) U cap false j fin (hr _)).toW
    (cq := 2 * 1) fun _ => (both_bud U cap false _ j A fin hf h).1.scale 2)) (fun _ => (two_msg _ (both_bud U cap false _ j A fin hf h).2).scale 4096)
    (fun s => s.2.1.2.1 ++ s.2.2.1.ov) (fun s => pot s.2.2.2.1) (funC_rp (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) H (FKey.rho ⟨fun _ => 0, sd⟩) sd m y cap.blk) (k := 1)
    (fun r => finW_rp (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) (FKey.rho ⟨fun _ => 0, sd⟩) (r.2.1.getD []) r.2.2.1.2.2.2 r.1 fun T e =>
      ((servedQ_rp (upd xa (FKey.rho ⟨fun _ => 0, sd⟩) M) H (FKey.rho ⟨fun _ => 0, sd⟩) sd m y (r.2.1.getD []) r.2.2.2 e).lift.map (m' := none')
        (fun x => toSol x.1) fun _ => Nat.zero_le _)) (feed (subL t)) Prod.fst sC0 none
  exact w
end Threshold.Moulin.OneOracle
