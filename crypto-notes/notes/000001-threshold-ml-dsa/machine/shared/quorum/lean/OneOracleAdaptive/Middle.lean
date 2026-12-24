import OneOracle.Count
import Model.AG.Main
import Model.AS.GTop
/-! The ideal game under adaptive corruption: the parties read on credit, the layers below them do not read, and the last signature reads once. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.PF2 Quant Quant.Cnt
open E2E.AL (VQA VAA CmdA progA ctrlA WithinI)
variable (xa : Rho → Mat)

section
variable {Q A Q' A' α τ : Type} {g c : Q → Nat} {m : α → Nat} {k n : Nat}
theorem RP.pay {P : Sb → Prog Q A α} (h : RP g False m k P) (l : ∀ q, g q ≤ c q) (hb : ∀ sb, (P sb).Budget c n) :
    RP none' False none' (k + n) P := by
  induction h generalizing n with
  | ret x => exact .ret x (Nat.zero_le _)
  | ask q _ ih =>
    have := (hb sb0).1
    have := l q
    exact .ask q fun a => .more (ih a fun sb => (hb sb).2 a) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x fun sb => hb sb b x
  | more _ l ih => exact .more (ih hb) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s fun _ => hb _) (by omega)
  | _ => exact False.elim ‹_›
theorem RP.beneath {P : Sb → Prog Q A α} (h : RP none' False none' k P) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    RP none' False none' k fun sb => (P sb).via f t := h.via (f := fun _ => f) (fun _ _ => .const _) t
def gA : VQA → Nat | .q x _ => gV x | _ => 0
theorem RP.toA (N) {P : Sb → Prog VQ VA α} (h : RP gV False m k P) : RP gA False m k fun sb => AL.liftA N (P sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [AL.liftA]
    refine .ask _ fun a => ?_
    cases a <;> first | exact ih _ | exact .dead
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
theorem RP.toS {P : Sb → Prog Bytes Y α} (h : RP none' False m k P) : RP none' False m k fun sb => AB.liftS (P sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [AB.liftS]
    refine .ask _ fun a => ?_
    rcases a with a | _ | _
    · cases a <;> first | exact ih _ | exact .dead
    all_goals exact .dead
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
  | _ => exact False.elim ‹_›
end

theorem ctrlA_rp (cap : Caps) (z) (q : CmdA) : RP gA False (fun _ => 2 * q.isHash) 0 fun sb => ctrlA cap ⟨xa, sb⟩ false z q := by
  cases q with
  | corrupt D i => exact .of_eq fun _ => rfl
  | c x =>
    refine RP.map (m := fun _ => 2 * x.isHash) (RP.toA _ ?_) _ fun _ => Nat.le_refl _
    unfold AL.ctrl1
    split
    · next h =>
      cases x <;> first | exact h.elim | exact .const _
    · exact ctrl_rp xa ..
theorem progA_rp {α : Type} (U : Setup) (cap : Caps) {A : AL.AdvA α} (fin : AL.FinA α) {c a : Nat}
    (h : RP (fun c : CmdA => 2 * c.isHash) False none' c fun sb => A ⟨xa, sb⟩) (hb : ∀ E, (progA U cap false A fin E).Budget VQA.isHash a) :
    RP none' False none' (c + 2 * a) fun sb => progA U cap false A fin ⟨xa, sb⟩ :=
  RP.pay (g := gA) (c := fun q => 2 * q.isHash) ((h.via (ctrlA_rp xa cap) _).bind (m' := none') fun _ => RP.const (k := 0) _)
    (fun q => by rcases q with ⟨x, _⟩ | _ <;> first | exact Nat.zero_le _ | cases x <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)
    fun _ => (hb _).scale 2

theorem forms_same (sb : Sb) : form ⟨xa, sb⟩ = form ⟨xa, sb0⟩ := by
  funext o k w
  cases w <;> rfl
theorem simE_same (X) (sb : Sb) : AB.simE X ⟨xa, sb⟩ = AB.simE X ⟨xa, sb0⟩ := by
  have a : ∀ s : AB.SE, s.fix (α := VA × AB.SE) ⟨xa, sb⟩ = s.fix ⟨xa, sb0⟩ := fun s => by
    funext n b c k
    unfold AB.SE.fix
    rfl
  have b : ∀ s : AB.SE, s.act ⟨xa, sb⟩ = s.act ⟨xa, sb0⟩ := fun s => by
    funext j n x
    unfold AB.SE.act
    rw [a]
  have c : AB.simQ ⟨xa, sb⟩ = AB.simQ ⟨xa, sb0⟩ := by
    funext j s x
    cases x <;> simp only [AB.simQ, b, forms_same xa sb]
  funext j s q
  unfold AB.simE
  rw [c]
theorem share_same (N : Nat) (sb : Sb) : AW.shareS (N := N) ⟨xa, sb⟩ = AW.shareS ⟨xa, sb0⟩ := by
  have a : AW.Lin.ev ⟨xa, sb⟩ = AW.Lin.ev ⟨xa, sb0⟩ := by
    funext o k l
    cases l <;> simp only [AW.Lin.ev, forms_same xa sb]
  have b : AW.SL.see (N := N) ⟨xa, sb⟩ = AW.SL.see ⟨xa, sb0⟩ := by
    funext s x l u
    simp only [AW.SL.see, a]
  have c : AW.fakeB ⟨xa, sb⟩ = AW.fakeB ⟨xa, sb0⟩ := by
    funext s b w V
    unfold AW.fakeB
    rfl
  have d : AW.SL.fake ⟨xa, sb⟩ = AW.SL.fake ⟨xa, sb0⟩ := by
    funext s ⟨x, y⟩
    cases x <;> simp only [AW.SL.fake, c]
  have e : AW.SL.corruption ⟨xa, sb⟩ = AW.SL.corruption ⟨xa, sb0⟩ := by
    funext s m i
    simp only [AW.SL.corruption, d]
  have f : AW.SL.gap ⟨xa, sb⟩ = AW.SL.gap ⟨xa, sb0⟩ := by
    funext s h m x
    simp only [AW.SL.gap, d]
  have g : AW.one (N := N) ⟨xa, sb⟩ = AW.one ⟨xa, sb0⟩ := by
    funext s x m i w v
    simp only [AW.one, b]
  have h : AW.jobS (N := N) ⟨xa, sb⟩ = AW.jobS ⟨xa, sb0⟩ := by
    funext s x m B V i w
    cases w <;> simp only [AW.jobS, b, g]
  funext s q
  unfold AW.shareS
  rw [e, f, g, h]
theorem twoS_rp {α : Type} {T : Sb → AW.AdvS Job α} {k : Nat} (N : Nat) (h : RP none' False none' k T) :
    RP none' False none' k fun sb => AW.twoS N ⟨xa, sb⟩ (T sb) := by
  have e : ∀ sb, AW.twoS N ⟨xa, sb⟩ (T sb) = AW.twoS N ⟨xa, sb0⟩ (T sb) := fun sb => by
    unfold AW.twoS AW.dealt
    rw [share_same]
  simp only [e]
  have a : RP none' False none' k fun sb => (.coin (unifT (AW.Lt N)) (AW.etaOf · (T sb)) : AW.AdvS AW.JL α) :=
    .coin _ fun _ _ => ((h.beneath _ _).beneath _ _).map _ fun _ => Nat.le_refl _
  exact .coin _ fun _ _ => ((a.beneath _ _).beneath _ _).map _ fun _ => Nat.le_refl _
theorem last_rp (s t) : RP none' False none' 1 fun sb => AS.Gu.last ⟨xa, sb⟩ s t := by
  have z : ∀ key x msgs, RP none' False none' 1 fun sb => signZero ⟨xa, sb⟩ key x msgs := fun key x msgs =>
    (RP.const (k := 1) _).bind fun μ => .ask _ fun y => chals_rp xa (k := 0) [y] (K := fun _ L => .ret (List.replicate ((msgs.map List.length).sum + 1) 0,
      Sig.Encode.sigEncode _ (fun l n => (L.headD 0 * polys x l).coeff n) fun _ _ => false)) fun _ => .ret _ (Nat.zero_le _)
  have c : ∀ sb, candidates ⟨xa, sb⟩ = candidates ⟨xa, sb0⟩ := fun _ => rfl
  rcases t with ⟨ms, _ | ⟨p, g⟩⟩
  · exact .fail
  simp only [AS.Gu.last]
  cases s.own p with
  | none => exact .fail
  | some o =>
    refine (RP.const (k := 1) _).bind fun s => ?_
    simp only [c]
    dsimp +instances only
    generalize List.find? _ _ = o
    cases o with
    | none => exact .fail
    | some x => exact (z ..).toS

variable {R : HReg} (H : AnaL) (n Q : Nat) (U : Setup) (cap : Caps) {qH qM c : Nat}
theorem ideal_of {T : Nat → Env → AW.AdvS Job Sg} {a b k : Nat} (h : ∀ j xa, RP none' False none' k fun sb => T j ⟨xa, sb⟩)
    (hb : ∀ j E, (T j E).Budget AW.QS.isHash a ∧ (T j E).Budget AW.QS.isMsg b) (M t) : W any True (k + 4096 * b + 1) fun sb =>
      (.ofProg (solveOf (AG.koAll2 H n Q fun j E => AW.twoS cap.run E (T j E)) sb M t) : QP R Bytes Y Sol) :=
  reads2 H n _ (fun j xa => (RW.ofProg (twoS_rp xa _ (h j xa))).toW (cq := 0) (n := 0) fun _ => budget_zero _)
    (fun j E => (AW.two _ _ E _ _ _ (hb j E).1 (hb j E).2).2) M t
theorem idealB (G) {A : AL.AdvA AG.Out} (hA : WithinI A qH qM)
    (hr : ∀ xa, RP (fun c : CmdA => 2 * c.isHash) False none' c fun sb => A ⟨xa, sb⟩) (M t) :
    W any True (c + 2 * (qH + 384 * qM) + 4096 * (8 * qM) + 1) fun sb =>
      (.ofProg (solveOf (AG.koAll2 H n Q (AG.adv2 AG.simB U cap A (AL.forgedA G))) sb M t) : QP R Bytes Y Sol) := by
  have b := fun E => AL.hopCA G U cap false E A _ _ (hA E).1 (hA E).2
  refine .more (ideal_of H n Q cap (T := fun j E => AB.simA AB.theX E j (progA U cap false A (AL.forgedA G) E)) (k := c + 2 * (qH + 384 * qM))
    (fun j xa => ?_) (fun j E => AB.hopBB _ E j _ _ _ _ (b E).1 (b E).2) M t) (by omega)
  have e : ∀ sb (T : Prog VQA VAA Bool), AB.simA AB.theX ⟨xa, sb⟩ j T = AB.simA AB.theX ⟨xa, sb0⟩ j T := fun sb T => by
    unfold AB.simA
    rw [simE_same]
  simp only [e]
  exact ((progA_rp xa U cap _ (hr xa) fun E => (b E).1).beneath _ _).bind fun _ => RP.const (k := 0) _
theorem idealG {A : AL.AdvA (Party × E2E.Vec)} (hA : WithinI A qH qM)
    (hr : ∀ xa, RP (fun c : CmdA => 2 * c.isHash) False none' c fun sb => A ⟨xa, sb⟩) (M t) :
    W any True (c + 2 * (qH + 384 * qM) + 4096 * (8 * qM) + 2) fun sb =>
      (.ofProg (solveOf (AG.koAll2 H n Q (AG.adv2 AS.simG U cap A AS.guessedA)) sb M t) : QP R Bytes Y Sol) := by
  have a := fun E => (AL.progA_bud AL.cost_hash (by decide) U cap false E A _ (AS.Gu.guessedA_bud fun _ _ _ => rfl) (hA E).1 (hA E).2).mono
    (show _ ≤ qH + 384 * qM by omega)
  have b := fun E => (AL.progA_bud AL.cost_msg (by decide) U cap false E A _ (AS.Gu.guessedA_bud fun _ _ _ => rfl) (hA E).1 (hA E).2).mono
    (show _ ≤ 8 * qM by omega)
  refine .more (ideal_of H n Q cap (T := fun j E => AS.Gu.simX AB.theX E j (progA U cap false A AS.guessedA E))
    (k := c + 2 * (qH + 384 * qM) + 1) (fun j xa => ?_) (fun j E => AS.Gu.hopBH _ E j _ _ _ _ (a E) (b E)) M t) (by omega)
  have e : ∀ sb (T : Prog VQA VAA Bool), AS.Gu.simX AB.theX ⟨xa, sb⟩ j T = ((T.via AS.Gu.note ([], none)).via
      (AB.simE AB.theX ⟨xa, sb0⟩ j) {}).bind fun r => AS.Gu.last ⟨xa, sb⟩ r.2 r.1.2 := fun sb T => by
    unfold AS.Gu.simX
    rw [simE_same]
  simp only [e]
  exact ((((progA_rp xa U cap _ (hr xa) a).beneath _ _).beneath _ _).frame 1).bind fun _ => last_rp xa ..
end Threshold.Moulin.OneOracle
