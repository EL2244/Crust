import OneOracle.Credit
import Model.QM.Game
/-! The honest parties and the simulator of the vault read on credit. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM Quant.Cnt
variable (xa : Rho → Mat)

section
variable {Q A α : Type} {g : Q → Nat} {sm : Prop} {m : α → Nat} {k : Nat}
theorem ofProg_bind {X Z β : Type} {R : Reg X Z} (P : Prog Q A α) (f : α → Prog Q A β) :
    (QP.ofProg (P.bind f) : QP R Q A β) = (QP.ofProg P).bind fun a => .ofProg (f a) := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
def keyAt (ct : Bytes) : Quant.Cnt.Key := fun i => Fin.ofNat 256 (ct.getD i 0)
theorem RP.sib (ct : Bytes) {K : Sb → Sig.NP Int → Prog Q A α} (h : ∀ c, RP g sm m k (K · c)) :
    RP g sm m (k + 1) fun sb => K sb (Env.sib ⟨xa, sb⟩ ct) := RP.peek (keyAt ct) (fun s => Env.sib ⟨xa, fun _ => s⟩ ct) h
theorem RP.ite {p : Prop} [Decidable p] {F G : Sb → Prog Q A α} (h : RP g sm m k F) (h' : RP g sm m k G) :
    RP g sm m k fun sb => if p then F sb else G sb := by
  by_cases e : p
  · simpa only [if_pos e] using h
  · simpa only [if_neg e] using h'
theorem RP.dead {f : Sb → Empty → Prog Q A α} : RP g sm m k fun sb => .coin Dist.zero (f sb) := .coin _ fun b _ => b.elim
def gV : VQ → Nat | .hash _ => 2 | _ => 0
variable {P : Sb → Prog Bytes Y α}
theorem RP.toV (h : RP (fun _ => 2) False m k P) : RP gV False m k fun sb => liftV (P sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [liftV]
    refine .ask _ fun a => ?_
    cases a <;> first | exact ih _ | exact .dead
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | same a => exact a.elim
  | read c _ ih => exact .read c ih
theorem RP.toH (h : RP (fun _ => 2) False m k P) :
    RP (fun q : QH => 2 * q.isHash) False m k fun sb => liftHH (P sb) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [liftHH]
    refine .ask _ fun a => ?_
    cases a <;> first | exact ih _ | exact .dead
  | coin d _ ih => exact .coin d ih
  | more _ l ih => exact .more ih l
  | same a => exact a.elim
  | read c _ ih => exact .read c ih
end

theorem chals_rp {Q A α : Type} {g : Q → Nat} {m : α → Nat} {k : Nat} (ys : List Y) {K : Sb → List (Sig.NP Int) → Prog Q A α}
    (h : ∀ L, RP g False m k (K · L)) : RP g False m (k + ys.length) fun sb => K sb (ys.map (Env.chal ⟨xa, sb⟩)) := by
  induction ys generalizing K with
  | nil => exact h []
  | cons y ys ih =>
    exact RP.sib xa ((bytesOf y).take 64) (k := k + ys.length) (K := fun sb c => K sb (c :: ys.map (Env.chal ⟨xa, sb⟩)))
      fun c => ih (K := fun sb L => K sb (c :: L)) fun _ => h _
theorem all_rp (l : List Bytes) : RP (fun _ : Bytes => 2) False (fun ys : List Y => ys.length) 0 fun _ => askAll l := by
  induction l with
  | nil => exact .ret [] (Nat.le_refl _)
  | cons x l ih => exact .ask x fun y => .more ((ih.frame 1).map (y :: ·) fun _ => Nat.le_refl _) (by omega)
theorem seed_rp (A : Mat) (μ : Y) (ψ) (l : List ((Nat → Fields.Fq) × Nat)) :
    RP (fun _ : Bytes => 2) False none' 0 fun sb => pickSeed ⟨xa, sb⟩ A μ ψ l := by
  induction l with
  | nil => exact .ret [] (Nat.le_refl _)
  | cons x l ih =>
    refine .ask _ fun y => .more ((all_rp _).bind fun ys => .more (chals_rp xa (k := 0) ys (K := fun sb L =>
      (pickSeed ⟨xa, sb⟩ A μ ψ l).map ((if (pickPts A μ (wShift A x.1 y)).Nodup then
        firstPair [] (L.filter fun c => decide (rowL.Passes c)) else none) :: ·)) fun L => ih.map _ fun _ => Nat.le_refl _) (by omega)) (by omega)
theorem picks_rp (A R cs wh μ ψ I) : RP (fun _ : Bytes => 2) False none' 0 fun sb => picksOf ⟨xa, sb⟩ A R cs wh μ ψ I :=
  (seed_rp xa A μ ψ _).map _ fun _ => Nat.le_refl _
attribute [local irreducible] picksOf

variable (U : Setup) (cap : Caps) (named : Bool) (j : Nat) {k : Nat}
theorem online_rp (s P n cs key x) : RP gV False none' 0 fun sb => online U ⟨xa, sb⟩ s P n cs key x := by
  cases x
  case v I M e =>
    simp only [online]
    exact .ite (.const _) (((RP.const (k := 0) _).bind fun _ => picks_rp xa ..).toV.bind fun L => .const _)
  all_goals exact .of_eq fun _ => rfl
attribute [local irreducible] online in
theorem ctrl_rp (s : World) (q : E2E.Cmd) : RP gV False (fun _ => 2 * q.isHash) 0 fun sb => ctrl U cap ⟨xa, sb⟩ named s q := by
  cases q with
  | hash x =>
    simp only [ctrl, askH, liftV, Prog.map, Prog.bind]
    refine .ask _ fun a => ?_
    cases a <;> first | exact .ret _ (Nat.le_refl _) | exact .dead
  | say h x =>
    simp only [ctrl]
    cases s.procs[h]? with
    | none => exact .const _
    | some P =>
      dsimp only
      generalize P.run = b, P.cs = c, P.key = d
      cases b <;> cases c <;> cases d <;> first | exact .const _ | exact .ite (online_rp xa U ..) (.const _)
  | _ => exact .of_eq fun _ => rfl

theorem signZero_rp (key : E2E.Key) (x msgs) : RP (fun _ : Bytes => 2) False none' 0 fun sb => signZero ⟨xa, sb⟩ key x msgs :=
  (RP.const (k := 0) _).bind fun μ => .ask _ fun y => .more (RP.sib xa ((bytesOf y).take 64) (k := 0) (K := fun _ c =>
    .ret (List.replicate ((msgs.map List.length).sum + 1) 0,
      Sig.Encode.sigEncode ((bytesOf y).take 64) (fun l n => (c * polys x l).coeff n) fun _ _ => false))
    fun c => .ret _ (Nat.le_refl _)) (by omega)
attribute [local irreducible] signZero simAct in
theorem sim_rp (s : SSt) (q : VQ) : RP (fun q : QH => 2 * q.isHash) False (fun _ => gV q) 0 fun sb => sim ⟨xa, sb⟩ j s q := by
  unfold sim
  refine .ite .dead ?_
  cases q with
  | hash x =>
    simp only [askH, liftHH, Prog.map, Prog.bind]
    refine .ask _ fun a => ?_
    cases a <;> first | exact .ret _ (Nat.le_refl _) | exact .dead
  | form n i w =>
    obtain ⟨v, hv⟩ : ∃ v, ∀ sb, form ⟨xa, sb⟩ (s.v.out n i) (s.v.key n i).sec w = v :=
      ⟨form ⟨xa, sb0⟩ (s.v.out n i) (s.v.key n i).sec w, fun _ => by cases w <;> rfl⟩
    simp only [hv]
    rcases s.runs[n]? with _ | ⟨R, a, b, _ | fx⟩
    · exact .const _
    · exact .const _
    · exact .ite (.of_eq fun _ => by cases w <;> rfl) (.const _)
  | guess a p g =>
    obtain ⟨v, hv⟩ : ∃ v, ∀ sb, candidates ⟨xa, sb⟩ g.k (s.own p).1 (s.own p).2 (s.v.disk p) g.v = v :=
      ⟨candidates ⟨xa, sb0⟩ g.k (s.own p).1 (s.own p).2 (s.v.disk p) g.v, fun _ => rfl⟩
    simp only [hv]
    dsimp +instances only
    generalize List.find? _ v = o
    cases o with
    | none => exact .dead
    | some x => exact (signZero_rp xa ..).toH.map _ fun _ => Nat.le_refl _
  | _ => exact .const _

attribute [local irreducible] ctrl sim
variable {α : Type} (fin : α → World → Prog VQ VA Bool)
theorem middle {A : E2E.Adv α} (h : RP (fun c : E2E.Cmd => 2 * c.isHash) False none' k fun sb => A ⟨xa, sb⟩) :
    RP (fun q : QH => 2 * q.isHash) False none' k fun sb => advF U cap named A fin j ⟨xa, sb⟩ :=
  (((h.via (ctrl_rp xa U cap named) {}).bind (m' := none') fun r => RP.const (k := 0) (fin r.1 r.2)).via
    (sim_rp xa j) {}).bind fun _ => RP.const (k := 0) _
theorem middleQ {R : HReg} {A : E2E.QM.QAdv R α} (h : RW (fun c : E2E.Cmd => 2 * c.isHash) none' k fun sb => A ⟨xa, sb⟩) :
    RW (fun q : QH => 2 * q.isHash) none' k fun sb => simQ ⟨xa, sb⟩ j (progQ U cap named A fin ⟨xa, sb⟩) := by
  refine (((h.via (fun _ => []) (ctrl_rp xa U cap named) {}).bind (m' := none') fun r =>
    RW.ofProg (RP.const (k := 0) (fin r.1 r.2))).via (fun _ => []) (sim_rp xa j) {}).bind fun r => ?_
  cases r.2.out with
  | none => exact RW.ofProg (RP.const (k := 0) Prog.fail)
  | some o => exact .ret o (Nat.le_refl _)
end Threshold.Moulin.OneOracle
