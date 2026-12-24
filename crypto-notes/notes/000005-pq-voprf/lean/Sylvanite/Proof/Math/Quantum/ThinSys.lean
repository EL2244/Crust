import Sylvanite.Proof.Math.Quantum.ThinFix
import Sylvanite.Proof.Math.Quantum.ThinLazy
import Sylvanite.Proof.Math.Quantum.ThinTree
/-! The extractor that holds only the Merkle tree implements the online extractor. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q T D β Y α σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {DT : Finset T}
  [DecidableEq T] [Fintype D] [Nonempty D] [∀ q, Nonempty (R q)]
  (S : Carve R T D) (hD : S.Dom M DT) (H : ∀ q, R q) (g : ∀ y, σ → PMF (RY y × σ))

theorem Carve.sub_kraus (x : TQry R M T D β Y) (s) : Sub (S.kraus hD H g x s) := by
  rcases x with (((I | q) | t | q) | e) | y
  · exact .query _ _ (fun ψ => (nsq_onW (M := M.on DT) I ψ).le) fun _ => .pure _
  · exact Sub.map (.query _ _ (fun ψ => by simp [nsq_cquery]) fun _ => .pure _) _
  · exact Sub.map (co_sub (M := M.on DT) (.inr (.ask t)) s.1) _
  · exact .pure _
  · exact (cmeas_sub e s.1).map _
  · exact Sub.map (.coin _) _

/-- Answers the outer reads from `H`. -/
theorem Carve.wp_reads (p : Comp (T ⊕ Q) (SumR (fun _ => D) R) α) (L s f ψ) :
    wp ((TProg.reads (β := β) p).sim (S.kraus hD H g) (L, s)) f ψ =
      wp ((p.subst (atR H)).sim cread L) (fun o => f (o.1, o.2, s)) ψ := by
  induction p generalizing L ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L ψ
  | query x k ih =>
    simp only [TProg.reads, TProg.call] at ih
    rcases x with t | q
    · simp only [TProg.reads, subst_query, TProg.call, wp_sim_bind, sim_ask, Carve.kraus, wp_map, ih,
        atR]
    · exact ih (H q) L ψ

theorem wp_readsX {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} (p : Comp Q R α) (L f) (ψ : Vec (Bas R M)) :
    wp ((readsX (β := β) p).sim coX L) f ψ = wp (p.sim cread L) f ψ := by
  rw [readsX, sim_subst]
  congr 2
  funext q L
  simp only [callX, sim_ask]; rfl

end Quantum

namespace ProofSys
variable {St Ctx Wit Q₂ Y : Type} {P : ProofSys St Ctx Wit} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- On the runs in which `X` succeeds, it has the law of the thin extractor on a fresh oracle for
the proof system. -/
def Thin.Implements (E : P.Thin) (X : P.QExt R₂ Y RY) : Prop :=
  ∀ ctx (M : Reg (P.Q ⊕ Q₂)) (DT : Finset E.T) (hD : E.carve.Dom M DT) {σ α : Type} (H₂ : ∀ q, R₂ q)
    (g : ∀ y, σ → PMF (SumR R₂ RY y × σ)), (∀ q s, g (.inl q) s = PMF.pure (H₂ q, s)) →
    ∀ (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY (Option Wit)) α) (s : σ)
      (v : α × σ → ℝ≥0∞), (∀ a, v a ≤ 1) →
    Mean (fun H => wp (A.sim (killed (E.step ctx) (E.carve.kraus hD (joinH H H₂) fun y => g (.inr y)))
        ((), [], s)) (Quantum.out fun o => v (o.1, o.2.2.2)) (start _ _))
      (Ex ((den (fun q => ask (R := SumR R₂ RY) (.inl q)) (A.sim (X.step ctx) X.init)).run g s)
        fun o => if X.ok o.1.2 then v (o.1.1, o.2) else 0)

end ProofSys

namespace Nizk
variable {St Ctx Tab Wit Mask Coins Msg Part Leaf X D Q₂ Y : Type} {R₂ : Q₂ → Type}
  {RY : Y → Type} [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {ε : ℕ → ℝ≥0∞} {a : ℕ}
  [DecidableEq (QL St Msg Leaf D D)] [Fintype Coins] [Nonempty Coins]
  {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {Rel : St × Ctx → Tab → Prop}

/-- The extractor that measures leaf and node hashes only. -/
@[reducible] noncomputable def Rbr.thin (r : Rbr P Rel ε a) (tab : St → Ctx → Wit → Mask → Tab)
    (pn : Pick (D × D)) (pl : Pick Leaf) (wit : St → Ctx → Tab → Wit)
    (test : St → Ctx → Wit → Bool) : (P.toSys D tab).Thin where
  T := Tree Leaf D
  D := D
  Aux := List X
  Tab := Tab
  decT := Classical.decEq _
  src := treeOf
  val | .inl _, d => d | .inr _, _ => Classical.arbitrary X
  aux := chalsM romOracle
  ext st ctx π xs p :=
    r.ext (st, ctx) (resolve pn pl (treeTab (St := Unit) (Msg := Unit) p) P.logN π.rt) π.msgs xs
  fin st ctx W := if test st ctx (wit st ctx W) then some (wit st ctx W) else none

theorem subst_chalsM {Z : Type} {RZ : Z → Type} (H : ∀ q, Ans St Msg Leaf D X q) (st : St)
    (π : Proof Msg Part D) : (chalsM romOracle st π).subst (fun q => (pure (H q) : Comp Z RZ _)) =
      pure (chalsM (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ st π) := by
  have h : ∀ ms h xs, (Iop.replay (romOracle (St := St) (Leaf := Leaf)) h xs ms).subst
      (fun q => (pure (H q) : Comp Z RZ _)) =
      pure (Iop.replay (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ h xs ms) := fun ms => by
    induction ms with
    | nil => exact fun _ _ => rfl
    | cons m ms ih => exact fun h xs => ih _ _
  simp only [chalsM, subst_bind, subst_map, h]
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] Iop.toSys in
theorem Rbr.thin_implements (r : Rbr P Rel ε a) (hr : r.Narrow) (tab : St → Ctx → Wit → Mask → Tab) (pn pl)
    (wit : St → Ctx → Tab → Wit) (test) :
    (r.thin (D := D) tab pn pl wit test).Implements (r.qext tab pn pl wit test R₂ Y RY) := by
  intro ctx M DT hD σ α H₂ g h₁ A s v hv
  classical
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  let _ : DecidableEq (Tree Leaf D) := Classical.decEq _
  have _ : ∀ q, Nonempty (SumR (Ans St Msg Leaf D X) R₂ q) := fun q => by
    cases q <;> infer_instance
  have hD' : TreeDom M DT := fun t => (hD t).trans ⟨fun ⟨q, h, e⟩ => by
    rcases q with q | q
    exacts [ofTree_treeOf e ▸ h, by cases e], fun h => ⟨_, h, treeOf_ofTree t⟩⟩
  refine (mean_tgame (Lk := D) (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st))
    ⟨hr.1, fun st => hr.2 (st, ctx st)⟩ hD' (fun q s => by rw [run_ask, h₁]) h₁ A s hv).congr fun H => ?_
  refine Eq.trans ?_ ((wp_killed (tgame (r.comap fun s => (s, ctx s))
    ⟨pn, pl, fun st W => test st (ctx st) (wit st (ctx st) W)⟩ (fun st => wit st (ctx st)) hD' H H₂
    fun y => g (.inr y)) coX A s [] (Quantum.out fun o => v (o.1, o.2.1)) _).trans
    (wp_sim_state (fun s : σ × _ => ((), s.2, s.1)) _ _ (fun x s f ψ => ?_) A (s, [])
      (Quantum.out fun o => v (o.1, o.2.2.2)) _))
  · refine congrArg (wp _ · _) ?_
    funext o φ
    rcases o with ⟨_ | a, t⟩
    · simp [Quantum.out]
    · rfl
  obtain ⟨s, L⟩ := s
  rw [wp_killed_step, wp_killed_step]
  have rd : ∀ q, ((r.thin (D := D) tab pn pl wit test).read
      (fun q => ask (R := SumR (P.toSys D tab).R R₂) (.inl q)) q).subst (atR (joinH H H₂)) =
      treeAt H q := by
    rintro (q | q)
    swap; · rfl
    simp only [ProofSys.Thin.read, treeAt]
    cases treeOf (.inl q : Q St Msg Leaf D) <;> rfl
  rcases x with (I | q) | (q | q) | w | y
  · rfl
  · simp only [tgame, ProofSys.Thin.step, wp_sim_map, callX, TProg.call, sim_ask, Carve.kraus, wp_map,
      wp_apply, coX, co]
    refine congrArg (fun q' => f ((), (), L, s) (cquery L q' ψ)) ?_
    unfold treeQuery ProofSys.Thin.carve Carve.mixed
    congr 1
    · funext w; rcases q.at' w with _ | _ | _ <;> rfl
    · funext G; congr 1; funext c
      rcases c with (c | _) | _ <;> rfl
  · simp only [tgame, ProofSys.Thin.step, wp_sim_map, wp_readsX]
    erw [Carve.wp_reads, rd]; rfl
  · rfl
  · have vr : ((P.toSys D tab).verify w.1 (ctx w.1) w.2) = ver (P.comap fun s => (s, ctx s)) w := rfl
    simp only [tgame, ProofSys.Thin.step, ProofSys.Thin.check, wp_sim_map, wp_sim_bind, wp_readsX]
    erw [Carve.wp_reads, subst_subst, funext rd, ← vr]
    refine congrArg (wp _ · ψ) ?_
    funext o φ
    rcases o with ⟨_ | _, L'⟩
    · rfl
    have ax : (liftR ((chalsM romOracle w.1 w.2).subst fun q =>
        ask (R := SumR (P.toSys D tab).R R₂) (.inl q))).subst (atR (RX := TreeR Leaf D) (joinH H H₂)) =
        pure (chalsM (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ w.1 w.2) := by
      rw [liftR, subst_subst, subst_subst]; exact subst_chalsM H w.1 w.2
    simp only [if_true, wp_sim_map, wp_sim_bind, callX, TProg.call, sim_ask]
    erw [Carve.wp_reads, ax]
    simp only [coX, Carve.kraus, wp_map]
    refine congrArg (wp _ · φ) ?_
    funext W φ
    simp only [Rbr.thin]
    split_ifs <;> rfl
  · simp only [tgame, ProofSys.Thin.step, wp_sim_map, TProg.call, sim_ask, Carve.kraus, wp_map,
      sim_coin]
    rfl

end Nizk
end Sylvanite
