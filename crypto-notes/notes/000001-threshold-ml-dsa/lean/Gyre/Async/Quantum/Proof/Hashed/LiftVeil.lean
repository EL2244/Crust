import Gyre.Async.Proof.Keys.LuckMulGame
import Gyre.Async.Quantum.Proof.Hashed.LiftRel
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Rename Classical
open Gyre.Async.Luck.Vec (setMul)
open Gyre.Async.Luck.Mul
section Set
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c : Ctx K A P} {W : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A} {l : Hiding.Later K A P}
  {D : Digs P A} {au : P → Signed P A → Bool} {x : Proc P A} {way : Way A}
def entries (D : Digs P A) (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (st : Step) (salts : List ℕ) (j : ℕ) (pub : Pub P A) :
    List (List A × ℕ) := s.positions.map fun k => ([], D.vec s st j k
      (vecFor (c.colsOn .none s pub st j (c.myPt x s)) (c.masksOn .none s pub st j (c.myPt x s)) k, salts.getD (k - 1) 0))
def Same (c : Ctx K A P) (W : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A) (l : Hiding.Later K A P)
    (s : Sid P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ)) : Prop := (∀ ds, W s ds st j hs = c.weight s ds st j hs) ∧
  (∀ ys pub, l.1 s ys pub st j hs = c.mulMasked s ys pub st j hs) ∧
    ∀ ys pub dg ts ms, l.2 s ys pub st j ⟨dg, hs, ts, ms⟩ = c.mulForms s ys pub st j ⟨dg, hs, ts, ms⟩
attribute [local semireducible] Ctx.wire
theorem act_set {b : Async.Local P A}
    (hS : ∀ s st salts y pub, b = .arith (.mulSend s st salts) → c.live x s = some y → c.gate .none x s st 2 = some pub →
      (mulSend D c x s st salts).isSome → Same c W l s st y.1 (entries D c x s st salts y.1 pub))
    (hE : ∀ s st run j pf, run ≠ 1 → x.heldProof s st run j = some pf → Same c W l s st j pf.hashes) :
    act D (setMul c W l) .none au x way b = act D c .none au x way b := by
  have old (h : ∀ s st salts, b ≠ .arith (.mulSend s st salts)) : (setMul c W l).act .none au x b = c.act .none au x b :=
    Luck.Mul.act_set (fun s st salts _ _ e => absurd e (h s st salts)) fun s st run j pub pf hr _ hp =>
      ⟨(hE s st run j pf hr hp).1 _, (hE s st run j pf hr hp).2.2 ..⟩
  rcases b with a | a | _ | _ | _ | _ | _ | _
  · cases a <;> rfl
  · cases a
    case mulSend s st salts =>
      simp only [act, mulSend, live_set, gate_set, myPt_set, stepVals_set, Luck.Vec.colsOn_set, Luck.Vec.masksOn_set, Luck.Vec.wires_set]
      cases hy : c.live x s with
      | none => rfl
      | some y =>
        cases hp : c.gate .none x s st 2 with
        | none => rfl
        | some pub =>
          simp only [Option.bind_some]
          by_cases hc : (x.has (.fellBack s) && !x.provedIn s st 2) = true
          swap
          · rw [if_neg hc, if_neg hc]
          have e := hS s st salts y pub rfl hy hp (by simp only [mulSend, hy, hp, Option.bind_some, if_pos hc, Option.isSome_some])
          have e1 : (setMul c W l).weight s pub.deals st y.1 (entries D c x s st salts y.1 pub) = _ := e.1 _
          have e2 : (setMul c W l).mulMasked s (c.shapes .none s pub.deals) pub st y.1 (entries D c x s st salts y.1 pub) = _ := e.2.1 ..
          simp only [entries] at e1 e2
          rw [if_pos hc, if_pos hc, e1, show (setMul c W l).shapes = c.shapes from rfl, e2]
          congr
    case mulKing s st js m =>
      have e (k ds j) : takeVec D (setMul c W l) x s st k ds m j = takeVec D c x s st k ds m j := by
        unfold takeVec
        refine congrArg _ (funext fun pay => ?_)
        cases pay <;> try rfl
        dsimp only
        cases hs : Ctx.stands .none x s st 2 j with
        | none => rfl
        | some pf => simp only [Option.bind_some, ← (hE s st 2 j pf (by decide) (Basic.filter_some hs)).1 ds]; rfl
      simp only [act, mulKing, live_set, mulOn_set, e]
      rfl
    all_goals exact old nofun
  all_goals exact old nofun
theorem guard_set {b : Async.Local P A} : guard (setMul c W l) x way D b ↔ guard c x way D b := Iff.rfl
theorem fit_set {O b} (F : Fit c x way D O b) : Fit (setMul c W l) x way D O b := by
  have e : vecs (setMul c W l) x b = vecs c x b := by
    unfold vecs
    split <;> simp only [Coupling.Luck.mulSend_isSome, gate_set, live_set, myPt_set, Luck.Vec.colsOn_set, Luck.Vec.masksOn_set]
  exact ⟨F.tree, F.sum, F.leaf, F.stub, F.total, F.key, e ▸ F.vec, F.own, F.position, F.bare⟩
end Set
variable {L : Type} [Field L] [Algebra Fq L] (S : Scene L)
theorem params_set (p : Game.Setup L) (u τ υ υ' π z S f) :
    let c υ : Ctx Fq (V L) ℕ := { p.params u τ υ π z S with cor := f }
    c υ' = setMul (c υ) (c υ').weight ((c υ').mulMasked, (c υ').mulForms) := rfl
theorem mid_set : S.mid = setMul S.c S.mid.weight (S.mid.mulMasked, S.mid.mulForms) :=
  params_set { S.p with cor := fun _ => true } S.u _ _ _ S.π _ _ S.p.cor
theorem same_of {s st j hs} (h : fill S.p S.e s st j hs = hs) : Same S.c S.mid.weight (S.mid.mulMasked, S.mid.mulForms) s st j hs := by
  let p' : Game.Setup L := { S.p with cor := fun _ => true }
  let υ₀ : MulCall (V L) → V L := inField (·.s) fun y => muls S.h { y with pf := { y.pf with hashes := fill S.p S.e y.s y.st y.j y.pf.hashes } }
  have e (ds n ts v) : υ₀ ⟨s, ds, st, j, n, ⟨none, p'.veiled s j hs, ts, v⟩⟩ =
      inField (·.s) (muls S.h) ⟨s, ds, st, j, n, ⟨none, p'.veiled s j hs, ts, v⟩⟩ := by
    rw [none_veiled]
    exact field_eq rfl (congrArg (fun hs => muls S.h ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩) h)
  have m (ys) (y : Pub ℕ (V L)) := mul_congr (p := p') (τ := inField sidOf (calls S.h S.τ)) (τ' := inField sidOf (calls S.h S.τ))
    (s := s) (ys := ys) (y := y) (y' := y) (st := st) (j := j) (hs := hs) S.u S.π (S.p.circuit S.u S.H)
    (fun s b i l key v => S.τ (.stream s b i l key v)) (fun s b i l key v => S.τ (.stream s b i l key v)) rfl (e y.deals)
  refine ⟨fun ds => funext fun v => ?_, fun ys y => (m ys y).1, fun ys y dg ts ms => (m ys y).2 dg dg ts ms⟩
  exact congrArg (fun a => let θ b := diag (nth a b); θ 27 * Whole.bitProd 27 θ v) (e ds 0 [] [])
theorem fill_corrupt {s st j hs} (h : ¬ S.p.pair s j j) : fill S.p S.e s st j hs = hs := by
  refine List.ext_getElem (by simp [fill]) fun k _ _ => ?_
  simp only [fill, List.getElem_mapIdx]
  exact if_neg fun e => h fun i hi => e i (by simp at hi; simp [hi])
theorem step_mid (σ : State ℕ (V L)) (a : Act ℕ (V L)) (h : ∀ pid b, a ≠ .loc pid b) :
    S.mid.step .none a σ = S.c.step .none a σ := by
  rw [mid_set]
  exact step_set σ a h
end Gyre.Async.Hashed.Lifts
