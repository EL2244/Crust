import Gyre.Async.Proof.Digests.Tab
import Gyre.Async.Proof.Fallback.LuckVec
import Gyre.Async.Proof.Signing.LuckGame
import Gyre.Async.Quantum.Proof.Hashed.LiftPlan
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Rename Classical
section Back
variable {P A : Type} {O B : Opn P A} (h : ∀ r, B.G (O.G r) = r)
include h
theorem roots_back (ro : List (List (Leaf P A))) : (ro.map O.G).map B.G = ro := by simp [Function.comp_def, h]
theorem hd_back (H : Header P A) : B.hd (O.hd H) = H := by simp only [Opn.hd, roots_back h]
theorem stmt_back (y : Stmt P A) : B.stmt (O.stmt y) = y := by
  simp [Opn.stmt, Function.comp_def, hd_back h]
theorem sts_back (y : Stmts P A) : B.sts (O.sts y) = y := by simp [Opn.sts, Function.comp_def, stmt_back h]
theorem dg_back (y : Digest P A) : B.dg (O.dg y) = y := by simp only [Opn.dg, sts_back h]
theorem deals_back (ds : List (Stmts P A)) : (ds.map O.sts).map B.sts = ds := by simp [Function.comp_def, sts_back h]
end Back
variable {L : Type} [Field L] [Algebra Fq L]
theorem digest_digest (p : Game.Setup L) (lf : Leaf ℕ (V L)) : Digests.digest p (Digests.digest p lf) = Digests.digest p lf := by
  by_cases h : Hidden p lf
  · have h' : Hidden p { lf with part := 0 } := h
    simp only [Digests.digest, if_pos h, if_pos h']
  · simp only [Digests.digest, if_neg h]
theorem inField_lies {X : Type} {sid : X → Sd L} {τ : X → V L} (h : Lies sid τ) : inField sid τ = τ := by
  funext x c
  exact onto_of_mem (h x c)
theorem field_eq {X : Type} {sid : X → Sd L} {τ τ' : X → V L} {x x' : X} (h1 : sid x = sid x') (h2 : τ x = τ' x') :
    inField sid τ x = inField sid τ' x' := funext fun c => by
  simp only [inField]
  rw [h1, h2]
theorem mul_two (p : Game.Setup L) (g k) (u : Public) (τ τ' : Place (V L) → V L) (υ υ' : MulCall (V L) → V L) (π : PadName L → V L)
    (z : Circ Fq (V L) ℕ) (S S' : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) {s ys} {y y' : Pub ℕ (V L)} {st j hs hs'}
    (hv : y'.vals = y.vals) (h : ∀ n ts v, υ ⟨s, y'.deals, st, j, n, ⟨none, p.veiled s j hs', ts, v⟩⟩ =
      υ' ⟨s, y.deals, st, j, n, ⟨none, ({ p with cor := k } : Game.Setup L).veiled s j hs, ts, v⟩⟩) :
    (({ p with tag := g } : Game.Setup L).params u τ υ π z S).mulMasked s ys y' st j hs' =
        (({ p with cor := k } : Game.Setup L).params u τ' υ' π z S').mulMasked s ys y st j hs ∧
      ∀ dg dg' ts ms, (({ p with tag := g } : Game.Setup L).params u τ υ π z S).mulForms s ys y' st j ⟨dg', hs', ts, ms⟩ =
        (({ p with cor := k } : Game.Setup L).params u τ' υ' π z S').mulForms s ys y st j ⟨dg, hs, ts, ms⟩ := by
  refine ⟨?_, fun dg dg' ts ms => ?_⟩
  · show (p.params u 0 (mulTab fun n ts v => υ ⟨s, y'.deals, st, j, n, ⟨none, p.veiled s j hs', ts, v⟩⟩) π z 0).mulMasked s ys
      ⟨[], [], none, y'.vals⟩ st j [] = _
    rw [hv, funext₃ h]
    rfl
  · show (p.params u 0 (mulTab fun n ts v => υ ⟨s, y'.deals, st, j, n, ⟨none, p.veiled s j hs', ts, v⟩⟩) π z 0).mulForms s ys
      ⟨[], [], none, y'.vals⟩ st j ⟨none, [], ts, ms⟩ = _
    rw [hv, funext₃ h]
    rfl
theorem rel_two (p : Game.Setup L) (g k) (u : Public) (τ τ' : Place (V L) → V L) (υ υ' : MulCall (V L) → V L) (π : PadName L → V L)
    (z : Circ Fq (V L) ℕ) (S S' : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) {O : Opn ℕ (V L)} (inj : Function.Injective O.G)
    (nil : O.G [] = []) (injV : ∀ s st j k, Function.Injective (O.V s st j k)) (injS : Function.Injective O.S) (strm : S = S') (tag : ∀ D, g (O.sts D) = p.tag D)
    (deal : ∀ s i prev N ro n v, τ (.deal s i n ⟨prev, N, ro.map O.G, v, []⟩) = τ' (.deal s i n ⟨prev, N, ro, v, []⟩))
    (kings : ∀ d, τ (.kings (O.dg d)) = τ' (.kings d))
    (check : ∀ s st j b d ts v, τ (.check s st j b ⟨Option.map O.dg d, [], ts, v⟩) = τ' (.check s st j b ⟨d, [], ts, v⟩))
    (mul : ∀ s ds st j n hs ts v, υ ⟨s, ds.map O.sts, st, j, n, ⟨none, p.veiled s j (O.hashes s st j hs), ts, v⟩⟩ =
      υ' ⟨s, ds, st, j, n, ⟨none, ({ p with cor := k } : Game.Setup L).veiled s j hs, ts, v⟩⟩) :
    O.Rel { ({ p with cor := k } : Game.Setup L).params u τ' υ' π z S' with cor := p.cor } (({ p with tag := g } : Game.Setup L).params u τ υ π z S) := by
  subst strm
  have hm {s ys} {y : Pub ℕ (V L)} {st j hs} := mul_two p g k u τ τ' υ υ' π z S S (s := s) (ys := ys) (y := y) (y' := O.pub y)
    (st := st) (j := j) (hs := hs) (hs' := O.hashes s st j hs) rfl fun n ts v => mul s y.deals st j n hs ts v
  have h0 (s : Sd L) (i prev N ro) : τ (.deal s i 0 ⟨prev, N, List.take s.n (List.map O.G ro), [], []⟩) =
      τ' (.deal s i 0 ⟨prev, N, List.take s.n ro, [], []⟩) := List.map_take ▸ deal s i prev N _ 0 []
  have hd (s i prev N ro) := deal_congr (p := p) (υ := υ') (υ' := υ) u π z S S (h0 s i prev N ro) fun n v => deal s i prev N ro n v
  refine ⟨inj, nil, injV, injS, rfl, rfl, tag,
    fun s i prev N ro => congrArg (fun a => colWeight (fun b => diag (nth a (28 + b))) _) (deal s i prev N ro 0 []),
    fun s i prev N ro => congrArg (fun a => Whole.bitProd 28 fun b => diag (nth a b)) (deal s i prev N ro 3 []),
    fun s i prev N ro => (hd s i prev N ro).1, fun s i prev N ro => (hd s i prev N ro).2,
    fun d => congrArg (fun a => Whole.bitProd 28 fun b => diag (nth a b)) (kings d), fun s η y st j d => ?_, fun s η y st j pf => ?_,
    fun s ds st j hs => funext fun v => ?_, fun s ys y st j hs => hm.1, fun s ys y st j pf => hm.2 ..⟩
  · exact chkMasked_congr (p := p) (υ := υ') (υ' := υ) (y := y) (y' := O.pub y) u π z S S rfl (kings d) fun b ts v => check s st j b (some d) ts v
  · obtain ⟨_ | d, hs, ts, ms⟩ := pf
    · exact chkForms_none (p := p) (υ := υ') (υ' := υ) (y := y) (y' := O.pub y) u π z S S rfl fun b ts v => check s st j b none ts v
    · exact chkForms_some (p := p) (υ := υ') (υ' := υ) (y := y) (y' := O.pub y) u π z S S rfl (kings d)
        fun b ts v => check s st j b (some d) ts v
  · exact congrArg (fun a => let θ b := diag (nth a b); θ 27 * Whole.bitProd 27 θ v) (mul s ds st j 0 hs [] [])
section Tag
variable (p : Game.Setup L) (g : Stmts ℕ (V L) → ℕ)
theorem tag_said : @Setup.said L _ _ { p with tag := g } = @Setup.said L _ _ p := by
  funext H k s η vals j
  induction j with
  | zero => rfl
  | succ j ih => rw [Setup.said, Setup.said, ih]; rfl
theorem tag_base : @Setup.base L _ _ { p with tag := g } = @Setup.base L _ _ p := by
  have e1 : @Setup.ready L _ _ { p with tag := g } = @Setup.ready L _ _ p := by
    funext H k s η vals r
    simp only [Setup.ready, tag_said]
  have e2 : @Setup.step L _ _ { p with tag := g } = @Setup.step L _ _ p := by
    funext H k s η vals r
    rw [Setup.step, Setup.step, tag_said]; rfl
  funext H k
  unfold Setup.base Setup.last Setup.told
  rw [e1, e2]
  rfl
theorem tag_circuit (u H) : ({ p with tag := g } : Game.Setup L).circuit u H = p.circuit u H := by
  unfold Setup.circuit Setup.whole
  rw [tag_base]
  rfl
end Tag
variable (S : Scene L)
theorem blind : Digests.Blind S.q := fun D => by
  have e (H : Header ℕ (V L)) : (cls S.p S.D).hd (onHd (Digests.digest S.q) H) = (cls S.p S.D).hd H := by
    simp only [Opn.hd, onHd, cls, List.map_map, Function.comp_def]
    congr 2
    funext r
    exact congrArg _ (List.map_congr_left fun lf _ => digest_digest S.p lf)
  show S.p.tag _ = S.p.tag _
  simp [Opn.sts, onSts, Opn.stmt, onStmt, onSay, Function.comp_def, e]
theorem t_other (hτ : Lies sidOf S.τ) {z : Place (V L)} (hz : ¬ Luck.IsChain z) : S.t.τ z = S.τ z := by
  rw [← inField_lies hτ]
  cases z <;> first | rfl | exact absurd trivial hz
theorem keys_t (hτ : Lies sidOf S.τ) : keys (plain S.t.τ) = keys S.τ := by
  funext s b i
  simp only [keys, plain, t_other S hτ (z := .key ..) id]
theorem none_veiled (p : Game.Setup L) (s j hs) : ({ p with cor := fun _ => true } : Game.Setup L).veiled s j hs = hs :=
  Luck.veiled_of_corrupt (fun h => by simpa using h j (by simp)) hs
def back : Place (V L) → Place (V L)
  | .deal s i n Hd => .deal s i n ((cls S.p S.D).hd Hd) | .kings dg => .kings ((cls S.p S.D).dg dg)
  | .check s st j b pf => .check s st j b ((cls S.p S.D).pf s st 1 j pf) | z => z
theorem t_back {z z' : Place (V L)} (h : back S z = z') (h1 : sidOf z = sidOf z') : S.t.τ z = inField sidOf (calls S.h S.τ) z' :=
  field_eq (τ := fun z => calls S.h S.τ (back S z)) h1 (congrArg _ h)
theorem t_mul {y y' : MulCall (V L)} {υ : MulCall (V L) → V L} (h1 : y.s = y'.s) (h : muls S.h ⟨y.s, y.ds.map (cls S.p S.D).sts, y.st, y.j, y.n,
    ⟨y.pf.dg, y.pf.hashes.mapIdx fun k z => if S.p.pair y.s y.j (k + 1) then ([], S.e (y.s, y.st, y.j, k + 1)) else
      (cls S.p S.D).V y.s y.st y.j (k + 1) z, y.pf.ts, y.pf.masked⟩⟩ = υ y') : S.t.υ y = inField (·.s) υ y' := by
  funext c
  show (onto L (degree y.s.committee) (muls S.h _ c) : L) = (onto L (degree y'.s.committee) (υ y' c) : L)
  rw [← h1, ← h]
theorem first_eq : S.c₁ = ({ S.p with tag := S.q.tag } : Game.Setup L).params S.u (plain S.t.τ) S.t.υ S.π (S.p.circuit S.u S.H)
    (strmOf S.q (plain S.t.τ)) :=
  congrArg (S.q.params S.u (plain S.t.τ) S.t.υ S.π · (strmOf S.q (plain S.t.τ))) (tag_circuit S.p _ S.u S.H)
variable {S}
theorem good (hS : S.Ok) : S.c₁.Good := by
  refine good_game S.q S.u S.H _ S.t.υ S.π (fun r => ?_) (lies_plain (lies_inField _ _)) (lies_inField _ _)
    ⟨hS.ok.2.2.1, hS.ok.2.2.2.1⟩ hS.binds
  rcases degree_cases r with e | e <;> rw [e]
  exacts [hS.ok.2.2.2.2.1, hS.ok.2.2.2.2.2]
theorem rel (hτ : Lies sidOf S.τ) (hV : ∀ s st j k, Function.Involutive (openVec S.D s st j k))
    (hZ : Function.Injective (openStub S.D)) (hG : Function.Injective fun r => (openRoot S.D r).map (Digests.digest S.p)) : S.O.Rel S.mid S.c₁ := by
  have hb : ∀ r, (cls S.p S.D).G (S.O.G r) = r := Function.leftInverse_invFun hG
  rw [first_eq, Scene.mid, paramsAt]
  refine rel_two S.p S.q.tag (fun _ => true) S.u (plain S.t.τ) _ S.t.υ _ S.π _ (strmOf S.q (plain S.t.τ)) _
    (fun a b e => hG (congrArg (List.map _) e)) rfl (fun s st j k => (hV s st j k).injective) hZ ?_ (fun D => congrArg S.p.tag (sts_back hb D))
    (fun s i prev N ro n v => t_back S (congrArg (fun ro => Place.deal s i n ⟨prev, N, ro, v, []⟩) (roots_back hb ro)) rfl)
    (fun d => t_back S (congrArg Place.kings (dg_back hb d)) rfl) (fun s st j b d ts v => t_back S ?_ rfl) fun s ds st j n hs ts v => ?_
  · funext s b i l κ v
    simp only [strmOf, plain, t_other S hτ (z := .stream ..) id, Pi.zero_apply, diag, map_zero, add_zero, ite_self]
  · cases d
    exacts [rfl, congrArg (fun d => Place.check s st j b ⟨some d, [], ts, v⟩) (dg_back hb _)]
  · rw [none_veiled]
    refine t_mul S rfl (congrArg₂ (fun ds hs => muls S.h ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩) (deals_back hb ds) ?_)
    refine List.ext_getElem (by simp [Setup.veiled, Opn.hashes, fill]) fun k _ _ => ?_
    simp only [Setup.veiled, Opn.hashes, fill, List.getElem_mapIdx]
    split_ifs
    · rfl
    · exact Function.leftInverse_invFun (hV s st j (k + 1)).injective _
end Gyre.Async.Hashed.Lifts
