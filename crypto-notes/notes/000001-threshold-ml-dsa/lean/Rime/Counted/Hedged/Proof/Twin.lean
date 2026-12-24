import Rime.Counted.Hedged.Claim
import Rime.Counted.Proof.Forgery.Law
import Rime.Counted.Proof.Forgery.Work
open Cost Rime.Counted.Library.Programs Rime.Identity Rime.Model Rime.Shake Rime.Shake.Identity
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs route pull asked)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
open Rime.Counted.Hedged (Hedges)
open scoped ENNReal
variable (x : Caps) {α β : Type}

def shed {Z : Type} {V : Z → Type} : (z : (Hash ⊕ Signed × Key) ⊕ Z) →
    Prog ((Hash ⊕ Bytes) ⊕ Z) (Two (Hedges x.L) V) (Two (Signs x.L Bytes) V z)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr (y, _)) => if y.1.length < 256 then .ask (.inl (.inr (format y.1 y.2))) .ret else .ret none
  | .inr z => .ask (.inr z) .ret
def handIn (a : Option (Signed × Bytes)) : Bytes × Bytes := a.elim ([], []) fun y => (format y.1.1 y.1.2, y.2)
@[reducible] def dropped {I Q γ : Type} {R : Q → Type} (L : Layer I R γ (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes))) :
    Layer I R γ (B 2592) (Hedges x.L) (Bytes × Bytes) :=
  ⟨L.σ, L.Z, L.V, L.ν, fun i => (L.first i).via (shed x), fun z s => (L.host z s).via (shed x), fun a s => handIn <$> (L.last a s).via (shed x)⟩
abbrev layer' (use : Bool) (i : HonestParty x.G) := split (Shake.Identity.forger x.C x.S use i) (Piece.law x.L) (eufWay x)
abbrev hedL (use : Bool) (i : HonestParty x.G) := limited (dropped x (layer' x use i)) (midMark x) (2 * x.N) (noMid x)

variable {x} (use : Bool) (i : HonestParty x.G)
abbrev way' (m : ℕ) (c) := (routed x.C use m c).via (through (eufWay x))
def low' (m : ℕ) (z : Ora x.T ⊕ Cell x.G) : Lo x (Keygen.Below x.T z) := (Identity.fresh m z).via (low x)
theorem way_full' (m : ℕ) (p : Shell.Full x.T α) : (right (right (right (right p)))).via (way' use m) = (p.via signs).via (low' m) := by
  refine (via_right _ _).trans ((via_right _ _).trans ((via_right _ _).trans ((via_right _ _).trans
    (Eq.trans (congrArg (Prog.via · p) (funext fun c => ?_)) (_root_.Cost.via_via signs (low' m) p).symm))))
  rcases c with ⟨_, y, rnd⟩ | z
  · rfl
  · refine ((_root_.Cost.via_via _ _ _).trans (congrArg (Prog.via · _) (funext fun z => ?_))).trans (Sim.bind_ret _).symm
    rcases z with z | c
    exacts [pull_eq x z, (Sim.bind_ret _).trans (cell_eq x c).symm]
theorem inner_eq' (m : ℕ) (y : Send x.ρ x.W) (s : Unit × Unit × Kept x) :
    (((toBytes x.C true).comp ((Whole.toTyped x.C true).comp ((Shake.recs x.T use).comp (Shell.toEuf x.T)))).inner Nothing
      (.inl (.inr y)) s).via (way' use m) = (innerMid (.inl y.call) s).via (low' m) := by
  have a := host_ask (Shake.recs x.T use) (Shell.toEuf x.T) y.call s.2.2 y.call (fun r => (r, note x y.call r s.2.2.1))
    (by cases y <;> rfl)
  have b := host_ask (Whole.toTyped x.C true) ((Shake.recs x.T use).comp (Shell.toEuf x.T)) (.send y.call (y.fair x.C)) s.2 y.call
    (fun r => (r, ())) rfl
  have c := host_ask (toBytes x.C true) ((Whole.toTyped x.C true).comp ((Shake.recs x.T use).comp (Shell.toEuf x.T))) (.inr y) s
    (.send y.call (y.fair x.C)) (fun r => (r, ())) rfl
  rw [b, a] at c
  refine (congrArg (fun p => (right p).via (way' use m)) c).trans ((congrArg (Prog.via (way' use m)) (four _ _ _ _)).trans
    ((via_map _ _ _).trans ((congrArg _ (way_full' use m _)).trans ?_)))
  simp only [innerMid, serving, map_map, via_map]; rfl
def runAt (y : Model.Move x.ρ x.W) (s : Kept x) : ℕ := match y with
  | .start _ => s.2.1.runs.length | .deliver m _ => if m < s.2.1.runs.length then m else 0 | _ => 0
theorem move_eq' (y : Model.Move x.ρ x.W) (s : (Shake.forger x.C x.S use i).σ) : (layer' x use i).host (.inl (.inr y)) s =
    (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((((send x).host (.inr y) s.2.1).serve innerMid s.2.2).via (Identity.fresh (runAt y s.2.2.2.2))).via (low x) := by
  have k : (((send x).host (.inr y) s.2.1).serve innerMid s.2.2).via (low' (runOf x.C use y s.2)) =
      (((send x).host (.inr y) s.2.1).serve innerMid s.2.2).via (low' (runAt y s.2.2.2.2)) := by
    cases y with
    | deliver m r =>
      by_cases h : m < s.2.2.2.2.2.1.runs.length
      · simp only [runAt, if_pos h]; rfl
      · have e : s.2.2.2.2.2.1.runs[m]? = none := List.getElem?_eq_none (by omega)
        have w : working (.step m r) s.2.2.2.2 = pure (none, s.2.2.2.2) := by
          simp only [working, Shell.work', e]; split <;> first | rfl | contradiction
        have b : Shell.brought s.2.2.2.2.2.1 (.step m r) = pure [] := by
          cases r <;> simp only [Shell.brought, e]
        obtain ⟨a, v⟩ : ∃ a, serving (.step m r) s.2.2.2.2 = .ret a := by
          refine (serving_eq (c := .step m r) (by nofun) s.2.2.2.2).symm ▸ ?_
          rw [b]; split
          · exact ⟨_, rfl⟩
          · exact ⟨_, w⟩
        change Prog.via _ (Prog.bind (_ <$> serving (.step m r) s.2.2.2.2) _) = Prog.via _ (Prog.bind (_ <$> serving (.step m r) s.2.2.2.2) _)
        rw [v]; rfl
    | _ => rfl
  rw [_root_.Cost.via_via, show (fun z => (Identity.fresh (runAt y s.2.2.2.2) z).via (low x)) = low' (runAt y s.2.2.2.2) from rfl, ← k]
  refine (split_host (L := Shake.Identity.forger x.C x.S use i) _ _).trans ?_
  change Prog.via _ (_ <$> Prog.via _ (_ <$> Prog.serve _ _ _)) = _ <$> Prog.via _ (Prog.serve _ (Prog.via _ _) _)
  refine (via_map _ _ _).trans ((congrArg _ ((_root_.Cost.via_via _ _ _).trans (via_map _ _ _))).trans ((map_map _ _ _).trans (congrArg _ ?_)))
  exact (Library.Programs.via_serve _ _ _ _).trans ((relay_serve (K' := fun c s => Prog.serve (fun c s => (innerMid c s).via (low' _)) _ s)
    (fun y s => (inner_eq' use _ y s).trans (Sim.bind_ret _).symm) y _ _).trans ((Library.Programs.serve_via _ _ _ _).symm.trans (Library.Programs.via_serve _ _ _ _).symm))

theorem spares' : Laws.Spares (Shake.Identity.forger x.C x.S use i) (NoMat x) where
  first := (spares x use i).first
  host
    | .inl (.inl z), s => ⟨trivial, fun _ => trivial⟩
    | .inl (.inr y), s => Laws.Within.map _ (Laws.Within.via (P := fun _ => True) (fun c _ => by
        have k (c) : Laws.Within (Laws.Side (NoMat x)) (Shake.route x.C use c) := by
          have := within_route x use (p := call c); rwa [show (call c : Prog _ _ _).via (Shake.route x.C use) = Shake.route x.C use c from Sim.bind_ret _] at this
        unfold routed; split
        exacts [Laws.Within.via (P := fun _ => True) (fun _ _ => k _) (Laws.Within.all _ fun _ => trivial), k _]) (Laws.Within.all _ fun _ => trivial))
    | .inr (j, y, rnd), s => within_ite (And.intro trivial fun _ => trivial) (within_ite trivial (Laws.Within.map _ (within_asked x _)))
  last := (spares x use i).last
def bare (x : Caps) : (z : Hash ⊕ Signed × Key) → Prog (Hash ⊕ Bytes) (Hedges x.L) (Signs x.L Bytes z)
  | .inl z => .ask (.inl z) .ret
  | .inr (y, _) => if y.1.length < 256 then .ask (.inr (format y.1 y.2)) .ret else .ret none
theorem strip_run (P : B 2592 → Prog _ (Signs x.L Bytes) (Option (Signed × Bytes))) (v : B 2592) :
    (Shake.Identity.strip x.C.L (B 2592) []).run P v = handIn <$> (P v).via (bare x) := by
  change Prod.fst <$> Prog.serve _ (Prog.bind (Prog.serve _ (P v) ()) _) _ = _
  generalize (fun _ => none : (z : _root_.Empty) → Option (Nothing z)) = T
  generalize P v = p
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    rcases z with z | ⟨y, r⟩
    · exact congrArg _ (funext ih)
    · by_cases h : y.1.length < 256
      · simp only [Prog.serve, Prog.via, Shake.Identity.strip, bare, if_pos h]; exact congrArg _ (funext ih)
      · simp only [Prog.serve, Prog.via, Shake.Identity.strip, bare, if_neg h]; exact ih _
theorem aside_shed {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog _ (Two (Signs x.L Bytes) V) α) :
    (aside ν p).via (bare x) = aside ν (p.via (shed x)) := by
  refine (via_map _ _ _).trans (congrArg _ ((Library.Programs.via_serve _ _ _ _).trans (Eq.trans (congrArg (fun K => Prog.serve K p _)
    (funext₂ fun c T => ?_)) (Library.Programs.serve_via _ _ _ _).symm)))
  rcases c with (z | ⟨y, r⟩) | z
  · rfl
  · change Prog.bind (bare x (.inr (y, r))) _ = _
    by_cases h : y.1.length < 256 <;> simp only [shed, bare, h, if_true, if_false] <;> rfl
  · simp only [keeps, shed, Prog.serve]; split <;> rfl
theorem run_dropped {I Q γ : Type} {R : Q → Type} (L : Layer I R γ (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes))) (A v) :
    (dropped x L).run A v = handIn <$> (L.run A v).via (bare x) := by
  have w : Laws.whole (dropped x L) A v = handIn <$> (Laws.whole L A v).via (shed x) := by
    refine Eq.symm ((congrArg _ (_root_.Cost.via_bind _ _ _)).trans ((bind_bind _ _ _).trans (congrArg _ (funext fun y => ?_))))
    refine (congrArg (Prog.bind · _) (_root_.Cost.via_bind _ _ _)).trans ((bind_bind _ _ _).trans ?_)
    rw [Library.Programs.via_serve]; rfl
  rw [Laws.run_eq, Laws.run_eq, aside_shed, w]
  generalize (Laws.whole L A v).via (shed x) = p
  unfold aside
  generalize (fun _ => none : (z : L.Z) → Option (L.V z)) = T
  induction p generalizing T with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    change _ <$> Prog.bind _ _ = _ <$> _ <$> Prog.bind _ _
    rw [map_map]; exact (bind_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun r => (ih r.1 r.2).trans (map_map _ _ _))) (bind_bind _ _ _).symm)
theorem same_via {p p' : Prog _ (Signs x.L Bytes) (Option (Signed × Bytes))} (e : Quantum.Same p p') :
    Quantum.Same (handIn <$> p.via (bare x)) (handIn <$> p'.via (bare x)) := fun σ H s => by
  rw [lawWith_map, lawWith_map, lawWith_via, lawWith_via, e]
theorem hedged_law (h : x.ρ ∈ Rime.rows) (D) (hD : Sends (midMark x) D (2 * x.N)) (v) : Quantum.Same
    ((Shake.Identity.strip x.C.L (B 2592) []).run ((Shake.Identity.forger x.C x.S use i).run D) v) ((hedL x use i).run D v) := fun σ H s => by
  refine Eq.trans ?_ ((limited_alike hD v).lawWith_eq H s).symm
  refine (congrArg (lawWith H · s) (strip_run _ v)).trans (Eq.trans ?_ (congrArg (lawWith H · s) (run_dropped (layer' x use i) D v)).symm)
  exact same_via (Laws.split_sameOn (spares' use i) (pieces x h) D v) σ H s
end Rime.Counted.Forgery
