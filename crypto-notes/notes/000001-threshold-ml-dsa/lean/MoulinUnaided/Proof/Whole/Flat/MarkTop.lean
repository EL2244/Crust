import MoulinUnaided.Proof.Shared.KemCarryBase
import MoulinUnaided.Proof.Shared.MarkTop
import MoulinUnaided.Proof.Whole.Committees.MarkTake
import MoulinUnaided.Proof.Whole.Committees.MarkTop
import MoulinUnaided.Whole.OwnCoins
open Common.Hop Moulin.Engine Moulin.Proof.Mark MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Piece Move World advance)
open MoulinUnaided.Whole.CrsLayer (Cell2 oracles)
open MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits)
open Moulin.Proof.Mark (Left Tw via_via via_call via_self serve_still marks_via marks_call coined_marks fresh_marks calls_coined Starts starts_drawn dithers_keyed plain enter coined outside plain_marks under_marks calls_plain calls_zero calls_under)
open MoulinUnaided.Whole.Parts.Mark (Face around around_marks calls_around inner_still)
open MoulinUnaided.Whole.Committees.Mark (members of_members starts_keyed)
open MoulinUnaided.Whole.Parts.Called.Carry (expand_marks run_marks thrice)
open _root_.Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β γ ι Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

variable (l : Places) (k : Kit G) (last : α → State G → X Bool)
theorem steps_marks {eL : (z : _ ⊕ Ora) → Left V' (Two (Cell2 (eng G)) Ora.Ans z)}
    {eK : (z : _ ⊕ Draw (Name k) Unit ⊕ Ora) → Draws.Keyed (Name k) Unit V' (Two (Cell2 (eng G)) (Two (fun _ => ℕ) Ora.Ans) z)}
    (hd : ∀ d, eK (.inr (.inl d)) = call (Sum.inl d)) (ho : ∀ z, Marks (eL (.inr z)) (eK (.inr (.inr z))))
    (hp : ∀ p, Marks (eL (.inl p)) (eK (.inl p))) (x t) :
    Tw eL eK ((steps l k last).host x t) ((overK l k last).host x t) := by
  have one (p) : Tw eL eK (call (R := Two (Cell2 (eng G)) _) (Sum.inl p)) (call (R := Two (Cell2 (eng G)) _) (Sum.inl p)) :=
    ((Moulin.Proof.Mark.via_call eL _).symm ▸ (Moulin.Proof.Mark.via_call eK _).symm ▸ hp p :)
  have read (s) (o : Option CrsLayer.Block) : Tw eL eK
      (o.elim (call (R := Two (Cell2 (eng G)) _) (Sum.inl (Sum.inr s))) pure)
      (o.elim (call (R := Two (Cell2 (eng G)) _) (Sum.inl (Sum.inr s))) pure) := by
    cases o
    exacts [one (.inr s), .ret _]
  have step (u y) (w : World (eng G) × (ProtocolLayer.bound true last).σ) : Tw eL eK ((ProtocolLayer.bound true last).beside
      ((ofCoins (Engine.Shared.answer (rules G k.nb) (fun _ => u) (Engine.Shared.real (rules G k.nb)) y w.1)).serve
        (ProtocolLayer.bound true last).around w.2)) ((move k last u y w).via fun z => call (Sum.inr z)) :=
    Tw.via (coined_marks (fun d => (Moulin.Proof.Mark.via_call ..).trans (hd d)) _ (fun z => around_marks (fun d => (Moulin.Proof.Mark.via_call ..).trans (hd d))
      (fun z => (Moulin.Proof.Mark.via_call eL _).symm ▸ (Moulin.Proof.Mark.via_call eK _).symm ▸ ho z) last _ _ z) _ _)
  refine Tw.map (Tw.serve (fun y w => ?_) _ _) _
  cases y with
  | move y => exact Tw.map (step _ y (w.1, w.2.1)) _
  | start j t s =>
    refine Tw.bind (read ..) fun c => ?_
    cases s
    exacts [Tw.map (step _ _ (w.1, w.2.1)) _, Tw.bind (read ..) fun b => Tw.map (step _ _ (w.1, w.2.1)) _]
  | ask p => exact Tw.map (one (.inl p)) _
  | fix e d g => exact .ret _
  | last => exact .ret _
  | block s => exact Tw.map (read ..) _
  | ring s => cases s <;> exact Tw.map (read ..) _
  | lead m => obtain ⟨w, j, _ | s, T⟩ := w; exacts [.ret _, by simp only [Nat.not_lt_zero, and_false, if_false]; exact .ret _]
structure Exits (eL : (z : Empty ⊕ (Lines.flat l k.nb last true).Z) → Left V' (Two Nothing (Lines.flat l k.nb last true).V z))
    (eK : (z : Empty ⊕ (belowK l k last).Z) → Draws.Keyed (Name k) Unit V' (Two Nothing (belowK l k last).V z)) : Prop where
  (d : ∀ d, eK (.inr (.inl (.inl d))) = call (Sum.inl d)) (o : ∀ z, Marks (eL (.inr (.inl z))) (eK (.inr (.inl (.inr z)))))
  (p : ∀ p, Marks (eL (.inr (.inr p))) (eK (.inr (.inr p))))
theorem below_marks {eL eK} (h : Exits (V' := V') l k last eL eK) (n x t) :
    Tw eL eK ((family l k last).Λ.host n x t) (lineK l k last n x t) := by
  refine Tw.map ?_ _
  rw [inner_still, inner_still, Moulin.Proof.Mark.serve_still, Moulin.Proof.Mark.serve_still]
  exact Tw.map (Tw.via (steps_marks l k last (fun d => (Moulin.Proof.Mark.via_call ..).trans (h.d d))
    (fun z => (Moulin.Proof.Mark.via_call eL _).symm ▸ (Moulin.Proof.Mark.via_call eK _).symm ▸ h.o z) (fun p => (Moulin.Proof.Mark.via_call eL _).symm ▸ (Moulin.Proof.Mark.via_call eK _).symm ▸ h.p p) _ _)) _

theorem digests_marks {eL eK} (h : Exits (V' := V') l k last eL eK) (x t) :
    Tw eL eK ((digests l k last).host x t) ((digestsK l k last).host x t) := by
  refine Tw.map ?_ _
  cases x with
  | pass n y off =>
    simp only [DigestLayer.Handed.host]
    split_ifs
    exacts [Tw.map (Tw.map (Tw.serve (below_marks l k last h n) _ _) _) _, .ret _]
  | book n =>
    simp only [DigestLayer.Handed.host]
    split_ifs
    exacts [.ret _, Tw.map (Tw.serve (below_marks l k last h n) _ _) _]
  | drop n => exact .ret _
  | free y => exact Tw.map (Tw.serve (below_marks l k last h 0) _ _) _
structure Gates (eL : (z : Empty ⊕ Hash ⊕ (digests l k last).Z) → Left V (Two Nothing (Two Ans (digests l k last).V) z))
    (eK : (z : Empty ⊕ Hash ⊕ (digestsK l k last).Z) →
      Draws.Keyed (Name k) Unit V (Two Nothing (Two Ans (digestsK l k last).V) z)) : Prop where
  (h : ∀ z, Marks (eL (.inr (.inl z))) (eK (.inr (.inl z)))) (d : ∀ d, eK (.inr (.inr (.inl (.inl d)))) = call (Sum.inl d))
  (o : ∀ z, Marks (eL (.inr (.inr (.inl z)))) (eK (.inr (.inr (.inl (.inr z))))))
  (p : ∀ p, Marks (eL (.inr (.inr (.inr p)))) (eK (.inr (.inr (.inr p)))))
theorem code_marks {eL eK} (h : Gates (V := V) l k last eL eK) (c t) :
    Tw eL eK ((closed (code l k last)).host c t) ((closed (codeK l k last)).host c t) := by
  by_cases p : Plain l k last c
  · refine (congrArg₂ (Tw eL eK) (congrArg lower (if_pos p)) (congrArg lower (if_pos p))).mpr
      (Tw.via (Tw.via (Tw.via (digests_marks l k last ⟨fun d => ?_, fun z => ?_, fun p => thrice (h.p p)⟩ c t))))
    · exact (Moulin.Proof.Mark.via_call ..).trans ((Moulin.Proof.Mark.via_call ..).trans ((Moulin.Proof.Mark.via_call ..).trans (h.d d)))
    · cases z with
      | h y => exact thrice (h.h (.inl y))
      | a rho =>
        refine Marks.bind (expand_marks (eL := fun y => (call (Sum.inr y)).via eL) (eK := fun y => (call (Sum.inr y)).via eK)
          (p := fun y => .ask (.inl (.inr y)) .ret) (p' := fun y => .ask (.inl (.inr y)) .ret) (fun y => ?_) rho) fun _ => .ret _
        exact ((h.h (.inr y)).bind fun _ => .ret _).bind fun _ => .ret _
      | tie => exact thrice (h.o _)
  · exact (congrArg₂ (Tw eL eK) (congrArg lower (if_neg p)) (congrArg lower (if_neg p))).mpr (.ret _)
theorem host_marks (x t) : Marks ((game l k last).host x t) (host l k last x t) := by
  let eK : (z : Empty ⊕ (gameK l k last).Z) →
      Draws.Keyed (Name k) Unit (game l k last).V (Two Nothing (gameK l k last).V z) :=
    fun z => (match z with | .inl e => e.elim | .inr z => call z : Prog _ (gameK l k last).V (Two Nothing _ z)).via (pull l k last)
  have main : Tw call eK ((game l k last).host x t) ((gameK l k last).host x t) := by
    refine Tw.map (Tw.serve (fun x t => ?_) _ _) _
    rcases x with x | e
    swap; · exact e.elim
    show Tw _ _ (right _) (right _)
    erw [right_via, right_via]
    refine Tw.via ?_
    rcases x with x | z
    swap; · rcases z with _ | _ <;> exact .ask _ fun _ => .ret _
    by_cases fits : Fits x
    swap; · exact (congrArg₂ (Tw _ _) (if_neg fits) (if_neg fits)).mpr (.ret _)
    refine (congrArg₂ (Tw _ _) (if_pos fits) (if_pos fits)).mpr (Tw.bind (run_marks (fun _ => by exact marks_call _) _) fun K => ?_)
    refine Tw.map (Tw.serve (fun y w => ?_) _ _) _
    cases y with
    | aim y => exact Tw.map (Tw.via (Tw.via (Tw.serve (code_marks l k last
        ⟨fun _ => marks_call _, fun _ => rfl, fun _ => marks_call _, fun _ => marks_call _⟩) _ _))) _
    | go y v => exact Tw.map (Tw.via (Tw.via (Tw.serve (code_marks l k last
        ⟨fun _ => marks_call _, fun _ => rfl, fun _ => marks_call _, fun _ => marks_call _⟩) _ _))) _
    | ora y => exact Tw.map (Tw.via (Tw.via (code_marks l k last
        ⟨fun _ => marks_call _, fun _ => rfl, fun _ => marks_call _, fun _ => marks_call _⟩ _ _))) _
    | svc y => exact Tw.map (Tw.via (marks_via (fun z => by
        cases z
        exacts [run_marks (fun _ => by exact marks_call _) _, .ret _, .ret _]) _)) _
    | _ => exact .ret _
  have e : host l k last x t = ((gameK l k last).host x t).via eK :=
    (Moulin.Proof.Mark.via_via ..).trans (congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl))
  rw [e]
  exact Moulin.Proof.Mark.via_self ((game l k last).host x t) ▸ main
theorem marked : Marked := fun _ _ l k last =>
  ⟨⟨_, host l k last, _, fresh_marks _, host_marks l k last, fun _ _ => fresh_marks _⟩, rfl, rfl, rfl⟩

omit l k last in
theorem keys : Keys := fun G α k last u y w => by
  refine ⟨calls_coined (fun _ h => by exact .inl h) (fun z => calls_around last (fun _ h => by exact .inl h)
    (fun j _ h => by exact .inr ⟨j, of_members h⟩) z) _ _, ?_, ?_⟩
  swap
  · rintro c v rfl le a ha j b hb
    obtain ⟨i, lt, e, before⟩ := List.find?_eq_some_iff_getElem.1 hb |>.2
    have f : (w.1.runs.findIdx? fun b => b.party = j ∧ b.dg = a.dg) = some i := by
      rw [List.findIdx?_eq_some_iff_getElem]
      exact ⟨lt, e ▸ (List.find?_eq_some_iff_getElem.1 hb).1, fun j' h => by simpa [imp_iff_not_or] using before j' h⟩
    exact ⟨⟨i, lt.trans_le le⟩, by rw [second, ha, Option.bind_some, f]; exact dif_pos _, e ▸ List.getElem?_eq_getElem lt⟩
  rintro j t rfl ok hj lt no
  rw [move, show Engine.Shared.answer (F := Mark.Face G) (rules G k.nb) (fun _ => u) _ (.start j t) w.1 =
      Moulin.Engine.answer (rules G k.nb) u _ (.start j t) w.1 from rfl,
    Moulin.Engine.answer, if_pos ⟨ok, hj, lt, fun h => no h.2⟩,
    show own k (.start j t) w.1 = some (⟨_, lt⟩, false) from dif_pos lt]
  exact starts_keyed last _ _ _ (starts_drawn j) _ _
end MoulinUnaided.Whole.Real.Mark
