import RangeKeys.Proof.Cells
import RangeKeys.Proof.Through
import Common.Hops.Proof.Eval
import Common.Tools.Mean
/-! # Shares from uniform points, and openings as hidden names -/
noncomputable section
namespace RangeKeys.Reshare
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ} {α : Type}

/-! ## Only the corrupt parties' points leave -/
def mask : (y : Need G) → Step G y.Ans
  | .points e => (fun (u : Party G → Dealt) j => if j ∈ G.C then u j else 0) <$> call (Need.points e)
  | y => call y
theorem mask_hash : (fun x => (needHash x : Step G Out).via mask) = needHash := funext fun _ => via_call ..
theorem pads_mask (κ π v ops) : (pads (G := G) κ π v ops).via mask = pads κ π v ops := by
  simp only [pads, Hop.via_bind, via_each, via_call, Hop.via_pure, mask]
theorem respond_mask (s : State G) (κ l π v c) : (respond s κ l π v c).via mask = respond s κ l π v c := by
  unfold respond; split
  · simp only [Hop.via_map, via_call, mask]
  · rfl
theorem act_mask (a : Rho × Mat) (s : State G) (κ l) (x : Ask G) : (act s κ l a x).via mask = act s κ l a x := by
  cases x with
  | deal =>
    simp only [act]; split
    · rfl
    · simp only [Hop.via_bind, via_each, via_call, Hop.via_pure, mask]
      refine congrArg _ (funext fun o => ?_)
      rw [each_map (fun b => (call (Need.points (κ, l, b)) : Step G _))
        fun _ (u : Party G → Dealt) j => if j ∈ G.C then u j else 0, bind_map_left]
      refine congrArg _ (funext fun u => ?_)
      congr 4; funext b j; dsimp only; split <;> rfl
  | take i =>
    simp only [act]; split
    · simp only [Hop.via_bind, via_each, via_call, Hop.via_pure, mask]
    · rfl
  | give i cm => rfl
  | echoDeal d => rfl
  | spares =>
    simp only [act]; split
    · split
      · simp only [Hop.via_bind, via_each, via_ite, via_call, Hop.via_pure, mask]
      · rfl
    · rfl
  | echoPlan π => rfl
  | openKey =>
    simp only [act]; split
    · split
      · simp only [Hop.via_map, via_call, mask]
      · rfl
    · rfl
  | vouch ops terms =>
    simp only [act]; split
    · split
      · simp only [Hop.via_bind, pads_mask, Hop.via_pure]
      · rfl
    · rfl
  | request v msg sum =>
    simp only [act]; split
    · split
      · simp only [Hop.via_bind, via_digest', mask_hash, Hop.via_pure]
      · rfl
    · rfl
  | «open» v =>
    simp only [act]; split
    · split
      · simp only [Hop.via_map, via_call, mask]
      · rfl
    · rfl
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact respond_mask ..
        | none =>
          simp only [Option.elim_none, Hop.via_bind, pads_mask]
          refine congrArg _ (funext fun o => ?_)
          cases o with
          | none => rfl
          | some pad => simp only [Option.elim_some, Hop.via_bind, via_challengeOf', mask_hash, via_ite, respond_mask, Hop.via_pure]
      · rfl
    · rfl
theorem onNeeds_mask (b : Bool) (𝒜 : Adversary G) (a : Rho × Mat) : (onNeeds b 𝒜 a).via mask = onNeeds b 𝒜 a := by
  simp only [onNeeds, Hop.via_bind, Hop.via_map, via_each, via_via, mask_hash, Hop.via_serve]
  refine congrArg _ (funext fun k => congrArg (· >>= _) (congrArg (Prog.serve · _ _) ?_))
  funext x s
  cases x with
  | hash x => simp only [host, Hop.via_map, via_call, mask]
  | commit e op => simp only [host, Hop.via_map, via_call, mask]
  | ask κ l x =>
    simp only [host, via_ite, Hop.via_pure, via_via, via_call]
    split
    · rfl
    · rw [act_mask, via_self]
  | sign i m => simp only [host, via_ite, Hop.via_pure, Hop.via_map, via_call, via_via, mask_hash]

/-! ## The coins of a lot are three cells -/
/-- The cells of the box of names, with those of the layer. -/
abbrev Both (G : Setting) := Keyed.Cell Op (Label G) (Label G) ⊕ Cell G
abbrev Both.Ans (G : Setting) : Both G → Type := Two (Keyed.Cell.Ans fun _ => Dig × Cover G) (Cell.Ans G)
abbrev Both.law (G : Setting) : (z : Both G) → PMF (Both.Ans G z) := laws (Keyed.Cell.law (sealLaw G)) (Cell.law G)
variable (E) in
def spread : (z : Point G) → Prog (Both G) (Both.Ans G) z.Ans
  | .h x => call (Sum.inr (Sum.inl x))
  | .g e op => call (Sum.inl (Keyed.Cell.base op e))
  | .coins e => .ask (.inr (.inr (.vec e))) fun x : Pair => .ask (.inl (.name e)) fun op : Op =>
      .ask (.inr (.inr (.points e))) fun u : Fin G.f → Dealt => .ret ⟨x, op, coefOf E (op, modq x.1) u⟩
def owns : Both G → Point G → Prop
  | .inr (.inl x), z => z = .h x
  | .inl (.base op e), z => z = .g e op
  | .inl (.name e), z | .inr (.inr (.vec e)), z | .inr (.inr (.points e)), z => z = .coins e
  | _, _ => False
theorem lazy_spread (hN : G.N ≤ 128) (p : Prog (Point G) Point.Ans α) :
    lazy (Both.law G) (p.via (spread E)) (fun _ => none) = lazy Point.law p fun _ => none := by
  refine lazy_via_cells (spread E) owns ?_ ?_ (fun z => lazyT_inside ?_) ?_ p
  · rintro (⟨_ | _ | _⟩ | _ | ⟨_ | _ | _ | _ | _⟩) z z' h h' <;> first | exact h.trans h'.symm | exact h.elim
  · rintro (_ | _ | _)
    exacts [fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial]
  · rcases z with _ | _ | _ <;> simp [spread, call, Prog.Calls, owns]
  · rintro (x | ⟨e, op⟩ | e) T h
    · exact (lazy_ask_none _ (h (.inr (.inl x)) rfl)).trans (PMF.bind_pure _)
    · exact (lazy_ask_none _ (h (.inl (.base op e)) rfl)).trans (PMF.bind_pure _)
    · refine (lazy_ask_none _ (h (.inr (.inr (.vec e))) rfl)).trans (congrArg (lotLaw e.2.2).bind (funext fun x => ?_))
      refine (lazy_ask_none _ ((@update_of_ne _ _ (_) _ _ (by simp) _ _).trans (h (.inl (.name e)) rfl))).trans
        (congrArg (unif Op).bind (funext fun op => ?_))
      refine (lazy_ask_none _ ((@update_of_ne _ _ (_) _ _ (by simp) _ _).trans ((@update_of_ne _ _ (_) _ _ (by simp) _ _).trans
        (h (.inr (.inr (.points e))) rfl)))).trans ?_
      have := unif_map_equiv (Equiv.ofBijective _ (coefOf_bijective (E := E) hN (op, modq x.1)))
      refine Eq.trans ?_ (congrArg (PMF.bind · fun c => PMF.pure (⟨x, op, c⟩ : Coins G)) this)
      rw [PMF.bind_map]; rfl

/-! ## The two ways to meet needs agree at each table -/
/-- The answers of the box when names are drawn early. -/
def earlyAns : (x : Names G) → Prog (Keyed.Cell Op (Label G) (Label G)) (Keyed.Cell.Ans fun _ => Dig × Cover G) (Names.Reply G x)
  | .ask n x => call (Keyed.Cell.base n x)
  | .eval h x _ => .ask (.name h) fun n => call (Keyed.Cell.base n x)
  | .show h => call (Keyed.Cell.name h)
theorem early_chance (B : Caller (Names.Reply G)) : (Keyed.early Eq (sealLaw G)).chance B =
    (lazy (Keyed.Cell.law (sealLaw G)) ((B ()).via earlyAns) (fun _ => none) true).toReal := by
  rw [Keyed.early, Hop.box, chance_on, Hop.play]
  congr 3
  refine (congrArg (fun h => Prog.serve h (B ()) () >>= _) (?_ : _ = fun x s => (·, s) <$> earlyAns x)).trans ?_
  · funext x s; cases x <;> rfl
  · rw [serve_still, bind_map_left]; simp
theorem noDraw_ite {Z : Type} {V : Z → Type} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split <;> assumption
theorem noDraw_real (A : Mat) (y : Need G) : NoDraw (real A y) := by
  have sh (κ l π v) : NoDraw (shares (G := G) κ l π v) :=
    noDraw_each fun _ => noDraw_ite trivial (noDraw_map _ (noDraw_call _))
  cases y with
  | hash x => exact noDraw_call _
  | commit e op => exact noDraw_call _
  | test e op => exact noDraw_map _ (noDraw_call _)
  | sealed e => exact fun _ _ => trivial
  | points e => exact noDraw_map _ (noDraw_call _)
  | spare e l => exact noDraw_map _ (noDraw_call _)
  | openings κ π w l => exact noDraw_map _ (sh ..)
  | response κ π v l c => exact noDraw_bind (sh ..) fun _ => noDraw_bind (sh ..) fun _ => trivial
theorem noDraw_named (A : Mat) (y : Need G) : NoDraw (named E A y) := by
  have sh (κ π v l) : NoDraw (vecsAt E κ π v l) :=
    noDraw_bind (noDraw_each fun _ => noDraw_ite trivial fun _ _ => trivial) fun _ => trivial
  cases y with
  | hash x => exact noDraw_call _
  | commit e op => exact noDraw_call _
  | test e op => exact noDraw_map _ (noDraw_call _)
  | sealed e => exact fun _ _ => trivial
  | points e => exact noDraw_map _ (noDraw_call _)
  | spare e l => exact fun _ _ _ _ _ => trivial
  | openings κ π w l => exact noDraw_each fun _ => noDraw_ite trivial fun _ _ => trivial
  | response κ π v l c => exact noDraw_bind (sh ..) fun _ => noDraw_bind (sh ..) fun _ => trivial
theorem noDraw_mask (y : Need G) : NoDraw (mask y) := by cases y <;> exact fun _ => trivial
theorem noDraw_spread (z : Point G) : NoDraw (spread E z) := by
  rcases z with _ | _ | _
  exacts [fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial]
theorem noDraw_early (y : Names G ⊕ Cell G) : NoDraw (beside (V' := Cell.Ans G) earlyAns y) := by
  rcases y with (_ | _ | _) | _
  exacts [fun _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial]
theorem eval_ite {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prop) [Decidable c] (p p' : Prog Z V α) :
    eval g (if c then p else p') = if c then eval g p else eval g p' := by split <;> rfl
section Agree
variable (g : (z : Both G) → Both.Ans G z)
/-- The name, the short vector and the points of a lot in the table. -/
def nameIn (e : Label G) : Op := g (.inl (.name e))
def vecIn (e : Label G) : Pair := g (.inr (.inr (.vec e)))
def pointsIn (e : Label G) : Fin G.f → Dealt := g (.inr (.inr (.points e)))
theorem share_in (hN : G.N ≤ 128) (e : Label G) (l : Party G) :
    (eval (fun z => eval g (spread E z)) (coins e)).share l =
      (through E (nameIn g e) (fun n => (pointsIn g e n).1) l, through E (modq (vecIn g e).1) (fun n => (pointsIn g e n).2) l) :=
  (share_coefOf hN (vecIn g e) (nameIn g e) (pointsIn g e) l).trans (through_pair ..)
theorem shares_in (hN : G.N ≤ 128) (κ l π v) (i : Fin G.D) :
    eval (fun z => eval g (spread E z)) (shares κ l π v) i = if (π.place v i).1 ∈ G.C then 0 else
      (through E (nameIn g (κ, π.place v i)) (fun n => (pointsIn g (κ, π.place v i) n).1) l,
        through E (modq (vecIn g (κ, π.place v i)).1) (fun n => (pointsIn g (κ, π.place v i) n).2) l) := by
  simp only [shares, eval_each, eval_ite, eval_map, eval_pure, share_in g hN]
theorem vecs_in (hN : G.N ≤ 128) (κ l π v) :
    eval (fun z => eval g (beside (V' := Cell.Ans G) earlyAns z)) (vecsAt E κ π v l) =
      ∑ i, (eval (fun z => eval g (spread E z)) (shares κ l π v) i).2 := by
  simp only [vecsAt, eval_bind, eval_each, eval_ite, eval_pure, shares_in g hN]
  refine sum_congr rfl fun i _ => ?_
  split <;> rfl
theorem agree_in (hG : G.Fit E w) (A : Mat) (y : Need G) :
    eval (fun y => eval (fun z => eval g (spread E z)) (real A y)) (mask y) =
      eval (fun y => eval (fun z => eval g (beside (V' := Cell.Ans G) earlyAns z)) (named E A y)) (mask y) := by
  have hN := hG.size.2
  cases y with
  | hash x => rfl
  | commit e op => rfl
  | test e op => rfl
  | sealed e => rfl
  | points e =>
    funext j
    show (if j ∈ G.C then (eval (fun z => eval g (spread E z)) (coins e)).share j else 0) =
      if j ∈ G.C then through E 0 (pointsIn g e) j else 0
    split
    · rename_i h
      exact (share_coefOf hN (vecIn g e) (nameIn g e) (pointsIn g e) j).trans (hG.through_corrupt _ _ _ h)
    · rfl
  | spare e l => exact Prod.ext (share_in g hN e l) rfl
  | openings κ π w l =>
    funext i
    simp only [mask, eval_call, real, named, eval_map, eval_each, eval_ite, eval_pure, shares_in g hN]
    split <;> rfl
  | response κ π v l c => simp only [mask, eval_call, real, named, eval_bind, eval_pure, vecs_in g hN]
end Agree
instance (z : Both G) : Countable (Both.Ans G z) := by
  rcases z with (_ | _ | _) | _ | (_ | _ | _ | _ | _) <;> dsimp only [Both.Ans, Two, Keyed.Cell.Ans, Cell.Ans, Own.Ans] <;>
    infer_instance

theorem lazy_le_fixed {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using Hop.lazy_le ν p p' (pure false) 1 0 fun g => by
    rw [one_mul]; exact (h g).trans (le_self_add.trans le_self_add)
theorem _root_.RangeKeys.reshares : Reshares := by
  intro G E w hG 𝒜
  have left : (realGame G).chance 𝒜 = (lazy (Both.law G) (sample (unif (Rho × Mat)) >>= fun a =>
      (onNeeds false 𝒜 a).via fun y => (real a.2 y).via (spread E)) (fun _ => none) true).toReal := by
    rw [Game.chance, odds, realGame, judged_still _ (fun x => lower (hash x)) (fun A x => lower (real A x)) (fun _ _ => rfl), fixed_aside,
      ← lazy_spread (E := E) hG.size.2]
    simp only [raise, Hop.via_bind, via_via]
    congr 4
    funext a
    congr 1
    funext y
    rw [← via_via]
    exact congrArg (Prog.via _) (raise_lower _)
  have right : (Keyed.early Eq (sealLaw G)).chance ((naming E).run 𝒜) = (lazy (Both.law G)
      (sample (unif (Rho × Mat)) >>= fun a => (onNeeds false 𝒜 a).via fun y => (named E a.2 y).via (beside earlyAns))
      (fun _ => none) true).toReal := by
    rw [early_chance, naming, judged_still _ cellH (named E) (fun _ _ => rfl), via_aside, lazy_aside]
    simp only [Hop.via_bind, via_via]
    rfl
  rw [left, right]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_le_fixed _ _ _ fun g => le_of_eq ?_
  rw [fixed_bind, fixed_bind]
  refine congrArg (fun f => PMF.bind _ f true) (funext fun a => ?_)
  rw [← onNeeds_mask, via_via, via_via]
  refine fixed_via_congr g (fun y => ?_) _
  rw [fixed_eval g (noDraw_via (noDraw_mask y) fun y => noDraw_via (noDraw_real _ y) noDraw_spread),
    fixed_eval g (noDraw_via (noDraw_mask y) fun y => noDraw_via (noDraw_named _ y) noDraw_early)]
  simp only [eval_via]
  exact congrArg _ (agree_in g hG a.2 y)
end RangeKeys.Reshare
