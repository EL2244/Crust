import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeInv
import Refine.GyreHelpedBatch.Proof.Play.DigestsWalk
/-! # What stands before a coin -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
section Shape
variable {κ : ℕ} {S α : Type}
/-- A coin of the check follows its list and bears its number, and the degree test's follows such a coin and an echo. -/
def QFits (V : List (Input κ)) : Plan κ S α → Prop
  | .coin (.coin i) _ => i + 1 = listsIn V ∧ ∃ U ps, V = U ++ [.listed ps]
  | .coin .degree _ => ∃ U ps r, V = U ++ [.listed ps, .coin r, .echoed]
  | .coin .form _ => False
  | _ => True
inductive QOnto : List (Input κ) → Plan κ S α → Prop
  | stop {V} : QOnto V .stop
  | step {V} {c : Plan κ S α} : QFits V c → (∀ e, QOnto (V ++ [e]) (c.after e)) → QOnto V c
theorem QOnto.run {V} {c : Plan κ S α} (h : QOnto V c) (W : List (Input κ)) : QFits (V ++ W) (c.run W) := by
  induction h generalizing W with
  | stop => rw [Shape.run_stop]; trivial
  | step hc _ ih => cases W with
    | nil => rw [List.append_nil]; exact hc
    | cons e W => have := ih e W; rwa [List.append_assoc] at this
variable {V : List (Input κ)}
theorem QOnto.pass (a : α) : QOnto V (.pass a : Plan κ S α) := .step trivial fun _ => .stop
theorem QOnto.deal {r n : ℕ} {k : Plan κ S α} (h : QOnto (V ++ [.dealt]) k) : QOnto V (.deal r n k) :=
  .step trivial fun e => by cases e <;> first | exact .stop | exact h
theorem QOnto.echo {k : Plan κ S α} (h : QOnto (V ++ [.echoed]) k) : QOnto V (.echo k) :=
  .step trivial fun e => by cases e <;> first | exact .stop | exact h
theorem QOnto.take {k : Plan κ S α} (h : QOnto (V ++ [.taken]) k) : QOnto V (.take k) :=
  .step trivial fun e => by cases e <;> first | exact .stop | exact h
theorem QOnto.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h0 : QFits V (.coin t k)) (h : ∀ r, QOnto (V ++ [.coin r]) (k r)) :
    QOnto V (.coin t k) := .step h0 fun e => by cases e <;> first | exact .stop | exact h _
theorem QOnto.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, QOnto (V ++ [.shown o]) (k o)) : QOnto V (.show v k) :=
  .step trivial fun e => by cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem QOnto.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, QOnto (V ++ [.listed ps]) (k ps)) : QOnto V (.list v k) :=
  .step trivial fun e => by cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem listsIn_append (U W : List (Input κ)) : listsIn (U ++ W) = listsIn U + listsIn W := List.countP_append
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- The view ends in a list and its coin. -/
def QTossed (V : List (Input κ)) : Prop := ∃ U ps r, V = U ++ [.listed ps, .coin r]
theorem query_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) (hl : ∀ V i F G H, QTossed V → QOnto V (last i F G H))
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) (V : List (Input g.κ)) (hV : listsIn V = f + 1) :
    QOnto V (GyreHelped.Engine.foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z V with
  | zero => exact .stop
  | succ fuel ih =>
    have one (o ps) : listsIn (V ++ [.shown o] ++ [.echoed] ++ [.listed ps]) = f + 1 + 1 := by simp only [listsIn_append, hV]; rfl
    unfold GyreHelped.Engine.foldsTo
    split_ifs <;> unfold GyreHelped.Engine.fold coinPlan <;>
      refine .shows fun o => .echo <| .list fun ps => .coin ⟨(one o ps).symm, _, _, rfl⟩ fun r => ?_ <;> dsimp only <;> split_ifs
    · exact .stop
    · exact ih _ _ _ _ _ _ _ (by rw [listsIn_append, one]; rfl)
    · exact .stop
    · exact hl _ _ _ _ _ ⟨V ++ [.shown o] ++ [.echoed], ps, r, by simp⟩
theorem query_batch (n nC : ℕ) (τ τ' : ℕ → S) (x : Circ g.κ S α) : QOnto [] (batch g pub n nC τ τ' x) := by
  have plan (x : Circ g.κ S α) (log V) (hV : listsIn V = 0) : QOnto V (x.plan (fun a log => check g pub n τ τ' log (.pass a)) log) := by
    induction x generalizing log V with
    | ask v x ih => exact .shows fun o => ih o _ _ (by rw [listsIn_append, hV]; rfl)
    | ret a =>
      show QOnto V (check g pub n τ τ' log (.pass a))
      simp only [check_to]
      unfold checkTo coinPlan
      dsimp only
      split_ifs
      · exact .stop
      have one (ps) : listsIn (V ++ [.dealt] ++ [.echoed] ++ [.taken] ++ [.echoed] ++ [.listed ps]) = 0 + 1 := by
        simp only [listsIn_append, hV]; rfl
      refine .deal <| .echo <| .take <| .echo <| .list fun ps => .coin ⟨(one ps).symm, _, _, rfl⟩ fun r =>
        query_folds g pub _ _ (fun W _ _ _ _ ⟨U, ps', r', e⟩ => ?_) _ _ _ _ _ _ _ _ (by rw [listsIn_append, one]; rfl)
      refine .echo <| .coin ⟨U, ps', r', by simp [e]⟩ fun δ => .list fun ps => ?_
      split_ifs
      exacts [.echo (.pass a), .stop]
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal <| .take <| plan x [] _ rfl
omit [AddCommGroup S] [Module Fq S] in
/-- **Before a coin.** -/
theorem query_shape {K : Plan κ S α} (h : QOnto [] K) {W tag f} (e : K.run W = .coin tag f) :
    (tag = .coin (listsIn W - 1) ∧ ∃ U ps, W = U ++ [.listed ps]) ∨ (tag = .degree ∧ ∃ U ps r f', W = U ++ [.listed ps, .coin r, .echoed] ∧
      K.run (U ++ [.listed ps]) = .coin (.coin (listsIn W - 1)) f') := by
  have fit := h.run W
  rw [e, List.nil_append] at fit
  cases tag with
  | coin i => exact .inl ⟨by rw [← fit.1]; rfl, fit.2⟩
  | form => exact fit.elim
  | degree =>
    obtain ⟨U, ps, r, rfl⟩ := fit
    have e2 : ((K.run (U ++ [.listed ps])).after (.coin r)).after .echoed = .coin .degree f := by
      rw [← e]; simp [Plan.run, List.foldl_append]
    have fit := h.run (U ++ [.listed ps])
    rw [List.nil_append] at fit
    generalize hk : K.run (U ++ [.listed ps]) = N at e2 fit
    cases N with
    | coin t f' =>
      cases t with
      | coin i =>
        have l : listsIn (U ++ [.listed ps, .coin r, .echoed]) = listsIn (U ++ [.listed ps]) := by simp only [listsIn_append]; rfl
        exact .inr ⟨rfl, U, ps, r, f', rfl, by rw [l, ← fit.1]; exact hk⟩
      | form => exact fit.elim
      | degree => obtain ⟨U', _, _, e'⟩ := fit; have := congrArg List.getLast? e'; simp at this
    | _ => simp [Plan.after] at e2
end Shape

variable {c : Scene} {D : Lot c} {T : Tab c}
attribute [local irreducible] batch in
theorem query_skel (c : Scene) (t : ℕ) : QOnto [] (skel c t) := by unfold skel; exact query_batch c.g _ _ _ _ _ _
theorem hashed_append {κ : ℕ} (U W : List (Input κ)) : Input.hashed (U ++ W) = Input.hashed U ++ Input.hashed W := List.filter_append ..
theorem dgOf_hashed (rid : Bytes) (W : List (Input c.k)) : dgOf D rid (Input.hashed W) = dgOf D rid W := by
  unfold dgOf Input.hashed
  rw [List.filterMap_filter]
  congr 1
  exact List.filterMap_congr fun i _ => by cases i <;> simp [broadcast]
theorem listsIn_hashed {κ : ℕ} (W : List (Input κ)) : listsIn (Input.hashed W) = listsIn W := by
  unfold listsIn Input.hashed
  rw [List.countP_filter]
  exact List.countP_congr fun i _ => by cases i <;> simp
/-- **The input that a helper hashes at a coin** is the point of the coin's name, if the coin before it is the table's. -/
theorem query_point {S α : Type} {K : Plan c.k S α} (h : QOnto [] K) {y : Helper c.g} {tag f ρ rid} (e : K.run y.view = .coin tag f)
    (dg : y.dg = dgOf D rid y.view) (coins : ∀ U r t f', U ++ [.coin r, .echoed] = y.view → K.run U = .coin t f' →
      T (.coin (.inl (ρ, Input.hashed U), t)) = some r) :
    coinInput y tag = coinPoint D T ρ rid (Input.hashed y.view) tag ∧ ((∀ i, tag ≠ .coin i) → (priorCoin T ρ (Input.hashed y.view)).isSome) := by
  rcases query_shape h e with ⟨rfl, U, ps, v⟩ | ⟨rfl, U, ps, r, f', v, e'⟩
  · refine ⟨?_, fun n => absurd rfl (n _)⟩
    simp only [coinPoint, coinInput, dgOf_hashed, dg]
    rw [v, hashed_append]
    simp [Input.hashed]
  · have p : priorCoin T ρ (Input.hashed y.view) = some r := by
      rw [← coins _ r _ _ (by rw [v]; simp) e', priorCoin, listsIn_hashed]
      have : (Input.hashed y.view).dropLast = Input.hashed (U ++ [.listed ps]) := by
        rw [v, hashed_append, hashed_append, show Input.hashed [Input.listed ps, .coin r, .echoed] = Input.hashed [.listed ps] ++ [.echoed] from rfl,
          ← List.append_assoc, List.dropLast_concat]
      rw [this]
    refine ⟨?_, fun _ => by rw [p]; rfl⟩
    simp only [coinPoint, coinInput, dgOf_hashed, dg, p]
    rw [v]; simp [List.filterMap_append]
end Refine.GyreHelpedBatch.Play.Hashed
