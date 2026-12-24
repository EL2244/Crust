import Graupel.Adaptive.Keygen.Witness.SmallSame
import Graupel.Keygen.Whole.Witness.RelayRound
import Graupel.Keygen.Whole.Witness.RelayShares
/-! # Key generation under adaptive corruption: falls are served up to the limit, and what they show -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Small
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Made Draw View Reply Stream Message honest lead handed follows through)
open Graupel.Keygen.Whole.Relay (sure_pos sure_neg mem_honest)
open Graupel.Control (Sure sure_bind sure_map sure_pure sure_skip sure_all sure_serve_bind chance_one chance_zero)
open Graupel.Release (Entry)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {α β : Type} {c : Count} {g : (z : Ask) → z.Ans}
  {tests : Tests} {d : Keygen.Whole.Drawn} {u : Party → Held}

/-! ## The fallen parties along any run -/
theorem mem_fallen' {w : Config (scheme F T N)} {i} : i ∈ fallen T N F w ↔ w.log.Corrupt i := by simp [fallen]
theorem sure_query {p : Prog Query Query.Ans α} {P} (h : Sure (fun z => g (.inl z)) p P) : Sure g (onQuery p) P := h.via fun _ => rfl
theorem fallen_add {w : Config (scheme F T N)} {i} : fallen T N F { w with log := w.log.add (.corrupt i) } = insert i (fallen T N F w) := by
  ext j; simp [mem_fallen', Adaptive.Control.corrupt_fall]
/-- The state b comes after a, and fewer than T parties have fallen. -/
def After' (a b : Bool × Stand T N D F) : Prop :=
  fallen T N F a.2.2.2.1 ⊆ fallen T N F b.2.2.2.1 ∧ #(fallen T N F b.2.2.2.1) < T
theorem After'.trans {a b e : Bool × Stand T N D F} (h : After' a b) (h' : After' b e) : After' a e := ⟨h.1.trans h'.1, h'.2⟩
theorem sure_fall_one (i : Party) (s : Bool × Stand T N D F) (few : #(fallen T N F s.2.2.2.1) < T) :
    Sure g (answers T N D F tests (model F T N) d u (.inl (.fall i)) s) fun r =>
      After' s r.2 ∧ (r.1.isSome → i ∈ fallen T N F r.2.2.2.2.1) := by
  obtain ⟨b, ω, s, w, l⟩ := s
  refine sure_map.2 ?_
  by_cases n : N ≤ i.val
  · exact sure_pos n ⟨⟨Subset.rfl, few⟩, nofun⟩
  refine sure_neg n (sure_map.2 (sure_query (sure_pure.2 ?_)))
  split_ifs with k
  · refine ⟨⟨fallen_add ▸ subset_insert .., fallen_add ▸ (card_insert_le ..).trans_lt k.1⟩, fun _ => fallen_add ▸ mem_insert_self ..⟩
  · exact ⟨⟨Subset.rfl, few⟩, nofun⟩
theorem sure_answer (x) (s : Bool × Stand T N D F) (few : #(fallen T N F s.2.2.2.1) < T) :
    Sure g (answers T N D F tests (model F T N) d u x s) fun r => After' s r.2 := by
  rcases x with (x | z | ⟨i, r, O, a⟩ | i) | σ
  case inl.fall => exact (sure_fall_one i s few).mono fun _ h => h.1
  all_goals obtain ⟨b, ω, s, w, l⟩ := s
  · refine sure_map.2 ?_
    by_cases o : Open T N F s x
    swap; · exact sure_neg o ⟨Subset.rfl, few⟩
    refine sure_pos o (sure_map.2 (sure_map.2 (sure_query ?_)))
    cases x with
    | oracle z => exact ⟨Subset.rfl, few⟩
    | corrupt i => exact o.elim
    | ideal _ x => exact x.elim
    | step i run x =>
      rw [Model.answer]
      split_ifs
      · refine sure_skip fun _ => sure_skip fun y => ?_
        have e : fallen T N F ⟨w.log.add (.step i run x y.1.1.1 y.1.1.2), update w.state i y.1.2, y.2⟩ = fallen T N F w := by
          ext j; simp [mem_fallen', Log.Corrupt, Log.add]
        exact ⟨e.ge, e ▸ few⟩
      · exact ⟨Subset.rfl, few⟩
  · exact ⟨Subset.rfl, few⟩
  · refine sure_map.2 ?_
    by_cases o : i ∉ honest N (fallen T N F w)
    · exact sure_pos o ⟨Subset.rfl, few⟩
    refine sure_neg o (sure_map.2 (sure_all _ ?_))
    rintro ⟨_ | _ | _, _⟩ <;> exact ⟨Subset.rfl, few⟩
  · exact ⟨Subset.rfl, few⟩
theorem sure_any (p : Player T N D F α) (s : Bool × Stand T N D F) (few : #(fallen T N F s.2.2.2.1) < T) :
    Sure g (p.serve (answers T N D F tests (model F T N) d u) s) fun r => After' s r.2 := by
  induction p generalizing s with
  | ret a => exact ⟨Subset.rfl, few⟩
  | draw q k ih => exact fun b _ => ih b s few
  | ask x k ih => exact sure_bind.2 ((sure_answer x s few).mono fun r h => (ih r.1 r.2 h.2).mono fun _ => h.trans)
variable (T N D F) in
def opening (ω : Party → D.Ω) (x : Party → Party → Keygen.Whole.Point) (K : Party × Party → Key) : Bool × Stand T N D F :=
  (false, ω, .start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])
theorem none_fallen {ω x K} : fallen T N F (opening T N D F ω x K).2.2.2.1 = ∅ :=
  eq_empty_of_forall_notMem fun _ m => List.not_mem_nil (mem_fallen'.1 m)
theorem sure_trial {M} {p : Player T N D F α} {test : Made → α → Stand T N D F → Code Prop} {P}
    (h : ∀ d u ω x K, Sure g (p.serve (answers T N D F tests M d u) (opening T N D F ω x K)) fun r => Sure g (test d.made r.1 r.2.2) P) :
    Sure g (do
      let d ← sample Keygen.Whole.Drawn.law; let u ← sample (unif _); let y ← (host T N (fun _ => True) D F .opened).init
      let r ← p.serve (answers T N D F tests M d u) (false, y.2)
      test d.made r.1 r.2.2 : Code Prop) P :=
  fun d _ u _ ω _ x _ K _ => (sure_bind (p := p.serve (answers T N D F tests M d u) (opening T N D F ω x K))).2 (h d u ω x K)
theorem trial_one {M} {p : Player T N D F α} {test : Made → α → Stand T N D F → Code Prop} (h : ∀ g d u ω x K,
    Sure g (p.serve (answers T N D F tests M d u) (opening T N D F ω x K)) fun r => Sure g (test d.made r.1 r.2.2) id) :
    trial T N D F tests M p test = 1 := chance_one _ fun g => sure_trial (h g)
theorem trial_zero {M} {p : Player T N D F α} {test : Made → α → Stand T N D F → Code Prop} (h : ∀ g d u ω x K,
    Sure g (p.serve (answers T N D F tests M d u) (opening T N D F ω x K)) fun r => Sure g (test d.made r.1 r.2.2) Not) :
    trial T N D F tests M p test = 0 := chance_zero _ fun g => sure_trial (h g)
theorem _root_.Graupel.Adaptive.Keygen.Control.refused : Refused := fun _ _ _ _ _ _ one _ _ _ p => trial_one fun _ _ _ _ _ _ =>
  (sure_any p _ (none_fallen ▸ one)).mono fun _ h => h.2

/-! ## The board shows fallen parties alone -/
/-- Each party on the board has fallen, and fewer than T have. -/
def Backed (b : Board D E) (s : Bool × Stand T N D F) : Prop :=
  #(fallen T N F s.2.2.2.1) < T ∧ ∀ j, (b.seen j).isSome → j ∈ fallen T N F s.2.2.2.1
theorem Backed.later {b : Board D E} {s s' : Bool × Stand T N D F} (h : Backed b s) (l : After' s s') : Backed b s' :=
  ⟨l.2, fun j m => l.1 (h.2 j m)⟩
variable {when : Party → ℕ} {b : Board D E} {s : Bool × Stand T N D F}
theorem backed_fall (ι) (h : Backed b s) :
    Sure g ((fall T N D F when ι b).serve (answers T N D F tests (model F T N) d u) s) fun r => Backed r.1 r.2 := by
  refine sure_serve_bind.2 ((Keygen.Whole.Relay.sure_each (I := fun _ => Backed b)
    (P := fun j a s => a.isSome → j ∈ fallen T N F s.2.2.2.1) (fun i s hs => ?_) h).mono fun r v => ⟨v.1.1, fun j m => ?_⟩)
  · split_ifs
    · refine sure_bind.2 ((sure_fall_one i s hs.1).mono fun r v => ?_)
      exact ⟨hs.later v.1, v.2, fun j a _ k m => v.1.1 (k m)⟩
    · exact ⟨hs, nofun, fun _ _ _ => id⟩
  · rcases e : r.1 j with _ | y
    · exact v.1.2 j (by simpa [e] using m)
    · exact v.2 j (by rw [e]; rfl)
theorem backed_then {p : Player T N D F α} {k : α → Player T N D F β} {P} (h : Backed b s)
    (rest : ∀ a s, Backed b s → Sure g ((k a).serve (answers T N D F tests (model F T N) d u) s) P) :
    Sure g ((p >>= k).serve (answers T N D F tests (model F T N) d u) s) P :=
  sure_serve_bind.2 ((sure_any p s h.1).mono fun r v => rest r.1 r.2 (h.later v))
theorem backed_turn (own ι r) (h : Backed b s) :
    Sure g ((turn T N D F when own ι b r).serve (answers T N D F tests (model F T N) d u) s) fun r => Backed r.1 r.2 :=
  sure_serve_bind.2 ((backed_fall ι h).mono fun _ v => backed_then v fun _ _ v => backed_then v fun _ _ v => v)
theorem backed_relay (edit own) (h : #(fallen T N F s.2.2.2.1) < T) :
    Sure g ((relay T N D F when edit own).serve (answers T N D F tests (model F T N) d u) s) fun r => Backed r.1 r.2 := by
  unfold relay
  refine sure_serve_bind.2 ((backed_fall (b := ⟨.start, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ => none⟩) 21 ⟨h, fun _ m => absurd m Bool.false_ne_true⟩).mono fun _ v => backed_then v fun _ _ v => ?_)
  iterate 2 refine sure_serve_bind.2 ((backed_turn _ _ _ v).mono fun _ v => ?_)
  replace v : Backed (Board.noted T N _) _ := ⟨v.1, fun j m => v.2 j (by simpa [Board.noted] using m)⟩
  iterate 8 refine sure_serve_bind.2 ((backed_turn _ _ _ v).mono fun _ v => ?_)
  exact backed_fall 32 v
theorem _root_.Graupel.Adaptive.Keygen.Control.thief_zero (one : 1 ≤ T) (when : Party → ℕ) (key : Board D E → Option (Vec 5 Fq)) (msg) (c : Count)
    (gives : ∀ b : Board D E, #{j | (b.seen j).isSome} < T → key b = none) :
    forge T N (fun _ => True) D F c (signer T N D F when key msg) = 0 := by
  refine (forge_eq _).trans <| trial_zero fun g d u ω x K => sure_serve_bind.2 ((backed_relay _ _ (none_fallen ▸ one)).mono fun r v => ?_)
  dsimp only
  rw [gives r.1 ((card_le_card fun j m => v.2 j (mem_filter.1 m).2).trans_lt v.1)]
  exact sure_map.2 (sure_query (Adaptive.Control.sure_valid (Reuse.void_rejected.mono fun _ n y => n y.2.1.1)))

/-! ## What two falls show -/
section
variable {ω : Party → D.Ω} {s : Run} {w : Config (scheme F T N)} {l : List Entry} {e : Bool} {i : Party} {C : Finset Party}
  (hC : fallen T N F w = C)
include hC
theorem sure_falls {P} (lt : i.val < N) (clean : i ∉ C) (room : #C + 1 < T)
    (h : P (some (s.inside T ω i, w.state i), e, ω, s, { w with log := w.log.add (.corrupt i) }, l)) :
    Sure g (answers T N D F tests (model F T N) d u (.inl (.fall i)) (e, ω, s, w, l)) P := by
  subst hC
  refine sure_map.2 (sure_neg lt.not_ge (sure_map.2 (sure_query (sure_pure.2 ?_))))
  rwa [if_pos ⟨room, mt mem_fallen'.2 clean⟩]
theorem sure_ended {M r O a} {P : Option Message × Bool × Stand T N D F → Prop} (hi : i ∉ honest N C) (h : P (none, e, ω, s, w, l)) :
    Sure g (answers T N D F tests M d u (.inl (.reply i r O a)) (e, ω, s, w, l)) P := sure_map.2 (sure_pos (hC ▸ hi) h)
theorem sure_sends {M r O a ι v p} {P : Option Message × Bool × Stand T N D F → Prop} (hi : i ∈ honest N C) (hr : s.round i = ι) (hv : s.view i = v) (ht : v.take ι r = some p) (n : ι ≠ 31)
    (h : Sure g (onViews p) fun v' => tests C s i O v v' ι ∧
      let y := (s.note T N C i O r).send T N C a i (ι + 1) v'; P (some y.1, e, ω, y.2, w, l)) :
    Sure g (answers T N D F tests M d u (.inl (.reply i r O a)) (e, ω, s, w, l)) P := by
  subst hC
  refine sure_map.2 (sure_neg (not_not.2 hi) (sure_map.2 ?_))
  unfold step
  simp only [hr, hv, ht, Option.elim_some]
  refine sure_map.2 (h.mono fun v' k => ?_)
  rw [if_neg (not_not.2 k.1), if_neg n]
  exact k.2
end
theorem lead_mem {C : Finset Party} {j : Party} (h : j ∈ honest N C) : lead N C ∈ honest N C := by
  rw [lead, dif_pos ⟨j, h⟩]; exact min'_mem _ _
theorem through_twice (i : Party) (y) (z : Party → Keygen.Whole.Point) : through T N i y (through T N i y z) = through T N i y z := by
  funext k
  refine sum_congr rfl fun o m => congrArg _ ?_
  rcases o with _ | o
  exacts [rfl, Keygen.Whole.Relay.through_node (some_mem_insertNone.1 m) ..]
theorem sent_points {C : Finset Party} {s : Run} {i a : Party} {y v} (hi : i.val < T) (m : a ∈ C) (ha : a.val < N) (n : a ∉ follows T N i) :
    (s.send T N C y i 24 v).1.points a = (s.send T N C y i 24 v).2.given i a := by
  simp only [Run.send, hi, and_self, if_true, m, ha, n, not_false_iff]
theorem _root_.Graupel.Adaptive.Keygen.Control.served : Served := fun T N D E F _ _ room _ a b j σ ω x three ha hb hj ab aj bj => trial_one fun g d u c y K => by
  let w₀ : Config (scheme F T N) := ⟨⟨View.start.table, []⟩, blank T N, ()⟩
  have zero : fallen T N F w₀ = ∅ := none_fallen (ω := c) (x := y) (K := K)
  have first : fallen T N F { w₀ with log := w₀.log.add (.corrupt a) } = {a} := fallen_add.trans (congrArg _ zero)
  have good : j ∈ honest N {a} := mem_honest.2 ⟨hj.trans_le room, by simpa using aj.symm⟩
  have out : a ≠ lead N {a} := fun e => (mem_honest.1 (lead_mem good)).2 (e ▸ mem_singleton_self a)
  unfold probe
  refine sure_bind.2 (sure_falls zero ha (notMem_empty a) (by rw [card_empty]; omega) ?_)
  refine sure_bind.2 (sure_pure.2 (sure_bind.2 (sure_sends (ι := 22) (v := .start) first good rfl rfl rfl (by decide) ⟨trivial, ?_⟩)))
  have bits : Sure g (onViews ((View.start.take 23 (.opened 1 ω x)).getD (pure .start))) fun v => ∀ b, v.came (.bit b) = 1 := fun _ => rfl
  refine sure_bind.2 (sure_sends (ι := 23) (v := .start) first good (update_self ..) ?_ rfl (by decide) (bits.mono fun v k => ⟨k, ?_⟩))
  · simp [Run.view, Run.send, Run.note]
  refine sure_bind.2 (sure_falls first hb (by simpa using ab.symm) (by rw [card_singleton]; omega) ?_)
  refine sure_bind.2 (sure_ended fallen_add (fun m => (mem_honest.1 m).2 (mem_insert_self ..)) ?_)
  have held {C : Finset Party} (e : C = {a}) : handed N C (mixed C σ u) d.whole a = σ (some a) :=
    e ▸ (if_neg out).trans (if_pos (mem_singleton_self a))
  refine ⟨_, _, _, rfl, rfl, (update_of_ne aj ..).symm, rfl, rfl, held first, ?_, rfl, rfl, ?_, rfl⟩
  · by_cases m : a ∈ follows T N j
    · rw [if_pos m]
      exact (congrFun (update_self ..) a).trans ((Keygen.Whole.Relay.through_node m ..).trans (if_pos (mem_singleton_self a)))
    · rw [if_neg m]
      exact (sent_points hj (mem_singleton_self a) ha m).symm
  · refine (if_pos hj).trans ?_
    simp only [Run.send, Run.note, update_self, through_twice]
end Graupel.Adaptive.Keygen.Control.Small
