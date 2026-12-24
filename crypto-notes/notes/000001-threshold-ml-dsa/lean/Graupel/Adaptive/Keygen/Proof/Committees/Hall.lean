import Graupel.Adaptive.Keygen.Statement.Committees
import Graupel.Adaptive.Keygen.Proof.Many.Splits
/-! # Many committees: one committee with no cap is the game of Many until its T-th fall -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole.Start (merge merge_left merge_right)
open Net (Base Tables tables later)
open Many (Stand plainly replay entered)
open Plays (Real)
open scoped ENNReal

/-- A private table in the state is the second part of a joint table. -/
theorem law_keeps {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (d : (z : Z ⊕ Z') → PMF (Two V V' z)) (p : Prog (Z ⊕ Z') (Two V V') α)
    (t : Tab V) (t' : Tab V') : lawWith (ro d) p (merge t t') =
      (lawWith (ro fun z => d (.inl z)) (p.serve (keeps fun z => d (.inr z)) t') t).map fun r => (r.1.1, merge r.2 r.1.2) := by
  have := Keygen.Whole.Start.law_both d (fun x (_ : Unit) => (·, ()) <$> call x) (fun x _ => (·, ()) <$> call x)
    (fun x _ => by rw [via_map, via_call]) (fun _ _ => rfl) p () t t'
  rw [serve_still, serve_still, via_self, via_self, lawWith_map, lawWith_map, PMF.map_comp] at this
  have e := congrArg (PMF.map fun r : (α × Unit) × Tab (Two V V') => (r.1.1, r.2)) this
  rw [PMF.map_comp, PMF.map_comp] at e
  exact (PMF.map_id _).symm.trans e

variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
/-! ## Falls -/
variable (loads c) in
def free (i : Party) (a : Real T N D F) : Many.Shown D (E := E) × Real T N D F := fell T N loads D F c i a
theorem free_eq {i} {a : Real T N D F} (few : #(fallen T N F a.2.2.1) + 1 < T) : free loads c i a = Many.fell i a := by
  unfold free fell Many.fell
  exact ite_congr (propext ⟨fun q => ⟨q.1, few, q.2⟩, fun q => ⟨q.1, q.2.2⟩⟩) (fun _ => rfl) fun _ => rfl
theorem fell_card (i) (a : Real T N D F) : #(fallen T N F (Many.fell i a).2.2.2.1) ≤ #(fallen T N F a.2.2.1) + 1 := by
  unfold Many.fell
  split_ifs
  exacts [(congrArg card (One.fallen_corrupt ..)).trans_le (card_insert_le ..), Nat.le_succ _]
theorem fold_card (L : List Party) (b : List (Many.Shown D (E := E)) × Real T N D F) :
    #(fallen T N F (L.foldl (fun b i => (b.1 ++ [(Many.fell i b.2).1], (Many.fell i b.2).2)) b).2.2.2.1) ≤ #(fallen T N F b.2.2.2.1) + L.length := by
  induction L generalizing b with
  | nil => exact le_rfl
  | cons i L ih => exact (ih _).trans (by have := fell_card i b.2; simp only [List.length_cons]; omega)
theorem fold_eq (L : List Party) (b : List (Many.Shown D (E := E)) × Real T N D F) (few : #(fallen T N F b.2.2.2.1) + L.length < T) :
    L.foldl (fun b i => (b.1 ++ [(free loads c i b.2).1], (free loads c i b.2).2)) b =
      L.foldl (fun b i => (b.1 ++ [(Many.fell i b.2).1], (Many.fell i b.2).2)) b := by
  induction L generalizing b with
  | nil => rfl
  | cons i L ih =>
    simp only [List.length_cons] at few
    rw [List.foldl_cons, List.foldl_cons, free_eq (by omega)]
    exact ih _ (by have := fell_card i b.2; dsimp only; omega)

/-! ## The answers -/
variable (loads c n) in
def loosely (s : Crs (Base N)) (x : Many.Move T N F) (u : Stand T N D F) : Net.Code N (x.Ans T N D F × Stand T N D F) :=
  uncapped T N loads D F c n s x u
section
variable (s : Crs (Base N)) (w : Net.World N) (L : List Party) (S : List (Net.Digest N × Real T N D F))
theorem loosely_fall (i) : loosely loads c n s (.fall i) (w, L, S) = pure (if i.val < N ∧ i ∉ L then
    (some (S.map fun u => (free loads c i u.2).1), w, L ++ [i], S.map fun u => (u.1, (free loads c i u.2).2)) else (none, w, L, S)) := rfl
theorem law_pass (d) (q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) (X : Tables N) :
    lawWith (ro (tables N)) (loosely loads c n s (.pass d) (w, L, S)) X = (Real.law T N D F).map fun a =>
      let r := L.foldl (fun b i => (b.1 ++ [(free loads c i b.2).1], (free loads c i b.2).2)) ([], a)
      ((some r.1, w, L, S ++ [(d, entered (w.rows s d) r.2)]), X) := by
  refine (congrArg (lawWith _ · X) (if_pos q)).trans ?_
  simp only [Real.law, PMF.map_bind, bind, pure, PMF.pure_map]
  iterate 3 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rfl
theorem plain_pass (d) (q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) (X : Tables N) :
    lawWith (ro (tables N)) (plainly loads c n s (.pass d) (w, L, S)) X = (Real.law T N D F).map fun a =>
      ((some (replay L a).1, w, L, S ++ [(d, entered (w.rows s d) (replay L a).2)]), X) := by
  rw [Many.plainly_pass, if_pos q, Net.split X]
  refine ((lawWith_map ..).trans (congrArg (PMF.map _) ((Net.law_later ..).trans (congrArg (PMF.map _) (Many.law_opening ..))))).trans ?_
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)
end
/-- Fewer than T parties have fallen, and no session holds more falls than the list. -/
def Few (u : Stand T N D F) : Prop := u.2.1.length < T ∧ ∀ v ∈ u.2.2, #(fallen T N F v.2.2.2.1) ≤ u.2.1.length
/-- Before the T-th fall the answers are those of Many. -/
theorem loosely_eq {s x} {u : Stand T N D F} (few : Few u) (X : Tables N) :
    lawWith (ro (tables N)) (loosely loads c n s x u) X = lawWith (ro (tables N)) (plainly loads c n s x u) X ∨
      (∃ i, x = .fall i ∧ ¬ Many.Falls T N u.2.1 i) ∧
        ∀ r ∈ (lawWith (ro (tables N)) (loosely loads c n s x u) X).support, T ≤ r.1.2.2.1.length := by
  obtain ⟨w, L, S⟩ := u
  rcases x with z | i | ⟨k, x⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j <;> try exact .inl rfl
  · rw [loosely_fall, Many.plainly_fall]
    by_cases q : i.val < N ∧ i ∉ L
    swap
    · rw [if_neg q, if_neg fun f => q ⟨f.1, f.2.1⟩]; exact .inl rfl
    by_cases l : L.length + 1 < T
    · have e (u) (m : u ∈ S) : free loads c i u.2 = Many.fell i u.2 := free_eq (by have := few.2 u m; dsimp only at this; omega)
      rw [if_pos q, if_pos ⟨q.1, q.2, l⟩, List.map_congr_left fun u m => congrArg Prod.fst (e u m),
        List.map_congr_left (f := fun u => (u.1, (free loads c i u.2).2)) fun u m => congrArg (fun y => (u.1, y.2)) (e u m)]
      exact .inl rfl
    · refine .inr ⟨⟨i, rfl, fun f => l f.2.2⟩, fun r hr => ?_⟩
      rw [if_pos q] at hr
      rw [mem_lawWith_pure.1 hr]
      simpa using l
  · by_cases q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d
    · rw [law_pass _ _ _ _ _ q, plain_pass _ _ _ _ _ q]
      refine .inl (bind_congr_support _ fun a ha => ?_)
      have := fold_eq (loads := loads) (c := c) L ([], a) (by rw [Plays.fallen_start ha]; simpa using few.1)
      simp only [Function.comp, this]; rfl
    · rw [Many.plainly_pass, if_neg q]; exact .inl (congrArg (lawWith _ · X) (if_neg q))
theorem plainly_few {s x} {u : Stand T N D F} (few : Few u) {X r} (hr : r ∈ (lawWith (ro (tables N)) (plainly loads c n s x u) X).support) :
    Few r.1.2 := by
  obtain ⟨w, L, S⟩ := u
  rcases x with z | i | ⟨k, x⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact few
  · rw [Many.plainly_fall, mem_lawWith_pure] at hr
    subst hr
    split_ifs with q
    swap; · exact few
    refine ⟨by simpa using q.2.2, fun v m => ?_⟩
    obtain ⟨u, m', rfl⟩ := List.mem_map.1 m
    exact (fell_card ..).trans (by simpa using few.2 u m')
  · rw [Many.plainly_within] at hr
    rcases e : S[k]?.filter _ with _ | u <;> rw [e] at hr
    · rw [mem_lawWith_pure.1 hr]; exact few
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨m, q⟩ := Option.mem_filter_iff.1 e
      refine ⟨few.1, fun v p => (List.mem_or_eq_of_mem_set p).elim (few.2 v) fun p => ?_⟩
      rw [Net.split X, Net.law_later] at hy
      obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      rw [p]
      exact (congrArg card (Many.real_still (by simpa using q) hy')).trans_le (few.2 u (List.mem_of_getElem? m))
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact few
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact few
  · rw [Many.plainly_coin] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact few
    · rw [mem_lawWith_pure.1 hr]; exact few
  · by_cases q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d
    · rw [plain_pass _ _ _ _ _ q] at hr
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨few.1, fun v p => (List.mem_append.1 p).elim (few.2 v) fun p => ?_⟩
      rw [List.mem_singleton.1 p]
      exact (fold_card L ([], a)).trans (by rw [Plays.fallen_start ha]; simp)
    · rw [Many.plainly_pass, if_neg q] at hr
      rw [mem_lawWith_pure.1 hr]; exact few
  · rw [mem_lawWith_pure.1 hr]; exact few
/-- The list of falls never gets shorter. -/
theorem loosely_grows {s x} {u : Stand T N D F} {X r} (hr : r ∈ (lawWith (ro (tables N)) (loosely loads c n s x u) X).support) :
    u.2.1.length ≤ r.1.2.2.1.length := by
  have plain (x) {r} (hr : r ∈ (lawWith (ro (tables N)) (plainly loads c n s x u) X).support) : u.2.1.length ≤ r.1.2.2.1.length := by
    rcases (Many.plainly_moves hr).2.1 with e | ⟨i, -, e⟩ <;> rw [e]
    simp
  obtain ⟨w, L, S⟩ := u
  rcases x with z | i | ⟨k, x⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j <;> try exact plain _ hr
  · rw [loosely_fall, mem_lawWith_pure] at hr
    subst hr
    split_ifs <;> simp
  · by_cases q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d
    · rw [law_pass _ _ _ _ _ q] at hr
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact le_rfl
    · rw [show loosely loads c n s (.pass d) (w, L, S) = pure (none, w, L, S) from if_neg q] at hr
      rw [mem_lawWith_pure.1 hr]
end Graupel.Adaptive.Keygen.Committees
