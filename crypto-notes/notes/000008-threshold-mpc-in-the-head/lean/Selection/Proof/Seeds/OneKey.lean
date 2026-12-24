import Selection.Proof.Seeds.Hybrids
/-! The hybrids over the places of the lists. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {f : (q : O.Q) → O.R q} (F : Keyed O lam s m)

/-- Uniform strings at the first `p` places. -/
def mixed (p : Nat) (nodes : List Nat) : Prog O (BitVec s × List (Blocks lam m)) :=
  (bits s).bind fun salt => (mapList (fun _ => vec (bits lam) m) (nodes.take p)).bind fun left =>
    (mapList (fresh salt F) (nodes.drop p)).bind fun right => .pure (salt, left ++ right)

theorem ex_fresh_uniform (salt : BitVec s) (l : List Nat) (g : List (Blocks lam m) → Rat) :
    ex f (mapList (fresh salt .uniform) l) g = ex f (mapList (fun _ => vec (bits lam) m) l) g :=
  ex_mapList_congr (fun _ _ g => by simp [fresh, Keyed.uniform]) _

theorem mixed_zero (nodes g) : ex f (mixed F 0 nodes) g = ex f (prfWorld F nodes) g := by
  simp [mixed, ex_prfWorld]

theorem mixed_all {n : Nat} {nodes : List Nat} (h : nodes.length ≤ n) (g) :
    ex f (mixed F n nodes) g = ex f (prfWorld .uniform nodes) g := by
  simp [mixed, ex_prfWorld, List.take_of_length_le h, List.drop_of_length_le h, ex_fresh_uniform]

def between (f : (q : O.Q) → O.R q) (qs : List (List Nat)) (g : List (BitVec s × List (Blocks lam m)) → Rat)
    (i p : Nat) : Rat :=
  ex f (mapList (prfWorld .uniform) (qs.take i)) fun before =>
    ex f (mapList (mixed F p) ((qs.drop i).take 1)) fun mid =>
      ex f (mapList (prfWorld F) (qs.drop (i + 1))) fun after => g (before ++ mid ++ after)

theorem drop_split {α : Type} (l : List α) (i : Nat) : l.drop i = (l.drop i).take 1 ++ l.drop (i + 1) := by
  rw [← List.drop_drop, List.take_append_drop]

theorem between_zero (qs g i) : between F f qs g i 0 =
    ex f (mapList (prfWorld .uniform) (qs.take i)) fun before =>
      ex f (mapList (prfWorld F) (qs.drop i)) fun after => g (before ++ after) := by
  refine ex_congr _ fun before => ?_
  rw [ex_mapList_congr fun _ _ => mixed_zero F _]
  conv => rhs; rw [drop_split, ex_mapList_append]
  simp only [List.append_assoc]

theorem between_last {qs : List (List Nat)} {n : Nat} (h : ∀ x ∈ qs, x.length ≤ n) (g i) :
    between F f qs g i n = between F f qs g (i + 1) 0 := by
  rw [between_zero, List.take_add, ex_mapList_append]
  refine ex_congr _ fun before => ?_
  exact ex_mapList_congr (fun x hx => mixed_all F (h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))) _

/-- The second stage of the reduction, in a world with the function `G`. -/
theorem place_stage (G : Keyed O lam s m) (qs : List (List Nat)) (g : List (BitVec s × List (Blocks lam m)) → Rat)
    (i p p' : Nat)
    (h : ∀ (nodes : List Nat) salt (g : List (Blocks lam m) → Rat),
      (ex f (mapList (fresh salt G) ((nodes.drop p).take 1)) fun x =>
        ex f (mapList (fun _ => vec (bits lam) m) (nodes.take p)) fun left =>
          ex f (mapList (fresh salt F) (nodes.drop (p + 1))) fun right => g (left ++ x ++ right)) =
      ex f (mapList (fun _ => vec (bits lam) m) (nodes.take p')) fun left =>
        ex f (mapList (fresh salt F) (nodes.drop p')) fun right => g (left ++ right)) :
    (ex f (prfWorld G (((qs.getD i []).drop p).take 1)) fun a =>
      ex f (mapList (prfWorld .uniform) (qs.take i)) fun before =>
        ex f (mapList (fun _ => vec (bits lam) m) ((qs.getD i []).take p)) fun left =>
          ex f (mapList (fresh a.1 F) ((qs.getD i []).drop (p + 1))) fun right =>
            ex f (mapList (prfWorld F) (qs.drop (i + 1))) fun after =>
              g (before ++ (if i < qs.length then [(a.1, left ++ a.2 ++ right)] else []) ++ after)) =
    between F f qs g i p' := by
  rw [ex_comm]
  refine ex_congr _ fun before => ?_
  by_cases hi : i < qs.length
  · have e : (qs.drop i).take 1 = [qs.getD i []] := by
      rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    simp only [hi, ite_true, e, ex_mapList_cons, ex_mapList_nil, ex_prfWorld, mixed, ex_bind, ex_pure]
    exact ex_congr _ fun salt => h _ salt fun xs =>
      ex f (mapList (prfWorld F) (qs.drop (i + 1))) fun after => g (before ++ [(salt, xs)] ++ after)
  · simp only [hi, ite_false, ex_const, List.drop_of_length_le (Nat.le_of_not_lt hi), List.take_nil, ex_mapList_nil]

theorem pr_place (G : Keyed O lam s m) (B : PrfAdv O lam s m) (i p p' : Nat)
    (h : ∀ (nodes : List Nat) salt (g : List (Blocks lam m) → Rat),
      (ex f (mapList (fresh salt G) ((nodes.drop p).take 1)) fun x =>
        ex f (mapList (fun _ => vec (bits lam) m) (nodes.take p)) fun left =>
          ex f (mapList (fresh salt F) (nodes.drop (p + 1))) fun right => g (left ++ x ++ right)) =
      ex f (mapList (fun _ => vec (bits lam) m) (nodes.take p')) fun left =>
        ex f (mapList (fresh salt F) (nodes.drop p')) fun right => g (left ++ right)) :
    pr f (placeAdv F B i p) (prfWorld G) =
      ex f B fun r => between F f r.1 (fun as => ex f (r.2 as) accept) i p' := by
  simp only [pr, placeAdv, ex_bind]
  refine ex_congr _ fun (qs, k) => ?_
  simp only [ex_pure, stage, ex_mapList_cons, ex_mapList_nil, List.headD_cons, bind_eq, ex_bind]
  exact place_stage F G qs (fun as => ex f (k as) accept) i p p' h

theorem prfFromOneKey : PrfFromOneKey := by
  intro O lam s m f F B q n hB
  constructor
  · refine fun i p => always_iff.2 (all_bind.2 (all_of_forall (fun (qs, k) => ?_) _))
    exact ⟨by simp, by simp [List.length_take]; omega⟩
  have place (i p : Nat) : advPrf f F (placeAdv F B i p) = ex f B fun r =>
      between F f r.1 (fun as => ex f (r.2 as) accept) i p -
        between F f r.1 (fun as => ex f (r.2 as) accept) i (p + 1) := by
    rw [advPrf, adv_eq, ex_sub, pr_place F F B i p p, pr_place F .uniform B i p (p + 1)]
    · intro nodes salt g
      rw [ex_fresh_uniform, List.take_add, ex_mapList_append, ex_comm]
    · intro nodes salt g
      rw [ex_comm]
      refine ex_congr _ fun left => ?_
      conv => rhs; rw [drop_split, ex_mapList_append]
      simp only [List.append_assoc]
  simp only [place, sumTo_eq, ← ex_lsum]
  rw [advPrf, adv_eq, pr, pr, ← ex_sub]
  refine ex_congr_on (always_iff.1 hB) fun (qs, k) hr => ?_
  simp only [← sumTo_eq, sumTo_telescope, between_last F hr.2]
  simp [between_zero, stage, List.take_of_length_le hr.1, List.drop_of_length_le hr.1]

end Selection.Seeds
