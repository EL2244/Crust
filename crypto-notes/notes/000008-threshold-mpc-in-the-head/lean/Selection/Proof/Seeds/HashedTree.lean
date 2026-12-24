import Selection.Proof.Seeds.OracleDefs
/-! The hidden calls of the cipher together with the pairs of the hidden leaves. -/
namespace Selection.Seeds.Hashed
open Faest Selection.Ratio Core
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w nb : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s nb} {α : Type}

def head (o : Blocks lam (w + nb)) : Blocks lam w := .ofFn fun i => o[i.val]
def tail (o : Blocks lam (w + nb)) : Blocks lam nb := .ofFn fun i => o[w + i.val]

theorem head_append (c : Blocks lam w) (θ : Blocks lam nb) : head (c ++ θ) = c := by
  apply Vector.ext; intro i hi; simp [head]
theorem tail_append (c : Blocks lam w) (θ : Blocks lam nb) : tail (c ++ θ) = θ := by
  apply Vector.ext; intro i hi; simp [tail]

theorem expect_split (p : P0 α) (w nb : Nat) (g : Vector α (w + nb) → Rat) :
    (vec p (w + nb)).expect g = (vec p w).expect fun c => (vec p nb).expect fun θ => g (c ++ θ) := by
  induction nb with
  | zero => simp [vec]
  | succ n ih =>
    show ((vec p (w + n)).bind fun v => p.bind fun a => .pure (v.push a)).expect g = _
    simp only [vec, expect_bind, expect_pure, ih, Vector.append_push]

def strip : Filled lam (w + nb) → Filled lam nb
  | .opened v z => .opened v z
  | .leaf v o => .leaf v (tail o)
  | .node v l r => .node v (strip l) (strip r)
  | .free l r => .free (strip l) (strip r)

theorem top_strip (F : Filled lam (w + nb)) : (strip F).top = F.top := by cases F <;> rfl

theorem fill_strip (t : Paths) (g : Filled lam nb → Rat) :
    (fill (m := w + nb) t).expect (fun F => g (strip F)) = (fill t).expect g := by
  induction t generalizing g with
  | opened v => simp only [fill, expect_bind, expect_pure, strip]
  | leaf v => simp only [fill, expect_bind, expect_pure, strip, expect_split, tail_append, expect_const]
  | node v l r il ir =>
    simp only [fill, expect_bind, expect_pure, strip, fun a => ir fun b => g (.node v a b)]
    exact il fun a => (fill r).expect fun b => g (.node v a b)
  | free l r il ir =>
    simp only [fill, expect_bind, expect_pure, strip, fun a => ir fun b => g (.free a b)]
    exact il fun a => (fill r).expect fun b => g (.free a b)

def stripAll (vs : List (Session lam s (w + nb))) : List (Session lam s nb) := vs.map fun v => (v.1, strip v.2)

theorem drawAll_strip (ts : List Paths) (g : List (Session lam s nb) → Rat) :
    (drawAll (m := w + nb) ts).expect (fun vs => g (stripAll vs)) = (drawAll ts).expect g := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih =>
    simp only [drawAll, stripAll, mapList, expect_bind, expect_pure, List.map_cons] at ih ⊢
    congr 1; funext salt
    simp only [fun v => ih fun vs => g (v :: vs)]
    exact fill_strip t fun F => (drawAll ts).expect fun vs => g ((salt, F) :: vs)

abbrev Both (lam s b w : Nat) := List (Call lam lam) × List (Pair lam s b w)

variable (b labT labΛ) in
def both (salt : BitVec s) : Filled lam (w + nb) → BitVec lam → P0 (Both lam s b w)
  | .opened .., _ => .pure ([], [])
  | .leaf v o, k => .pure (List.zipWith (fun x y => ⟨k, x, y⟩) (labΛ salt v).toList (tail o).toList,
      [((salt, k, .ofNat b v), head o)])
  | .node v l r, k => l.top.bind fun x => r.top.bind fun y =>
      (both salt l x).bind fun Hl => (both salt r y).bind fun Hr =>
        .pure (⟨k, (labT salt v)[0], x⟩ :: ⟨k, (labT salt v)[1], y⟩ :: (Hl.1 ++ Hr.1), Hl.2 ++ Hr.2)
  | .free l r, _ => l.top.bind fun x => r.top.bind fun y =>
      (both salt l x).bind fun Hl => (both salt r y).bind fun Hr => .pure (Hl.1 ++ Hr.1, Hl.2 ++ Hr.2)

theorem both_fst (salt) (F : Filled lam (w + nb)) (k) (g : List (Call lam lam) → Rat) :
    (both b labT labΛ salt F k).expect (fun x => g x.1) = ((strip F).calls labT labΛ salt k).expect g := by
  induction F generalizing k g with
  | opened => rfl
  | leaf => rfl
  | node v l r il ir =>
    simp only [both, strip, Filled.calls, expect_bind, expect_pure, top_strip, ← il, ← ir]
  | free l r il ir =>
    simp only [both, strip, Filled.calls, expect_bind, expect_pure, top_strip, ← il, ← ir]

variable (b labT labΛ) in
def hiddenBoth : List (Session lam s (w + nb)) → P0 (Both lam s b w)
  | [] => .pure ([], [])
  | v :: vs => v.2.top.bind fun k => (both b labT labΛ v.1 v.2 k).bind fun x => (hiddenBoth vs).bind fun y =>
      .pure (x.1 ++ y.1, x.2 ++ y.2)

theorem hiddenBoth_fst (vs : List (Session lam s (w + nb))) (g : List (Call lam lam) → Rat) :
    (hiddenBoth b labT labΛ vs).expect (fun x => g x.1) = (hiddenAll labT labΛ (stripAll vs)).expect g := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih =>
    simp only [stripAll] at ih
    simp only [hiddenBoth, stripAll, List.map_cons, expect_hiddenAll_cons, expect_bind, expect_pure, top_strip,
      ← both_fst (b := b), ← ih]

/-! The names of the pairs -/

def tag (x : Input lam s b) : BitVec s × BitVec b := (x.1, x.2.2)

def tagsOf (b : Nat) (salt : BitVec s) (t : Paths) : List (BitVec s × BitVec b) := (names b t.leaves).map (salt, ·)

def allTags (b : Nat) (vs : List (Session lam s (w + nb))) : List (BitVec s × BitVec b) :=
  vs.flatMap fun v => tagsOf b v.1 v.2.paths

theorem both_tags (salt) (F : Filled lam (w + nb)) (k) :
    All (fun x => x.2.map (tag ·.1) = tagsOf b salt F.paths) (both b labT labΛ salt F k) := by
  induction F generalizing k with
  | opened => rfl
  | leaf => rfl
  | node v l r il ir =>
    exact all_bind.2 (all_of_forall (fun x => all_bind.2 (all_of_forall (fun y => (il x).bind fun _ hl =>
      (ir y).bind fun _ hr => by simp_all [tagsOf, names, Filled.paths, Paths.leaves]) _)) _)
  | free l r il ir =>
    exact all_bind.2 (all_of_forall (fun x => all_bind.2 (all_of_forall (fun y => (il x).bind fun _ hl =>
      (ir y).bind fun _ hr => by simp_all [tagsOf, names, Filled.paths, Paths.leaves]) _)) _)

theorem hiddenBoth_tags (vs : List (Session lam s (w + nb))) :
    All (fun x => x.2.map (tag ·.1) = allTags b vs) (hiddenBoth b labT labΛ vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    exact all_bind.2 (all_of_forall (fun k => (both_tags _ _ k).bind fun _ hx => ih.bind fun _ hy => by
      simp_all [allTags]) _)

noncomputable def aims (x : Input lam s b) (G : List (Pair lam s b w)) : Rat := lsum G fun g => ind (g.1 = x)

theorem both_aims (x : Input lam s b) (salt) (F : Filled lam (w + nb)) :
    F.top.expect (fun k => (both b labT labΛ salt F k).expect fun y => aims x y.2) ≤
      1 / 2 ^ lam * (tagsOf b salt F.paths).count (tag x) := by
  have happ (G G' : List (Pair lam s b w)) : aims x (G ++ G') = aims x G + aims x G' := lsum_append ..
  induction F with
  | opened => simp [Filled.top, both, aims, tagsOf, names, Filled.paths, Paths.leaves]
  | leaf v o =>
    simp only [top_leaf, both, expect_pure, aims, lsum_cons, lsum_nil, Rat.add_zero, tagsOf, names, Filled.paths,
      Paths.leaves, List.map_cons, List.map_nil]
    by_cases h : (salt, BitVec.ofNat b v) = tag x
    · rw [h, List.count_singleton_self]
      refine Rat.le_trans (expect_mono _ fun k => ind_mono (q := k = x.2.1) fun e => by rw [← e]) (le_of_eq' ?_)
      simpa [mass_eq] using mass_bits lam x.2.1
    · refine expect_le _ fun k => ?_
      rw [ind_false fun e => h (by rw [← e]; rfl)]
      exact Rat.mul_nonneg (inv_two_pow_nonneg lam) Rat.natCast_nonneg
  | node v l r il ir =>
    simp only [top_node, both, expect_bind, expect_pure, happ, expect_add, expect_const, tagsOf, names, Filled.paths,
      Paths.leaves, List.map_append, List.count_append, Rat.natCast_add] at *
    grind
  | free l r il ir =>
    simp only [top_free, both, expect_bind, expect_pure, happ, expect_add, expect_const, tagsOf, names, Filled.paths,
      Paths.leaves, List.map_append, List.count_append, Rat.natCast_add] at *
    grind

theorem hiddenBoth_aims (x : Input lam s b) (vs : List (Session lam s (w + nb))) :
    (hiddenBoth b labT labΛ vs).expect (fun y => aims x y.2) ≤ 1 / 2 ^ lam * (allTags b vs).count (tag x) := by
  have happ (G G' : List (Pair lam s b w)) : aims x (G ++ G') = aims x G + aims x G' := lsum_append ..
  induction vs with
  | nil => simp [hiddenBoth, aims, allTags]
  | cons v vs ih =>
    have := both_aims (labT := labT) (labΛ := labΛ) x v.1 v.2
    simp only [hiddenBoth, expect_bind, expect_pure, happ, expect_add, expect_const, allTags, List.flatMap_cons,
      List.count_append, Rat.natCast_add] at *
    grind

end Selection.Seeds.Hashed
