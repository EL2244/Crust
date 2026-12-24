import Faest.Proof.IdealGsDefs
import Faest.Proof.TreeMuIdeal
import Faest.Proof.MuPrpIdeal
import Faest.Proof.VoleConvert
/-! What `c₁` and the seeds read of the cipher. -/
namespace Faest.Ideal.Gs.Eq
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {iv : BitVec 128} {E E' : C.Ciph}

theorem pts_length (t : Nat) : (pts iv t).length = 32 := by simp [pts]

theorem pts_inj {t t' : Nat} (h : t < 2 ^ 32) (h' : t' < 2 ^ 32) {x} (hx : x ∈ pts iv t) (hx' : x ∈ pts iv t') : t = t' := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j', hj', e⟩ := List.mem_map.1 hx'
  have := List.mem_range.1 hj; have := List.mem_range.1 hj'
  exact (pi_ivAdd_inj iv h' (by omega) h (by omega) e).1.symm

theorem pts_nodup {t : Nat} (h : t < 2 ^ 32) : (pts iv t).Nodup := by
  refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a b} ha hb hne e => hne ?_)
  have := List.mem_range.1 ha; have := List.mem_range.1 hb
  exact (pi_ivAdd_inj iv h (by omega) h (by omega) e).2

theorem prg_join (k : C.Key) (t : Nat) {m : Nat} (hm : nblk m ≤ 32) :
    (C.withE E).prg k iv t m = join m 0 ((pts iv t).map (E.enc k)) := by
  unfold prg join joinBlocks
  congr 1
  refine xorNat_congr fun j hj => ?_
  have : j < 32 := Nat.lt_of_lt_of_le hj hm
  simp [pts, List.getD_eq_getElem?_getD, this]

theorem prg_congr {k : C.Key} {t m : Nat} (hm : nblk m ≤ 32) (h : ∀ x ∈ pts iv t, E.enc k x = E'.enc k x) :
    (C.withE E).prg k iv t m = (C.withE E').prg k iv t m := by
  rw [prg_join k t hm, prg_join k t hm, List.map_congr_left h]

theorem unif_join {ι : Type} (Q : List ι) (hQ : Q.length = 32) {m : Nat} (hm : nblk m ≤ 32) (G : BitVec m → Rat) :
    (mapList (fun _ => bits 128) Q : Prog Sig.empty _).expect (fun b => G (join m 0 b)) = avg G := by
  have := si_one (Q.map fun _ => (0, 0)) m (by simpa [hQ] using hm) G
  rwa [unifSet, si_mapList_map] at this

theorem foldl_congr' {α β : Type} {f g : β → α → β} (l : List α) (h : ∀ b, ∀ a ∈ l, f b a = g b a) (b : β) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, h b a (.head _)]; exact ih (fun b a ha => h b a (.tail _ ha)) _

theorem blk_le (hP : ParamsOK C.P) {c : Nat} (hc : c ≤ 4) : nblk (c * C.P.lam) ≤ 32 := by
  have := hP.lam_le
  have := Nat.mul_le_mul hc this
  unfold nblk; omega

/-- `E` and `E'` agree at the tweaks of the tree. -/
def Same (iv : BitVec 128) (E E' : C.Ciph) (t : Nat) : Prop := ∀ k, ∀ x ∈ pts iv t, E.enc k x = E'.enc k x

theorem fullKeys_congr (hP : ParamsOK C.P) (h : ∀ t ≤ C.P.L, Same iv E E' t) (r : C.Key) :
    (C.withE E).fullKeys iv r = (C.withE E').fullKeys iv r := by
  refine foldl_congr' _ (fun ks a ha => ?_) _
  have := List.mem_range.1 ha
  simp only [Bool.false_eq_true, ite_false]
  rw [prg_congr (blk_le hP (by omega)) (h a (by show a ≤ C.P.L; have : a < C.P.L - 1 := this; omega) _)]

theorem seed_congr (hP : ParamsOK C.P) (h : ∀ t ≤ C.P.L, Same iv E E' t) {i : Nat} (hi : i ≤ 1) (k : C.Key) :
    ((C.withE E).leafCommit 0 iv i k).1 = ((C.withE E').leafCommit 0 iv i k).1 := by
  unfold leafCommit
  cases C.P.em
  · simp only [Bool.false_eq_true, ite_false]
    rw [prg_congr (blk_le hP (by omega)) (h _ (by show i + C.P.L - 1 ≤ C.P.L; omega) _)]
  · rfl

def xs {m : Nat} {α : Type} (f : α → BitVec m) (l : List α) : BitVec m := l.foldr (fun a acc => f a ^^^ acc) 0

theorem xs_append {m : Nat} {α : Type} (f : α → BitVec m) (l l' : List α) : xs f (l ++ l') = xs f l ^^^ xs f l' := by
  induction l with
  | nil => simp [xs]
  | cons a l ih => simp only [xs, List.cons_append, List.foldr_cons] at *; rw [ih, BitVec.xor_assoc]

theorem bvSum_xs {m : Nat} {α : Type} (f : α → BitVec m) (g : Nat → α) (n : Nat) :
    bvSum n (fun j => f (g j)) = xs f ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bvSum_succ, ih, List.range_succ, List.map_append, xs_append]; simp [xs]

theorem xs_split {m : Nat} {α : Type} [DecidableEq α] (f : α → BitVec m) (a : α) (l : List α) :
    xs f l = (if l.count a % 2 = 1 then f a else 0) ^^^ xs (fun x => if x = a then 0 else f x) l := by
  induction l with
  | nil => simp [xs]
  | cons x l ih =>
    have e : ∀ g : α → BitVec m, xs g (x :: l) = g x ^^^ xs g l := fun _ => rfl
    rw [e, e, ih, List.count_cons]
    by_cases h : x = a
    · subst h
      by_cases h2 : l.count x % 2 = 1
      · rw [ite_eq_left h2, ite_eq_right (by simp; omega), ← BitVec.xor_assoc]; simp
      · rw [ite_eq_right h2, ite_eq_left (by simp; omega)]; simp
    · simp only [beq_iff_eq, h, ite_false, Nat.add_zero]
      rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (f x)]

/-- The seeds of vector `i`. -/
def seedsAt (C : Ctx) (iv : BitVec 128) (r : C.Key) (i : Nat) : List C.Key :=
  (List.range (C.P.N i)).map fun j => (C.leafAt 0 iv (C.fullKeys iv r) i j).1

def str (C : Ctx) (iv : BitVec 128) (i : Nat) (sd : C.Key) : BitVec C.P.ell := (C.stream iv i sd).setWidth _

theorem firstCorr_eq (hP : ParamsOK C.P) (r : C.Key) :
    C.firstCorr r iv = xs (str C iv 0) (seedsAt C iv r 0) ^^^ xs (str C iv 1) (seeds C iv r) := by
  have ht := hP.tau_ge
  have key (i : Nat) (hi : i < C.P.tau) :
      (((((C.streams iv (C.leaves 0 iv (C.fullKeys iv r))).zipIdx.map fun (li : List C.Stream × Nat) => convert (C.P.d li.2) li.1).map
        Prod.fst).getD i 0).setWidth C.P.ell) = xs (str C iv i) (seedsAt C iv r i) := by
    rw [streams_leaves, range_map_zipIdx_map, List.map_map, range_map_getD _ _ hi]
    show ((convert _ _).1).setWidth _ = _
    rw [(convert_spec _ _ (by simp [Params.N])).1, setWidth_bvSum, seedsAt, ← bvSum_xs]
    refine bvSum_congr fun j hj => ?_
    exact congrArg _ (range_map_getD (n := C.P.N i) _ _ hj)
  unfold firstCorr signerPre
  dsimp only
  rw [vector_ofFn_getD _ _ (by omega)]
  exact congr (congrArg _ (key 0 (by omega))) (key 1 (by omega))

/-- The same, outside the subtree of `α`. -/
def outAt (C : Ctx) (iv : BitVec 128) (α : Nat) (r : C.Key) (i : Nat) : List C.Key :=
  (out C α i).map fun j => (C.leafAt 0 iv (C.fullKeys iv r) i j).1

theorem foldl_xs {m : Nat} {α : Type} (f : α → BitVec m) (l : List α) (b) : (l.map f).foldl (· ^^^ ·) b = b ^^^ xs f l := by
  induction l generalizing b with
  | nil => simp [xs]
  | cons a l ih => rw [List.map_cons, List.foldl_cons, ih, BitVec.xor_assoc]; rfl

theorem corr_eq (α : Nat) (r : C.Key) :
    C.corrOutside α r iv = xs (str C iv 0) (outAt C iv α r 0) ^^^ xs (str C iv 1) (seedsOut C iv α r) := by
  have : C.corrOutside α r iv =
      ((outAt C iv α r 0).map (str C iv 0) ++ (outAt C iv α r 1).map (str C iv 1)).foldl (· ^^^ ·) 0 := by
    simp only [corrOutside, outAt, List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  rw [this, List.foldl_append, foldl_xs, foldl_xs]
  exact congrArg (· ^^^ _) BitVec.zero_xor

theorem out_all (hP : ParamsOK C.P) {α i : Nat} (h : 2 * C.P.L - 1 ≤ α) (hi : i ≤ 1) : out C α i = List.range (C.P.N i) :=
  List.filter_eq_self.2 fun j hj => by
    have := Params.pos_lt hP (show i < C.P.tau by have := hP.tau_ge; omega) (List.mem_range.1 hj)
    cases e : isAnc α (C.P.pos i j)
    · rfl
    · have := isAnc_le e; omega

theorem corr_all (hP : ParamsOK C.P) {α : Nat} (h : 2 * C.P.L - 1 ≤ α) (r : C.Key) :
    C.corrOutside α r iv = C.firstCorr r iv := by
  rw [corr_eq, firstCorr_eq hP, outAt, seedsOut, out_all hP h (by omega), out_all hP h (by omega)]; rfl

end Faest.Ideal.Gs.Eq
