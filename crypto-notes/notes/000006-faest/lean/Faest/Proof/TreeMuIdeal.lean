import Faest.Proof.TreeMuDefs
/-! The ideal side of one level hybrid: patching with uniform blocks preserves uniformity. -/
namespace Faest
open Prog hiding pure bind
attribute [local irreducible] avg

theorem si_fold {F ι β : Type} [Enum F] (samp : ι → Prog Sig.empty β) (step : F → ι × β → F)
    (h : ∀ a (g : F → Rat), (samp a).expect (fun b => avg fun f => g (step f (a, b))) = avg g)
    (items : List ι) (g : F → Rat) :
    (mapList samp items).expect (fun bs => avg fun f => g ((items.zip bs).foldl step f)) = avg g := by
  induction items with
  | nil => rfl
  | cons a as ih =>
    simp only [mapList, expect_bind, expect_pure, List.zip_cons_cons, List.foldl_cons]
    rw [expect_comm, ← ih]
    congr 1; funext bs
    exact h a fun f => g ((as.zip bs).foldl step f)

theorem si_mapList_map {S : Sig} {α β γ : Type} (f : β → Prog S γ) (e : α → β) (l : List α) :
    mapList f (l.map e) = mapList (fun a => f (e a)) l := by
  induction l <;> simp [mapList, *]

theorem si_swap {F β : Type} [Enum F] [Enum β] [Nonempty β] (put : F → β → F) (get : F → β → β)
    (h1 : ∀ f x, put (put f x) (get f x) = f) (h2 : ∀ f x, get (put f x) (get f x) = x) (g : F → Rat) :
    avg (fun x => avg fun f => g (put f x)) = avg g := by
  rw [avg_comm, ← avg_prod (fun p : F × β => g (put p.1 p.2))]
  have := avg_inj (fun p : F × β => (put p.1 p.2, get p.1 p.2)) (fun p q e => by
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only at e1 e2
    exact Prod.ext (by rw [← h1 p.1 p.2, e1, e2, h1]) (by rw [← h2 p.1 p.2, e1, e2, h2]))
    (fun p => g p.1)
  simp only at this
  rw [this, avg_prod]; simp

theorem si_set1 {α : Type} {n : Nat} (v : Vector α n) (a : Nat) (x : α) :
    (v.setIfInBounds a x).setIfInBounds a (v.getD a x) = v := by
  ext i hi
  by_cases h : a = i
  · subst h; simp [Vector.getD, hi]
  · simp [h]

theorem si_set2 {α : Type} {n : Nat} (v : Vector α n) (a : Nat) (x : α) :
    (v.setIfInBounds a x).getD a (v.getD a x) = x := by
  by_cases h : a < n
  · simp [Vector.getD, h]
  · simp [Vector.getD, h]

def siSplit : (n : Nat) → BitVec (128 * n) → List Block
  | 0, _ => []
  | n + 1, x => x.extractLsb' 0 128 :: siSplit n (x.extractLsb' 128 (128 * n))

theorem si_unifSet (s : List (Nat × Nat)) (G : List Block → Rat) :
    (Ctx.unifSet s).expect G = avg fun x : BitVec (128 * s.length) => G (siSplit _ x) := by
  induction s generalizing G with
  | nil => exact (avg_const _).symm
  | cons a s ih =>
    have := Reg.extract2 (m := 128 * (s.length + 1)) 0 128 128 (128 * s.length) (by omega) (by omega)
      fun p => G (p.1 :: siSplit _ p.2)
    refine Eq.trans ?_ this.symm
    rw [avg_prod]
    simp only [Ctx.unifSet, mapList, expect_bind, expect_pure, expect_bits]
    exact avg_congr fun b => ih fun bs => G (b :: bs)

theorem si_split_bit (n : Nat) (x : BitVec (128 * n)) (j i : Nat) (hi : i < 128) :
    ((siSplit n x).getD j 0).getLsbD i = x.getLsbD (128 * j + i) := by
  induction n generalizing j with
  | zero => simp [siSplit]
  | succ n ih =>
    cases j with
    | zero => simp [siSplit, hi]
    | succ j =>
      simp only [siSplit, List.getD_cons_succ, ih, BitVec.getLsbD_extractLsb']
      by_cases h : 128 * j + i < 128 * n
      · simp [h]; congr 1; omega
      · simp [h]; exact BitVec.getLsbD_of_ge _ _ (by omega)

namespace Ctx

theorem si_join_bit (m o : Nat) (b : List Block) (i : Nat) (hi : i < m) :
    (join m o b).getLsbD i = (b.getD (o + i / 128) 0).getLsbD (i % 128) := by
  simp only [join, joinBlocks, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, testBit_xorNat]
  rw [parity_single (k := i / 128) (by omega)]
  · simp only [Nat.testBit_shiftLeft, BitVec.getLsbD]
    have : i - 128 * (i / 128) = i % 128 := by omega
    simp [this]; intro; omega
  · intro j _ hj
    simp only [Nat.testBit_shiftLeft]
    by_cases h : 128 * j ≤ i
    · have := BitVec.getLsbD_of_ge (b.getD (o + j) 0) (i - 128 * j) (by omega)
      simp only [BitVec.getLsbD] at this
      rw [this]; simp
    · simp [h]

theorem si_join_split (m o n : Nat) (x : BitVec (128 * n)) :
    join m o (siSplit n x) = x.extractLsb' (128 * o) m := by
  apply bv_ext; intro i hi
  rw [si_join_bit _ _ _ _ hi, si_split_bit _ _ _ _ (by omega)]
  simp [hi]; congr 1; omega

theorem si_len (t m : Nat) : (prgSet t m).length = nblk m := by simp [prgSet]
theorem si_nblk (m : Nat) : m ≤ 128 * nblk m := by unfold nblk; omega

theorem si_one (s : List (Nat × Nat)) (m : Nat) (hs : nblk m ≤ s.length) (G : BitVec m → Rat) :
    (unifSet s).expect (fun b => G (join m 0 b)) = avg G := by
  rw [si_unifSet]; simp only [si_join_split]
  exact Reg.extract _ _ (by have := si_nblk m; omega) G

theorem si_two (s : List (Nat × Nat)) (m m' : Nat) (hs : nblk m + nblk m' ≤ s.length)
    (G : BitVec m → BitVec m' → Rat) :
    (unifSet s).expect (fun b => G (join m 0 b) (join m' (nblk m) b)) = avg fun x => avg (G x) := by
  rw [si_unifSet]; simp only [si_join_split]
  have := Reg.extract2 (m := 128 * s.length) (128 * 0) m (128 * nblk m) m'
    (by have := si_nblk m; omega) (by have := si_nblk m'; omega) fun p => G p.1 p.2
  rw [avg_prod] at this; exact this

theorem si_halves {m : Nat} (n n' : Nat) (h : n + n' ≤ m) (G : BitVec n → BitVec n' → Rat) :
    avg (fun s : BitVec m => G (s.extractLsb' 0 n) (s.extractLsb' n n')) = avg fun x => avg (G x) := by
  have := Reg.extract2 (m := m) 0 n n n' (by omega) h fun p => G p.1 p.2
  rw [avg_prod] at this; exact this

variable {C : Ctx}

theorem si_keys (a : Nat) (g : Fresh C → Rat) :
    avg (fun x => avg fun f : Fresh C => g { f with keys := f.keys.setIfInBounds a x }) = avg g := by
  have := si_swap (F := Fresh C) (β := C.Key) (fun f x => { f with keys := f.keys.setIfInBounds a x }) (fun f x => f.keys.getD a x)
    (fun f x => by simp only [si_set1]) (fun f x => si_set2 _ _ _) g
  exact this
theorem si_sds (a : Nat) (g : Fresh C → Rat) :
    avg (fun x => avg fun f : Fresh C => g { f with sds := f.sds.setIfInBounds a x }) = avg g := by
  have := si_swap (F := Fresh C) (β := C.Key) (fun f x => { f with sds := f.sds.setIfInBounds a x }) (fun f x => f.sds.getD a x)
    (fun f x => by simp only [si_set1]) (fun f x => si_set2 _ _ _) g
  exact this
theorem si_coms (a : Nat) (g : Fresh C → Rat) :
    avg (fun x => avg fun f : Fresh C => g { f with coms := f.coms.setIfInBounds a x }) = avg g := by
  have := si_swap (F := Fresh C) (β := C.Com) (fun f x => { f with coms := f.coms.setIfInBounds a x }) (fun f x => f.coms.getD a x)
    (fun f x => by simp only [si_set1]) (fun f x => si_set2 _ _ _) g
  exact this
theorem si_hid (a : Nat) (g : Fresh C → Rat) :
    avg (fun x => avg fun f : Fresh C => g { f with hid := f.hid.setIfInBounds a x }) = avg g := by
  have := si_swap (F := Fresh C) (β := C.Stream) (fun f x => { f with hid := f.hid.setIfInBounds a x }) (fun f x => f.hid.getD a x)
    (fun f x => by simp only [si_set1]) (fun f x => si_set2 _ _ _) g
  exact this
theorem si_uhi (g : Fresh C → Rat) :
    avg (fun x => avg fun f : Fresh C => g { f with uhi := x }) = avg g := by
  have := si_swap (F := Fresh C) (β := BitVec (10 * C.P.w)) (fun f x => { f with uhi := x })
    (fun f _ => f.uhi) (fun _ _ => rfl) (fun _ _ => rfl) g
  exact this

theorem si_keys2 (a b : Nat) (g : Fresh C → Rat) :
    avg (fun s : BitVec (2 * C.P.lam) => avg fun f : Fresh C =>
      g { f with keys := (f.keys.setIfInBounds a (s.extractLsb' 0 _)).setIfInBounds b
                           (s.extractLsb' C.P.lam _) }) = avg g := by
  rw [si_halves C.P.lam C.P.lam (by omega) fun x y => avg fun f : Fresh C =>
    g { f with keys := (f.keys.setIfInBounds a x).setIfInBounds b y }, avg_comm, ← si_keys b g]
  exact avg_congr fun y => si_keys a fun f => g { f with keys := f.keys.setIfInBounds b y }

theorem si_patch (h a : Nat) (uh) (g : Fresh C → Rat) :
    (unifSet (C.levelSet h a)).expect (fun b => avg fun f => g (C.patch h uh f (a, b))) = avg g := by
  by_cases h1 : h < C.D
  · by_cases ha : a = 0
    · simp only [patch, levelSet, h1, ha, ite_true]
      rw [si_two _ (2 * C.P.lam) (10 * C.P.w) (by simp [si_len]) fun s u => avg fun f : Fresh C =>
        g { f with keys := (f.keys.setIfInBounds (2 * 0 + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * 0 + 2)
                       (s.extractLsb' C.P.lam _), uhi := u }, avg_comm, ← si_uhi g]
      exact avg_congr fun u => si_keys2 _ _ fun f => g { f with uhi := u }
    · simp only [patch, levelSet, h1, ha, ite_true, ite_false]
      rw [si_one _ (2 * C.P.lam) (by simp [si_len]) fun s => avg fun f : Fresh C =>
        g { f with keys := (f.keys.setIfInBounds (2 * a + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * a + 2)
                       (s.extractLsb' C.P.lam _) }]
      exact si_keys2 _ _ g
  · by_cases h2 : h > C.D
    · simp only [patch, levelSet, h1, h2, ite_true, ite_false]
      rw [si_one _ C.P.lhat (by simp [si_len]) fun s => avg fun f : Fresh C =>
        g { f with hid := f.hid.setIfInBounds a s }]
      exact si_hid a g
    · cases hem : C.P.em
      · simp only [patch, levelSet, h1, h2, hem, ite_false, Bool.false_eq_true]
        rw [si_one _ (4 * C.P.lam) (by simp [si_len]) fun s => avg fun f : Fresh C =>
          g { f with sds := f.sds.setIfInBounds a (s.extractLsb' 0 C.P.lam)
                     coms := f.coms.setIfInBounds a ((C.leafHash uh (s.extractLsb' 0 C.P.lam)
                       (s.extractLsb' C.P.lam _)).setWidth _) }]
        rw [si_halves C.P.lam (3 * C.P.lam) (by omega) fun x y => avg fun f : Fresh C =>
          g { f with sds := f.sds.setIfInBounds a x
                     coms := f.coms.setIfInBounds a ((C.leafHash uh x y).setWidth _) }, ← si_sds a g]
        refine avg_congr fun x => ?_
        have hr : Reg fun y => (C.leafHash uh x y).setWidth C.P.ncom :=
          (Reg.setWidth (by simp [Params.ncom, hem])).comp (Reg.xor_left _)
        rw [hr fun c => avg fun f : Fresh C =>
          g { f with sds := f.sds.setIfInBounds a x, coms := f.coms.setIfInBounds a c }]
        exact si_coms a fun f => g { f with sds := f.sds.setIfInBounds a x }
      · simp only [patch, levelSet, h1, h2, hem, ite_false, ite_true]
        rw [si_two _ C.P.ncom C.P.lhat (by simp [si_len]) fun c y => avg fun f : Fresh C =>
          g { f with coms := f.coms.setIfInBounds a c, hid := f.hid.setIfInBounds a y }, ← si_coms a g]
        exact avg_congr fun c => si_hid a fun f => g { f with coms := f.coms.setIfInBounds a c }

theorem step_ideal (hP : ParamsOK C.P) (h : Nat) (δ : C.Chal) (uh) (g : Fresh C → Rat) :
    (mapList unifSet ((C.level h δ).map (C.levelSet h))).expect
      (fun bs => avg fun f => g (((C.level h δ).zip bs).foldl (C.patch h uh) f)) = avg g := by
  have _ := hP
  rw [si_mapList_map]
  exact si_fold _ _ (fun a g => si_patch h a uh g) _ g

end Ctx
end Faest
