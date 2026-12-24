import Refine.MoulinMajorityFull.Proof.ProgramRoundBoard3
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

def addsOf (p : List field.Fp) (lists : List ℕ) (l : List program.Claims) : List Fp :=
  l.flatMap fun r => (List.range r.len.val).map (addVal p lists r)
def LeftAt (L : List Fp) (A : ℕ → Fp) (q : ℕ) (left : List field.Fp) : Prop :=
  left.length = L.length ∧ (∀ z ∈ left, FpOk z) ∧
    ∀ n (hn : n < left.length), fpOf left[n] = if n < q then L.getD n 0 - A n else L.getD n 0

@[simp] theorem deref_mut_eq {T : Type} (W : secret.Wipe T) (s : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W s = ok (s, fun t => t) := rfl

theorem left_inner_spec (c' : program.Program) (ci : Usize) (r : program.Claims) (hr : c'.claims.val[ci.val]? = some r)
    (hok : RecOk (pts c') (c'.lists.val.map (·.val)) r) (hp : ∀ z ∈ pts c', FpOk z)
    (L : List Fp) (A : ℕ → Fp) (left : secret.Secret (alloc.vec.Vec field.Fp)) (p : Usize)
    (hA : ∀ k < r.len.val, A (p.val + k) = addVal (pts c') (c'.lists.val.map (·.val)) r k)
    (hL : LeftAt L A p.val (left : alloc.vec.Vec field.Fp).val)
    (hq : p.val + r.len.val ≤ (left : alloc.vec.Vec field.Fp).val.length) :
    Program.weigh_loop0_loop0 ⟨0#usize, UScalar.cast UScalarTy.Usize r.len⟩ c'.points c'.follows c'.received c'.signs c'.dealt
      c'.taken c'.wires c'.nodes c'.terms c'.inputs c'.maps c'.floor c'.lists c'.bounds c'.kept c'.claims c'.count c'.products
      c'.values c'.used left p ci ⦃ z => z.2.val = p.val + r.len.val ∧
        LeftAt L A (p.val + r.len.val) (z.1 : alloc.vec.Vec field.Fp).val ⦄ := by
  unfold program.Program.weigh_loop0_loop0
  have hlen : (UScalar.cast UScalarTy.Usize r.len).val = r.len.val := usize_of_u32 _
  obtain ⟨q1, -, -, q4⟩ := hok
  refine Loop.range_loop _ r.len.val (fun j (z : secret.Secret (alloc.vec.Vec field.Fp) × Usize) =>
      z.2.val = p.val + j ∧ LeftAt L A (p.val + j) (z.1 : alloc.vec.Vec field.Fp).val) _ _ _ hlen (by simp)
      ⟨by simp, by simpa using hL⟩ ?_ ?_
  · intro k it it' z hk e ⟨h1, h2, h3, h4⟩
    unfold program.Program.weigh_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    simp only [deref_eq, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    have hz2 : z.2.val < (z.1 : alloc.vec.Vec field.Fp).val.length := by rw [h1, h2, ← hL.1]; omega
    have hz2' : z.2.val < alloc.vec.Vec.length (z.1 : alloc.vec.Vec field.Fp) := hz2
    step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
    have hci : ci.val < c'.claims.val.length := by
      rcases hh : c'.claims.val[ci.val]? with _ | x
      · rw [hh] at hr; cases hr
      · exact (List.getElem?_eq_some_iff.1 hh).1
    have hrc : c'.claims.val[ci.val] = r := by rw [List.getElem?_eq_getElem hci] at hr; exact Option.some.inj hr
    have hci' : ci.val < alloc.vec.Vec.length c'.claims := hci
    step with alloc.vec.Vec.index_usize_spec as ⟨c1, hc1⟩
    rw [hrc] at hc1
    subst hc1
    have hkr : Reads (c'.lists.val.map (·.val)) c1.v k.val (k.val + 1) (pts c').length ∨ c1.v.len.val = 0 :=
      q4.imp (fun h t a b => h t (Nat.zero_le _) (by omega)) id
    step with added_spec c' c1 k q1 hkr hp as ⟨f1, hf1a, hf1b⟩
    have hfo : FpOk f := h3 f (by rw [hf]; exact List.getElem_mem _)
    step with fp_sub_spec as ⟨f2, hf2a, hf2b⟩
    simp only [deref_mut_eq, bind_tc_ok]
    step as ⟨x, back, hx, hback⟩
    step as ⟨place1, hp1⟩
    refine ⟨_, rfl, by rw [hp1, h1]; ring, ?_⟩
    rw [hback]
    have hset : (alloc.vec.Vec.set z.1 z.2 f2).val = (z.1 : alloc.vec.Vec field.Fp).val.set z.2.val f2 := by
      simp [alloc.vec.Vec.set]
    refine ⟨by rw [hset, List.length_set, h2], fun y hy => ?_, fun n hn => ?_⟩
    · rw [hset] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact h3 y hy
      · rw [hy]; exact hf2a
    · have hn' : n < (z.1 : alloc.vec.Vec field.Fp).val.length := by rw [hset, List.length_set] at hn; exact hn
      simp only [hset, List.getElem_set]
      split
      · next hnz =>
        rw [← hnz, hf2b, hf, hf1b, h4 _ hz2, if_neg (by omega), h1, ← hA _ hk, if_pos (by omega)]
      · next hnz =>
        rw [h4 n hn']
        have : n ≠ p.val + k.val := fun x => hnz (by rw [h1]; exact x.symm)
        by_cases hlt : n < p.val + k.val
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  · intro it z e ⟨h1, h2⟩
    unfold program.Program.weigh_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨z, rfl, h1, h2⟩

theorem adds_at (P : List field.Fp) (lists : List ℕ) : ∀ (l : List program.Claims) (j : ℕ) (hj : j < l.length)
    (k : ℕ), k < l[j].len.val → (addsOf P lists l).getD (((l.take j).map (·.len.val)).sum + k) 0 = addVal P lists l[j] k
  | [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | r :: l, 0, _, k, hk => by
    simp only [addsOf, List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by simpa using hk)]
    have hk' : k < r.len.val := hk
    simp [List.getElem?_range hk']
  | r :: l, j + 1, hj, k, hk => by
    have ih := adds_at P lists l j (by simpa using hj) k (by simpa using hk)
    simp only [addsOf, List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_map, List.length_range]
    rw [show r.len.val + ((List.take j l).map (·.len.val)).sum + k - r.len.val = ((List.take j l).map (·.len.val)).sum + k by omega]
    exact ih

theorem left_outer_spec (c' : program.Program) (hrec : ∀ r ∈ c'.claims.val, RecOk (pts c') (c'.lists.val.map (·.val)) r)
    (hp : ∀ z ∈ pts c', FpOk z) (L : List Fp) (left : secret.Secret (alloc.vec.Vec field.Fp))
    (hL : LeftAt L (fun g => (addsOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val).getD g 0) 0
      (left : alloc.vec.Vec field.Fp).val)
    (hlen : (left : alloc.vec.Vec field.Fp).val.length = (c'.claims.val.map (·.len.val)).sum) :
    Program.weigh_loop0 ⟨0#usize, alloc.vec.Vec.len c'.claims⟩ c'.points c'.follows c'.received c'.signs c'.dealt
      c'.taken c'.wires c'.nodes c'.terms c'.inputs c'.maps c'.floor c'.lists c'.bounds c'.kept c'.claims c'.count c'.products
      c'.values c'.used left 0#usize ⦃ z => LeftAt L (fun g => (addsOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val).getD g 0)
        (c'.claims.val.map (·.len.val)).sum (z : alloc.vec.Vec field.Fp).val ⦄ := by
  unfold program.Program.weigh_loop0
  refine Loop.range_loop _ c'.claims.val.length (fun j (z : secret.Secret (alloc.vec.Vec field.Fp) × Usize) =>
      z.2.val = ((c'.claims.val.take j).map (·.len.val)).sum ∧
      LeftAt L (fun g => (addsOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val).getD g 0) z.2.val
        (z.1 : alloc.vec.Vec field.Fp).val) _ _ _ (by simp) (by simp) ⟨by simp, by simpa using hL⟩ ?_ ?_
  · intro i it it' z hi e ⟨h1, h2⟩
    unfold program.Program.weigh_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    have hi' : i.val < alloc.vec.Vec.length c'.claims := hi
    step with alloc.vec.Vec.index_usize_spec as ⟨r, hr⟩
    simp only [Std.lift, bind_tc_ok]
    have hsplit : ((c'.claims.val.take (i.val + 1)).map (·.len.val)).sum =
        ((c'.claims.val.take i.val).map (·.len.val)).sum + c'.claims.val[i.val].len.val := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp only [Option.toList_some, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hle : ((c'.claims.val.take (i.val + 1)).map (·.len.val)).sum ≤ (c'.claims.val.map (·.len.val)).sum := by
      have := ((List.take_prefix (i.val + 1) c'.claims.val).map (·.len.val)).sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
      exact this
    have hzl : (z.1 : alloc.vec.Vec field.Fp).val.length = (c'.claims.val.map (·.len.val)).sum := by
      rw [h2.1, ← hL.1, hlen]
    have hq : z.2.val + r.len.val ≤ (z.1 : alloc.vec.Vec field.Fp).val.length := by
      rw [hzl, h1, hr, ← hsplit]; exact hle
    have hA : ∀ k < r.len.val, (addsOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val).getD (z.2.val + k) 0 =
        addVal (pts c') (c'.lists.val.map (·.val)) r k := by
      intro k hk
      rw [h1, hr]; rw [hr] at hk
      exact adds_at _ _ c'.claims.val i.val hi k hk
    have hri : c'.claims.val[i.val]? = some r := by rw [hr]; exact List.getElem?_eq_getElem hi
    step with left_inner_spec c' i r hri (hrec r (by rw [hr]; exact List.getElem_mem _)) hp L _ z.1 z.2 hA h2 hq as ⟨w, pl, hw1, hw2⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hw1, h1, hr, hsplit]
    · rw [hw1]; exact hw2
  · intro it z e ⟨h1, h2⟩
    unfold program.Program.weigh_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_length] at h1
    rw [← h1]; exact h2
end Refine.MoulinMajorityFull.Prog.Round
