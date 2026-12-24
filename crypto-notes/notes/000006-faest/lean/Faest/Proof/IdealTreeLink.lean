import Faest.Proof.IdealTreeDefs
import Faest.Proof.IdealLink
/-! The program of `IdealTreeDefs` is the tree oracle in both worlds. -/
namespace Faest.Ideal.Tree
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx}

def body (δ : C.Chal) (ivpre iv : Block) (uh : BitVec (3 * C.P.lam)) : Prog (ChalSig C.P.lam) (TreeOut C) :=
  C.fresh.bind fun f => (grow C δ iv uh (items C δ) f).bind fun f => .pure (outOf C δ ivpre f)

def treeG (C : Ctx) : Link.Oracle C C.TreeSig
  | .ro q => (ask (S := C.O) q).bind fun a => .pure (.pure a)
  | .tree mu δ => (bits 128).bind fun ivpre => (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv =>
      (C.uhash iv).bind fun uh => .pure (body δ ivpre iv uh)

theorem hOf_treeG (H : HFun C) : Link.hOf (treeG C) H = treeH C H := by
  funext q c
  cases q with
  | ro q =>
    simp only [Link.hOf, treeG, treeH, simulate_bind, simulate_pure, pi_embed_bind, pi_embed_pure,
      bind_assoc', pure_bind']
    exact (bind_pure' _).trans (congrArg Prog.embed (simulate_ask (S := C.O) (Link.eager H) q c))
  | tree mu δ =>
    simp only [Link.hOf, treeG, treeH, simulate_bind, simulate_bits, simulate_pure, pi_embed_bind, pi_embed_pure,
      bind_assoc', pure_bind', body, eager]
    rfl

theorem unif_pts (iv : Block) (s : List (Nat × Nat)) : drawUnif (pts iv s) = unifSet s := si_mapList_map _ _ _

theorem grow_unif (δ iv uh) (l : List (Nat × Nat)) (g : Fresh C → Rat) :
    avg (fun f => ((grow C δ iv uh l f).lift (S := ChalSig C.P.lam) fun c => drawUnif c.2).expect g) = avg g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [grow, lift_query, expect_bind, unif_pts]
    rw [← expect_avg_comm, si_patch a.1 a.2 uh fun f =>
      ((grow C δ iv uh l f).lift (S := ChalSig C.P.lam) fun c => drawUnif c.2).expect g, ih]

theorem link_unif (hP : ParamsOK C.P) (B : C.Adv C.TreeSig Bool) :
    C.icmProb B (fun _ => C.treeIdeal) = avg fun H => pWith (fun _ => plain (treeH C H) drawUnif) B [] := by
  simp only [← hOf_treeG]
  rw [← Link.link_plain]
  refine Eq.trans (b := C.icmProb B fun _ => C.hybHandler C.nh) (by simp only [icmProb, hyb_last hP])
    (Link.icmProb_congr (fun E q c f => ?_) B).symm
  cases q with
  | ro q => simp only [Link.oracle, treeG, hybHandler, bind_assoc', pure_bind', lift_pure, pi_embed_pure, bind_pure']
  | tree mu δ =>
    simp only [Link.oracle, treeG, hybHandler, wp_bind, wp_bits, wp_pure, wp_embed, wp_fresh, hybOut_last, body, lift_bind,
      lift_fresh, expect_bind, lift_pure, expect_pure, isUnif_fresh C _]
    congr 1; funext r; congr 1; funext r; congr 1; funext u
    exact grow_unif δ _ _ _ fun x => f (outOf C δ _ x, u.2)

/-! The real world -/

def step (C : Ctx) (δ : C.Chal) (iv : Block) (uh : BitVec (3 * C.P.lam)) (f : Fresh C) (it : Nat × Nat) : Fresh C :=
  C.patch it.1 uh f (it.2, C.realBlocks iv (keyAt C δ it f) (C.levelSet it.1 it.2))

theorem keyAt_patch {δ : C.Chal} {h a b : Nat} (ha : a ∈ C.level h δ) (hb : b ∈ C.level h δ) (uh bs) (f : Fresh C) :
    keyAt C δ (h, b) (C.patch h uh f (a, bs)) = keyAt C δ (h, b) f := by
  unfold keyAt patch
  by_cases h1 : h < C.D
  · have a1 := (sr_mem_level_lt h1 δ a).1 ha
    have b1 := (sr_mem_level_lt h1 δ b).1 hb
    have d1 := sr_depth_parent (β := 2 * a + 1) (by omega)
    have d2 := sr_depth_parent (β := 2 * a + 2) (by omega)
    rw [show (2 * a + 1 - 1) / 2 = a by omega] at d1
    rw [show (2 * a + 2 - 1) / 2 = a by omega] at d2
    simp only [ite_eq_left h1, sr_vec_getD_set]
    rw [ite_eq_right, ite_eq_right]
    · rintro ⟨rfl, -⟩; omega
    · rintro ⟨rfl, -⟩; omega
  · simp only [ite_eq_right h1]
    by_cases h2 : h > C.D
    · simp only [ite_eq_left h2]
    · simp only [ite_eq_right h2]; split <;> rfl

theorem set_getD {α : Type} {n : Nat} (v : Vector α n) (a : Nat) (d : α) : v.setIfInBounds a (v.getD a d) = v := by
  ext i hi
  rw [Vector.getElem_setIfInBounds]
  split
  · subst i; simp [Vector.getD, hi]
  · rfl

theorem plant_self (δ : C.Chal) (h a : Nat) (f : Fresh C) : C.plant h δ f (a, keyAt C δ (h, a) f) = f := by
  unfold plant keyAt
  split
  · simp only [set_getD]
  split <;> simp only [set_getD]

theorem fold_level {δ : C.Chal} {h : Nat} (iv uh) (f0 : Fresh C) (l : List Nat) (hl : ∀ a ∈ l, a ∈ C.level h δ)
    (f : Fresh C) (hf : ∀ b ∈ C.level h δ, keyAt C δ (h, b) f = keyAt C δ (h, b) f0) :
    (l.map fun a => (h, a)).foldl (step C δ iv uh) f = l.foldl (srPatch h iv uh fun a => keyAt C δ (h, a) f0) f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (.head _)
    simp only [List.map_cons, List.foldl_cons]
    have e : step C δ iv uh f (h, a) = srPatch h iv uh (fun a => keyAt C δ (h, a) f0) f a := by
      simp only [step, srPatch, hf a ha]
    rw [e]
    exact ih (fun b hb => hl b (.tail _ hb)) _ fun b hb => (keyAt_patch ha hb _ _ _).trans (hf b hb)

theorem level_real (hP : ParamsOK C.P) {h : Nat} (hh : h < C.nh) (δ ivpre iv uh) (f : Fresh C) :
    C.hybOut (h + 1) δ ivpre iv uh (((C.level h δ).map fun a => (h, a)).foldl (step C δ iv uh) f) =
      C.hybOut h δ ivpre iv uh f := by
  have e : (C.level h δ).foldl (srPlant h δ fun a => keyAt C δ (h, a) f) f = f := by
    generalize C.level h δ = l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, srPlant, plant_self, ih]
  rw [fold_level iv uh f _ (fun _ h => h) f fun _ _ => rfl]
  refine Eq.trans ?_ (congrArg _ e)
  rcases Nat.lt_trichotomy h C.D with c | c | c
  · exact point_lt hP c ivpre f
  · subst c; exact point_eq hP ivpre f
  · exact point_gt c hh (by unfold nh at *; split <;> omega) ivpre f

theorem all_real (hP : ParamsOK C.P) (δ ivpre iv uh) (f : Fresh C) :
    outOf C δ ivpre ((items C δ).foldl (step C δ iv uh) f) = C.hybOut 0 δ ivpre iv uh f := by
  have : ∀ n ≤ C.nh, C.hybOut n δ ivpre iv uh
      (((List.range n).flatMap fun h => (C.level h δ).map fun a => (h, a)).foldl (step C δ iv uh) f) =
      C.hybOut 0 δ ivpre iv uh f := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.foldl_append, ← ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact level_real hP hn ..
  exact (hybOut_last ..).symm.trans (this _ (Nat.le_refl _))

def up (E : C.Ciph) (f : Fresh C) : Fresh (C.withE E) := ⟨f.1, f.2, f.3, f.4, f.5⟩
def down (E : C.Ciph) (o : TreeOut (C.withE E)) : TreeOut C := ⟨o.1, o.2, o.3, o.4, o.5⟩

theorem up_patch (E : C.Ciph) (h uh ab) (f : Fresh C) : up E (C.patch h uh f ab) = (C.withE E).patch h uh (up E f) ab := by
  have e : (C.withE E).D = C.D := rfl
  unfold patch
  simp only [e]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem grow_real (E : C.Ciph) (δ iv uh) (l : List (Nat × Nat)) (f : Fresh C) : ∃ f',
    (grow C δ iv uh l f).lift (S := ChalSig C.P.lam) (Link.realAns E) = .pure f' ∧
      up E f' = l.foldl (step (C.withE E) δ iv uh) (up E f) := by
  induction l generalizing f with
  | nil => exact ⟨f, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨f', h1, h2⟩ := ih (C.patch a.1 uh f
      (a.2, (pts iv (C.levelSet a.1 a.2)).map (E.enc (keyAt C δ a f))))
    refine ⟨f', h1, h2.trans ?_⟩
    rw [List.foldl_cons, up_patch, pts, List.map_map]
    rfl

theorem link_real (hP : ParamsOK C.P) (B : C.Adv C.TreeSig Bool) :
    C.icmProb B C.treeRealE = avg fun H => pWith (real (treeH C H)) B [] := by
  simp only [← hOf_treeG]
  rw [← Link.link_real]
  refine Link.icmProb_congr (fun E q c f => ?_) B
  cases q with
  | ro q =>
    simp only [Link.oracle, treeG, treeRealE, treeReal, bind_assoc', pure_bind', lift_pure, pi_embed_pure, bind_pure']
  | tree mu δ =>
    have hb (ivpre iv uh) (g : TreeOut C → Rat) :
        ((body δ ivpre iv uh).lift (S := ChalSig C.P.lam) (Link.realAns E)).expect g =
          avg fun f => g (down E ((C.withE E).hybOut 0 δ ivpre iv uh (up E f))) := by
      simp only [body, lift_bind, lift_fresh, expect_bind, isUnif_fresh C _]
      refine avg_congr fun f => ?_
      obtain ⟨f', h1, h2⟩ := grow_real E δ iv uh (items C δ) f
      rw [h1, ← all_real (C := C.withE E) hP]
      exact congrArg g (congrArg (fun x => down E (outOf (C.withE E) δ ivpre x)) h2)
    simp only [Link.oracle, treeG, treeRealE, treeReal, Bind.bind, Pure.pure, wp_bind, wp_bits, wp_pure, wp_embed, hb,
      hybOut_zero (C := C.withE E) hP]
    refine avg_congr fun ivpre => ?_
    rw [← wp_avg_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [← wp_avg_comm]
    refine congrArg _ (funext fun r' => ?_)
    rw [avg_fresh]
    have hL := Params.L_ge hP
    have ht := hP.tau_ge
    simp only [up, avg_const]
    exact (avg_head (α := C.Key) (n := 2 * C.P.L - 1) (by omega) 0 fun k => f (down E
      { ivpre := ivpre
        nodes := (C.revealed δ).map fun α => ((C.withE E).fullKeys r.1 k).getD α 0
        uhi := (C.withE E).prg k r.1 (2 ^ 31 - 1) _
        coms := Vector.ofFn fun i => ((C.withE E).leafCommit r'.1 r.1 i
          (((C.withE E).fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).2
        hid := Vector.ofFn fun i => (C.withE E).stream r.1 i ((C.withE E).leafCommit r'.1 r.1 i
          (((C.withE E).fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).1 }, r'.2)).symm

end Faest.Ideal.Tree
