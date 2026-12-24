import Faest.Proof.IdealGsManyNum
import Faest.Proof.TreeMuIdeal
import Faest.Proof.TreeMuReal
import Faest.Proof.TreeOpen
/-! Few roots have a given seed among the leaves of repetition 1. -/
namespace Faest.Ideal.Gs
open Prog hiding pure bind
namespace Many
variable {C : Ctx} {iv : BitVec 128} {sd : C.Key}

def leaves1 (C : Ctx) : List Nat := (List.range (C.P.N 1)).map (C.P.pos 1)

/-- With key `k` at node `β`, a leaf of repetition 1 below it has the seed `sd`. -/
def inX (C : Ctx) (iv : BitVec 128) (sd : C.Key) (β : Nat) (k : C.Key) : Bool :=
  if β < C.P.L - 1 then
    inX C iv sd (2 * β + 1) (C.childKey iv (2 * β + 1) k) || inX C iv sd (2 * β + 2) (C.childKey iv (2 * β + 2) k)
  else decide (β ∈ leaves1 C) && decide (seedOf C iv k = sd)
termination_by C.P.L - β

noncomputable def size (C : Ctx) (iv : BitVec 128) (sd : C.Key) (β : Nat) : Nat :=
  (Enum.elems : List C.Key).countP (inX C iv sd β)

theorem inX_root {r : C.Key} : ∀ β, β < 2 * C.P.L - 1 → inX C iv sd β ((C.fullKeys iv r).getD β 0) = true →
    inX C iv sd 0 ((C.fullKeys iv r).getD 0 0) = true := by
  intro β
  induction β using Nat.strongRecOn with
  | _ β ih =>
    intro hβ h
    by_cases h0 : β = 0
    · subst h0; exact h
    refine ih ((β - 1) / 2) (by omega) (by omega) ?_
    rw [Ctx.fullKeys_child iv r (by omega) hβ] at h
    rw [inX, ite_eq_left (by omega), Bool.or_eq_true]
    by_cases ho : β % 2 = 1
    · exact .inl (by rw [show 2 * ((β - 1) / 2) + 1 = β by omega]; exact h)
    · exact .inr (by rw [show 2 * ((β - 1) / 2) + 2 = β by omega]; exact h)

theorem inX_of_mem (hP : Ctx.ParamsOK C.P) {r : C.Key} (h : sd ∈ seeds C iv r) : inX C iv sd 0 r = true := by
  obtain ⟨j, hj, e⟩ := List.mem_map.1 h
  have ht := hP.tau_ge
  have h1 := Params.pos_lt hP (i := 1) (by omega) (List.mem_range.1 hj)
  have h2 := Params.pos_ge C.P 1 j
  have := inX_root (sd := sd) (r := r) _ h1 (by
    rw [inX, ite_eq_right (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.mem_map.2 ⟨j, hj, rfl⟩, e⟩)
  rwa [Ctx.fullKeys_zero hP] at this

/-- The ciphers agree at the tweaks from `β` to `L`. -/
def Same (C : Ctx) (iv : BitVec 128) (E E' : C.Ciph) (β : Nat) : Prop :=
  ∀ k t j, β ≤ t → t ≤ C.P.L → j < 32 → E.enc k (Ctx.ivAdd iv t j) = E'.enc k (Ctx.ivAdd iv t j)

theorem joinBlocks_congr {m : Nat} (hm : m ≤ 4096) {f g : Nat → Block} (h : ∀ j < 32, f j = g j) :
    Ctx.joinBlocks m f = Ctx.joinBlocks m g := by
  unfold Ctx.joinBlocks
  congr 1
  exact xorNat_congr fun j hj => by rw [h j (by omega)]

variable {E E' : C.Ciph} {β : Nat}

theorem Same.prg (h : Same C iv E E' β) (k) {t m} (h1 : β ≤ t) (h2 : t ≤ C.P.L) (hm : m ≤ 4096) :
    (C.withE E).prg k iv t m = (C.withE E').prg k iv t m := joinBlocks_congr hm fun j hj => h k t j h1 h2 hj

theorem Same.seedOf (hl : C.P.lam ≤ 256) (h : Same C iv E E' β) (hβ : β ≤ C.P.L) (k) :
    seedOf (C.withE E) iv k = seedOf (C.withE E') iv k := by
  unfold Gs.seedOf Ctx.leafCommit
  dsimp only
  split
  · rfl
  · dsimp only; rw [h.prg k (by omega) (by omega) (by omega)]

theorem Same.inX (hl : C.P.lam ≤ 256) (h : Same C iv E E' β) (hβ : β ≤ C.P.L) (γ : Nat) (hγ : β ≤ γ) (k) :
    inX (C.withE E) iv sd γ k = inX (C.withE E') iv sd γ k := by
  rw [Many.inX, Many.inX.eq_def (C.withE E')]
  dsimp only
  split
  · have e (δ) (hδ : (δ - 1) / 2 = γ) : (C.withE E).childKey iv δ k = (C.withE E').childKey iv δ k := by
      unfold Ctx.childKey; rw [hδ, h.prg k hγ (by omega) (by show 2 * C.P.lam ≤ _; omega)]
    rw [e _ (by omega), e _ (by omega), Same.inX hl h hβ _ (by omega), Same.inX hl h hβ (2 * γ + 2) (by omega)]
  · rw [h.seedOf hl hβ]; rfl
termination_by C.P.L - γ

theorem Same.size (hl : C.P.lam ≤ 256) (h : Same C iv E E' β) (hβ : β ≤ C.P.L) {γ : Nat} (hγ : β ≤ γ) :
    size (C.withE E) iv sd γ = size (C.withE E') iv sd γ := by
  unfold Many.size; congr 1; funext k; exact h.inX hl hβ γ hγ k

theorem Same.heavy (hl : C.P.lam ≤ 256) (h : Same C iv E E' β) (hβ : β ≤ C.P.L) :
    Heavy (C.withE E) iv sd = Heavy (C.withE E') iv sd := by
  have : (fun k => decide (Gs.seedOf (C.withE E) iv k = sd)) = fun k => decide (Gs.seedOf (C.withE E') iv k = sd) := by
    funext k; rw [h.seedOf hl hβ]
  unfold Heavy pre; rw [this]; rfl

def prod (f : Nat → Rat) : List Nat → Rat
  | [] => 1
  | a :: l => f a * prod f l

theorem prod_append (f) (l l' : List Nat) : prod f (l ++ l') = prod f l * prod f l' := by
  induction l with
  | nil => simp [prod]
  | cons a l ih => simp [prod, ih, Rat.mul_assoc]

theorem prod_congr {f g} {l : List Nat} (h : ∀ a ∈ l, f a = g a) : prod f l = prod g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [prod, prod, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem prod_nonneg {f} {l : List Nat} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ prod f l := by
  induction l with
  | nil => simp only [prod]; decide
  | cons a l ih => exact Rat.mul_nonneg (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem prod_le {f} {Z : Rat} {M : Nat} {p : Nat → Bool} {l : List Nat}
    (h : ∀ a ∈ l, 0 ≤ f a ∧ f a ≤ Z ^ if p a then M else 0) : prod f l ≤ Z ^ (l.countP p * M) := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    have h1 := h a (.head _)
    have h2 := ih fun b hb => h b (.tail _ hb)
    have h3 := prod_nonneg (f := f) fun b hb => (h b (.tail _ hb)).1
    have : (a :: l).countP p * M = (if p a then M else 0) + l.countP p * M := by
      rw [List.countP_cons]; split <;> simp [Nat.add_mul, Nat.add_comm]
    rw [this, rat_pow_add, prod]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1.2 h3)
      (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans h1.1 h1.2))

noncomputable def wgt (c : Nat) (C : Ctx) (iv : BitVec 128) (sd : C.Key) (γ : Nat) : Rat :=
  z c (Ctx.depth γ) ^ size C iv sd γ

/-- The moment over the nodes `β, …, 2β`. -/
noncomputable def G (c : Nat) (C : Ctx) (iv : BitVec 128) (sd : C.Key) (β : Nat) : Rat :=
  ind (¬Heavy C iv sd) * prod (wgt c C iv sd) (List.range' β (β + 1))

theorem depth_le {γ} (h : γ ≤ 2 * C.P.L - 2) : Ctx.depth γ ≤ C.D := Ctx.sr_depth_mono h

theorem halves (hl : C.P.lam ≤ 256) (p q : C.Key → Bool) :
    (mapList (fun _ => bits 128) (pts iv β) : Prog Sig.empty _).expect (fun l =>
      ind ((p ((Ctx.join (2 * C.P.lam) 0 l).extractLsb' 0 _) ||
        q ((Ctx.join (2 * C.P.lam) 0 l).extractLsb' C.P.lam _)) = true)) ≤
      (((Enum.elems : List C.Key).countP p + (Enum.elems : List C.Key).countP q : Nat) : Rat) / 2 ^ C.P.lam := by
  have e : (mapList (fun _ => bits 128) (pts iv β) : Prog Sig.empty _) =
      Ctx.unifSet ((List.range 32).map fun j => (β, j)) := by
    unfold pts Ctx.unifSet; rw [si_mapList_map, si_mapList_map]
  rw [e, Ctx.si_one _ _ (by rw [List.length_map, List.length_range]; unfold Ctx.nblk; omega)
    fun s => ind ((p (s.extractLsb' 0 _) || q (s.extractLsb' C.P.lam _)) = true),
    Ctx.si_halves _ _ (by omega) fun x y => ind ((p x || q y) = true)]
  refine Rat.le_trans (avg_mono (g := fun x => ind (p x = true) + avg fun y => ind (q y = true)) fun x => ?_) ?_
  · rw [← avg_const (α := C.Key) (ind (p x = true)), ← avg_add]
    exact avg_mono fun y => by rw [Bool.or_eq_true]; exact ind_or_le _ _
  · rw [avg_add, avg_const, avg_ind_countP, avg_ind_countP, card_bitVec, Rat.natCast_add, Rat.natCast_pow]
    simp only [Rat.div_def, Rat.add_mul]; exact Rat.le_refl

theorem mem_pts {t x} : x ∈ pts iv t ↔ ∃ j < 32, Ctx.ivAdd iv t j = x := by simp [pts]

theorem step {c} (hs : Steps c C.D) (hl : C.P.lam ≤ 256) (hL : (C.P.L + 1) * 32 ≤ 2 ^ 22) (hβ : β < C.P.L - 1) :
    icm (fun E : C.Ciph => G c (C.withE E) iv sd β) ≤ icm fun E : C.Ciph => G c (C.withE E) iv sd (β + 1) := by
  rw [← cexp_nil, ← cexp_nil]
  refine cexp_fix WF.nil ((Enum.elems : List C.Key).flatMap fun k =>
    ((List.range' (β + 1) (C.P.L - β)).flatMap (pts iv)).map fun x => (k, x)) fun t E₀ ht hU _ _ _ hE => ?_
  have same (E) (h : Agrees E t) : Same C iv E E₀ (β + 1) := fun k u j h1 h2 hj =>
    hE E h (k, _) (List.mem_flatMap.2 ⟨k, Enum.complete _, List.mem_map.2 ⟨_, List.mem_flatMap.2
      ⟨u, List.mem_range'_1.2 ⟨h1, by omega⟩, mem_pts.2 ⟨j, hj, rfl⟩⟩, rfl⟩⟩)
  have ent (e) (he : e ∈ t) : ∃ u, β < u ∧ u ≤ C.P.L ∧ e.x ∈ pts iv u := by
    obtain ⟨k, -, h⟩ := List.mem_flatMap.1 ((hU e he).resolve_left (by simp))
    obtain ⟨x, hx, h⟩ := List.mem_map.1 h
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
    have := List.mem_range'_1.1 hu
    exact ⟨u, by omega, by omega, (Prod.mk.inj h).2 ▸ hx⟩
  let R := ind (¬Heavy (C.withE E₀) iv sd) * prod (wgt c (C.withE E₀) iv sd) (List.range' (β + 1) β)
  let p := inX (C.withE E₀) iv sd (2 * β + 1)
  let q := inX (C.withE E₀) iv sd (2 * β + 2)
  let A (_ : C.Key) (l : List Block) : Bool := p ((Ctx.join (2 * C.P.lam) 0 l).extractLsb' 0 _) ||
    q ((Ctx.join (2 * C.P.lam) 0 l).extractLsb' C.P.lam _)
  have hd : Ctx.depth β ≤ C.D := depth_le (by omega)
  have hz (γ) (h : γ ≤ 2 * C.P.L - 2) : 1 ≤ z c (Ctx.depth γ) := (hs _ (depth_le h)).1
  have hR : 0 ≤ R := Rat.mul_nonneg (ind_nonneg _) (prod_nonneg fun a ha =>
    Rat.pow_nonneg (Rat.le_trans (by decide) (hz a (by have := List.mem_range'_1.1 ha; omega))))
  have rest (E) (h : Agrees E t) (l : List Nat) (hl' : ∀ a ∈ l, β + 1 ≤ a) :
      prod (wgt c (C.withE E) iv sd) l = prod (wgt c (C.withE E₀) iv sd) l :=
    prod_congr fun a ha => by unfold wgt; rw [(same E h).size hl (by omega) (hl' a ha)]
  have e1 : cexp t (fun E => G c (C.withE E) iv sd β) = R * cexp t fun E =>
      z c (Ctx.depth β) ^ (Enum.elems : List C.Key).countP fun k => A k ((pts iv β).map (E.enc k)) := by
    rw [← cexp_mul_left]
    refine cexp_congr fun E _ h => ?_
    have : size (C.withE E) iv sd β = (Enum.elems : List C.Key).countP fun k => A k ((pts iv β).map (E.enc k)) := by
      unfold size; congr 1; funext k
      have j : Ctx.join (2 * C.P.lam) 0 ((pts iv β).map (E.enc k)) = (C.withE E).prg k iv β (2 * C.P.lam) :=
        joinBlocks_congr (by omega) fun j hj => by simp [pts, List.getD_eq_getElem?_getD, hj]
      rw [inX, ite_eq_left hβ, (same E h).inX hl (by omega) _ (by omega), (same E h).inX hl (by omega) (2 * β + 2) (by omega)]
      simp only [A, j, Ctx.childKey]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show (2 * β + 1 - 1) / 2 = β by omega, show (2 * β + 2 - 1) / 2 = β by omega]
    rw [G, List.range'_succ, prod, rest E h _ (fun a ha => (List.mem_range'_1.1 ha).1), (same E h).heavy hl (by omega), wgt, this]
    simp only [R]; grind
  have e2 : cexp t (fun E => G c (C.withE E) iv sd (β + 1)) = R *
      z c (Ctx.depth β + 1) ^ ((Enum.elems : List C.Key).countP p + (Enum.elems : List C.Key).countP q) := by
    rw [← cexp_const ht (R * _)]
    refine cexp_congr fun E _ h => ?_
    have : List.range' (β + 1) (β + 1 + 1) = List.range' (β + 1) β ++ [2 * β + 1, 2 * β + 2] := by
      rw [List.range'_concat, List.range'_concat, List.append_assoc]
      simp only [Nat.one_mul, List.cons_append, List.nil_append]
      rw [show β + 1 + β = 2 * β + 1 by omega, show β + 1 + (β + 1) = 2 * β + 2 by omega]
    rw [G, rest E h _ (fun a ha => (List.mem_range'_1.1 ha).1), (same E h).heavy hl (by omega), this, prod_append,
      rat_pow_add]
    simp only [R, prod, wgt]
    rw [Ctx.sr_depth_parent (β := 2 * β + 1) (by omega), Ctx.sr_depth_parent (β := 2 * β + 2) (by omega),
      show (2 * β + 1 - 1) / 2 = β by omega, show (2 * β + 2 - 1) / 2 = β by omega, Rat.mul_one, Rat.mul_assoc]
    rfl
  rw [e1, e2]
  refine Rat.mul_le_mul_of_nonneg_left ?_ hR
  have len (l : List Nat) : (l.flatMap (pts iv)).length = l.length * 32 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]; simp [pts]
  have inj {u u' j j'} (h1 : u ≤ C.P.L) (h2 : u' ≤ C.P.L) (h3 : j < 32) (h4 : j' < 32)
      (h : Ctx.ivAdd iv u j = Ctx.ivAdd iv u' j') : u = u' ∧ j = j' :=
    pi_ivAdd_inj iv (by omega) (by omega) (by omega) (by omega) h
  refine Rat.le_trans (cexp_moment ht (P := (List.range (C.P.L + 1)).flatMap (pts iv)) (m := 2 ^ 22) (fun e he => ?_)
    (by rw [len, List.length_range]; exact hL) (by decide) (Q := pts iv β) ?_ (fun x hx => ?_) (fun e he hx => ?_) A
    (hz β (by omega)) fun _ => halves hl p q) ?_
  · obtain ⟨u, -, h, hx⟩ := ent e he
    exact List.mem_flatMap.2 ⟨u, List.mem_range.2 (by omega), hx⟩
  · refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun h1 h2 hne h => hne ?_)
    exact (inj (by omega) (by omega) (List.mem_range.1 h1) (List.mem_range.1 h2) h).2
  · exact List.mem_flatMap.2 ⟨β, List.mem_range.2 (by omega), hx⟩
  · obtain ⟨u, h1, h2, hx'⟩ := ent e he
    obtain ⟨j, hj, a⟩ := mem_pts.1 hx
    obtain ⟨j', hj', a'⟩ := mem_pts.1 hx'
    have := (inj (by omega) h2 hj hj' (a.trans a'.symm)).1
    omega
  · rw [show (pts iv β).length = 32 by simp [pts]]
    exact level hs hd (Rat.pow_nonneg (by decide +kernel)) slack _ _

theorem chain {c} (hs : Steps c C.D) (hl : C.P.lam ≤ 256) (hL : (C.P.L + 1) * 32 ≤ 2 ^ 22) (β) (hβ : β ≤ C.P.L - 1) :
    icm (fun E : C.Ciph => G c (C.withE E) iv sd 0) ≤ icm fun E : C.Ciph => G c (C.withE E) iv sd β := by
  induction β with
  | zero => exact Rat.le_refl
  | succ β ih => exact Rat.le_trans (ih (by omega)) (step hs hl hL (by omega))

theorem G_last {c} (hs : Steps c C.D) (hL : 2 ≤ C.P.L) : G c C iv sd (C.P.L - 1) ≤ z c C.D ^ (C.P.N 1 * mult C) := by
  have hZ := (hs _ (Nat.le_refl _)).1
  by_cases h : Heavy C iv sd
  · rw [G, ind_false (not_not_intro h), Rat.zero_mul]; exact Rat.pow_nonneg (by grind)
  rw [G, ind_true h, Rat.one_mul]
  refine Rat.le_trans (prod_le (Z := z c C.D) (M := mult C) (p := fun a => a ∈ leaves1 C) fun a ha => ?_)
    (pi_pow_mono hZ (Nat.mul_le_mul_right _ ?_))
  · have ha := List.mem_range'_1.1 ha
    obtain ⟨h1, h2, -⟩ := hs _ (depth_le (C := C) (γ := a) (by omega))
    refine ⟨Rat.pow_nonneg (by grind), Rat.le_trans (pow_le_pow_of_le (by grind) h2 _) (pi_pow_mono hZ ?_)⟩
    have e : inX C iv sd a = fun k => decide (a ∈ leaves1 C) && decide (seedOf C iv k = sd) := by
      funext k; rw [inX, ite_eq_right (by omega)]
    unfold size; rw [e]
    split
    · rename_i hm; simp only [hm, Bool.true_and]; exact Nat.le_of_not_lt h
    · rename_i hm; simp [hm]
  · have := lsum_ind_le_length (s := leaves1 C) (List.nodup_range' (s := C.P.L - 1) (n := C.P.L - 1 + 1))
      (p := fun a => decide (a ∈ leaves1 C) = true) fun a _ h => of_decide_eq_true h
    rw [lsum_ind_eq_countP] at this
    simpa [leaves1] using Rat.natCast_le_natCast.1 this

theorem G_zero {c K} (hs : Steps c C.D) (hP : Ctx.ParamsOK C.P) : z c 0 ^ (K + 1) * ind (Many C iv K sd) ≤ G c C iv sd 0 := by
  have hZ := (hs 0 (Nat.zero_le _)).1
  have e : G c C iv sd 0 = ind (¬Heavy C iv sd) * z c 0 ^ size C iv sd 0 := by
    show _ * (_ * 1) = _; rw [Rat.mul_one]; rfl
  by_cases h : Many C iv K sd
  · rw [e, ind_true h, ind_true h.1, Rat.mul_one, Rat.one_mul]
    exact pi_pow_mono hZ (Nat.le_trans h.2 (List.countP_mono_left fun r _ hr => inX_of_mem hP (of_decide_eq_true hr)))
  · rw [e, ind_false h, Rat.mul_zero]; exact Rat.mul_nonneg (ind_nonneg _) (Rat.pow_nonneg (by grind))

theorem cancel {x Z N : Rat} (hZ : 0 < Z) (hN : 0 < N) (h : Z * x * N ≤ Z) : x ≤ 1 / N := by
  have : x * N ≤ 1 := Rat.le_of_mul_le_mul_left (by rw [Rat.mul_one, ← Rat.mul_assoc]; exact h) hZ
  have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.2 hN))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hN), Rat.mul_one] at this

theorem paramsOK (s : ParamSet) : Ctx.ParamsOK s.params := by cases s <;> constructor <;> decide +kernel

end Many
open Many
variable (s : ParamSet) (T : Tables s.params) (b : Bool) (iv : BitVec 128)

theorem many_bound (sd : BitVec s.params.lam) :
    icm (fun E => ind (Many ((faest s T b).withE E) iv (most s) sd)) ≤ 1 / 2 ^ (2 * s.params.lam + 130) := by
  have hP := paramsOK s
  obtain ⟨h1, h2, h3, -⟩ := sizes s
  have hs : Steps (start s) (faest s T b).D := steps s
  have a := chain (C := faest s T b) (iv := iv) (sd := sd) hs h2 h1 _ (Nat.le_refl _)
  have a0 := expect_mono (idealCipher s.params.lam 128) fun E =>
    G_zero (C := (faest s T b).withE E) (iv := iv) (sd := sd) (K := most s) hs hP
  have a1 := expect_le (idealCipher s.params.lam 128)
    (c := z (start s) (depthOf s) ^ (s.params.N 1 * if s.params.em then 1 else 128)) fun E =>
    G_last (C := (faest s T b).withE E) (iv := iv) (sd := sd) hs h3
  rw [expect_mul_left] at a0
  have a2 := Rat.le_trans a0 (Rat.le_trans a a1)
  have a3 := last s
  have hZ : 0 < z (start s) 0 ^ (most s + 1) := Rat.pow_pos (by have := (hs 0 (Nat.zero_le _)).1; grind)
  have hN : (0 : Rat) < 2 ^ (2 * s.params.lam + 130) := Rat.pow_pos (by decide)
  have a4 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a2 (Rat.le_of_lt hN)) a3
  exact cancel hZ hN a4

end Faest.Ideal.Gs
