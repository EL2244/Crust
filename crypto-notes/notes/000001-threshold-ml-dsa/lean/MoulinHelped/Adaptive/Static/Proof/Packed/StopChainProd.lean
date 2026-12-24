-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopChainProd`.
import MoulinHelped.Adaptive.Static.Proof.Check.Affine
import MoulinHelped.Adaptive.Static.Proof.Packed.StopChainBase
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Check.Aff
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt.Chn
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums Affine)
open MoulinMajority.Check.Aff
variable {G : Setup} {t : Task G} {y : Course}

abbrev Both := Dealt × (ℕ → Kp)
def firstW (t : Task G) (y : Course) (z : Both) : InnerProduct :=
  let n := (y.l.map (·.pairs.length)).sum; let w := claim1 z.1 (y.l.map fun x => ((x.pairs, x.l), 0)) y.r₀.1
  ⟨(c₁ t y z.1 0).x, fun e => if e < n then w.y e else if e = n then 1 else if e ≤ n + polysPerUnit t then z.2 (e - n - 1) else 0, 0⟩
def lastW (t : Task G) (y : Course) (z : Both) : InnerProduct :=
  (plan t).fourth.folded (((plan t).second.folded (firstW t y z) 0 0 y.r₁).cons (ch t z.1 false 0) (ch t z.1 false 8)) 0 0 y.r₂
theorem c₁_eq (v : Dealt) (x : ℕ) : c₁ t y v x = firstW t y (v, fun e => mixWeight t y.r₀.1 y.σ e x) := by
  rfl
theorem c₅_eq (v : Dealt) (x : ℕ) : c₅ t y v x = lastW t y (v, fun e => mixWeight t y.r₀.1 y.σ e x) := by
  rw [c₅, c₃, c₁_eq, lastW]
theorem aff_fst {N : Type} [AddCommGroup N] [Module Fp N] {f : Dealt → N} (h : Check.Affine f) : Check.Affine fun z : Both => f z.1 := by
  obtain ⟨L, c, e⟩ := h
  exact ⟨L ∘ₗ LinearMap.fst Fp _ _, c, fun z => e z.1⟩
theorem aff_snd (n : ℕ) : Check.Affine fun z : Both => z.2 n :=
  ⟨LinearMap.proj (R := Fp) (φ := fun _ : ℕ => Kp) n ∘ₗ LinearMap.snd Fp Dealt (ℕ → Kp), 0, fun _ => (add_zero _).symm⟩
theorem aff_neg {M N : Type} [AddCommGroup M] [Module Fp M] [AddCommGroup N] [Module Fp N] {f : M → N} (h : Check.Affine f) :
    Check.Affine fun z => -f z := by simpa using sub (const (0 : N)) h
theorem ch_affine (b : Bool) (n : ℕ) : Check.Affine fun v : Dealt => ch t v b n :=
  Aff.map (Aff.pi fun c : Fin 8 => read_affine (cell b (top t b + n + c))) ofCoords.toLinearMap
def XY {M : Type} [AddCommGroup M] [Module Fp M] (C : M → InnerProduct) : Prop :=
  (∀ n, Check.Affine fun z => (C z).x n) ∧ ∀ n, Check.Affine fun z => (C z).y n
theorem XY.folded {M : Type} [AddCommGroup M] [Module Fp M] {C : M → InnerProduct} (h : XY C) (R : Fold)
    (r : Kp) : XY fun z => R.folded (C z) 0 0 r :=
  ⟨fun _ => Aff.ite _ (thru _ _ (fun _ => h.1 _) r) (const 0),
    fun _ => Aff.ite _ (thru _ _ (fun _ => h.2 _) r) (const 0)⟩
theorem smul_affine (h : Affine) (r : Kp) : Check.Affine fun v : Dealt => read v h • r :=
  Aff.map (read_affine h) (LinearMap.toSpanSingleton Fp Kp r)
theorem firstW_xy : XY (firstW t y) := by
  have w := claim1_affine (y.l.map fun x => ((x.pairs, x.l), 0)) y.r₀.1
  refine ⟨fun e => aff_fst (f := fun v => (c₁ t y v 0).x e) ?_, fun e => ?_⟩
  · have m (u : ℕ) : Check.Affine fun v : Dealt => read v (mixed t (polysPerUnit t * u + e - (y.l.map (·.pairs.length)).sum - 1)) •
        y.r₀.1 ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) := smul_affine _ _
    simp only [c₁, packedPart]
    split_ifs
    exacts [w.1 e, aff_neg w.2.2, aff_neg (sum _ fun u _ => m u), const 0]
  · simp only [firstW]
    split_ifs
    exacts [aff_fst (w.2.1 e), const 1, aff_snd _, const 0]
theorem lastW_xy : XY (lastW t y) := by
  have h := (firstW_xy (t := t) (y := y)).folded (plan t).second y.r₁
  exact XY.folded ⟨fun | 0 => aff_fst (ch_affine false 0) | n + 1 => h.1 n, fun | 0 => aff_fst (ch_affine false 8) | n + 1 => h.2 n⟩ _ _

theorem c₅'_affine : ClaimAffine (c₅' t y) := by
  have w := claim1_affine y.l' y.r₀.1
  have h : ClaimAffine (c₁' t y) := ⟨fun e => mul _ (w.1 e), w.2.1, add (mul _ w.2.2) (list_sum _ fun _ => sum _ fun s _ =>
    smul_affine _ _)⟩
  exact folded_affine _ (cons_affine (folded_affine _ h (fun _ => ch_affine true _) y.τ₂ y.r₁) (ch_affine true _)
    (ch_affine true _)) (fun _ => ch_affine true _) y.τ₄ y.r₂

theorem weighed_congr {a a' : Affine → Fp} {l : List OpenedRelation} (h : ∀ x ∈ l, a' x.1.2 = a x.1.2 ∧ ∀ p ∈ x.1.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2)
    (r : Kp) : combined a' r l = combined a r l := by
  have hp {n : ℕ} {z : ℕ × Affine × Affine} (e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? = some z) :
      a' z.2.1 = a z.2.1 ∧ a' z.2.2 = a z.2.2 := by
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact (h x.1 (List.fst_mem_of_mem_zipIdx hx)).2 p hp
  simp only [combined, InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, congrArg List.sum (List.map_congr_left fun x hx => ?_)⟩
  · cases e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).1]
  · cases e : (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).2]
  · rw [(h x.1 (List.fst_mem_of_mem_zipIdx hx)).1]
variable (hl : Lists t y) {v v' : Dealt}
include hl
theorem c₅_plain (h : v' false = v false) (x : ℕ) : c₅ t y v' x = c₅ t y v x := by
  have p {n : ℕ} {z : Affine} (hz : Plain t n z) : read v' z = read v z := hz v v' fun e _ _ => congrFun h e
  have w := weighed_congr (a := read v) (a' := read v') (l := y.l.map fun x => ((x.pairs, x.l), 0)) (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact ⟨p (hl.reads.1 z hz).1, fun q hq => ⟨p ((hl.reads.1 z hz).2.2 q hq).1, p ((hl.reads.1 z hz).2.2 q hq).2⟩⟩) y.r₀.1
  have m (n : ℕ) : read v' (mixed t n) = read v (mixed t n) := by
    show v' false _ + v' false _ = v false _ + v false _
    rw [h]
  have e : c₁ t y v' x = c₁ t y v x := by simp only [c₁, packedPart, w, m]
  simp only [c₅, c₃, e, ch, h]
theorem c₅'_kept (h : v' true = v true) : c₅' t y v' = c₅' t y v := by
  have p {n : ℕ} {z : Affine} (hz : KeptOnly t n z) : read v' z = read v z := hz v v' fun e _ _ => congrFun h e
  have w := weighed_congr (a := read v) (a' := read v') (l := y.l') (fun x hx =>
    ⟨p (hl.reads.2 x hx).1, fun q hq => ⟨p ((hl.reads.2 x hx).2 q hq).1, p ((hl.reads.2 x hx).2 q hq).2⟩⟩) y.r₀.1
  have e : c₁' t y v' = c₁' t y v := by
    simp only [c₁', plainPart, w]
    congr 3
    refine List.map_congr_left fun x hx => sum_congr rfl fun s hs => ?_
    rw [p ((hl.reads.1 x.1 (List.fst_mem_of_mem_zipIdx hx)).2.1 s (mem_range.1 hs))]
  have c (n : ℕ) : ch t v' true n = ch t v true n := by simp only [ch, h]
  have m2 : mask2 t v' = mask2 t v := funext fun _ => c _
  have m4 : mask4 t v' = mask4 t v := funext fun _ => c _
  simp only [c₅', c₃', e, c, m2, m4]

variable (ho : Ok t) (hS : Sized t) (x : Bool → Party G → Vals)
include ho hS
omit hl hS in
theorem core_on (b : Bool) : core t b ⊆ G.members t.committee := fun _ hj => ho.task.1 (seats_old (core_sub hj).1)
omit hl in
theorem core_one (b : Bool) (e : ℕ) : ∑ a ∈ core t b, (weight G.point (core t b) a e).1 = 1 :=
  weights_one ho.setup (core_on ho b) (card_pos.1 (by rw [core_card ho.setup ho.task hS]; omega)) e
omit hl in
theorem omega_through (r σ : Kp) (i e : ℕ) :
    ∑ a ∈ core t false, (weight G.point (core t false) a e).1 • mixWeight t r σ i (G.point a) = mixWeight t r σ i e := by
  simp only [mixWeight, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_smul]
  congr 1
  have hd : Deg (degree t false) (weight slotAt (range t.slots) s) := (weight_deg slotAt hs).mono (by
    have := hS.sizes.1
    simp only [degree, deg, card_range, Bool.false_eq_true, if_false]; omega)
  have h := through_deg (inj ho.setup (core_on ho false)) (fun a _ => (ho.setup.1 a).2)
    (core_card ho.setup ho.task hS false).ge hd e
  simpa [MoulinMajority.through, Prod.fst_sum] using congrArg Prod.fst h
theorem c₅_slot {s : ℕ} (hs : s < t.slots) : let w (a : Party G) := (weight G.point (core t false) a (slotAt s)).1
    let c (a : Party G) := c₅ t y (fun b n => (x b a n).1) (G.point a); let c₀ := c₅ t y (atSlot t (values t x) s) (slotAt s)
    ∑ a ∈ core t false, w a • (c a).x 0 = c₀.x 0 ∧ ∑ a ∈ core t false, w a • (c a).y 0 = c₀.y 0 := by
  intro w c c₀
  let z (a : Party G) : Both := (fun b n => (x b a n).1, fun e => mixWeight t y.r₀.1 y.σ e (G.point a))
  have one := core_one ho hS false (slotAt s)
  have e : c₀ = lastW t y (∑ a ∈ core t false, w a • z a) := by
    have h2 : (∑ a ∈ core t false, w a • z a).2 = fun e => mixWeight t y.r₀.1 y.σ e (slotAt s) := by
      funext e
      rw [← omega_through ho hS, Prod.snd_sum, Finset.sum_apply]
      rfl
    have h1 : (∑ a ∈ core t false, w a • z a).1 false = atSlot t (values t x) s false := by
      funext n
      have k0 : 0 < t.slots := by omega
      simp only [atSlot, values, Bool.false_eq_true, if_false, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div k0,
        Nat.div_eq_of_lt hs, add_zero, through_fst, Prod.fst_sum, Finset.sum_apply]
      rfl
    generalize (∑ a ∈ core t false, w a • z a) = Z at h1 h2
    obtain ⟨Z₁, Z₂⟩ := Z
    subst h2
    rw [← c₅_eq, c₅_plain hl h1]
  rw [e, (lastW_xy.1 0).comb _ w one z, (lastW_xy.2 0).comb _ w one z]
  simp only [c, c₅_eq, z, and_self]
theorem c₅'_total : let w (a : Party G) := (weight G.point (core t true) a 0).1
    let c (a : Party G) := c₅' t y fun b n => (x b a n).1; let c₀ := c₅' t y (values t x)
    ∑ a ∈ core t true, w a • (c a).x 0 = c₀.x 0 ∧ ∑ a ∈ core t true, w a • (c a).y 0 = c₀.y 0 ∧
      ∑ a ∈ core t true, w a • (c a).z = c₀.z := by
  intro w c c₀
  let z (a : Party G) : Dealt := fun b n => (x b a n).1
  have one := core_one ho hS true 0
  have e : c₀ = c₅' t y (∑ a ∈ core t true, w a • z a) := by
    refine (c₅'_kept hl ?_).symm
    funext n
    simp only [values, if_true, through_fst, Finset.sum_apply]
    rfl
  rw [e, (c₅'_affine.1 0).comb _ w one z, (c₅'_affine.2.1 0).comb _ w one z, c₅'_affine.2.2.comb _ w one z]
  exact ⟨rfl, rfl, rfl⟩
end MoulinHelped.Adaptive.Packed.Halt.Chn
