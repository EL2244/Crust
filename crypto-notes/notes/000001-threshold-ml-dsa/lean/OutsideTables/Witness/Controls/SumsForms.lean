import OutsideTables.Witness.Controls.SumsRead
import SeedEngine.Proof.CheckTools

/-! # The sums under the labels of a position, in closed form -/
noncomputable section
namespace OutsideTables.Wire.Controls.Sums
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Row Fp statistic index gram)
variable {p : Profile} {R : Rings p} (s : Scene R) (g : Tables R)

namespace Scene
/-- The true number of a position under a challenge. -/
def number (x : Position) (c : Chal) : Fp := statistic s.key.2 (s.V.items.nonces x.attempt) c + (s.V.items.kits x.kit).mask
/-- The verdict of a kit at a told number. -/
def verdict (κ : Name) (v : Fp) : Bool := decide ((s.V.items.kits κ).Passes .three (index p.seeds v))
/-- The kit was handed off. -/
def Has (κ : Name) : Prop := κ.unpair.2 < s.kits κ.unpair.1 ∧ κ.unpair.2 < p.most
/-- The parts of the tokens that honest signers hold, by place, and the sum of their streams for the wraps. -/
def hidden (S : Finset p.Holder) (n : Name) : p.Place → R.Tok × (Bool → R.K) := s.honest (.attempt n) fun a => (s.parts g S n a).2.2
def wraps (S : Finset p.Holder) (n : Name) : Wrap R := ∑ t, s.honest (.attempt n) (fun a => (s.parts g S n a).2.1) t
/-- The sums under Answer, if the coordinator tells the sums under Open plus `σ`. -/
def answered (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (σ : R.L × R.K) : p.Place → R.Tok × (Bool → R.K) :=
  s.read g (.answer l i π v (s.read g (.open l i π v) + σ))
end Scene

variable {s g} {ε ε' : ℝ} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp}
theorem bit_eq (lock gs) (κ : Name) (v : Fp) : (truth s.key s.V lock gs : Mine R).bit κ (cellOf p v) = if s.verdict κ v then 1 else 0 := by
  have : (s.V.items.kits κ).Passes .three (cellOf p v).val ↔ (s.V.items.kits κ).Passes .three (index p.seeds v) := by
    simp only [MoulinTables.Kit.Passes, Row.cells, cellOf, Fin.val_ofNat]
    generalize index p.seeds v = j
    generalize ((s.V.items.kits κ).cell .three : ℤ) = c
    have e : (((j % 128).toNat % 128 : ℕ) : ℤ) = j % 128 := by omega
    rw [e, show (c - j % 128 - (Row.three.k₀ : ℤ) - 1) % ((128 : ℕ) : ℤ) = (c - j - Row.three.k₀ - 1) % (128 : ℕ) by push_cast; omega]
  simp only [truth, Scene.verdict, this, decide_eq_true_eq]
theorem held_kit {x : Position} (h : s.Has x.kit) (S) : let t : Slot R := slotOf x.kit.unpair.2; let y := g (.guards x.kit); let r := (s.V.items.kits x.kit).mask
    s.held g S x .wiresP t = (r, y.1) ∧ s.held g S x .wires2 t = y.2 ∧ s.held g S x .prodP t = (r • (g .locks).1, fun t => R.circ (y.1.2 t) y.1.1) ∧
    s.held g S x .prod2 t = (fun j => (g .locks).2 * (s.values g x.kit.unpair.1).bit x.kit j,
      fun t b => y.2.2 t b * (y.2.1 + if b then 0 else (g .locks).2)) := by
  have k (c : Kind) (e : c.group = 2) : s.held g S x c =
      (s.values g x.kit.unpair.1).vectors (s.kits x.kit.unpair.1) (.kits x.kit.unpair.1 (x.kit.unpair.2 / R.κ)) c := by
    cases c <;> first | rfl | cases e
  have y : beyond (fun i : Fin p.most => (g (.guards (nameOf x.kit.unpair.1 i)) : GuardP R × Guard2 R)) x.kit.unpair.2 = g (.guards x.kit) :=
    (dif_pos h.2).trans (congrArg (fun n => (g (.guards n) : GuardP R × Guard2 R)) (Nat.pair_unpair _))
  have a : (s.values g x.kit.unpair.1).wiresP x.kit = ((s.V.items.kits x.kit).mask, (g (.guards x.kit)).1) := by rw [← y]; rfl
  have b : (s.values g x.kit.unpair.1).wires2 x.kit = (g (.guards x.kit)).2 := by rw [← y]; rfl
  simp only [k .wiresP rfl, k .wires2 rfl, k .prodP rfl, k .prod2 rfl, Mine.vectors, div_add_slotOf, h.1, if_true, nameOf, Nat.pair_unpair, a, b]
  exact ⟨trivial, trivial, rfl, rfl⟩
theorem along_smul (c) (u : Slot R → Fin 256 → Fp) (y : Fin 256 → Fp) (r : Fp) (x : R.L) :
    along c (fun s t => u s t • x) (fun i => y i • x) (r • x) = along c u y r • x := by
  simp only [along, add_smul, sum_smul, smul_assoc]
theorem along_number (S) (x : Position) (c : Chal) :
    along c (s.held g S x .second) (s.values g 0).gram (s.V.items.kits x.kit).mask = s.number x c := by
  have e (i : Fin 256) : s.held g S x .second (slotOf i) ⟨i / R.κ, (Nat.div_le_self _ _).trans_lt i.2⟩ = (s.V.items.nonces x.attempt).second i := by
    show (if h : R.κ * (i / R.κ) + (slotOf (R := R) i).val < 256 then (s.V.items.nonces x.attempt).second ⟨_, h⟩ else 0) = _
    simp only [div_add_slotOf, i.2, dif_pos]
  have e' : ∑ i, mul c (conj c) i • (s.values g 0).gram i = Row.three.gain * (∑ i, mul c (conj c) i * gram s.key.2 i : ℤ) := by
    rw [Int.cast_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul, Int.cast_mul, mul_left_comm]; rfl
  rw [along, e', sum_congr rfl fun i _ => by rw [e i, zsmul_eq_mul]]; rfl
variable (h : Fine s.C s.C' s.Cs R ε ε') (k : s.Has (l.at i).kit)
include h k
/-- Mask shows the true number. -/
theorem read_mask : s.read g (.mask l i π) = s.number (l.at i) π.chal := by
  rw [read_eq g h]
  exact (congrArg (along π.chal _ _) (congrArg Prod.fst (held_kit k l.signers).1)).trans (along_number ..)
theorem read_open : s.read g (.open l i π v) = ((s.number (l.at i) π.chal - v) • (g .locks).1 - (g (.guards (l.at i).kit)).1.1,
    (g .locks).2 * (1 + if s.verdict (l.at i).kit v then 1 else 0) - (g (.guards (l.at i).kit)).2.1) := by
  obtain ⟨a, b, c, d⟩ := held_kit (g := g) k l.signers
  rw [read_eq g h]
  refine Prod.ext ?_ ?_
  · show along π.chal (s.held g l.signers (l.at i) .secondProd) (s.held g l.signers (l.at i) .keyProd 0)
      (s.held g l.signers (l.at i) .prodP (slotOf (l.at i).kit.unpair.2)).1 - v • (g .locks).1 -
      (s.held g l.signers (l.at i) .wiresP (slotOf (l.at i).kit.unpair.2)).2.1 = _
    rw [a, c, ← along_number (g := g) l.signers, sub_smul, ← along_smul]; rfl
  · show (g .locks).2 + (s.held g l.signers (l.at i) .prod2 (slotOf (l.at i).kit.unpair.2)).1 (cellOf p v) -
      (s.held g l.signers (l.at i) .wires2 (slotOf (l.at i).kit.unpair.2)).1 = _
    rw [b, d, mul_add, mul_one, ← bit_eq]; rfl
theorem read_answer (e : R.L × R.K) (t : p.Place) : let y := g (.guards (l.at i).kit); let κ := s.hidden g l.signers (l.at i).attempt t
    s.read g (.answer l i π v e) t = (κ.1 + R.circ (y.1.2 t) (e.1 + y.1.1),
      fun b => κ.2 b + y.2.2 t b * (e.2 + y.2.1 + if b then 0 else (g .locks).2) + s.wraps g l.signers (l.at i).attempt t b) := by
  obtain ⟨a, b, c, d⟩ := held_kit (g := g) k l.signers
  have q (t) : s.honest (.attempt (l.at i).attempt) (s.parts g l.signers (l.at i).attempt) t = (s.honest (.attempt (l.at i).attempt)
      (fun a => (s.parts g l.signers (l.at i).attempt a).1) t, s.honest (.attempt (l.at i).attempt) (fun a => (s.parts g l.signers (l.at i).attempt a).2.1) t,
      s.hidden g l.signers (l.at i).attempt t) := by
    unfold Scene.hidden Scene.honest; split_ifs <;> rfl
  rw [read_eq g h]
  refine Prod.ext ?_ (funext fun x => ?_)
  · show (s.honest (.attempt (l.at i).attempt) (s.parts g l.signers (l.at i).attempt) t).2.2.1 +
      R.circ ((s.held g l.signers (l.at i) .wiresP (slotOf (l.at i).kit.unpair.2)).2.2 t) e.1 +
      (s.held g l.signers (l.at i) .prodP (slotOf (l.at i).kit.unpair.2)).2 t = _
    rw [a, c, q, map_add, add_assoc]
  · show (s.honest (.attempt (l.at i).attempt) (s.parts g l.signers (l.at i).attempt) t).2.2.2 x +
      (s.held g l.signers (l.at i) .wires2 (slotOf (l.at i).kit.unpair.2)).2 t x * e.2 + (s.held g l.signers (l.at i) .prod2 (slotOf (l.at i).kit.unpair.2)).2 t x +
      ∑ t', (s.honest (.attempt (l.at i).attempt) (s.parts g l.signers (l.at i).attempt) t').2.1 t x = _
    simp only [b, d, q, Scene.wraps, Finset.sum_apply]; ring
/-- **The sums under Answer:** tokens, plus the factors times what the told values lack, plus the streams for the wraps. -/
theorem answered_eq (σ : R.L × R.K) (t : p.Place) : let y := g (.guards (l.at i).kit); let κ := s.hidden g l.signers (l.at i).attempt t
    s.answered g l i π v σ t = (κ.1 + R.circ (y.1.2 t) ((s.number (l.at i) π.chal - v) • (g .locks).1 + σ.1),
      fun b => κ.2 b + y.2.2 t b * ((if b = s.verdict (l.at i).kit v then 0 else (g .locks).2) + σ.2) + s.wraps g l.signers (l.at i).attempt t b) := by
  rw [Scene.answered, read_answer h k, read_open h k]
  refine Prod.ext (by simp only [Prod.fst_add]; congr 2; abel) (funext fun b => ?_)
  have two : (2 : R.K) = 0 := CharTwo.two_eq_zero
  simp only [Prod.snd_add]
  cases b <;> cases s.verdict (l.at i).kit v <;> simp <;> first | ring1 | (left; first | ring1 | linear_combination (g .locks).2 * two)
omit k in
theorem read_respond : s.read g (.respond l i π v) = scale π.chal (modq s.key.2.1) +
    ∑ t, s.honest (.attempt (l.at i).attempt) (fun a => (s.parts g l.signers (l.at i).attempt a).1) t := by
  rw [read_eq g h]
  refine congrArg (_ + ·) (sum_congr rfl fun t _ => ?_)
  show (s.honest (.attempt (l.at i).attempt) (s.parts g l.signers (l.at i).attempt) t).1 = _
  unfold Scene.honest; split_ifs <;> rfl
omit k

/-- Sums over honest keepers, by place and by helper. -/
theorem sum_keepers {β : Type} [AddCommMonoid β] (n : Name) (f : p.Helper → β) :
    ∑ a ∈ p.wide n \ s.C, (if ∃ t, p.keeper (.attempt n) t = a then f a else 0) = ∑ t, s.honest (.attempt n) f t := by
  rw [← sum_filter]
  simp only [Scene.honest, ← ite_not (p.keeper _ _ ∈ s.C), ← sum_filter]
  refine (sum_bij (fun t _ => p.keeper (.attempt n) t) (fun t ht => ?_) (fun _ _ _ _ e => h.ok.keepers.1 _ e) (fun a ha => ?_) fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_sdiff.2 ⟨h.ok.keepers.2 _ _, (mem_filter.1 ht).2⟩, t, rfl⟩
  · obtain ⟨ha, t, rfl⟩ := mem_filter.1 ha
    exact ⟨t, mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 ha).2⟩, rfl⟩
/-- **The response opens on the tokens:** the sum under Respond, the messages for `y` and the values `G(V, κ^P, κ¹)` add up to `∑ y_a + c s₁`. -/
theorem response_opens (y : p.Helper → Pair) : let n := (l.at i).attempt
    s.read g (.respond l i π v) + ∑ a ∈ p.wide n \ s.C, s.covered g l.signers n (y a) a + ∑ t, s.honest (.attempt n) (fun a => Scene.cover g n a (s.token g l.signers n a)) t =
      ∑ a ∈ p.wide n \ s.C, modq (y a).1 + scale π.chal (modq s.key.2.1) := by
  intro n
  have e (a) (ha : a ∈ p.wide n \ s.C) : s.covered g l.signers n (y a) a = modq (y a).1 + (∑ l ∈ (p.wide n \ s.C).erase a, signed a l (g (.makers n) s(a, l))).1 -
      (if ∃ t, p.keeper (.attempt n) t = a then (s.parts g l.signers n a).1 else 0) -
      if ∃ t, p.keeper (.attempt n) t = a then Scene.cover g n a (s.token g l.signers n a) else 0 := by
    simp only [Scene.covered, if_pos (mem_sdiff.1 ha).1]; split_ifs <;> simp
  rw [read_respond h, sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← Prod.fst_sum, Proof.Pad.sum_signed, sum_keepers h, sum_keepers h]
  simp only [Prod.fst_zero]; abel
/-- The wraps: their streams and the messages for them add up to values of `G` at the tokens `κ^P`. -/
theorem wraps_eq (S n) : s.wraps g S n = ∑ t, s.honest (.attempt n) (fun a => (g (.oracle (.wrap n a (s.token g S n a).1)) : Wrap R) - s.wrapped g S n a) t :=
  sum_congr rfl fun t _ => by simp only [Scene.honest, Scene.wrapped, sub_sub_cancel]
omit h

/-! ## Uniform values -/
theorem unif_affine {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (φ : A →+ B) (h : Surjective φ) (c : B) {f : A → B}
    (e : ∀ a, f a = c + φ a) : (unif A).map f = unif B := by
  rw [show f = (c + ·) ∘ φ from funext e, ← PMF.map_comp, Proof.Check.unif_map_onto φ h, unif_map_add]
/-- A uniform value meets a given one with chance one over the size. -/
theorem unif_meets {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {f : A → B} (h : (unif A).map f = unif B) (b : B) :
    mean (unif A) (fun a => ind (f a = b)) = (Fintype.card B : ENNReal)⁻¹ := by
  rw [← mean_map (unif A) f fun y => ind (y = b), h, mean_unif]
  simp [ind, div_eq_mul_inv]

end OutsideTables.Wire.Controls.Sums
