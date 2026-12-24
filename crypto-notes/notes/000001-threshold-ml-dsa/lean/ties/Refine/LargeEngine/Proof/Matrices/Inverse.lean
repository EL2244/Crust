import Refine.LargeEngine.Proof.Matrices.Cells
/-! # The inverse of a matrix -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss
open large_engine.base (Ring)
namespace Inverse

theorem local_pub (ρ : Ring) : IsLocalRing (ZMod (pub ρ)) := by
  cases ρ
  case Q => exact (show pub .Q = q ^ 1 from (pow_one _).symm) ▸ local_zmod (by norm_num [q]) one_pos
  all_goals exact local_zmod Nat.prime_two (by norm_num)
/-- The word a holds the value y. -/
def Val (ρ : Ring) (a : U64) (y : ZMod (pub ρ)) : Prop := Good ρ a ∧ (scalar ρ a : ZMod (pub ρ)) = y
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ] (hρ : ρ ≠ .Huge)
theorem val_zero : Val ρ 0#u64 0 := by cases ρ <;> simp [Val, Good, scalar, q]
theorem val_one : Val ρ 1#u64 1 := by cases ρ <;> simp [Val, Good, scalar, q]
theorem Val.is {a y} (h : Val ρ a y) : IsScalar ρ a (scalar ρ a) := ⟨h.1, rfl⟩
include hρ
theorem vadd {a b x y} (ha : Val ρ a x) (hb : Val ρ b y) : B.add a b ⦃ r => Val ρ r (x + y) ⦄ :=
  spec_mono (L.add hρ a b _ _ ha.is hb.is) fun _ h => ⟨h.1, by rw [h.2, ← ha.2, ← hb.2, Int.cast_add]⟩
theorem vmul {a b x y} (ha : Val ρ a x) (hb : Val ρ b y) : B.mul a b ⦃ r => Val ρ r (x * y) ⦄ :=
  spec_mono (L.mul hρ a b _ _ ha.is hb.is) fun _ h => ⟨h.1, by rw [h.2, ← ha.2, ← hb.2, Int.cast_mul]⟩
theorem vneg {a x} (ha : Val ρ a x) : B.neg a ⦃ r => Val ρ r (-x) ⦄ :=
  spec_mono (L.neg hρ a _ ha.is) fun _ h => ⟨h.1, by rw [h.2, ← ha.2, Int.cast_neg]⟩
theorem vunit {a x} (ha : Val ρ a x) : B.unit a ⦃ r => (r = true ↔ IsUnit x) ⦄ := ha.2 ▸ L.unit hρ a _ ha.is
theorem vinv {a x} (ha : Val ρ a x) (hx : IsUnit x) : B.inverse a ⦃ r => ∃ u, Val ρ r u ∧ x * u = 1 ⦄ :=
  spec_mono (L.inverse hρ a _ ha.is) fun _ ⟨y, h, e⟩ =>
    ⟨y, h, by rw [e (.inr (ha.2 ▸ hx)), ha.2, Ring.mul_inverse_cancel _ hx]⟩

variable {n r c : Usize} {s t : Slice U64} {A C M : ℕ → ℕ → ZMod (pub ρ)} (hn : n.val < 2 ^ 16)
include hn
theorem add_row_spec (h : Sq (Val ρ) n.val s.val C) (hr : r.val < n.val) (hc : c.val < n.val) (ne : r.val ≠ c.val) {f y} (hf : Val ρ f y) :
    base.add_row B s n (r, c) f ⦃ s' => Sq (Val ρ) n.val s'.val fun i j => if i = r.val then C i j + y * C c j else C i j ⦄ := by
  unfold base.add_row base.add_row_loop
  refine index_loop _ (fun k (x : Slice _) => Sq (Val ρ) n.val x.val fun i j => if i = r.val ∧ j < k then C i j + y * C c j else C i j)
    _ _ _ _ (by simp) (by simpa using h) (fun k it it' x hk e hx => ?_) fun it it' x e hx => ?_
  · obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hr hk
    obtain ⟨a2, p2, e3, e4, hp2, l2⟩ := place hn hc hk
    rw [← hx.1] at l1 l2
    simp only [base.add_row_loop.body, e, e1, e2, e3, e4, sget _ _ l1, sget _ _ l2, sput _ _ _ l1, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vmul B hρ hf (hx.at hc hk hp2)) fun u hu => spec_bind (vadd B hρ (hx.at hr hk hp1) hu) fun w hw =>
      spec.ret ⟨_, rfl, ?_⟩
    rw [Slice.set_val_eq]
    refine (hx.set hr hk hp1 hw).congr fun i _ l _ => ?_
    split_ifs <;> first | rfl | omega | (have := ne; simp_all)
  · simp only [base.add_row_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i _ l hl => by simp [hl]⟩
theorem bring_spec (h : Sq (Val ρ) n.val s.val C) (hr : r.val < n.val) (hc : c.val < n.val) {f y} (hf : Val ρ f y) :
    base.bring B s n (c, r) f ⦃ s' => Sq (Val ρ) n.val s'.val (brought c.val r.val y C) ⦄ := by
  unfold base.bring base.bring_loop
  refine index_loop _ (fun k (x : Slice _) => Sq (Val ρ) n.val x.val fun i j => if j < k then brought c.val r.val y C i j else C i j)
    _ _ _ _ (by simp) (by simpa using h) (fun k it it' x hk e hx => ?_) fun it it' x e hx => ?_
  · obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hr hk
    obtain ⟨a2, p2, e3, e4, hp2, l2⟩ := place hn hc hk
    rw [← hx.1] at l1 l2
    have l3 : ∀ v, p2.val < (x.set p1 v).val.length := fun v => by simpa using l2
    simp only [base.bring_loop.body, e, e1, e2, e3, e4, sget _ _ l1, sget _ _ l2, sput _ _ _ l1, sput _ _ _ (l3 _), bind_tc_ok,
      Std.uncurry_apply_pair]
    refine spec_bind (vmul B hρ (hx.at hr hk hp1) hf) fun u hu => spec.ret ⟨_, rfl, ?_⟩
    rw [Slice.set_val_eq, Slice.set_val_eq]
    refine ((hx.set hr hk hp1 (hx.at hc hk hp2)).set hc hk hp2 hu).congr fun i _ l _ => ?_
    simp only [brought, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | omega | simp_all
  · simp only [base.bring_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i _ l hl => by simp [hl]⟩
theorem pivot_spec (h : Sq (Val ρ) n.val s.val A) (hc : c.val < n.val) : base.eliminate_loop0 B s n c c ⦃ p =>
    c.val ≤ p.val ∧ p.val ≤ n.val ∧ (p.val < n.val → IsUnit (A p c)) ∧ ∀ i, c.val ≤ i → i < p.val → ¬ IsUnit (A i c) ⦄ := by
  unfold base.eliminate_loop0
  refine loop.spec_decr_nat (fun p => n.val - p.val)
    (fun p => c.val ≤ p.val ∧ p.val ≤ n.val ∧ ∀ i, c.val ≤ i → i < p.val → ¬ IsUnit (A i c)) _ _ _ ?_ ⟨le_rfl, hc.le, fun _ _ _ => by omega⟩
  rintro p ⟨h1, h2, h3⟩
  unfold base.eliminate_loop0.body
  split
  · have hp : p.val < n.val := by scalar_tac
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hp hc
    rw [← h.1] at l1
    obtain ⟨p', e3, hp'⟩ := add_eq (a := p) (b := 1#usize) (by simp; omega)
    simp only [e1, e2, e3, sget _ _ l1, bind_tc_ok]
    refine spec_bind (vunit B hρ (h.at hp hc hp1)) fun b hb => ?_
    split
    · exact spec.ret ⟨h1, h2, fun _ => hb.1 ‹_›, h3⟩
    · have : p'.val = p.val + 1 := by simpa using hp'
      refine spec.ret ⟨⟨by omega, by omega, fun i hi hi' => ?_⟩, by omega⟩
      by_cases q : i = p.val
      · exact q ▸ fun u => ‹¬ b = true› (hb.2 u)
      · exact h3 i hi (by omega)
  · have hp : ¬ p.val < n.val := by scalar_tac
    exact spec.ret ⟨h1, h2, fun q => absurd q hp, h3⟩
theorem clear_spec (ha : Sq (Val ρ) n.val s.val A) (hb : Sq (Val ρ) n.val t.val C) (hc : c.val < n.val) :
    base.eliminate_loop1 B ⟨0#usize, n⟩ s t n c ⦃ y => Sq (Val ρ) n.val y.1.val (cleared c.val A A) ∧
      Sq (Val ρ) n.val y.2.val (cleared c.val A C) ⦄ := by
  unfold base.eliminate_loop1
  refine index_loop _ (fun k (x : Slice _ × Slice _) =>
      Sq (Val ρ) n.val x.1.val (fun i j => if i < k then cleared c.val A A i j else A i j) ∧
      Sq (Val ρ) n.val x.2.val fun i j => if i < k then cleared c.val A C i j else C i j) _ _ _ _
    (by simp) ⟨by simpa using ha, by simpa using hb⟩ ?_ ?_
  · rintro i it it' ⟨x, z⟩ hi e ⟨hx, hz⟩
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hi hc
    rw [← hx.1] at l1
    simp only [base.eliminate_loop1.body, e, e1, e2, sget _ _ l1, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vneg B hρ (hx.at hi hc hp1)) fun f hf => ?_
    simp only [lt_self_iff_false, if_false] at hf
    split
    · have ne : i.val ≠ c.val := by scalar_tac
      split
      · refine spec_bind (add_row_spec B hρ hn hx hi hc ne hf) fun x' h1 => spec_bind (add_row_spec B hρ hn hz hi hc ne hf) fun z' h2 =>
          spec.ret ⟨(x', z'), rfl, h1.congr fun a _ l _ => ?_, h2.congr fun a _ l _ => ?_⟩ <;>
          simp only [cleared] <;> split_ifs <;> first | rfl | omega | (subst_vars; ring)
      · have f0 : f = 0#u64 := by scalar_tac
        have a0 : A i c = 0 := by
          have := (f0 ▸ hf).2.symm.trans (val_zero (ρ := ρ)).2
          simpa using this
        refine spec.ret ⟨(x, z), rfl, hx.congr fun a _ l _ => ?_, hz.congr fun a _ l _ => ?_⟩ <;>
          simp only [cleared] <;> split_ifs <;> first | rfl | omega | (rw [show a = i.val by omega, a0]; ring)
    · have q : i.val = c.val := by scalar_tac
      refine spec.ret ⟨(x, z), rfl, hx.congr fun a _ l _ => ?_, hz.congr fun a _ l _ => ?_⟩ <;>
        simp only [cleared] <;> split_ifs <;> first | rfl | omega
  · rintro it it' ⟨x, z⟩ e ⟨hx, hz⟩
    simp only [base.eliminate_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i hi l _ => if_pos hi, hz.congr fun i hi l _ => if_pos hi⟩
/-- The lists after k columns, or a matrix with no inverse. -/
def State (ρ : Ring) (n k : ℕ) (M : ℕ → ℕ → ZMod (pub ρ)) (good : Bool) (a out : List U64) : Prop :=
  if good then ∃ A C, Sq (Val ρ) n a A ∧ Sq (Val ρ) n out C ∧ Part n k M A C else ¬ IsUnit (sq n M)
theorem eliminate_spec (ha : Sq (Val ρ) n.val s.val A) (hb : Sq (Val ρ) n.val t.val C) (hc : c.val < n.val) (P : Part n.val c.val M A C) :
    base.eliminate B s t n c ⦃ y => State ρ n.val (c.val + 1) M y.1 y.2.1.val y.2.2.val ⦄ := by
  unfold base.eliminate
  refine spec_bind (pivot_spec B hρ hn ha hc) fun p ⟨h1, h2, h3, h4⟩ => ?_
  split
  · have hp : p.val = n.val := by scalar_tac
    refine spec.ret fun u => ?_
    have := local_pub ρ
    obtain ⟨i, g1, g2, g3⟩ := P.pivot hc u
    exact h4 i g1 (by omega) g3
  · have hp : p.val < n.val := by scalar_tac
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hp hc
    rw [← ha.1] at l1
    simp only [e1, e2, sget _ _ l1, bind_tc_ok]
    refine spec_bind (vinv B hρ (ha.at hp hc hp1) (h3 hp)) fun f ⟨u, hf, hu⟩ => spec_bind (bring_spec B hρ hn ha hp hc hf) fun x hx =>
      spec_bind (bring_spec B hρ hn hb hp hc hf) fun z hz => spec_bind (clear_spec B hρ hn hx hz hc) ?_
    rintro ⟨x', z'⟩ ⟨g1, g2⟩
    exact spec.ret ⟨_, _, g1, g2, P.step h1 hp hu⟩
omit hρ hn L in
theorem unit_spec (m out : base.Matrix) (hn : m.rows.val < 2 ^ 16) (h : Sq (Val ρ) m.rows.val out.at.val fun _ _ => 0) :
    base.Matrix.inverse_loop0 m ⟨0#usize, m.rows⟩ out ⦃ r => r.rows = out.rows ∧ r.cols = out.cols ∧ r.high = out.high ∧
      Sq (Val ρ) m.rows.val r.at.val fun i j => if i = j then 1 else 0 ⦄ := by
  unfold base.Matrix.inverse_loop0
  refine index_loop _ (fun k (x : base.Matrix) => x.rows = out.rows ∧ x.cols = out.cols ∧ x.high = out.high ∧
    Sq (Val ρ) m.rows.val x.at.val fun i j => if i = j ∧ i < k then 1 else 0) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, by simpa using h⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3, hx⟩
    obtain ⟨a1, p1, e1, e2, hp1, l1⟩ := place hn hi hi
    rw [← hx.1] at l1
    simp only [base.Matrix.inverse_loop0.body, e, e1, e2, vput _ _ l1, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, h1, h2, h3, ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    refine (hx.set hi hi hp1 val_one).congr fun a _ l _ => ?_
    split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨h1, h2, h3, hx⟩
    simp only [base.Matrix.inverse_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, h1, h2, h3, hx.congr fun i hi l _ => by simp [hi]⟩
omit hn in
theorem columns_spec (m a out : base.Matrix) (hn : m.rows.val < 2 ^ 16) (h : State ρ m.rows.val 0 M true a.at.val out.at.val) :
    base.Matrix.inverse_loop1 B m ⟨0#usize, m.rows⟩ a out true ⦃ y => y.1.rows = out.rows ∧ y.1.cols = out.cols ∧ y.1.high = out.high ∧
      ∃ l, State ρ m.rows.val m.rows.val M y.2 l y.1.at.val ⦄ := by
  unfold base.Matrix.inverse_loop1
  refine index_loop _ (fun k (x : base.Matrix × base.Matrix × Bool) => x.2.1.rows = out.rows ∧ x.2.1.cols = out.cols ∧
    x.2.1.high = out.high ∧ State ρ m.rows.val k M x.2.2 x.1.at.val x.2.1.at.val) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨x, z, g⟩ hi e ⟨h1, h2, h3, hx⟩
    simp only [base.Matrix.inverse_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    cases g
    · exact spec.ret ⟨(x, z, false), rfl, h1, h2, h3, hx⟩
    · obtain ⟨A, C, g1, g2, P⟩ := hx
      simp only [if_true, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (eliminate_spec B hρ hn (s := x.at.slice) (t := z.at.slice) g1 g2 hi P) ?_
      rintro ⟨g', x', z'⟩ hs
      exact spec.ret ⟨_, rfl, h1, h2, h3, hs⟩
  · rintro it it' ⟨x, z, g⟩ e ⟨h1, h2, h3, hx⟩
    simp only [base.Matrix.inverse_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, h1, h2, h3, _, hx⟩
end Inverse
open Inverse

theorem inverse_spec {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) (ρ : Ring) [Laws B ρ] {m : base.Matrix} {M : Mat}
    (h : IsMat ρ m M) (hρ : ρ ≠ .Huge) (hc : M.cols = M.rows) : base.Matrix.inverse B m ⦃ r => match r with
      | some r => IsUnit (M.modulo (pub ρ)) ∧ IsMat ρ r (M.inverse (pub ρ)) ∧ r.high.val = []
      | none => ¬ IsUnit (M.modulo (pub ρ)) ⦄ := by
  have hn : m.rows.val < 2 ^ 16 := h.rows ▸ h.caps.1
  have up : ∀ x, above ρ x = 0 := fun x => by cases ρ <;> first | rfl | exact absurd rfl hρ
  have hm : Sq (Val ρ) m.rows.val m.at.val fun i j => (M.val i j : ZMod (pub ρ)) := by
    rw [h.rows]
    refine ⟨by rw [h.length, hc], fun i hi j hj => ⟨?_, ?_⟩⟩
    · have l := place_lt hi hj
      rw [getElem!_pos _ _ (by rwa [h.length, hc])]
      exact h.good _ (List.getElem_mem _)
    · simpa only [up, add_zero, hc] using h.val i hi j (hc ▸ hj)
  have eM : M.modulo (pub ρ) = sq M.rows fun i j => (M.val i j : ZMod (pub ρ)) := rfl
  obtain ⟨k, ek, hk⟩ := mul_eq (a := m.rows) (b := m.rows) (square_lt hn)
  unfold base.Matrix.inverse base.Matrix.Insts.CoreCloneClone.clone base.Matrix.new
  simp only [lift, core.clone.impls.CloneUsize.clone, clone_vec core.clone.CloneU64 fun _ => rfl, ek, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  refine spec_bind (unit_spec (ρ := ρ) m _ hn (Sq.replicate val_zero (hk ▸ hv))) fun o ⟨o1, o2, o3, ho⟩ => ?_
  refine spec_bind (columns_spec B hρ m _ o hn ⟨_, _, hm, ho, Part.start⟩) ?_
  rintro ⟨z, g⟩ ⟨z1, z2, z3, l, hz⟩
  dsimp only at z1 z2 z3 hz o1 o2 o3
  rw [h.rows] at hz
  cases g
  · exact spec.ret hz
  obtain ⟨A, C, -, hz, P⟩ := hz
  have hi : z.high.val = [] := by rw [z3, o3]; rfl
  have : NeZero (pub ρ) := ⟨by cases ρ <;> simp [pub, q]⟩
  refine spec.ret ⟨P.isUnit, ⟨by rw [z1, o1]; exact h.rows, by rw [z2, o2]; exact h.rows, ⟨h.caps.1, h.caps.1⟩, hz.1, .inl hi,
    fun a ha => (hz.mem ha).elim fun _ hy => hy.1, fun i hi j hj => ?_⟩, hi⟩
  simp only [Mat.inverse] at hi hj ⊢
  rw [up, add_zero, dif_pos ⟨hi, hj⟩, (hz.2 i hi j hj).2, eM, P.inv, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

end Refine.LargeEngine.Proof
