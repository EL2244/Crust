import Frm.GatInst
namespace Frm.Lss
open Classical Lean.Grind
variable {Pt K O : Type} [Field K] [Mod K O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt}

/-- The Lagrange coefficient of b among the parties l, for the point z. -/
noncomputable def lag (pt inv : Pt → K) (l : List Pt) (z : K) (b : Pt) : K :=
  vanish inv (l.filter (· ≠ b)) z * (vanish inv (l.filter (· ≠ b)) (pt b))⁻¹
/-- The points are invertible, and those of l are distinct. -/
structure Points (pt inv : Pt → K) (l : List Pt) : Prop where
  unit : ∀ i, inv i * pt i = 1
  nodup : l.Nodup
  inj : ∀ i ∈ l, ∀ j ∈ l, pt i = pt j → i = j

theorem ksum_one {l : List Pt} (hn : l.Nodup) {b : Pt} (hb : b ∈ l) {f : Pt → K} (h : ∀ c ∈ l, c ≠ b → f c = 0) : ksum l f = f b := by
  induction l with
  | nil => cases hb
  | cons c l ih =>
    have hc := List.nodup_cons.1 hn
    rw [ksum_cons]
    rcases List.mem_cons.1 hb with rfl | m
    · have : ksum l f = ksum l fun _ => 0 * 0 + 0 * 0 :=
        ksum_congr fun x m => by rw [h x (List.mem_cons_of_mem _ m) fun e => hc.1 (e ▸ m)]; grind
      rw [this, ksum_lin]; grind
    · rw [ih hc.2 m fun x y => h x (List.mem_cons_of_mem _ y), h c (List.mem_cons_self ..) fun e => hc.1 (e ▸ m)]; grind
theorem vanish_ne (hu : ∀ i, inv i * pt i = 1) {l : List Pt} {z : K} (h : ∀ c ∈ l, pt c ≠ z) : vanish inv l z ≠ 0 := by
  induction l with
  | nil => exact (Field.zero_ne_one (α := K)).symm
  | cons c l ih =>
    have a := ih fun x m => h x (List.mem_cons_of_mem _ m)
    have b := h c (List.mem_cons_self ..)
    have u := hu c
    show (1 - inv c * z) * vanish inv l z ≠ 0
    grind
theorem others_len {l : List Pt} {b : Pt} (hb : b ∈ l) : (l.filter (· ≠ b)).length + 1 ≤ l.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨b, hb, by simp⟩
theorem lag_pow {l : List Pt} (h : Points pt inv l) (z : K) (n : Nat) (hn : n < l.length) :
    ksum l (fun b => lag pt inv l z b * pt b ^ n) = z ^ n := by
  obtain ⟨a, ha⟩ := weights pt z l h.nodup fun i hi j hj e =>
    ⟨(pt i - pt j)⁻¹, by have : pt i ≠ pt j := fun x => e (h.inj i hi j hj x); grind⟩
  refine Eq.trans (ksum_congr fun b hb => congrArg (· * pt b ^ n) ?_) (ha n hn)
  let m := l.filter (· ≠ b)
  have len : m.length + 1 ≤ l.length := others_len hb
  have e1 : ksum l (fun c => a c * vanish inv m (pt c)) = a b * vanish inv m (pt b) :=
    ksum_one h.nodup hb fun c hc ne => by rw [vanish_mem (List.mem_filter.2 ⟨hc, by simpa using ne⟩) (h.unit c)]; grind
  have e2 : ∀ d, d < l.length → ksum l (fun c => a c * (1 + ksum (List.range d) fun j => pt c ^ (j + 1) * coef inv m j)) =
      1 + ksum (List.range d) fun j => z ^ (j + 1) * coef inv m j := fun d hd => by
    induction d with
    | zero =>
      have := ha 0 hd
      simp only [Semiring.pow_zero] at this
      refine (ksum_congr fun c _ => ?_).trans (this.trans ?_)
      · show a c * (1 + 0) = _; grind
      · show (1 : K) = 1 + 0; grind
    | succ d ih =>
      rw [ksum_succ, ← Semiring.add_assoc, ← ih (by omega), ← ha (d + 1) hd]
      refine (ksum_congr (g := fun c => 1 * (a c * (1 + ksum (List.range d) fun j => pt c ^ (j + 1) * coef inv m j)) +
        coef inv m d * (a c * pt c ^ (d + 1))) fun c _ => by rw [ksum_succ]; grind).trans ((ksum_lin ..).trans (by grind))
  have e3 := e2 m.length (by omega)
  simp only [fun x => (coef_spec inv m x _ (Nat.le_refl _)).2] at e3
  have ne : vanish inv m (pt b) ≠ 0 := vanish_ne h.unit fun c hc e =>
    have k := List.mem_filter.1 hc; (by simpa using k.2 : c ≠ b) (h.inj c k.1 b hb e)
  show vanish inv m z * (vanish inv m (pt b))⁻¹ = a b
  rw [← e3, e1]; grind
theorem interp {l : List Pt} (h : Points pt inv l) {c : Nat} (hl : deg c + 1 ≤ l.length) (z : K) (v : O) (ρ : Nat → O) :
    msum K l (fun b => Mod.smul (lag pt inv l z b) ((shamir com deg pt inv bad).row c v ρ b)) =
      v + msum K (List.range (deg c)) fun j => Mod.smul (z ^ (j + 1)) (ρ j) := by
  have a := lag_pow h z 0 (by omega)
  simp only [Semiring.pow_zero] at a
  simp only [Par.row, shamir, Mod.smul_add, smul_msum, ← Mod.mul_smul, msum_add]
  rw [← ksum_smul, a, Mod.one_smul, msum_swap]
  exact congrArg _ (msum_congr fun j hj => by rw [← ksum_smul, lag_pow h z _ (by have := List.mem_range.1 hj; omega)])

/-- **The test on opening shares is a parity check.** For Shamir's scheme over a field and any deg + 1 members l of W, the shares
of W fit one sharing exactly if each is the Lagrange interpolation of those of l, and the value is their interpolation at 0. -/
theorem shamir_parity {W l : List Pt} (h : Points pt inv l) (hs : l ⊆ W) {c : Nat} (hl : l.length = deg c + 1) (e : Pt → Pt → O) :
    ((∃ v, (shamir com deg pt inv bad).Code c W e v) ↔
      ∀ j ∈ W, e j j = msum K l fun b => Mod.smul (lag pt inv l (pt j) b) (e b b)) ∧
    ((∃ v, (shamir com deg pt inv bad).Code c W e v) →
      (shamir com deg pt inv bad).value c W e = msum K l fun b => Mod.smul (lag pt inv l 0 b) (e b b)) := by
  have fwd : ∀ v ρ, (∀ j ∈ W, ∀ k ∈ (shamir com deg pt inv bad).rows j, e j k = (shamir com deg pt inv bad).row c v ρ k) → ∀ z,
      msum K l (fun b => Mod.smul (lag pt inv l z b) (e b b)) = v + msum K (List.range (deg c)) fun j => Mod.smul (z ^ (j + 1)) (ρ j) :=
    fun v ρ x z => (msum_congr fun b hb => by rw [x b (hs hb) b (List.mem_singleton.2 rfl)]).trans (interp h (by omega) z v ρ)
  refine ⟨⟨fun ⟨v, ρ, x⟩ j hj => ?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [fwd v ρ x, x j hj j (List.mem_singleton.2 rfl)]; simp only [Par.row, shamir, Mod.one_smul]
  · let w := fun b => (vanish inv (l.filter (· ≠ b)) (pt b))⁻¹
    refine ⟨msum K l fun b => Mod.smul (w b) (e b b), fun n => msum K l fun b => Mod.smul (coef inv (l.filter (· ≠ b)) n * w b) (e b b),
      fun j hj k hk => ?_⟩
    obtain rfl := List.mem_singleton.1 hk
    rw [x k hj]
    simp only [Par.row, shamir, Mod.one_smul, smul_msum, ← Mod.mul_smul]
    rw [msum_swap, ← msum_add]
    refine msum_congr fun b hb => ?_
    have len := others_len hb
    rw [← ksum_smul, ← Mod.add_smul, lag, ← (coef_spec inv _ (pt k) (deg c) (by omega)).2]
    have := ksum_lin (List.range (deg c)) (fun j => pt k ^ (j + 1) * coef inv (l.filter (· ≠ b)) j) (fun _ => 0) (w b) 0
    rw [ksum_congr (f := fun j => pt k ^ (j + 1) * (coef inv (l.filter (· ≠ b)) j * w b))
      (g := fun j => w b * (pt k ^ (j + 1) * coef inv (l.filter (· ≠ b)) j) + 0 * 0) fun _ _ => by generalize w b = y; grind, this]
    exact congrArg (Mod.smul · _) (by show _ * w b = _; generalize w b = y; grind)
  · obtain ⟨ρ, y⟩ := choose_spec x
    rw [Par.value, dif_pos x, fwd _ ρ y, msum_congr (g := fun _ => 0) fun j _ => by
      rw [Semiring.pow_succ, show (0 : K) ^ j * 0 = 0 by grind, Mod.zero_smul], msum_zero, madd_zero]

end Frm.Lss
