import SeedEngine.Specified.Proof.StringsRead
import MoulinCores.Witness.Engine.Words
import SeedEngine.Specified.Statement.Strings

/-! # Galois rings modulo a smaller power of 2, and strings of 32 bytes -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness SeedEngine.Specified
open MoulinCores.Run.Witness (Cover)

section Quotient
variable {n : ℕ} {K : Type} [Field K] (G : Cover n K) (m : ℕ)
/-- The ring modulo `2^m`. -/
abbrev Low := G.R ⧸ Ideal.span {(2 : G.R) ^ m}
variable {m} (h : m ≤ n + 1)
/-- The coordinates modulo `2^m`. -/
def coords : G.R →+ (G.ι → ZMod (2 ^ m)) :=
  (AddMonoidHom.compLeft (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))).toAddMonoidHom G.ι).comp G.basis.equivFun.toLinearMap.toAddMonoidHom
theorem coords_onto : Surjective (coords G h) :=
  (Surjective.comp_left (ZMod.castHom_surjective (pow_dvd_pow 2 h))).comp G.basis.equivFun.surjective
theorem coords_ker (y : G.R) : coords G h y = 0 ↔ y ∈ Ideal.span {(2 : G.R) ^ m} := by
  have two (z : G.R) : (2 : G.R) ^ m * z = ((2 ^ m : ℕ) : ZMod (2 ^ (n + 1))) • z := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; push_cast; rfl
  rw [Ideal.mem_span_singleton]
  constructor
  · intro e
    have ex (i : G.ι) : ∃ c : ZMod (2 ^ (n + 1)), G.basis.equivFun y i = ((2 ^ m : ℕ) : ZMod _) * c := by
      have : ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (G.basis.equivFun y i) = 0 := congrFun e i
      rw [← ZMod.natCast_zmod_val (G.basis.equivFun y i), map_natCast, ZMod.natCast_eq_zero_iff] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rw [← ZMod.natCast_zmod_val (G.basis.equivFun y i), hc, Nat.cast_mul]⟩
    choose c hc using ex
    refine ⟨G.basis.equivFun.symm c, G.basis.equivFun.injective (funext fun i => ?_)⟩
    rw [two, map_smul, LinearEquiv.apply_symm_apply]; exact hc i
  · rintro ⟨z, rfl⟩
    funext i
    change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (G.basis.equivFun _ i) = 0
    rw [two, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
include h in
theorem card_low : Nat.card (Low G m) = (2 ^ m) ^ Fintype.card G.ι := by
  have e : (coords G h).ker = (Ideal.span {(2 : G.R) ^ m}).toAddSubgroup := AddSubgroup.ext fun y => coords_ker G h y
  have := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (coords_onto G h)).toEquiv
  rw [e, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := G.ι)] at this
  exact this
theorem red_two : G.red 2 = 0 := by
  have z : (2 : G.R) ^ (n + 1) = 0 := by
    have := congrArg (algebraMap (ZMod (2 ^ (n + 1))) G.R) (ZMod.natCast_self (2 ^ (n + 1)))
    rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this
  exact (pow_eq_zero_iff (Nat.succ_ne_zero n)).1 (by rw [← map_pow, z, map_zero])
theorem card_basis : 2 ^ Fintype.card G.ι = Nat.card K := by
  have e : RingHom.ker G.red = Ideal.span {(2 : G.R) ^ 1} := Ideal.ext fun y => by
    rw [pow_one, Ideal.mem_span_singleton, RingHom.mem_ker]
    exact ⟨G.ker y, fun ⟨z, e⟩ => by rw [e, map_mul, red_two, zero_mul]⟩
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective G.onto).toEquiv, e, card_low G (by omega), pow_one]
theorem card_ring : Nat.card G.R = (2 ^ (n + 1)) ^ Fintype.card G.ι := by
  rw [Nat.card_congr G.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
/-- The map onto the residue field. -/
def redLow (m : ℕ) : Low G (m + 1) →+* K := Ideal.Quotient.lift _ G.red fun y hy => by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hy
  rw [map_mul, map_pow, red_two, zero_pow (Nat.succ_ne_zero m), zero_mul]
instance (m : ℕ) : IsLocalRing (Low G (m + 1)) :=
  have := (redLow G m).domain_nontrivial
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
theorem residues_low (m : ℕ) : residues (Low G (m + 1)) = Nat.card K :=
  residues_of_onto (redLow G m) (Ideal.Quotient.lift_surjective_of_surjective _ _ G.onto)
include h in
theorem char_low : CharP (Low G m) (2 ^ m) := ⟨fun k => by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun z => ?_, fun ⟨c, e⟩ => Ideal.mem_span_singleton.2 ⟨c, by rw [e]; push_cast; rfl⟩⟩
  have := congrFun ((coords_ker G h _).2 z) G.first
  change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (G.basis.repr _ G.first) = 0 at this
  rwa [← map_natCast (algebraMap (ZMod (2 ^ (n + 1))) G.R), repr_algebraMap _ G.one, map_natCast, ZMod.natCast_eq_zero_iff] at this⟩
end Quotient

section Strings
open Rule
theorem string_eq (w : List (Fin 256)) : element.string w = Nat.ofDigits 256 ((w.take 32).map Fin.val) ∧ element.string w < 2 ^ 256 := by
  refine ⟨Nat.mod_eq_of_lt ((Nat.ofDigits_lt_base_pow_length (by norm_num) fun x hx => ?_).trans_le ?_), Nat.mod_lt _ (by positivity)⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
  · calc _ ≤ 256 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by simp [element])
      _ = _ := by norm_num [element]
theorem read_step {f n : ℕ} {w : List (Fin 256)} (h : 32 ≤ w.length) : readOn (f + 1) (List.replicate (n + 1) element) w =
    (element.string w :: ·) <$> readOn f (List.replicate n element) (w.drop 32) := by
  rw [List.replicate_succ, readOn]
  exact (if_neg (not_lt.2 h)).trans (if_pos (string_eq w).2)
/-- Strings of 32 bytes are never refused, and their values fix the bytes. -/
theorem read_all (n : ℕ) : ∀ f (w : List (Fin 256)), n ≤ f → w.length = 32 * n → ∃ v, readOn f (List.replicate n element) w = some v ∧
    List.Forall₂ (fun (d : Rule) x => x < d.m) (List.replicate n element) v ∧
    ∀ w' : List (Fin 256), w'.length = 32 * n → readOn f (List.replicate n element) w' = some v → w' = w := by
  induction n with
  | zero => exact fun f w _ e => ⟨[], by cases f <;> rfl, .nil, fun w' e' _ => by rw [List.eq_nil_of_length_eq_zero e, List.eq_nil_of_length_eq_zero e']⟩
  | succ n ih =>
    rintro (_ | f) w hf e
    · omega
    obtain ⟨v, a, b, c⟩ := ih f (w.drop 32) (by omega) (by rw [List.length_drop]; omega)
    refine ⟨element.string w :: v, by rw [read_step (by omega), a]; rfl, .cons (string_eq w).2 b, fun w' e' z => ?_⟩
    rw [read_step (by omega)] at z
    obtain ⟨v', a', z⟩ := Option.map_eq_some_iff.1 z
    obtain ⟨s, rfl⟩ := List.cons.inj z
    rw [(string_eq w).1, (string_eq w').1] at s
    have lt (w : List (Fin 256)) : ∀ x ∈ (w.take 32).map Fin.val, x < 256 := fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
    have := Nat.ofDigits_inj_of_len_eq (by norm_num) (by simp; omega) (lt w') (lt w) s
    rw [← List.take_append_drop 32 w', ← List.take_append_drop 32 w, List.map_injective_iff.2 Fin.val_injective this, c _ (by rw [List.length_drop]; omega) a']

/-- A stream of `n` strings of 32 bytes. -/
abbrev Bytes32 (n : ℕ) := Fin 1 → Fin (32 * n) → Fin 256
/-- The course that reads `k` of them, for `k = n` or `k = 0`. -/
@[reducible] def course (n : ℕ) (all : Bool) : Course (Bytes32 n) := ⟨1, fun _ => 32 * n, .refl _, fun _ => List.replicate (if all then n else 0) element⟩
theorem never_short (n : ℕ) (all t) : ¬ (course n all).Short t := fun ⟨k, h⟩ => by
  cases all
  · have nil (f w) : readOn f [] w = some [] := by cases f <;> rfl
    exact nomatch (nil _ _).symm.trans h
  · obtain ⟨v, a, -⟩ := read_all n (32 * n) (List.ofFn (t k)) (by omega) List.length_ofFn
    exact nomatch a.symm.trans h
theorem element_ok : element.Ok := by simp [Rule.Ok, element]
theorem fits_none (n : ℕ) {V : Type} [Subsingleton V] (v : V) : (course n false).Fits fun _ => v :=
  Specified.Proof.Strings.fits_of_bijOn ⟨fun _ _ h => by simp at h, fun _ _ => trivial, fun a ha b hb _ => funext fun k => by
    rw [List.forall₂_nil_left_iff.1 (ha k), List.forall₂_nil_left_iff.1 (hb k)], fun y _ => ⟨fun _ => [], fun _ => .nil, Subsingleton.elim ..⟩⟩
/-- If a type has `2^(256 n)` elements, the course reads uniform values of it. -/
theorem fits_all (n : ℕ) (V : Type) [Fintype V] [Nonempty V] (h : Fintype.card V = (2 ^ 256) ^ n) :
    ∃ e : (Fin 1 → List ℕ) → V, (course n true).Fits e ∧ (unif (V × Bytes32 n)).map ((course n true).read e) = unif V := by
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (2 ^ 256)) ≃ V) := Fintype.card_eq.1 (by rw [h, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  have len {v : List ℕ} (a : List.Forall₂ (fun (d : Rule) x => x < d.m) (List.replicate n element) v) : v.length = n ∧ ∀ x ∈ v, x < 2 ^ 256 := by
    refine ⟨a.length_eq.symm.trans List.length_replicate, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := (List.forall₂_iff_get.1 a).2 i (a.length_eq ▸ hi) hi
    simpa [element] using this
  let e (v : Fin 1 → List ℕ) : V := φ fun i => .ofNat _ ((v 0).getD i 0)
  have inj : Set.InjOn e {v | (course n true).Allowed v} := fun a ha b hb z => funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim ..
    obtain ⟨la, sa⟩ := len (ha 0); obtain ⟨lb, sb⟩ := len (hb 0)
    refine List.ext_getElem (la.trans lb.symm) fun i hi hi' => ?_
    have := congrArg Fin.val (congrFun (φ.injective z) ⟨i, la ▸ hi⟩)
    rwa [Fin.val_ofNat, Fin.val_ofNat, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', Nat.mod_eq_of_lt (sa _ (List.getElem_mem _)),
      Nat.mod_eq_of_lt (sb _ (List.getElem_mem _))] at this
  refine ⟨e, Specified.Proof.Strings.fits_of_bijOn ⟨fun _ d hd => List.eq_of_mem_replicate hd ▸ element_ok, fun _ _ => trivial, inj, fun y _ => ?_⟩, ?_⟩
  · refine ⟨fun _ => List.ofFn fun i => (φ.symm y i).val, fun _ => List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => ?_⟩, ?_⟩
    · simp [element]
    · exact φ.eq_symm_apply.1 (funext fun i => Fin.ext (by simp))
  · let g (t : Bytes32 n) : V := e fun k => ((course n true).values t k).getD []
    have spec (t : Bytes32 n) (k) := read_all n (32 * n) (List.ofFn (t k)) (by omega) List.length_ofFn
    have gi : Injective g := fun t t' z => funext fun k => by
      have ok (t : Bytes32 n) : (course n true).Allowed fun k => ((course n true).values t k).getD [] := fun k => by
        obtain ⟨v, a, b, -⟩ := spec t k
        have e : ((course n true).values t k).getD [] = v := congrArg (·.getD []) a
        exact (congrArg (List.Forall₂ _ _) e).mpr b
      have := congrFun (inj (ok t) (ok t') z) k
      obtain ⟨v, a, -, c⟩ := spec t k; obtain ⟨v', a', -⟩ := spec t' k
      have : v = v' := (congrArg (·.getD []) a).symm.trans (this.trans (congrArg (·.getD []) a'))
      exact (List.ofFn_injective (c _ List.length_ofFn (this ▸ a'))).symm
    have bij : Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨gi, by
      rw [h, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, pow_one, pow_mul]; norm_num⟩
    have r : (course n true).read e = g ∘ Prod.snd := funext fun a => if_neg (never_short n true a.2)
    rw [r, ← PMF.map_comp, show (unif (V × Bytes32 n)).map Prod.snd = unif _ from ext_mean fun _ => by simp [mean_unif_prod]]
    exact unif_map_equiv (.ofBijective g bij)
end Strings

end MoulinTables.Run.Witness
