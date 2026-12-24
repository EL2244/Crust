import MoulinTables.Witness.Two.Engine.Sizes
import MoulinTables.Witness.Engine.Smaller.Tools
import SeedEngine.Specified.Proof.Strings

/-! # Coins from a stream, in two rounds

The coins of the rings for bits and for values modulo powers of 2 are read from strings of 32 bytes, as many as one for each element of `K` and 22 for each element of the ring
modulo `2^22`. The coins modulo `P` are read from residues, as the specification says: eight bytes are read until they lie under the largest multiple of `P` below `2^64`,
and are reduced. Within each of the two parts the map from strings to coins is a bijection that is taken by choice. No batch is run. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinCores.Run.Witness.Nine (card_big)
open MoulinTables.Run.Witness (Bytes32 element_ok card_basis card_ring)
open MoulinTables.Two.Witness (large middle rows_ok)

/-- Eight bytes under `36447 P`, the largest multiple of `P` below `2^64`. -/
def eight : Rule := ⟨8, 64, prime * 36447⟩
theorem eight_bound : eight.m = prime * ((2 ^ 64 - 1) / prime) := by norm_num [eight]
theorem eight_ok : eight.Ok ∧ eight.refusal ≤ 1 / 2 ^ 15 := by norm_num [Rule.Ok, Rule.refusal, eight]
theorem replicate_iff {d : Rule} {n : ℕ} {v : List ℕ} :
    List.Forall₂ (fun (d : Rule) x => x < d.m) (List.replicate n d) v ↔ v.length = n ∧ ∀ x ∈ v, x < d.m := by
  induction n generalizing v with
  | zero => exact List.forall₂_nil_left_iff.trans ⟨fun e => by simp [e], fun e => List.eq_nil_of_length_eq_zero e.1⟩
  | succ n ih => cases v <;> simp [List.replicate_succ, ih, and_left_comm]
/-- The course that reads `a` elements and `b` strings of eight bytes from a stream with room for 127 more strings. -/
@[reducible] def course (a b : ℕ) : Course (Bytes32 (a + b + 127)) :=
  ⟨1, fun _ => 32 * (a + b + 127), .refl _, fun _ => List.replicate a .element ++ List.replicate b eight⟩
theorem allowed_iff {a b : ℕ} {v : Fin 1 → List ℕ} : (course a b).Allowed v ↔
    (((v 0).take a).length = a ∧ ∀ x ∈ (v 0).take a, x < 2 ^ 256) ∧ ((v 0).drop a).length = b ∧ ∀ x ∈ (v 0).drop a, x < prime * 36447 := by
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · have x := (List.forall₂_take_append _ _ _ (h 0).flip).flip
    have y := (List.forall₂_drop_append _ _ _ (h 0).flip).flip
    rw [List.length_replicate] at x y
    exact ⟨replicate_iff.1 x, replicate_iff.1 y⟩
  · obtain rfl : k = 0 := Subsingleton.elim ..
    rw [← List.take_append_drop a (v 0)]
    exact List.rel_append (replicate_iff.2 h.1) (replicate_iff.2 h.2)
theorem rules_ok (a b : ℕ) (k) : ∀ d ∈ (course a b).rules k, d.Ok ∧ d.bytes ≤ 32 ∧ d.refusal ≤ 1 / 2 ^ 15 := fun d hd => by
  rcases List.mem_append.1 hd with h | h <;> rw [List.eq_of_mem_replicate h]
  exacts [⟨element_ok, le_rfl, by norm_num [Rule.refusal, Rule.element]⟩, ⟨eight_ok.1, by norm_num [eight], eight_ok.2⟩]
/-- The elements, and the residues of the strings of eight bytes. -/
def values (a b : ℕ) (v : Fin 1 → List ℕ) : (Fin a → Fin (2 ^ 256)) × (Fin b → Fp) :=
  (fun i => .ofNat _ (((v 0).take a).getD i 0), fun i => (((v 0).drop a).getD i 0 : ℕ))
/-- With the quotients by `P` beside them, these values are one to one. -/
theorem fits (a b : ℕ) {V : Type} (φ : (Fin a → Fin (2 ^ 256)) × (Fin b → Fp) ≃ V) :
    (course a b).Fits fun v => (φ (values a b v), fun i : Fin b => Fin.ofNat 36447 (((v 0).drop a).getD i 0 / prime)) := by
  have get {l : List ℕ} {i m} (hi : i < l.length) (h : ∀ x ∈ l, x < m) : l.getD i 0 = l[i] ∧ l[i] < m :=
    ⟨List.getD_eq_getElem _ _ hi, h _ (List.getElem_mem _)⟩
  refine Specified.Proof.Strings.fits_of_bijOn ⟨fun k d hd => (rules_ok a b k d hd).1, fun _ _ => trivial, fun x hx y hy z => funext fun k => ?_, fun y _ => ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim ..
    obtain ⟨⟨l₁, s₁⟩, l₂, s₂⟩ := allowed_iff.1 hx; obtain ⟨⟨l₃, s₃⟩, l₄, s₄⟩ := allowed_iff.1 hy
    obtain ⟨z₁, z₃⟩ := Prod.mk.inj z
    obtain ⟨z₁, z₂⟩ := Prod.mk.inj (φ.injective z₁)
    rw [← List.take_append_drop a (x 0), ← List.take_append_drop a (y 0)]
    congr 1
    · refine List.ext_getElem (l₁.trans l₃.symm) fun i hi hi' => ?_
      have := congrArg Fin.val (congrFun z₁ ⟨i, l₁ ▸ hi⟩)
      rwa [Fin.val_ofNat, Fin.val_ofNat, (get hi s₁).1, (get hi' s₃).1, Nat.mod_eq_of_lt (get hi s₁).2, Nat.mod_eq_of_lt (get hi' s₃).2] at this
    · refine List.ext_getElem (l₂.trans l₄.symm) fun i hi hi' => ?_
      have u := (ZMod.natCast_eq_natCast_iff' ..).1 (congrFun z₂ ⟨i, l₂ ▸ hi⟩)
      have w := congrArg Fin.val (congrFun z₃ ⟨i, l₂ ▸ hi⟩)
      rw [Fin.val_ofNat, Fin.val_ofNat, (get hi s₂).1, (get hi' s₄).1, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (get hi s₂).2),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (get hi' s₄).2)] at w
      rw [(get hi s₂).1, (get hi' s₄).1] at u
      rw [← Nat.div_add_mod (List.drop a (x 0))[i] prime, w, u, Nat.div_add_mod]
  · let l₁ := List.ofFn fun i => ((φ.symm y.1).1 i).val
    let l₂ := List.ofFn fun i => ((φ.symm y.1).2 i).val + prime * (y.2 i).val
    have t : (l₁ ++ l₂).take a = l₁ := List.take_left' List.length_ofFn
    have d : (l₁ ++ l₂).drop a = l₂ := List.drop_left' List.length_ofFn
    have lt (i) : ((φ.symm y.1).2 i).val < prime := ZMod.val_lt _
    have g (i : Fin b) : l₂.getD i 0 = ((φ.symm y.1).2 i).val + prime * (y.2 i).val := by simp [l₂]
    refine ⟨fun _ => l₁ ++ l₂, allowed_iff.2 ?_, Prod.ext (φ.eq_symm_apply.1 (Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_))) (funext fun i => Fin.ext ?_)⟩
    · rw [t, d]
      refine ⟨⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun i => Fin.is_lt _⟩, List.length_ofFn, List.forall_mem_ofFn_iff.2 fun i => ?_⟩
      have := lt i; have := (y.2 i).is_lt
      nlinarith
    · simp only [values, t]; simp [l₁]
    · simp only [values, d, g]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [d, g, Fin.val_ofNat]
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (lt i), zero_add, Nat.mod_eq_of_lt (y.2 i).is_lt]
/-- The values are uniform. -/
theorem fair (even : Even) (a b : ℕ) {V : Type} [Fintype V] [Nonempty V] (φ : (Fin a → Fin (2 ^ 256)) × (Fin b → Fp) ≃ V) :
    (unif (V × Bytes32 (a + b + 127))).map ((course a b).read (φ ∘ values a b)) = unif V := by
  have e := congrArg (PMF.map Prod.fst) (even _ _ _ _ (fits a b φ))
  refine ext_mean fun g => ?_
  have e' := congrArg (mean · g) e
  simp only [mean_map, mean_unif_prod, mean_const, Course.read, apply_ite Prod.fst] at e' ⊢
  exact e'
set_option exponentiation.threshold 3000 in
/-- The stream runs out with chance under `2^-260`. -/
theorem rare (runs : RunsOut) {a b : ℕ} (h : a + b ≤ 342229) :
    (#{t | (course a b).Short t} : ℝ) ≤ 1 / 2 ^ 260 * Fintype.card (Bytes32 (a + b + 127)) := by
  refine (runs _ (course a b) (a + b) 32 127 (1 / 2 ^ 15) (fun k => ⟨by simp, le_rfl, rules_ok a b k⟩) (by positivity)).trans ?_
  gcongr
  have c : ((a + b + 127).choose (127 + 1) : ℝ) ≤ (342356 : ℝ) ^ 128 / (128 : ℕ).factorial :=
    (Nat.choose_le_pow_div 128 _).trans (by gcongr; exact_mod_cast (by omega : a + b + 127 ≤ 342356))
  calc _ ≤ ((1 : ℕ) : ℝ) * ((342356 : ℝ) ^ 128 / (128 : ℕ).factorial * (1 / 2 ^ 15) ^ (127 + 1)) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

variable {p : Profile} {κ : ℕ} (h : Site p κ) (r : p.row ≠ .three)
/-- The frame with 13 levels, 5,900 weights a side and streams of `n` strings of 32 bytes. -/
@[reducible] def streamed (n : ℕ) : Frame p :=
  { resize (frame h ∅ (counted r)) 13 5900 with Tail := Bytes32 n, tail := inferInstance, tail' := inferInstance }
theorem card_coins (n : ℕ) : Fintype.card (streamed h r n).Coins = (2 ^ 256) ^ (23 * 11801) * prime ^ (6 * 11801) := by
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans card_big)
  have a : Fintype.card ((streamed h r n).check none).Λ = 2 ^ 256 := cardK
  have b : Fintype.card ((streamed h r n).check (some false)).Λ = (2 ^ 256) ^ 22 :=
    Nat.card_eq_fintype_card.symm.trans ((card_ring tower.high).trans (by rw [ι, ← pow_mul, ← pow_mul]))
  have c : Fintype.card ((streamed h r n).check (some true)).Λ = prime ^ 6 := cardL
  rw [Fintype.card_pi, Fintype.prod_option, Fintype.prod_bool]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, a, b, c]
  generalize 2 ^ 256 = x
  generalize prime = y
  simp only [← pow_mul, ← pow_add, ← pow_succ]
  rw [mul_left_comm, ← pow_add, mul_comm]

/-- The coins of one ring. -/
abbrev Coin (F : Frame p) (c : Option Bool) := ((F.A → (F.check c).Λ) × (F.B → (F.check c).Λ)) × (F.check c).Λ
/-- The coins, with those modulo `P` apart. -/
def parted (F : Frame p) : (Coin F none × Coin F (some false)) × Coin F (some true) ≃ F.Coins where
  toFun z | none => z.1.1 | some false => z.1.2 | some true => z.2
  invFun z := ((z none, z (some false)), z (some true))
  left_inv _ := rfl
  right_inv z := funext fun | none | some false | some true => rfl
theorem card_wide (n : ℕ) : Fintype.card (Coin (streamed h r n) (some true)) = prime ^ (6 * 11801) := by
  have c : Fintype.card ((streamed h r n).check (some true)).Λ = prime ^ 6 := cardL
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, c]
  generalize prime = y
  simp only [← pow_mul, ← pow_add, ← pow_succ]

/-- What the witness shows on one row. -/
def Streams (p : Profile) : Prop := ∃ F : Frame p, Capped F ∧ Sized F 1 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧
  ∃ (a b : ℕ) (J : Course F.Tail) (e : (Fin J.parts → List ℕ) → F.Coins), a = 23 * 11801 ∧ b = 6 * 11801 ∧ J.parts = 1 ∧
    (∀ k, J.rules k = List.replicate a .element ++ List.replicate b eight) ∧ (∀ k, J.length k = 32 * (a + b + 127)) ∧
    J.Fits e ∧ (∀ v v', (∀ k, (v k).take a = (v' k).take a) → ∀ c ≠ some true, e v c = e v' c) ∧
    (∀ v v', (∀ k, ((v k).drop a).map (· % prime) = ((v' k).drop a).map (· % prime)) → e v (some true) = e v' (some true)) ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ (∀ o r, (plan o).coins r = J.read e) ∧
      ∀ C C', Suffices (Deployment.rules (F := F) C C' ⟨plan, read⟩).profile (1 / 2 ^ 260)
theorem streams (even : Even) (runs : RunsOut) (h : Site p 0) (r : p.row ≠ .three) : Streams p := by
  obtain ⟨a, b, ha, hb, card⟩ : ∃ a b, a = 23 * 11801 ∧ b = 6 * 11801 ∧ ∀ n, Fintype.card (streamed h r n).Coins = (2 ^ 256) ^ a * prime ^ b ∧
      Fintype.card (Coin (streamed h r n) (some true)) = prime ^ b := ⟨_, _, rfl, rfl, fun n => ⟨card_coins h r n, card_wide h r n⟩⟩
  let F := streamed h r (a + b + 127)
  have room := Sizes.roomy h ∅ r (le_refl 13)
  have room' : Roomy F := ⟨room.pairs, room.levels⟩
  have z₀ := sized h ∅ (counted r) 13 5900
  have z : Sized F 1 := ⟨z₀.most, z₀.hash, z₀.fields, z₀.strings, z₀.text, z₀.slots⟩
  have f := frame_ok h ∅ (counted r) 13 5900
  obtain ⟨e⟩ := exists_pairs room'
  obtain ⟨φ₂⟩ : Nonempty ((Fin b → Fp) ≃ Coin F (some true)) := Fintype.card_eq.1 (by rw [(card _).2, Fintype.card_fun, Fintype.card_fin, ZMod.card])
  obtain ⟨φ₁⟩ : Nonempty ((Fin a → Fin (2 ^ 256)) ≃ Coin F none × Coin F (some false)) := Fintype.card_eq.1 (by
    have := (Fintype.card_congr (parted F)).trans (card _).1
    rw [Fintype.card_prod, (card _).2] at this
    rw [Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) this, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  let φ := (φ₁.prodCongr φ₂).trans (parted F)
  let L : F.Plan := { plan e (bare F) with coins := fun _ => (course a b).read (φ ∘ values a b) }
  refine ⟨F, capped (h := r) ⟨rfl, rfl, rfl⟩, z, rfl, Fintype.card_fin _, Fintype.card_fin _, a, b, course a b, φ ∘ values a b, ha, hb, rfl, fun _ => rfl, fun _ => rfl,
    ?_, fun v v' s c hc => ?_, fun v v' s => congrArg φ₂ (funext fun i => (ZMod.natCast_eq_natCast_iff' ..).2 ?_),
    fun read => ⟨fun _ => L, ⟨h.ok, rings_ok h, ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩, h.one, fun o _ => ?_, z.large⟩, fun _ _ => rfl, fun C C' => ?_⟩⟩
  · obtain ⟨ok, R, _, _, e', bij⟩ := fits a b φ
    refine ⟨ok, (Fin b → Fin 36447) × R, inferInstance, inferInstance, fun v => (fun i => Fin.ofNat 36447 (((v 0).drop a).getD i 0 / prime), e' v), ?_⟩
    exact (Equiv.prodAssoc ..).bijective.bijOn_univ.comp bij
  · have : (values a b v).1 = (values a b v').1 := by simp only [values, s 0]
    rcases c with _ | _ | _
    exacts [congrArg (fun z => (φ₁ z).1) this, congrArg (fun z => (φ₁ z).2) this, absurd rfl hc]
  · have m (l : List ℕ) : l.getD i 0 % prime = (l.map (· % prime)).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i.val]? <;> rfl
    rw [m, m, s 0]
  · have q := plan_ok h.many room' e (bare F) o nofun
    exact ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => by convert fair even a b φ⟩
  · have one : Subsingleton (F.setting C C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
    refine ⟨univ.filter fun t => (course a b).Short t, by convert rare runs (a := a) (b := b) (by omega), fun x y hy t ht => ?_⟩
    rcases x with o | x
    · simp only [Rules.profile] at hy
      split_ifs at hy; cases hy
      have n : ¬ (course a b).Short t := by simpa only [mem_filter, mem_univ, true_and] using ht
      have key (u : F.Coins) : (course a b).read (φ ∘ values a b) (u, t) = (φ ∘ values a b) fun k => ((course a b).values t k).getD [] := if_neg n
      exact ⟨fun _ u => congrArg (Coins.at C C') ((key (Coins.of C C' u)).trans (key (Coins.of C C' 0)).symm), fun _ _ => Subsingleton.elim ..⟩
    · cases hy
/-- **Coins from a stream.** On both rows a deployment in bounds reads all coins of the three check rings from one stream, those modulo `P` from the strings of eight
bytes alone and the others from the strings of 32 bytes alone. The stream runs out with chance at most `2^-260`. -/
theorem rows_stream : ∀ p ∈ [large, middle], Streams p := by
  have even := Specified.Proof.even; have runs := Specified.Proof.runsOut
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨streams even runs (site_large _ rows_ok.1 (Nat.zero_le _)) nofun, streams even runs (site_middle _ rows_ok.2.1 (Nat.zero_le _)) nofun⟩

end MoulinTables.Two.Run.Witness
