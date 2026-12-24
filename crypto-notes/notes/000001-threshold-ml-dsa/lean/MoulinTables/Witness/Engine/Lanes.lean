import MoulinTables.Witness.Engine.Opened
import MoulinTables.Statement.Numbers
import SeedEngine.Specified.Witness.SizeCode
import SeedEngine.Specified.Proof.StringsTimed

/-! # Values from strings, by the samplers of the specifications

A value is a tuple of entries. In a long stream each entry has strings of its own, and takes the first that fits. In a pad or an answer of the hash the entries are
read in turn, and a refused string serves nothing. A bit that is read in turn takes a byte, where the specification packs eight. -/
noncomputable section
namespace MoulinTables.Opened.Lanes
open Finset Function Classical Common SeedEngine.Specified
open SeedEngine.Specified.Witness.Size (Coded course decode entries)

/-- The kinds of entries: a bit, a number of up to 256 bits, a residue modulo `q`, one modulo `P`, and one modulo a number of at most `2^29`. -/
inductive Lane | bit | bits (b : {b : ℕ // 0 < b ∧ b ≤ 256}) | big | wide | small (m : {m : ℕ // 0 < m ∧ m ≤ 2 ^ 29})
namespace Lane
/-- The modulus. -/
@[reducible] def m : Lane → ℕ | bit => 2 | bits b => 2 ^ b.1 | big => Common.q | wide => prime | small m => m.1
/-- A string is taken if it lies under `k m`. For strings of eight bytes this is the largest multiple of the modulus below `2^64`. -/
def k : Lane → ℕ | wide => (2 ^ 64 - 1) / prime | small m => (2 ^ 64 - 1) / m.1 | _ => 1
/-- The bits that count in a string, the bits that it takes in a long stream, and its bytes where strings are read in turn. -/
def b : Lane → ℕ | bit => 1 | bits b => b.1 | big => 23 | _ => 64
@[inherit_doc b] def cell : Lane → ℕ | big => 32 | a => a.b
@[inherit_doc b] def bytes (a : Lane) : ℕ := (a.b + 7) / 8
/-- The spare strings. -/
def spares : Lane → ℕ | bit | bits _ => 0 | big => 32 | _ => 16
/-- The rule for reading in turn. It is BelowQ for `q`, and reads eight bytes for `P`. -/
@[reducible] def rule (a : Lane) : Rule := ⟨a.bytes, a.b, a.k * a.m⟩
/-- The bits of all strings of an entry, and the chance that all are refused, in units of `2^-290`. -/
def width (a : Lane) : ℕ := (a.spares + 1) * a.cell
@[inherit_doc width] def weight : Lane → ℕ | bit | bits _ => 0 | wide => 12000000 | _ => 1
instance (a : Lane) : NeZero a.m := ⟨by
  cases a with
  | bits b => exact (Nat.two_pow_pos _).ne'
  | small m => exact m.2.1.ne'
  | _ => decide⟩
theorem b_le (a : Lane) : a.b ≤ a.cell := by cases a <;> simp [cell, b]
theorem small_near (m : {m : ℕ // 0 < m ∧ m ≤ 2 ^ 29}) : 1 ≤ (small m).k ∧ (small m).k * m.1 ≤ 2 ^ 64 ∧ 2 ^ 64 ≤ (small m).k * m.1 + 2 ^ 29 := by
  have a := Nat.div_add_mod (2 ^ 64 - 1) m.1
  have c := Nat.mod_lt (2 ^ 64 - 1) m.2.1
  have d := m.2.2
  rw [mul_comm] at a
  refine ⟨(Nat.one_le_div_iff m.2.1).2 (by omega), ?_, ?_⟩ <;> simp only [k] <;> omega
theorem fit (a : Lane) : 1 ≤ a.k ∧ a.k * a.m ≤ 2 ^ a.b := by
  cases a with
  | bits b => exact ⟨le_rfl, (one_mul _).le⟩
  | small m => exact ⟨(small_near m).1, (small_near m).2.1⟩
  | _ => decide +kernel
theorem refusal (a : Lane) : 0 ≤ 1 - (a.k * a.m : ℝ) / 2 ^ a.b ∧ 1 - (a.k * a.m : ℝ) / 2 ^ a.b ≤
    match a with | bit | bits _ => 0 | big => 1 / 2 ^ 10 | wide => 352192599731809 / 2 ^ 64 | small _ => 1 / 2 ^ 35 := by
  refine ⟨sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast a.fit.2)), ?_⟩
  cases a with
  | bit => norm_num [k, b]
  | bits b => simp [k, Lane.b]
  | big => norm_num [k, b, Common.q]
  | wide => norm_num [k, b, prime, Common.q]
  | small m =>
    have h : (2 : ℝ) ^ 64 ≤ (small m).k * m.1 + 2 ^ 29 := by exact_mod_cast (small_near m).2.2
    simp only [b]
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    linarith
set_option exponentiation.threshold 700 in
theorem loss (a : Lane) : (1 - (a.k * a.m : ℝ) / 2 ^ a.b) ^ (a.spares + 1) ≤ a.weight / 2 ^ 290 := by
  refine (pow_le_pow_left₀ a.refusal.1 a.refusal.2 _).trans ?_
  cases a <;> norm_num [spares, weight]
theorem rule_ok (a : Lane) : a.rule.Ok ∧ a.rule.bytes ≤ 32 ∧ a.rule.refusal ≤ 1 / 2 ^ 8 := by
  have p : 0 < a.b ∧ a.b ≤ 256 := by
    cases a with
    | bits c => exact c.2
    | _ => simp [b]
  refine ⟨⟨?_, ?_, Nat.mul_pos a.fit.1 (NeZero.pos _), a.fit.2⟩, ?_, ?_⟩
  iterate 3 simp only [bytes]; omega
  rw [Rule.refusal, Nat.cast_mul]
  refine a.refusal.2.trans ?_
  cases a <;> norm_num
/-- A number under `k m` is its residue and its quotient. -/
def split (a : Lane) : ZMod (a.k * a.m) ≃ ZMod a.m × Fin a.k :=
  have : NeZero (a.k * a.m) := ⟨(Nat.mul_pos a.fit.1 (NeZero.pos _)).ne'⟩
  .ofBijective (fun x => ((x.val : ZMod a.m), ⟨x.val / a.m, Nat.div_lt_of_lt_mul (mul_comm a.k a.m ▸ x.val_lt)⟩)) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => by
      have u := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.fst h)
      have w : x.val / a.m = y.val / a.m := congrArg (fun z => z.2.val) h
      exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val a.m, w, u, Nat.div_add_mod]), by simp [mul_comm]⟩
theorem split_cast (a : Lane) (x : ℕ) : (a.split x).1 = x := by
  have : NeZero (a.k * a.m) := ⟨(Nat.mul_pos a.fit.1 (NeZero.pos _)).ne'⟩
  change (((x : ZMod (a.k * a.m)).val : ℕ) : ZMod a.m) = x
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]
end Lane

/-- Values as entries of these kinds. -/
abbrev Laned := Coded Lane.m
variable {V W Raw T Tail ι : Type}

/-! ## Sizes -/
/-- The strings take at most `w` bits, and all strings of some entry are refused with chance at most `t 2^-290`. -/
structure Within (C : Laned V) (w t : ℕ) : Prop where (width : ∑ i, (C.kind i).width ≤ w) (weight : ∑ i, (C.kind i).weight ≤ t)
namespace Within
variable {C : Laned V} {D : Laned W} {w t w' t' : ℕ}
theorem mono (h : Within C w t) (a : w ≤ w') (b : t ≤ t') : Within C w' t' := ⟨h.width.trans a, h.weight.trans b⟩
theorem one (a : Lane) (f : ZMod a.m ≃ V) : Within (.one a f) a.width a.weight := ⟨by simp, by simp⟩
theorem many (a : Lane) (n) (f : (Fin n → ZMod a.m) ≃ V) : Within (.many a n f) (n * a.width) (n * a.weight) := ⟨by simp, by simp⟩
theorem via (h : Within C w t) (f : V ≃ W) : Within (C.via f) w t := ⟨h.width, h.weight⟩
theorem prod (h : Within C w t) (h' : Within D w' t') : Within (C.prod D) (w + w') (t + t') :=
  ⟨(Fintype.sum_sum_type _).trans_le (add_le_add h.width h'.width), (Fintype.sum_sum_type _).trans_le (add_le_add h.weight h'.weight)⟩
theorem pi [Fintype ι] {U : ι → Type} {C : (x : ι) → Laned (U x)} {n : ℕ} (h : ∀ x, Within (C x) w t) (c : Fintype.card ι ≤ n) :
    Within (.pi C) (n * w) (n * t) :=
  ⟨(Fintype.sum_sigma _).trans_le ((sum_le_card_nsmul _ _ _ fun x _ => (h x).width).trans (Nat.mul_le_mul_right _ c)),
    (Fintype.sum_sigma _).trans_le ((sum_le_card_nsmul _ _ _ fun x _ => (h x).weight).trans (Nat.mul_le_mul_right _ c))⟩
theorem pi_two [Fintype ι] {U : ι → Type} {C : (x : ι) → Laned (U x)} {n n' : ℕ} (P : ι → Prop) (h : ∀ x, ¬ P x → Within (C x) w t) (h' : ∀ x, P x → Within (C x) w' t')
    (c : Fintype.card ι ≤ n) (c' : #{x | P x} ≤ n') : Within (.pi C) (n' * w' + n * w) (n' * t' + n * t) := by
  have k (f : ι → ℕ) {a a'} (u : ∀ x, ¬ P x → f x ≤ a) (u' : ∀ x, P x → f x ≤ a') : ∑ x, f x ≤ n' * a' + n * a := by
    rw [← sum_filter_add_sum_filter_not univ P]
    exact add_le_add ((sum_le_card_nsmul _ _ _ fun x y => u' x (mem_filter.1 y).2).trans (Nat.mul_le_mul_right _ c'))
      ((sum_le_card_nsmul _ _ _ fun x y => u x (mem_filter.1 y).2).trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans c)))
  exact ⟨(Fintype.sum_sigma _).trans_le (k _ (fun x y => (h x y).width) fun x y => (h' x y).width),
    (Fintype.sum_sigma _).trans_le (k _ (fun x y => (h x y).weight) fun x y => (h' x y).weight)⟩
end Within

/-! ## Long streams -/
/-- The bits of all strings of all entries. -/
abbrev Spots (C : Laned V) := Σ i, Fin ((C.kind i).spares + 1) × Fin (C.kind i).cell
theorem card_spots {C : Laned V} {w t} (h : Within C w t) : Fintype.card (Spots C) ≤ w := by
  simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Lane.width] using h.width
/-- Each entry is the first of its strings that fits, reduced, or zero. `pos` gives each bit of each string a place of its own. -/
def readAt (C : Laned V) (bits : Raw ≃ (T → Fin 2)) (pos : Spots C ↪ T) (t : Raw) : V :=
  C.e fun i => spared (C.kind i).k _ (b := (C.kind i).b) fun s => finFunctionFinEquiv fun β => bits t (pos ⟨i, s, β.castLE (C.kind i).b_le⟩)
theorem readAt_near [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] {C : Laned V} {w t} (h : Within C w t) (bits : Raw ≃ (T → Fin 2)) (pos : Spots C ↪ T) :
    statDist ((unif Raw).map (readAt C bits pos)) (unif V) ≤ t / 2 ^ 290 := by
  let at' : (Σ i, Fin ((C.kind i).spares + 1) × Fin (C.kind i).b) ↪ T :=
    Embedding.trans ⟨fun x => (⟨x.1, x.2.1, x.2.2.castLE (C.kind x.1).b_le⟩ : Spots C), by
      rintro ⟨i, s, β⟩ ⟨j, t, γ⟩ e
      obtain rfl : i = j := congrArg Sigma.fst e
      obtain ⟨rfl, e⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
      obtain rfl : β = γ := Fin.castLE_injective _ e
      rfl⟩ pos
  refine (Proof.sparedAll C.ι Raw ({x // ¬ x ∈ Set.range at'} → Fin 2) V (fun i => (C.kind i).k) (fun i => (C.kind i).m) (fun i => (C.kind i).b)
    (fun i => (C.kind i).spares) (fun i => (C.kind i).fit)
    (bits.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range at') _).trans (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.ofInjective at' at'.injective).symm (.refl _)).trans ((Equiv.piCurry fun _ _ => Fin 2).trans
        (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv)))) (.refl _)))) C.e).trans ?_
  refine (sum_le_sum fun i _ => (C.kind i).loss).trans ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.weight) (by positivity)

/-- The refused strings of each entry. -/
def refusedOf (C : Laned V) (bits : Raw ≃ (T → Fin 2)) (pos : Spots C ↪ T) (t : Raw) (i : C.ι) : Finset (Fin ((C.kind i).spares + 1)) :=
  refusedAt ((C.kind i).k * (C.kind i).m) (b := (C.kind i).b) fun s => finFunctionFinEquiv fun β => bits t (pos ⟨i, s, β.castLE (C.kind i).b_le⟩)
/-- One mark for each string. -/
def marks (C : Laned V) (r : (i : C.ι) → Finset (Fin ((C.kind i).spares + 1))) : List Bool :=
  (univ : Finset (Σ i, Fin ((C.kind i).spares + 1))).toList.map fun x => decide (x.2 ∈ r x.1)
/-- What time shows of such a stream: one mark for each string, which is true if the string is refused. Spares after the string that is taken have marks too. -/
def refusedIn (C : Laned V) (bits : Raw ≃ (T → Fin 2)) (pos : Spots C ↪ T) : Raw → List Bool := marks C ∘ refusedOf C bits pos
theorem readAt_timed [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] {C : Laned V} {w t} (h : Within C w t) (bits : Raw ≃ (T → Fin 2)) (pos : Spots C ↪ T) :
    leak (readAt C bits pos) (refusedIn C bits pos) ≤ t / 2 ^ 290 := by
  let at' : (Σ i, Fin ((C.kind i).spares + 1) × Fin (C.kind i).b) ↪ T :=
    Embedding.trans ⟨fun x => (⟨x.1, x.2.1, x.2.2.castLE (C.kind x.1).b_le⟩ : Spots C), by
      rintro ⟨i, s, β⟩ ⟨j, t, γ⟩ e
      obtain rfl : i = j := congrArg Sigma.fst e
      obtain ⟨rfl, e⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
      obtain rfl : β = γ := Fin.castLE_injective _ e
      rfl⟩ pos
  refine (Proof.coded _ _ _ _ (readAt C bits pos) (refusedOf C bits pos) (marks C)).trans ?_
  refine (Proof.sparedTimed.2 C.ι Raw ({x // ¬ x ∈ Set.range at'} → Fin 2) V (fun i => (C.kind i).k) (fun i => (C.kind i).m) (fun i => (C.kind i).b)
    (fun i => (C.kind i).spares) (fun i => (C.kind i).fit)
    (bits.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range at') _).trans (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.ofInjective at' at'.injective).symm (.refl _)).trans ((Equiv.piCurry fun _ _ => Fin 2).trans
        (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv)))) (.refl _)))) C.e).trans ?_
  refine (sum_le_sum fun i _ => (C.kind i).loss).trans ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.weight) (by positivity)

/-! ## Reading in turn -/
/-- The entries with their quotients. -/
@[reducible] def whole (C : Laned V) : Coded (fun a => (Lane.rule a).m) (V × ((i : C.ι) → Fin (C.kind i).k)) :=
  ⟨C.ι, C.kind, (Equiv.piCongrRight fun i => (C.kind i).split).trans ((Equiv.arrowProdEquivProdArrow ..).trans (C.e.prodCongr (.refl _)))⟩
variable (C : Laned V) {len : ℕ} (cut : Tail ≃ (Fin 1 → Fin len → Fin 256))
/-- The course that reads all entries in some order, each by the rule of its kind. -/
@[reducible] def turn : Course Tail := course Lane.rule (whole C) (n := 1) 0 [] cut
/-- Each entry takes the residue of the number at its place. -/
def value (v : Fin 1 → List ℕ) : V := C.e fun i => ((v 0).getD ((entries Lane.rule (whole C) (n := 1) 0 [] 0).idxOf i) 0 : ℕ)
theorem turn_fits : (turn C cut).Fits (value C) := by
  obtain ⟨ok, R, _, _, e', bij⟩ := Witness.Size.fits Lane.rule (whole C) (n := 1) 0 [] cut fun a => a.rule_ok.1
  have (i : C.ι) : Nonempty (Fin (C.kind i).k) := ⟨⟨0, (C.kind i).fit.1⟩⟩
  refine ⟨ok, ((i : C.ι) → Fin (C.kind i).k) × R, inferInstance, inferInstance, fun v => ((decode Lane.rule (whole C) (n := 1) 0 [] v).2, e' v), ?_⟩
  have : value C = fun v => (decode Lane.rule (whole C) (n := 1) 0 [] v).1 := funext fun v => congrArg C.e (funext fun i => ((C.kind i).split_cast _).symm)
  rw [this]
  exact (Equiv.prodAssoc ..).bijective.bijOn_univ.comp bij
theorem turn_seldom [Fintype Tail] {t : ℕ} (ht : Fintype.card C.ι ≤ t) (room : 32 * (2 * t + 64) ≤ len) :
    (#{x | (turn C cut).Short x} : ℝ) ≤ 1 / 2 ^ 450 * Fintype.card Tail := by
  simpa only [Nat.cast_one, one_mul] using Witness.Size.seldom Lane.rule (whole C) (n := 1) 0 [] cut Lane.rule_ok t ht fun _ => room
theorem Fits.map {c : Course Tail} {e : (Fin c.parts → List ℕ) → V} (h : c.Fits e) (f : V ≃ W) : c.Fits (f ∘ e) :=
  let ⟨ok, R, a, b, e', bij⟩ := h
  ⟨ok, R, a, b, e', (f.prodCongr (.refl R)).bijective.bijOn_univ.comp bij⟩
/-- The course that reads nothing. -/
@[reducible] def still : Course Tail := ⟨1, fun _ => len, cut, fun _ => []⟩
theorem still_long (t) : ¬ (still cut).Short t := fun ⟨k, h⟩ => by
  have nil (f w) : readOn f [] w = some [] := by cases f <;> rfl
  exact nomatch (nil _ _).symm.trans h
theorem still_fits [Subsingleton V] (v : V) : (still cut).Fits fun _ => v :=
  Proof.Strings.fits_of_bijOn ⟨fun _ _ h => by simp at h, fun _ _ => trivial, fun a ha b hb _ => funext fun k => by
    rw [List.forall₂_nil_left_iff.1 (ha k), List.forall₂_nil_left_iff.1 (hb k)], fun y _ => ⟨fun _ => [], fun _ => .nil, Subsingleton.elim ..⟩⟩
/-- Bytes with room for twice the entries and 64 more strings. -/
abbrev Roomy := Fin (32 * (2 * Fintype.card C.ι + 64)) → Fin 256
/-- Reads a value from such bytes, or takes zero. -/
def inTurn [Zero V] [Unique T] (t : T × Roomy C) : V := (turn C ((Equiv.uniqueProd _ _).trans (Equiv.funUnique _ _).symm)).read (value C) (0, t)
theorem inTurn_near [Zero V] [Fintype V] [Unique T] [Fintype T] : statDist ((unif (T × Roomy C)).map (inTurn C)) (unif V) ≤ 1 / 2 ^ 450 := by
  refine (Proof.nearly _ V _ _ 0 (turn_fits C _)).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact turn_seldom C _ le_rfl le_rfl
/-- What time shows of such bytes: the refused strings. -/
def refusedInTurn [Unique T] (t : T × Roomy C) : List Bool := (turn C ((Equiv.uniqueProd _ _).trans (Equiv.funUnique _ _).symm)).refused t 0
theorem inTurn_timed [Zero V] [Fintype V] [Unique T] [Fintype T] : leak (T := T × Roomy C) (inTurn C) (refusedInTurn C) ≤ 1 / 2 ^ 450 := by
  refine (Proof.coded _ _ _ _ _ _ fun r : Fin 1 → List Bool => r 0).trans ((Proof.nearlyTimed _ V _ _ 0 (turn_fits C _)).trans ?_)
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact turn_seldom C _ le_rfl le_rfl

end MoulinTables.Opened.Lanes
