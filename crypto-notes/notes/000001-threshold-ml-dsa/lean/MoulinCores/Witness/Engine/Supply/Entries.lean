import SeedEngine.Specified.Witness.SizeCode
import MoulinCores.Statement.Numbers

/-! # Values of Serac as entries that are read from bytes

An entry is a number of up to 260 bits, a residue modulo `q`, a string of eight bytes under the largest multiple of `P`, or an exponent of the link. A
residue modulo `P` is the remainder of such a string, and the quotient serves nothing. -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Specified SeedEngine.Specified.Witness.Size

/-- The kinds of entries. -/
inductive Item | bits (n : Fin 260) | residue | wide | exponent
instance : Fintype Item := Fintype.ofEquiv _ (proxy_equiv% Item)
/-- The number of multiples of `P` that fit eight bytes. -/
abbrev times : ℕ := (2 ^ 64 - 1) / prime
/-- Whole bytes for `n + 1` bits, BelowQ, eight bytes under the largest multiple of `P`, and 33 bytes with one string skipped. -/
@[reducible] def rule : Item → Rule
  | .bits n => ⟨n / 8 + 1, n + 1, 2 ^ (n.val + 1)⟩ | .residue => .belowQ | .wide => ⟨8, 64, times * prime⟩ | .exponent => ⟨33, 260, 2 ^ 260 - 1⟩
/-- The number of spare strings of an entry in a long stream. -/
def spares : Item → ℕ | .bits _ => 0 | .residue => 32 | .wide => 16 | .exponent => 1

set_option exponentiation.threshold 600 in
theorem rule_ok (a : Item) : (rule a).Ok ∧ (rule a).bytes ≤ 33 ∧ (rule a).refusal ≤ 1 / 2 ^ 8 := by
  rcases a with n | _ | _ | _
  · have := n.2
    exact ⟨⟨Nat.succ_pos _, by show n.val + 1 ≤ 8 * (n.val / 8 + 1); omega, by positivity, le_rfl⟩, by show n.val / 8 + 1 ≤ 33; omega,
      by simp [Rule.refusal]⟩
  · exact ⟨(Proof.stringFigures.1 _ (by simp)).1, by decide, (Proof.stringFigures.1 _ (by simp)).2.le⟩
  all_goals exact ⟨⟨by norm_num, by norm_num, by norm_num [Common.q], by norm_num [Common.q]⟩, by norm_num, by norm_num [Rule.refusal, Common.q]⟩
instance (a : Item) : NeZero (rule a).m := ⟨(rule_ok a).1.2.2.1.ne'⟩
set_option exponentiation.threshold 1200 in
theorem lost (a : Item) : (1 - ((rule a).m : ℝ) / 2 ^ (rule a).bits) ^ (spares a + 1) ≤ 1 / 2 ^ 320 + if a = .wide then 1 / 2 ^ 273 else 0 := by
  rcases a with n | _ | _ | _
  · simp [spares]
  · simpa [spares, Rule.belowQ] using Proof.stringFigures.2.2.2.1.le
  · norm_num [spares, Common.q]
  · rw [if_neg nofun]; norm_num [spares]

/-- A value with a rest that nobody reads, as a tuple of entries. -/
structure Code (V : Type) where
  W : Type
  [fin : Fintype W] [some : Nonempty W]
  C : Coded (fun a => (rule a).m) (V × W)
attribute [instance] Code.fin Code.some
namespace Code
variable {V V' X : Type}
@[reducible] def via (c : Code V) (e : V ≃ V') : Code V' := ⟨c.W, c.C.via (e.prodCongr (.refl _))⟩
@[reducible] def prod (c : Code V) (d : Code V') : Code (V × V') := ⟨c.W × d.W, (c.C.prod d.C).via (.prodProdProdComm ..)⟩
@[reducible] def pi [Fintype X] {V : X → Type} (c : (x : X) → Code (V x)) : Code ((x : X) → V x) :=
  ⟨(x : X) → (c x).W, (Coded.pi fun x => (c x).C).via (.arrowProdEquivProdArrow ..)⟩
/-- At most `t` entries, of which at most `w` are strings for `P`. With none of these there is no rest. -/
def Small (c : Code V) (t w : ℕ) : Prop := Fintype.card c.C.ι ≤ t ∧ c.C.tally .wide ≤ w ∧ (w = 0 → Subsingleton c.W)
theorem Small.prod {c : Code V} {d : Code V'} {t w t' w'} (h : c.Small t w) (h' : d.Small t' w') : (c.prod d).Small (t + t') (w + w') :=
  ⟨(Fintype.card_sum ..).trans_le (add_le_add h.1 h'.1), (Coded.tally_prod ..).trans_le (add_le_add h.2.1 h'.2.1), fun z =>
    have := h.2.2 (by omega); have := h'.2.2 (by omega); inferInstanceAs (Subsingleton (_ × _))⟩
end Code

/-- The values have such a code. -/
def Has (V : Type) (t w : ℕ) : Prop := ∃ c : Code V, c.Small t w
namespace Has
variable {V V' X : Type} {t w t' w' k : ℕ}
theorem one (a : Item) (h : a ≠ .wide) (e : ZMod (rule a).m ≃ V) : Has V 1 0 :=
  ⟨⟨Unit, .one a (e.trans (Equiv.prodUnique _ _).symm)⟩, le_rfl, by rw [Coded.tally_one, if_neg h], fun _ => inferInstanceAs (Subsingleton Unit)⟩
theorem bits (n : ℕ) (h : n < 260) : Has (ZMod (2 ^ (n + 1))) 1 0 := one (.bits ⟨n, h⟩) nofun (.refl _)
theorem bit : Has (ZMod 2) 1 0 := bits 0 (by norm_num)
theorem residue : Has Fq 1 0 := one .residue nofun (.refl _)
theorem exponent : Has (ZMod (2 ^ 260 - 1)) 1 0 := one .exponent nofun (.refl _)
instance : NeZero times := ⟨by norm_num [Common.q]⟩
theorem wide : Has Fp 1 1 :=
  ⟨⟨Fin times, .one .wide ((ZMod.finEquiv _).symm.toEquiv.trans (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    ((ZMod.finEquiv prime).toEquiv.prodCongr (.refl _)))))⟩, le_rfl, by rw [Coded.tally_one, if_pos rfl], nofun⟩
theorem via (h : Has V t w) (e : V ≃ V') : Has V' t w := let ⟨c, h⟩ := h; ⟨c.via e, h⟩
theorem prod (h : Has V t w) (h' : Has V' t' w') : Has (V × V') (t + t') (w + w') := let ⟨c, h⟩ := h; let ⟨d, h'⟩ := h'; ⟨c.prod d, h.prod h'⟩
theorem mono (h : Has V t w) (a : t ≤ t') (b : w ≤ w') : Has V t' w' :=
  let ⟨c, h⟩ := h; ⟨c, h.1.trans a, h.2.1.trans b, fun z => h.2.2 (by omega)⟩
theorem pi [Fintype X] {V : X → Type} (hk : Fintype.card X ≤ k) (h : ∀ x, Has (V x) t w) : Has ((x : X) → V x) (k * t) (k * w) := by
  choose c hc using h
  have up {g : X → ℕ} {n} (e : ∀ x, g x ≤ n) : ∑ x, g x ≤ k * n :=
    (sum_le_card_nsmul _ _ n fun x _ => e x).trans (Nat.mul_le_mul_right _ hk)
  refine ⟨.pi c, (Fintype.card_sigma ..).trans_le (up fun x => (hc x).1), (Coded.tally_pi ..).trans_le (up fun x => (hc x).2.1), fun z => ?_⟩
  refine ⟨fun a b => funext fun x => ?_⟩
  have : 0 < k := (Fintype.card_pos_iff.2 ⟨x⟩).trans_le hk
  exact ((hc x).2.2 ((Nat.mul_eq_zero.1 z).resolve_left this.ne')).elim _ _
theorem fin {n : ℕ} {V : Fin n → Type} (hk : n ≤ k) (h : ∀ x, Has (V x) t w) : Has ((x : Fin n) → V x) (k * t) (k * w) :=
  pi ((Fintype.card_fin n).trans_le hk) h
/-- With no string for `P` the entries are the value. -/
theorem exact (h : Has V t 0) : ∃ C : Coded (fun a => (rule a).m) V, Fintype.card C.ι ≤ t ∧ ∀ i, C.kind i ≠ .wide := by
  obtain ⟨c, a, b, e⟩ := h
  have := e rfl
  have : Unique c.W := uniqueOfSubsingleton (Classical.arbitrary _)
  refine ⟨c.C.via (Equiv.prodUnique _ _), a, fun i hi => ?_⟩
  rw [Coded.tally_eq, Nat.le_zero, card_eq_zero] at b
  exact notMem_empty i (b ▸ mem_filter.2 ⟨mem_univ _, hi⟩)
end Has

/-! ## Long streams -/
/-- A page of 1,088 bytes. -/
abbrev Page := Fin 1088 → Fin 256
section Long
variable {V Raw T : Type} (c : Code V)
/-- The bits of all strings and spare strings. -/
abbrev Bits := Σ i, Fin (spares (c.C.kind i) + 1) × Fin (rule (c.C.kind i)).bits
/-- Each entry is the first of its strings that fits, or zero. -/
def readAt (bits : Raw ≃ (T → Fin 2)) (pos : Bits c ↪ T) (t : Raw) : V :=
  (c.C.e fun i => spared 1 _ (b := (rule (c.C.kind i)).bits) fun s => finFunctionFinEquiv fun β => bits t (pos ⟨i, s, β⟩)).1
theorem readAt_near [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (bits : Raw ≃ (T → Fin 2)) (pos : Bits c ↪ T) {t w} (h : c.Small t w) :
    statDist ((unif Raw).map (readAt c bits pos)) (unif V) ≤ t / 2 ^ 320 + w / 2 ^ 273 := by
  have a := Proof.sparedAll_one c.C.ι Raw ({x // ¬ x ∈ Set.range pos} → Fin 2) (V × c.W) (fun i => (rule (c.C.kind i)).m) (fun i => (rule (c.C.kind i)).bits)
    (fun i => spares (c.C.kind i)) (fun i => (rule_ok _).1.2.2.2)
    (bits.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) _).trans (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.ofInjective pos pos.injective).symm (.refl _)).trans ((Equiv.piCurry fun _ _ => Fin 2).trans
        (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv)))) (.refl _)))) c.C.e
  have b := (statDist_map _ _ Prod.fst).trans a
  rw [PMF.map_comp, show (unif (V × c.W)).map Prod.fst = unif V from ext_mean fun _ => by simp [mean_unif_prod]] at b
  refine b.trans ((sum_le_sum fun i _ => lost _).trans ?_)
  have x : (Fintype.card c.C.ι : ℝ) ≤ t := by exact_mod_cast h.1
  have y : (#{i | c.C.kind i = .wide} : ℝ) ≤ w := by rw [← Coded.tally_eq]; exact_mod_cast h.2.1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, mul_one_div]
  gcongr
/-- The refused strings, each by the number of its entry and its own number. -/
def refusedIn (bits : Raw ≃ (T → Fin 2)) (pos : Bits c ↪ T) (t : Raw) : Set (ℕ × ℕ) :=
  {x | ∃ i s, x = ((Fintype.equivFin _ i).val, s.val) ∧ s ∈ refusedAt (1 * (rule (c.C.kind i)).m) (b := (rule (c.C.kind i)).bits)
    fun s : Fin (spares (c.C.kind i) + 1) => finFunctionFinEquiv fun β => bits t (pos ⟨i, s, β⟩)}
theorem leak_fst {A W S : Type} [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (f : A → V × W) (h : A → S) :
    leak (fun t => (f t).1) h ≤ leak f h := by
  refine le_of_eq_of_le ?_ (statDist_map _ _ (Prod.map Prod.fst id))
  rw [leak, PMF.map_comp, PMF.map_bind]
  congr 1
  exact ext_mean fun _ => by simp [mean_unif_prod]
theorem readAt_timed [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (bits : Raw ≃ (T → Fin 2)) (pos : Bits c ↪ T) {t w} (h : c.Small t w) :
    leak (readAt c bits pos) (refusedIn c bits pos) ≤ t / 2 ^ 320 + w / 2 ^ 273 := by
  have a := Proof.sparedTimed.2 c.C.ι Raw ({x // ¬ x ∈ Set.range pos} → Fin 2) (V × c.W) (fun _ => 1) (fun i => (rule (c.C.kind i)).m)
    (fun i => (rule (c.C.kind i)).bits) (fun i => spares (c.C.kind i)) (fun i => ⟨le_rfl, (one_mul _).trans_le (rule_ok _).1.2.2.2⟩)
    (bits.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) _).trans (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.ofInjective pos pos.injective).symm (.refl _)).trans ((Equiv.piCurry fun _ _ => Fin 2).trans
        (Equiv.piCongrRight fun _ => (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv)))) (.refl _)))) c.C.e
  have b := (Proof.coded _ _ _ (Set (ℕ × ℕ)) _ _ fun r => {x | ∃ i s, x = ((Fintype.equivFin _ i).val, Fin.val s) ∧ s ∈ r i}).trans ((leak_fst _ _).trans a)
  simp only [Nat.cast_one, one_mul (M := ℝ)] at b
  refine b.trans ((sum_le_sum fun i _ => lost _).trans ?_)
  have x : (Fintype.card c.C.ι : ℝ) ≤ t := by exact_mod_cast h.1
  have y : (#{i | c.C.kind i = .wide} : ℝ) ≤ w := by rw [← Coded.tally_eq]; exact_mod_cast h.2.1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, mul_one_div]
  gcongr
theorem card_bits {t w} (h : c.Small t w) : Fintype.card (Bits c) ≤ t * 8704 := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ 8704 fun i _ => ?_).trans (Nat.mul_le_mul_right _ h.1)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rcases c.C.kind i with n | _ | _ | _
  · have := n.2; show (0 + 1) * (n.val + 1) ≤ _; omega
  all_goals decide
/-- The bits of the pages under `k` keys. -/
def pageBits (k n : ℕ) : (Fin k → Fin n → Page) ≃ (Fin k × Fin n × Fin 8704 → Fin 2) :=
  (Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ => (finFunctionFinEquiv (m := 2) (n := 8)).symm).trans
    (flat (a := 1088) (b := 8))).trans (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm
/-- The function reads each entry of a code by spare strings, from the pages under the key `home` of the entry, and no bit serves two strings. -/
def Spares {k n : ℕ} (home : c.C.ι → Fin k) (read : (Fin k → Fin n → Page) → V) : Prop :=
  ∃ pos : Bits c ↪ Fin k × Fin n × Fin 8704, (∀ x, (pos x).1 = home x.1) ∧ read = readAt c (pageBits k n) pos
theorem exists_spares [Fintype V] [Nonempty V] {t w k n} (h : c.Small t w) (room : t ≤ n) (home : c.C.ι → Fin k) :
    ∃ read : (Fin k → Fin n → Page) → V, Spares c home read ∧ statDist ((unif _).map read) (unif V) ≤ t / 2 ^ 320 + w / 2 ^ 273 := by
  obtain ⟨e⟩ : Nonempty (Bits c ↪ Fin n × Fin 8704) := Embedding.nonempty_of_card_le ((card_bits c h).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_right _ room))
  exact ⟨_, ⟨⟨fun x => (home x.1, e x), fun _ _ z => e.injective (congrArg Prod.snd z)⟩, fun _ => rfl, rfl⟩, readAt_near c _ _ h⟩
/-- The same, where `refused` gives all strings that do not fit. -/
def Shows {k n : ℕ} (home : c.C.ι → Fin k) (read : (Fin k → Fin n → Page) → V) (refused : (Fin k → Fin n → Page) → Set (ℕ × ℕ)) : Prop :=
  ∃ pos : Bits c ↪ Fin k × Fin n × Fin 8704, (∀ x, (pos x).1 = home x.1) ∧ read = readAt c (pageBits k n) pos ∧ refused = refusedIn c (pageBits k n) pos
theorem exists_shows [Fintype V] [Nonempty V] {t w k n} (h : c.Small t w) (room : t ≤ n) (home : c.C.ι → Fin k) :
    ∃ (read : (Fin k → Fin n → Page) → V) (refused : _), Shows c home read refused ∧ statDist ((unif _).map read) (unif V) ≤ t / 2 ^ 320 + w / 2 ^ 273 ∧
      leak read refused ≤ t / 2 ^ 320 + w / 2 ^ 273 := by
  obtain ⟨_, ⟨pos, a, -⟩, -⟩ := exists_spares c h room home
  exact ⟨_, _, ⟨pos, a, rfl, rfl⟩, readAt_near c _ _ h, readAt_timed c _ _ h⟩
end Long

/-! ## Streams that are read in turn -/
section Turn
variable {V Tail : Type} (C : Coded (fun a => (rule a).m) V) {len : ℕ} (cut : Tail ≃ (Fin 1 → Fin len → Fin 256))
/-- The course that reads all entries from one string of bytes. -/
@[reducible] def along : Course Tail := course rule C (n := 1) 0 [] cut
theorem along_fits : (along C cut).Fits (decode rule C (n := 1) 0 []) := fits rule C _ _ _ fun a => (rule_ok a).1
theorem along_short [Fintype Tail] {t} (h : Fintype.card C.ι ≤ t) (room : 33 * (2 * t + 64) ≤ len) :
    (#{x | (along C cut).Short x} : ℝ) ≤ 1 / 2 ^ 450 * Fintype.card Tail := by
  refine (Proof.runsOut Tail (along C cut) t 33 (t + 64) (1 / 2 ^ 8) (fun k => ⟨?_, le_of_eq_of_le (by ring) room, fun d hd => ?_⟩) (by positivity)).trans ?_
  · exact (List.length_map _).trans_le ((length_entries ..).trans h)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact rule_ok _
  · have := (Proof.stringFigures.2.1 t).le
    show ((1 : ℕ) : ℝ) * _ * _ ≤ _
    rw [Nat.cast_one, one_mul]
    gcongr
theorem along_near [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] {t} (h : Fintype.card C.ι ≤ t) (room : 33 * (2 * t + 64) ≤ len) (v : V) :
    statDist ((unif Tail).map fun x => (along C cut).read (decode rule C (n := 1) 0 []) (v, x)) (unif V) ≤ 1 / 2 ^ 450 := by
  refine (Proof.nearly _ V _ _ v (along_fits C cut)).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact along_short C cut h room
theorem along_timed [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] {t} (h : Fintype.card C.ι ≤ t) (room : 33 * (2 * t + 64) ≤ len) (v : V) :
    leak (fun x => (along C cut).read (decode rule C (n := 1) 0 []) (v, x)) (along C cut).refused ≤ 1 / 2 ^ 450 := by
  refine (Proof.nearlyTimed _ V _ _ v (along_fits C cut)).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact along_short C cut h room
theorem along_rules {d} (h : ∀ i, C.kind i ≠ .wide) {k} (hd : d ∈ (along C cut).rules k) : ∃ a, a ≠ .wide ∧ d = rule a :=
  let ⟨i, _, e⟩ := List.mem_map.1 hd; ⟨_, h i, e.symm⟩
end Turn

end MoulinCores.Run.Bytewise
