import MoulinTables.Statement.Engine.Opened
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Setup.Witness.Serves
import SeedEngine.Setup.Witness.Hedged
import SeedEngine.Witness.Covers

/-! # Hash, streams and set-up that meet the premises

Pages have 1,088 bytes. A stream is read as one number, modulo the number of values. This reading is not the sampler of the specification, and serves to show
that the premises and the sizes can be met together. The KEM hides nothing, the dealer gives one key to all pairs and sets, the hashes of the set-up are zero and `F` under pair keys is arbitrary.
So both set-ups are toys, the terms of the set-up may be near 1 on them, and no bound under 1 is shown. The premises on a build read none of these functions (`any_origin`, and
`Witness/Engine/Rehashed` for the hashes). That the pieces `υ_U` must not be
named freely is shown on values in `Witness/Named`. -/
noncomputable section
namespace MoulinTables.Opened.Witness
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open SeedEngine.Setup.Witness SeedEngine.Setup.Witness.Serving
open GyreHelped.Links (Key Digest)

/-! ## Sizes in bits -/
/-- The type has at most `2^n` elements. -/
structure Bits (T : Type) (n : ℕ) : Prop where (fin : Finite T) (le : Nat.card T ≤ 2 ^ n)
namespace Bits
variable {T U ι : Type} {m n : ℕ}
theorem mono (h : Bits T m) (e : m ≤ n) : Bits T n := ⟨h.fin, h.le.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem prod (a : Bits T m) (b : Bits U n) : Bits (T × U) (m + n) :=
  have := a.fin; have := b.fin
  ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul a.le b.le⟩
theorem pi [Fintype ι] {β : ι → Type} {k : ℕ} (a : ∀ i, Bits (β i) m) (b : Fintype.card ι ≤ k) : Bits ((i : ι) → β i) (k * m) :=
  have : ∀ i, Finite (β i) := fun i => (a i).fin
  ⟨inferInstance, by
    rw [Nat.card_pi, mul_comm, pow_mul]
    exact (prod_le_pow_card _ _ _ fun i _ => (a i).le).trans (Nat.pow_le_pow_right (Nat.two_pow_pos m) b)⟩
theorem of_inj (f : T → U) (i : Injective f) (b : Bits U n) : Bits T n :=
  have := b.fin
  ⟨.of_injective f i, (Nat.card_le_card_of_injective f i).trans b.le⟩
theorem of_card [Fintype T] (h : Fintype.card T ≤ 2 ^ n) : Bits T n := ⟨inferInstance, Nat.card_eq_fintype_card.trans_le h⟩
theorem zmod (m : ℕ) [NeZero m] (h : m ≤ 2 ^ n) : Bits (ZMod m) n := ⟨inferInstance, (Nat.card_zmod m).trans_le h⟩
theorem card [Fintype T] (h : Bits T n) : Fintype.card T ≤ 2 ^ n := Nat.card_eq_fintype_card.symm.trans_le h.le
end Bits
/-- With no link, three rings of at most 5,632 bits an element, 13 levels, nine slots and 25 holders, masks of the check and blinds take `2^23` bits. -/
theorem seeded_bits (G : Setting) [IsEmpty G.Mod] {w : ℕ} (s : Bits G.Stream w) (deep : G.deep = 0) (top : G.top ≤ 13) (rings : Fintype.card G.Rg ≤ 3)
    (slots : Fintype.card G.σ ≤ 9) (holders : Fintype.card G.H ≤ 25) (r : ∀ c, Bits (G.ring c).Λ 5632) : Bits (Seeded G) (w + 2 ^ 23) := by
  have none : IsEmpty (Fin (parts G.deep)) := by rw [deep]; exact Fin.isEmpty'
  have a := (Bits.pi (fun _ : Bool => r .two) (Fintype.card_bool.le)).prod
    ((Bits.pi (fun c => Bits.pi (fun _ : Fin G.top => Bits.pi (fun _ : Fin 14 => r c) (Fintype.card_fin _).le) ((Fintype.card_fin _).trans_le top)) rings).prod
      (Bits.pi (fun c => Bits.pi (fun _ : G.σ => r c) slots) rings))
  have side : Bits G.Side _ := .of_inj (fun s : G.Side => (s.coin, s.level, s.last)) (by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    congr <;> funext _ t <;> first | exact isEmptyElim t.1 | exact isEmptyElim t) a
  have tested : Fintype.card G.Tested ≤ 11 := by simp only [Fintype.card_option]; omega
  exact (s.prod (side.prod (Bits.pi (fun _ : G.H => Bits.pi (fun c => Bits.pi (fun _ : G.Tested => r c) tested) rings) holders))).mono (by norm_num)

/-! ## A number modulo the number of values -/
section Reading
variable (V T : Type) [Fintype V] [Nonempty V] [Fintype T] [Nonempty T]
/-- The value that a stream gives. -/
def modulo (t : T) : V := (Fintype.equivFin V).symm ⟨(Fintype.equivFin T t).val % Fintype.card V, Nat.mod_lt _ Fintype.card_pos⟩
variable {V T} (h : Fintype.card V * 2 ^ 300 ≤ Fintype.card T)
include h
theorem ratio : (Fintype.card V : ℝ) / Fintype.card T ≤ 1 / 2 ^ 300 := by
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), one_mul]; exact_mod_cast h
theorem modulo_near : statDist ((unif T).map (modulo V T)) (unif V) ≤ 1 / 2 ^ 300 := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Fintype.card T) := ⟨Fintype.card_ne_zero⟩
  have k := Keyed.Witness.mod_near (Fintype.card T) (Fintype.card V)
  rw [← unif_map_equiv (Fintype.equivFin V).symm, ← unif_map_equiv (Fintype.equivFin T).symm]
  refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (Fintype.equivFin V).symm)) (k.trans (ratio h))
  rw [PMF.map_comp, PMF.map_comp]
  congr 2; funext i; simp [modulo]
/-- A reading that takes the given value on few streams alone, and is exactly uniform. -/
theorem exists_reader : ∃ (read : V × T → V) (short : Finset T), (#short : ℝ) ≤ 1 / 2 ^ 300 * Fintype.card T ∧
    (unif (V × T)).map read = unif V ∧ ∀ t ∉ short, ∀ u u', read (u, t) = read (u', t) := by
  let c := Fintype.card V
  obtain ⟨e⟩ : Nonempty (T ≃ (V × Fin (Fintype.card T / c)) ⊕ Fin (Fintype.card T % c)) :=
    Fintype.card_eq.1 (by simp [c, Nat.div_add_mod])
  refine ⟨fun y => (e y.2).elim Prod.fst fun _ => y.1, univ.map ⟨fun i => e.symm (.inr i), fun _ _ z => Sum.inr.inj (e.symm.injective z)⟩, ?_, ?_,
    fun t ht u u' => ?_⟩
  · have := (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).1 (ratio h)
    rw [card_map, card_univ, Fintype.card_fin]
    exact le_trans (by exact_mod_cast (Nat.mod_lt _ Fintype.card_pos).le) this
  · let f (y : V × T) : V := (e y.2).elim Prod.fst fun _ => y.1
    have move (v w : V) : (unif (V × T)).map f v = (unif (V × T)).map f w := by
      let σ := Equiv.swap v w
      let Φ : V × T ≃ V × T := σ.prodCongr (e.trans (((σ.prodCongr (.refl _)).sumCongr (.refl _)).trans e.symm))
      have c (y : V × T) : f (Φ y) = σ (f y) := by
        rcases z : e y.2 with a | a <;> simp [f, Φ, z]
      rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv Φ]
      refine congrArg _ (funext fun y => congrArg ind (propext ?_))
      rw [c, Equiv.apply_eq_iff_eq_symm_apply]; simp [σ]
    refine PMF.ext fun v => ?_
    have s := ((unif (V × T)).map f).tsum_coe
    rw [tsum_fintype, sum_congr rfl fun w _ => move w v, sum_const, card_univ, nsmul_eq_mul] at s
    rw [unif_apply]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact s)
  · rcases z : e t with a | a
    · simp [z]
    · exact absurd (mem_map.2 ⟨a, mem_univ _, (e.symm_apply_eq).2 z.symm⟩) ht
end Reading

/-! ## The build -/
/-- A page of 1,088 bytes, and `n` pages under each of `k` keys. -/
abbrev Page := Fin 1088 → Fin 256
@[inherit_doc Page, reducible] def reach (k n : ℕ) : Reach (Fin n) := ⟨k, fun _ => n, fun _ => .refl _⟩
theorem card_page : Fintype.card Page = 2 ^ 8704 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem card_pages (k n : ℕ) : Fintype.card ((reach k n).Pages Page) = 2 ^ (8704 * (n * k)) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Fin k → Fin n → Page) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Page), card_page, Nat.card_fin, Nat.card_fin, ← pow_mul, ← pow_mul]
theorem paged_reader (V T : Type) [Fintype V] [Nonempty V] [Fintype T] [Nonempty T] {n w : ℕ} (join : (reach 1 n).Pages Page ≃ T) (c : Bits V w)
    (d : w + 300 ≤ 8704 * (n * 1)) : ∃ (read : V × T → V) (short : Finset T), (#short : ℝ) ≤ 1 / 2 ^ 300 * Fintype.card T ∧
      (unif (V × T)).map read = unif V ∧ ∀ t ∉ short, ∀ u u', read (u, t) = read (u', t) :=
  exists_reader (by
    refine (Nat.mul_le_mul_right _ c.card).trans (le_of_le_of_eq ?_ ((card_pages 1 n).symm.trans (Fintype.card_congr join)))
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos d)
/-- The keys for covers among 25 holders on nine slots are at most `2^16`, and each has two members or more (ten, by `wide_ok`). -/
theorem covers_few : #(SeedEngine.Witness.wideCover ∅).family ≤ 2 ^ 16 ∧ ∀ B ∈ (SeedEngine.Witness.wideCover ∅).family, 2 ≤ #B := by
  refine ⟨?_, fun B h => by rw [(SeedEngine.Witness.wide_ok ∅ (by simp)).2.2.2.2.1 B h]; simp⟩
  have sub (S : Finset (Finset (Fin 25))) (hS : ∀ O, SeedEngine.Witness.WideAnchor O → O ∈ S) :
      #(SeedEngine.Witness.wideCover ∅).family ≤ #(S ×ˢ (univ : Finset (Fin 25))) := by
    refine (card_le_card (t := (S ×ˢ univ).image fun y => insert y.2 y.1) fun B h => ?_).trans card_image_le
    obtain ⟨O, a, j, -, e⟩ := (mem_filter.1 h).2
    exact mem_image.2 ⟨(O, j), mem_product.2 ⟨hS O a, mem_univ _⟩, Eq.trans (by ext; simp only [mem_insert]) e⟩
  refine (sub (powersetCard 9 (Iio 12) ∪ powersetCard 9 (Ici 12)) fun O a =>
    mem_union.2 (a.2.imp (fun b => mem_powersetCard.2 ⟨b, a.1⟩) fun b => mem_powersetCard.2 ⟨b, a.1⟩)).trans ?_
  · rw [card_product, card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
    rw [card_powersetCard, card_powersetCard, Fin.card_Iio, Fin.card_Ici]
    exact (by decide +kernel : (Nat.choose 12 9 + Nat.choose 13 9) * 25 ≤ 2 ^ 16)
variable (G : Setting) [G.Chosen] (n : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail)
@[reducible] def hashing : Hashing G where
  Page := Page
  No := Fin n
  first := reach 1 n
  join := join
  Fresh := Fin 64 → Fin 256
  Beside := G.H × Digest
/-- Four keys under the label of a seed, and none under the one label of another step, which gives 32 bytes. -/
def keysAt : G.Use ⊕ Unit → ℕ | .inl (.seed ..) => 4 | _ => 0
/-- Pads, MACs and covers are read from the answer of `F`, which is 300 bits longer than the values. -/
def plainBits : G.Use ⊕ Unit → ℕ | .inl (.seed ..) => 0 | .inl u => Nat.clog 2 (Fintype.card (Use.Ans G u)) + 300 | .inr _ => 256
@[reducible] def streaming : Streaming (hashing G n join) where
  Key := Key
  Other := Unit
  reach l := reach (keysAt G l) n
  Plain l := Fin (2 ^ plainBits G l)
  read _ u := modulo (Use.Ans G u) _
  seeds u h := by cases u <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl h
variable [Nonempty G.H]
/-- A toy set-up with one run for each holder and constant hashes. -/
@[reducible] def setup : Setup.Setting :=
  under G (streaming G n join).short (Classical.arbitrary _) Key (fun _ => 0) (fun _ => 0) fun _ => 0
/-- On the toy KEM, or from a toy dealer, which gives one key under all labels. -/
def origin : Bool → Origin (setup G n join)
  | true => .kem _ (Fresh.toyHedging _ (fun _ z => Classical.choice (Setup.Setting.Label.some _ z)) (Fin 64 → Fin 256))
  | false => .dealer { Fresh := Fin 64 → Fin 256, derive := fun k _ => k, F := Classical.arbitrary _ }
@[reducible] def build (kem : Bool) : Build G :=
  ⟨hashing G n join, streaming G n join, setup G n join, serves (.refl _), ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩, Prod.mk, origin G n join kem⟩
variable {G} in
/-- The set-up runs on a KEM. -/
def onKem {P : Setup.Setting} : Origin P → Bool | .kem .. => true | .dealer _ => false
variable {G} in
/-- Failures of decapsulation, and two runs that draw the same fresh bytes. -/
def loss {P : Setup.Setting} : Origin P → ℝ
  | .kem W D => Fintype.card P.Slot * W.κ.failure + Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh
  | .dealer _ => 0
variable {G} in
/-- Strings hold the reply alone, some terms serve the engine, each holder has a run, and an honest set-up rarely fails. -/
structure Runs (V : Build G) : Prop where
  (plain : V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩) (terms : ∃ τ, V.T.fits τ) (ids : ∃ run : V.P.H → V.P.Id, Injective run)
  loss : loss V.O ≤ Fintype.card G.H ^ 2 / 2 ^ 512
variable {G} in
/-- Pages of 1,088 bytes, keys of 32 bytes, 64 fresh bytes, one key for the first coin, under the label of a seed four keys with no plain part, a label of another
step with 32 bytes, and a set-up that can run. -/
structure AsSpecified (V : Build G) : Prop where
  (page : Fintype.card V.Y.Page = 2 ^ 8704) (key : Fintype.card V.S.Key = 2 ^ 256) (fresh : Fintype.card V.Y.Fresh = 2 ^ 512)
  (first : V.Y.first.keys = 1) (names : Fintype.card V.P.Dg = 2 ^ 512)
  seed : ∀ rid U, (V.S.reach (.inl (.seed rid U))).keys = 4 ∧ Fintype.card (V.S.Plain (.inl (.seed rid U))) = 1
  layer : ∃ x, Nat.card (V.S.long.Out x) = 2 ^ 256
  runs : Runs V

/-- **A build exists on a KEM and on a dealer.** Take a setting with `f + 2` or more holders and sets for covers of two or more members, whose hash gives streams of `n`
pages, and in which the values under a seed take at least 300 bits less than `4 n` pages. Then a build with the pages, keys and fresh bytes of the specification meets the premises at `δ = 2^-300`, for
each profile whose programs read their coins from the streams. -/
theorem exists_build (G : Setting) [G.Chosen] (n w : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail) (a : G.f + 2 ≤ Fintype.card G.H)
    (b : ∀ B ∈ G.family, 2 ≤ #B) (c : Bits (Seeded G) w) (d : w + 300 ≤ 8704 * (n * 4)) (kem : Bool) : ∃ V : Build G, onKem V.O = kem ∧ AsSpecified V ∧
    ∀ (X : G.Profile) (k l : ℕ) (η : ℝ), Suffices X η → V.Ok X ⟨k, l, 1, 4, 1 / 2 ^ 300, η⟩ (4 * n) := by
  have : Nonempty G.H := Fintype.card_pos_iff.1 (by omega)
  have most (l) : keysAt G l ≤ 4 := by rcases l with (_ | _ | _ | _ | _) | _ <;> simp [keysAt]
  refine ⟨build G n join kem, by cases kem <;> rfl, ⟨card_page, ?_, ?_, rfl, ?_, fun _ _ => ⟨rfl, Fintype.card_fin _⟩, ⟨(), ?_⟩,
    rfl, ⟨(), trivial⟩, ⟨id, injective_id⟩, ?_⟩, fun X k l η h =>
    (fun r => ⟨under_ok a b, r, Proof.timed_of_const r _ fun _ _ _ => rfl, h, most, ?_, fun l => ?_⟩ : (build G n join kem).S.long.Reads X _ _ → _)
      ⟨by positivity, fun x y _ u => modulo_near ?_, .inl rfl⟩⟩
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun ..).trans (by rw [Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul])
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · change Nat.card ((Fin 0 → Fin n → Page) × Fin (2 ^ 256)) = _
    rw [Nat.card_prod, Nat.card_unique, Nat.card_fin, one_mul]
  · cases kem
    · exact div_nonneg (sq_nonneg _) (by positivity)
    · have e : Fintype.card (Fin 64 → Fin 256) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
      change _ * toyKem.failure + (Fintype.card G.H : ℝ) * Fintype.card G.H / Fintype.card (Fin 64 → Fin 256) ≤ _
      rw [toy_failure, mul_zero, zero_add, e, sq, Nat.cast_pow, Nat.cast_ofNat]
  · have e : Fintype.card ((reach (keysAt G (.inl u)) n).Pages Page × Fin (2 ^ plainBits G (.inl u))) =
        2 ^ (8704 * (n * keysAt G (.inl u)) + plainBits G (.inl u)) := by rw [Fintype.card_prod, card_pages, Fintype.card_fin, pow_add]
    refine le_of_le_of_eq ?_ ((Fintype.card_congr (.refl _)).trans e).symm
    have plain (u : G.Use) : Fintype.card (Use.Ans G u) * 2 ^ 300 ≤ 2 ^ (Nat.clog 2 (Fintype.card (Use.Ans G u)) + 300) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)
    cases u with
    | seed rid U =>
      refine (Nat.mul_le_mul_right _ c.card).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos d
    | _ => exact (plain _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; exact Nat.mul_le_mul_right _ (most l)
/-- **The premises on a build do not read the KEM, the dealer or `F` under pair keys.** Each other set-up on the same data serves in place of the toys. -/
theorem any_origin {G : Setting} [G.Chosen] {V : Build G} {X z b} (h : V.Ok X z b) (O : Origin V.P) : Build.Ok { V with O := O } X z b :=
  ⟨h.setup, h.reads, h.timed, h.suffices', h.most, h.pages⟩

end MoulinTables.Opened.Witness
