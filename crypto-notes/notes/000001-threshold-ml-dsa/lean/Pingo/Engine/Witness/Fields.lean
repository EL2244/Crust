import Pingo.Engine.Statement.Coin
import Pingo.Engine.Proof.Basic
import Pingo.Coin.Proof.Rows
import Mathlib.FieldTheory.Finite.GaloisField
/-! # The premises on sizes and public maps can be met

The fields with `2⁸` and `2²⁵⁶` elements, one inside the other, give places for up to 255 signers, fifteen nodes and a map
`bit`. With them each row of the design has a setting that meets `Ok` at the design's sizes. Its parser refuses empty pools, and
its reader refuses a message with an entry outside its round.

The witness meets the sizes of the specification and not its form: the fields are Mathlib's, in an arbitrary order, and bytes
are not modelled. The claims hold for all such choices. That the specified modulus of the large field is irreducible is not
claimed here. -/
noncomputable section
namespace Pingo.Engine.Witness
open Common Finset Function Classical Setting

/-- The field of points of bits. -/
abbrev Small := GaloisField 2 8
/-- The field of the check. -/
abbrev Large := GaloisField 2 256

instance : Fintype Small := Fintype.ofFinite _
instance : Fintype Large := Fintype.ofFinite _

theorem card_small : Fintype.card Small = 2 ^ 8 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by norm_num)
theorem card_large : Fintype.card Large = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)

/-- The small field lies in the large one. -/
def emb : Small →+* Large := (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := Small) (L := Large) (by
  rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)).some.toRingHom

/-- The elements of the small field in an order that begins with zero. -/
def elt : Fin 256 ≃ Small :=
  let e : Fin 256 ≃ Small := (Fintype.equivFinOfCardEq card_small).symm
  e.trans (Equiv.swap (e 0) 0)

theorem elt_zero : elt 0 = 0 := by simp [elt]

/-- Places for up to 255 signers, in the small field. -/
def smallPlaces {T : ℕ} (h : T ≤ 255) : Places T Small where
  x j := elt ⟨j + 1, by omega⟩
  inj j l e := by have := Fin.mk.inj (elt.injective e); exact Fin.ext (by omega)
  ne j e := by rw [← elt_zero] at e; have := congrArg Fin.val (elt.injective e); simp at this

/-- The same places in the large field. -/
def places {T : ℕ} (h : T ≤ 255) : Places T Large where
  x j := emb ((smallPlaces h).x j)
  inj := emb.injective.comp (smallPlaces h).inj
  ne j := (map_ne_zero emb).2 ((smallPlaces h).ne j)

/-- The nodes, from zero on. -/
def node (m : ℕ) : Large := emb (elt (Fin.ofNat 256 m))

theorem node_inj : Set.InjOn node (Set.Iio 15) := fun m hm n hn e => by
  have := congrArg Fin.val (elt.injective (emb.injective e))
  simp only [Set.mem_Iio, Fin.val_ofNat] at hm hn this
  omega

theorem exists_bit : ∃ b : Large →+ Bit, b 1 = 1 :=
  let ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (V := Large) one_ne_zero
  ⟨f.toAddMonoidHom, hf⟩

/-- A setting with `N` parties, names of attempts below `2¹⁶`, 32 bytes in step 1 and digests of 64 bytes. Each layout with a
list is a name, and a string is a message. -/
abbrev plain (N T f T' : ℕ) (h : T ≤ 255) (C : Circuit T') (corrupt : Finset (Fin N)) : Setting where
  Party := Fin N
  Att := Fin (2 ^ 16)
  Nonce := Fin 32 → Fin 256
  Dg := Fin 64 → Fin 256
  Name := Layout (Fin N) (Fin (2 ^ 16)) T T' × (Fin T → Fin 32 → Fin 256)
  Str := Message C.P (Fin (2 ^ 16)) Large
  Pos := Option (C.P × Fin (2 ^ 16))
  F := Large
  T := T
  f := f
  T' := T'
  place := places h
  node := node
  bit := exists_bit.choose
  circ := C
  corrupt := corrupt
  parse := some
  read _ _ := some
  spot _ p a := some (p, a)
  first := none

/-- The same setting with the two tests. -/
def setting (N T f T' : ℕ) (h : T ≤ 255) (C : Circuit T') (corrupt : Finset (Fin N)) : Setting :=
  { plain N T f T' h C corrupt with
    parse x := if x.1.atts = [] then none else some x
    read L r e := if keep (G := plain N T f T' h C corrupt) L r e = e then some e else none }

variable {N T f T' : ℕ} (h : T ≤ 255) (C : Circuit T') (corrupt : Finset (Fin N))

theorem setting_ok (h1 : 1 ≤ f) (h2 : 2 * f + 1 ≤ T) (h3 : f + 1 ≤ T') (h4 : #corrupt ≤ f) :
    (setting N T f T' h C corrupt).Ok :=
  ⟨h1, h2, h3, h4, exists_bit.choose_spec, node_inj, fun _ _ _ _ _ _ _ e => Prod.mk.inj (Option.some.inj e)⟩

/-- The design's sizes, names for each pool with an attempt, and strings that read as each message of a round. -/
structure Full (G : Setting) : Prop where
  field : Fintype.card G.F = 2 ^ 256
  nonce : Fintype.card G.Nonce = 2 ^ 256
  digest : Fintype.card G.Dg = 2 ^ 512
  attempts : Fintype.card G.Att = 2 ^ 16
  names : ∀ y, y.1.atts ≠ [] → ∃ x, G.parse x = some y
  strings : ∀ L r m, keep L r m = m → ∃ e, G.read L r e = some m

set_option exponentiation.threshold 600 in
theorem setting_full : Full (setting N T f T' h C corrupt) :=
  ⟨card_large, (Fintype.card_congr (Equiv.refl (Fin 32 → Fin 256))).trans (by simp),
    (Fintype.card_congr (Equiv.refl (Fin 64 → Fin 256))).trans (by simp), Fintype.card_fin _,
    fun y e => ⟨y, if_neg e⟩, fun _ _ m e => ⟨m, if_pos e⟩⟩

/-- The reader refuses a message with an element of the check in round 1. -/
theorem refuses_one {nE far : ℕ} (L) : (setting N T f T' h (coinCircuit T' nE far) corrupt).read L 1 (0, fun _ => 1) = none :=
  if_neg fun e => by
    have := congrFun (congrArg Prod.snd e) 1
    simp [keep, IsLevel, coinCircuit] at this

/-- The engine stops there. -/
theorem stops_one {nE far : ℕ} (s : (setting N T f T' h (coinCircuit T' nE far) corrupt).Real) (i ν L j pid)
    (live : s.runs i ν = .live L j ⟨pid, []⟩) :
    engine (.reply i ν (0, fun _ => 1)) s = pure (.stop, { s with runs := s.runs.set i ν .stopped }) := by
  have lt : (⟨pid, []⟩ : (setting N T f T' h (coinCircuit T' nE far) corrupt).View).len < last L := by simp [View.len, last]
  have rd : (setting N T f T' h (coinCircuit T' nE far) corrupt).read L
    ((⟨pid, []⟩ : (setting N T f T' h (coinCircuit T' nE far) corrupt).View).len + 1) (0, fun _ => 1) = none :=
    refuses_one h corrupt L
  simp only [engine, live, if_pos lt, advance, rd]
  rfl

/-- A layout with the first `T` parties, all names of attempts, and the first `T'` places active. -/
def layout (hN : T ≤ N) (hT : T' ≤ T) : (setting N T f T' h C corrupt).Lay :=
  ⟨Fin.castLEEmb hN, univ.toList, nodup_toList _, fun _ => Fin.castLEEmb hT⟩

theorem count_first (hf : f ≤ T) (P : Fin T → Prop) {_ : DecidablePred P} (e : ∀ j, P j ↔ j.val < f) : #{j | P j} = f := by
  rw [show univ.filter P = univ.map (Fin.castLEEmb hf) from ?_, card_map, card_univ, Fintype.card_fin]
  ext j
  simp only [mem_filter, mem_univ, true_and, e, mem_map, Fin.castLEEmb_apply]
  exact ⟨fun k => ⟨⟨j, k⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.isLt⟩

/-- **Each row has a full setting on the circuit for the coin,** with `f` corrupt parties, all among the signers of a pool of
`2¹⁶` attempts. The rows hold five signers with `f = 2` and `T' = 3`, and seventeen of 25 parties with `f = 8`. -/
theorem rows : ∀ r ∈ Coin.rows, ∃ G : Setting, G.Ok ∧ Full G ∧ G.T = r.T ∧ G.f = r.f ∧ G.T' = r.active ∧
    Fintype.card G.Party = r.N ∧ G.circ = coinCircuit G.T' r.nE r.far ∧
    ∃ L : G.Lay, L.atts.length = 2 ^ 16 ∧ #{j | ¬ Honest L j} = r.f := fun r hr => by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, g, -⟩, -⟩ := Coin.Proof.rowSizes.2 r hr
  have hT : r.T ≤ 255 := by omega
  have hf : r.f ≤ r.N := by omega
  refine ⟨setting r.N r.T r.f r.active hT (coinCircuit _ r.nE r.far) (univ.map (Fin.castLEEmb hf)),
    setting_ok _ _ _ a b e (by simp), setting_full _ _ _, rfl, rfl, rfl, Fintype.card_fin _, rfl,
    layout _ _ _ c g, (length_toList _).trans (Fintype.card_fin _), ?_⟩
  refine count_first (T := r.T) (by omega) _ fun j => not_not.trans (mem_map.trans ⟨?_, fun k => ⟨⟨j, k⟩, mem_univ _, rfl⟩⟩)
  rintro ⟨k, -, e⟩
  exact (congrArg Fin.val e : k.val = j.val) ▸ k.isLt

end Pingo.Engine.Witness
