import Pingo.Powers.Proof.Honest
/-! # The premises can be met at the printed numbers

Residues modulo `2²⁵⁵ - 19` read from 255 bits, names of series below `2¹⁶`, 32 bytes in step 1 and digests of 64 bytes. An input
of the hash of names carries its form, and the reader refuses a message with an entry outside its round. -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal

/-- The places `1, …, T`. -/
def places {T : ℕ} (h : T ≤ 32) : Places T (ZMod prime) where
  x j := (j.val + 1 : ℕ)
  inj j l e := by
    have k : ∀ j : Fin T, ((j.val + 1 : ℕ) : ZMod prime).val = j.val + 1 := fun j =>
      ZMod.val_cast_of_lt (lt_of_le_of_lt (by omega : j.val + 1 ≤ 32) (by norm_num))
    have := congrArg ZMod.val e
    rw [k, k] at this
    exact Fin.ext (by omega)
  ne j e := by
    have := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (lt_of_le_of_lt (by omega : j.val + 1 ≤ 32) (by norm_num)), ZMod.val_zero] at this
    omega

/-- A setting with `N` parties. A name is a form, a layout and a list, and a string is a message. -/
abbrev bare (N T f : ℕ) (h : T ≤ 32) (corrupt : Finset (Fin N)) : Setting where
  Party := Fin N
  Ser := Fin (2 ^ 16)
  Nonce := Fin 32 → Fin 256
  Dg := Fin 64 → Fin 256
  Name := Bool × Layout (Fin N) (Fin (2 ^ 16)) T × (Fin T → Fin 32 → Fin 256)
  Str := Option (Fin (2 ^ 16)) → ZMod prime
  F := ZMod prime
  Word := Seeds.Bits
  T := T
  f := f
  red := Seeds.reduced
  place := places h
  corrupt := corrupt
  parse x := if x.1 then some x.2 else none
  read _ _ := some

/-- The same setting with the test of replies. -/
def setting (N T f : ℕ) (h : T ≤ 32) (corrupt : Finset (Fin N)) : Setting :=
  { bare N T f h corrupt with read L r e := if keep (G := bare N T f h corrupt) L r e = e then some e else none }

/-- `2¹⁶` names of series, inputs of both forms, and strings that read as each message of a round. -/
structure Full (G : Setting) : Prop where
  series : Fintype.card G.Ser = 2 ^ 16
  names : ∀ y, ∃ x, G.parse x = some y
  other : ∃ x, G.parse x = none
  strings : ∀ L r m, keep L r m = m → ∃ e, G.read L r e = some m

variable {N T f : ℕ} (h : T ≤ 32) (corrupt : Finset (Fin N))

set_option exponentiation.threshold 600 in
theorem setting_printed : (setting N T f h corrupt).Printed :=
  ⟨⟨RingEquiv.refl _, Equiv.refl _, fun _ => rfl⟩, h, (Fintype.card_fin _).le,
    (Fintype.card_congr (Equiv.refl (Fin 32 → Fin 256))).trans (by simp),
    (Fintype.card_congr (Equiv.refl (Fin 64 → Fin 256))).trans (by simp)⟩

theorem setting_full (hN : T ≤ N) : Full (setting N T f h corrupt) :=
  ⟨Fintype.card_fin _, fun y => ⟨(true, y), rfl⟩, ⟨(false, ⟨Fin.castLEEmb hN, ∅⟩, 0), rfl⟩, fun L r m e => ⟨m,
    if_pos (c := keep (G := bare N T f h corrupt) L r m = m) (Eq.trans (funext fun p => by cases p <;> rfl) e)⟩⟩

/-- The reader refuses a reply to round 1 with a value at the place of the sum. -/
theorem refuses (L) : (setting N T f h corrupt).read L 1 (fun _ => 1) = none :=
  if_neg fun e => by simpa [keep, Uses] using congrFun e none

theorem count_first (hf : f ≤ T) (P : Fin T → Prop) {_ : DecidablePred P} (e : ∀ j, P j ↔ j.val < f) : #{j | P j} = f := by
  rw [show univ.filter P = univ.map (Fin.castLEEmb hf) from ?_, card_map, card_univ, Fintype.card_fin]
  ext j
  simp only [mem_filter, mem_univ, true_and, e, mem_map, Fin.castLEEmb_apply]
  exact ⟨fun k => ⟨⟨j, k⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.isLt⟩

theorem plan_fits {G : Setting} (h : Full G) (known : G.Table) (L : G.Lay) : ∃ p : G.Plan, p.Fits ∧ p.known = known ∧ p.L = L := by
  have z : keep L 0 (0 : G.Msg) = 0 := keep_zero L 0
  refine ⟨⟨known, L, fun _ => Classical.arbitrary _, fun ν => (h.names (L, ν)).choose, fun r m =>
    if k : keep L r m = m then (h.strings L r m k).choose else (h.strings L 0 0 z).choose⟩,
    ⟨fun ν => (h.names (L, ν)).choose_spec, fun r m k => ?_⟩, rfl, rfl⟩
  simp only [dif_pos k]
  exact (h.strings L r m k).choose_spec

/-- **For each `f` from 1 to 15, each `c ≤ f` and each number of key holders from `2 f + 1` on,** a setting meets all premises with
`T = 2 f + 1`, and a plan for a pool of `2¹⁶` series with `c` corrupt holders fits. -/
theorem rows (f c N : ℕ) (h1 : 1 ≤ f) (h2 : f ≤ 15) (h3 : c ≤ f) (h4 : 2 * f + 1 ≤ N) : ∃ (G : Setting) (p : G.Plan),
    G.Ok ∧ G.Printed ∧ Full G ∧ p.Fits ∧ G.T = 2 * f + 1 ∧ G.f = f ∧ Fintype.card G.Party = N ∧ #p.L.series = 2 ^ 16 ∧
      #{j | ¬ Honest p.L j} = c := by
  have hT : 2 * f + 1 ≤ 32 := by omega
  have hc : c ≤ N := by omega
  let G := setting N (2 * f + 1) f hT (univ.map (Fin.castLEEmb hc))
  obtain ⟨p, fits, -, e⟩ := plan_fits (G := G) (setting_full hT _ h4) 0 ⟨Fin.castLEEmb h4, univ⟩
  refine ⟨G, p, ⟨h1, le_rfl, (card_map _).le.trans ((card_fin c).le.trans h3)⟩, setting_printed hT _, setting_full hT _ h4, fits, rfl, rfl,
    Fintype.card_fin _, by rw [e]; exact Fintype.card_fin _, ?_⟩
  rw [e]
  refine count_first (T := 2 * f + 1) (by omega) _ fun j => not_not.trans (mem_map.trans ⟨?_, fun k => ⟨⟨j, k⟩, mem_univ _, rfl⟩⟩)
  rintro ⟨k, -, e⟩
  exact (congrArg Fin.val e : k.val = j.val) ▸ k.isLt

end Pingo.Powers.Witness
