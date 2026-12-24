import Graupel.Proof.NoiseRingOrbit
import Graupel.Proof.NoiseTailSpec
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoRowsLock
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel.Proof.Two.Actual (engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)

def Holding (r : Row) (c : RingSk × RingSk) (B : RingSk) (x : SkSecret) (s : Pair) (γ : Gamma) : Prop := ∃ v, Rows.size v ≤ 42200 ∧
  ((∃ b, r.kind = .seed b) → v = 0) ∧ RingSk.reduce r.Q (c.1 + c.2 * B - RingSk.element v) = r.payload x s γ
theorem holding_of {r : Row} {c : RingSk × RingSk} {B x s γ v} {c0 c1 : RingSk.Mod r.Q} (h0 : RingSk.reduce _ c.1 = c0) (h1 : RingSk.reduce _ c.2 = c1)
    (h : c0 + c1 * RingSk.reduce _ B - r.payload x s γ = RingSk.reduce _ (RingSk.element v)) : RingSk.reduce r.Q (c.1 + c.2 * B - RingSk.element v) = r.payload x s γ := by
  rw [map_sub, map_add, map_mul, h0, h1, ← h, sub_sub_cancel]
theorem dvd_of_cut {p : ℕ} {y y' : RingSk} (h : RingSk.reduce p y = RingSk.reduce p y') : (p : RingSk) ∣ y - y' :=
  (cut_zero_iff ..).1 (by rw [map_sub, h, sub_self])
variable {r : Row} {c : RingSk × RingSk} {B : RingSk} {x : SkSecret} {s : Pair} {γ : Gamma}
theorem Holding.limbs (h : Holding r c B x s γ) (hr : r ∈ allRows) : ∃ v, Rows.size v ≤ 42200 ∧
    ∀ p ∈ r.primes, (p : RingSk) ∣ c.1 + c.2 * B - (r.limb x s γ p + RingSk.element v) := by
  obtain ⟨v, short, -, e⟩ := h
  exact ⟨v, short, fun p hp => by
    have := dvd_of_cut ((Two.Rows.payload_iff hr x s γ _).1 e p hp)
    rwa [sub_sub, add_comm (RingSk.element v)] at this⟩
theorem kinds (i : Fin 8) : let k := (Name.dealt i).shape.1; k = .square ∨ k = .switch ∨ ∃ m, k = .moved m ∧ Odd m.1 := by
  fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_, rfl, by decide⟩)
theorem limb_key {i : Fin 8} (hr : r ∈ (Name.dealt i).rows) (p : ℕ) :
    r.limb x s γ p = (Name.dealt i).payload (RingSk.element x.1) * r.gadget p := by
  have k : r.kind = (Name.dealt i).shape.1 := by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hr; rfl
  rcases kinds i with e | e | ⟨m, e, odd⟩ <;> simp [Row.limb, Name.payload, Name.map, k, e]
  exact .inl ((autos_held m odd).1 _).symm
theorem key_rows : ∀ i : Fin 8, ∀ r ∈ (Name.dealt i).rows, r ∈ allRows := fun i r h => by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, ?_, h⟩)))
  fin_cases i <;> simp [Name.shape, switchingKeys]
theorem holds_of {G : Ground} {h : Hidden} {i : Fin 8} (e : h.S = RingSk.element x.1) (all : ∀ g : Fin (Name.dealt i).rows.length,
    Holding (Name.dealt i).rows[g] (G.key (.dealt i) g) (if (Name.dealt i).sub then RingSk.ofOk h.S2 else h.S) x s γ) :
    Holds G h (.dealt i) := fun g => by
  have mem : (Name.dealt i).rows[g] ∈ (Name.dealt i).rows := List.getElem_mem g.2
  obtain ⟨v, short, dvd⟩ := (all g).limbs (key_rows i _ mem)
  refine ⟨RingSk.element v, fun σ => (spread_held.2 σ v).trans (mul_le_mul spread_held.1 short (size_nonneg v) (by norm_num [one])),
    fun p hp => ?_⟩
  have := dvd p hp
  rwa [limb_key mem, ← e] at this
theorem tight_of {G : Ground} {h : Hidden} {i : Fin 8} (e : h.S = RingSk.element x.1) (all : ∀ g : Fin (Name.dealt i).rows.length,
    Holding (Name.dealt i).rows[g] (G.key (.dealt i) g) (if (Name.dealt i).sub then RingSk.ofOk h.S2 else h.S) x s γ) :
    Tight G h (.dealt i) := fun g => by
  have mem : (Name.dealt i).rows[g] ∈ (Name.dealt i).rows := List.getElem_mem g.2
  obtain ⟨v, short, dvd⟩ := (all g).limbs (key_rows i _ mem)
  refine ⟨v, short, fun p hp => ?_⟩
  have := dvd p hp
  rwa [limb_key mem, ← e] at this

abbrev Tag := Fin 8 × ℕ ⊕ Fin 3 ⊕ Fin 5 ⊕ Unit
def tags : List Tag := ([0, 2, 3, 4, 5, 6, 7].flatMap fun i => (List.range (Name.dealt i).rows.length).map
  fun g => .inl (i, g)) ++ List.ofFn (.inr <| .inl ·) ++ List.ofFn (.inr <| .inr <| .inl ·) ++ [.inr (.inr (.inr ()))]
def pairAt (G : Ground) : Tag → RingSk × RingSk
  | .inl (i, g) => G.key (.dealt i) g | .inr (.inl b) => G.seed b | .inr (.inr (.inl i)) => G.sbar i | _ => G.gamma
def rowAt : Tag → Row
  | .inl (i, g) => (Name.dealt i).rows.getD g ⟨.gamma, 0, 0, []⟩ | .inr (.inl b) => ⟨.seed b, 29, 0, []⟩
  | .inr (.inr (.inl i)) => ⟨.sbar i, 8, 0, []⟩ | _ => ⟨.gamma, 6, 0, []⟩
theorem listed_eq (G : Ground) : G.listed = tags.map (pairAt G) := by
  simp only [Ground.listed, tags, List.map_append, List.map_flatMap, List.map_map, List.map_ofFn]; rfl
def flat (r : Row) : RowKind × ℕ × ℕ × List ℕ := (r.kind, r.level, r.special, r.digit)
theorem flat_inj : Function.Injective flat := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
theorem underS_eq : rowsUnderSk = tags.map rowAt :=
  List.map_injective_iff.2 flat_inj (by decide +kernel)
theorem underS2_eq : rowsUnderOk = (Name.dealt 1).rows := List.map_injective_iff.2 flat_inj (by decide +kernel)
theorem tagged {G : Ground} (all : ∀ i : Fin rowsUnderSk.length,
    Holding rowsUnderSk[i] (G.listed.getD i 0) B x s γ) {t : Tag} (ht : t ∈ tags) :
    Holding (rowAt t) (pairAt G t) B x s γ ∧ rowAt t ∈ allRows := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have lt : j < rowsUnderSk.length := by rw [underS_eq, List.length_map]; exact hj
  have e : rowsUnderSk[j] = rowAt tags[j] := (List.getElem_of_eq underS_eq lt).trans (List.getElem_map ..)
  have := all ⟨j, lt⟩
  rw [Fin.getElem_fin, e, listed_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map] at this
  exact ⟨this, e ▸ List.mem_of_mem_filter (List.getElem_mem lt)⟩
theorem mem_tags : (∀ b, .inr (.inl b) ∈ tags) ∧ (∀ i, .inr (.inr (.inl i)) ∈ tags) ∧ .inr (.inr (.inr ())) ∈ tags :=
  ⟨fun b => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩))),
    fun i => List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)),
    List.mem_append_right _ (List.mem_singleton_self _)⟩
theorem others : ∀ i : Fin 8, i ≠ 1 → i ∈ [0, 2, 3, 4, 5, 6, 7] ∧ (Name.dealt i).sub = false := by decide

theorem phased : Phased := by
  intro K Z dS κ d G inside sub seeds short quiet quiet2 hd lifts
  have main (i : Fin rowsUnderSk.length) : Holding rowsUnderSk[i] (G.listed.getD i 0) (RingSk.element κ.x.1) κ.x κ.k.s κ.k.γ :=
    let ⟨v, a, b, e⟩ := quiet i; ⟨v, a, b, holding_of (lifts.1 i).1 (lifts.1 i).2 e⟩
  have side (i : Fin rowsUnderOk.length) :
      Holding rowsUnderOk[i] (G.key .ks1 i) (RingSk.ofOk (RingOk.element κ.x')) κ.x (κ.k.s.1, 0) 0 := by
    obtain ⟨v, a, b, e⟩ := quiet2 i
    refine ⟨v, a, b, holding_of (c0 := κ.table.sub.1 i) ((lifts.2 i).1.trans ?_) (lifts.2 i).2 ?_⟩
    · show κ.table.sub.1 i + d.1 i = _
      rw [hd]; exact add_zero _
    · rw [← (Two.Rows.payloads_held (engine Z dS) κ.x κ.k κ.x').2.1 i]; exact e
  refine ⟨inside, sub, seeds, short, fun i => ?_, fun b => ?_, fun i => ?_, ?_, ?_⟩
  · by_cases e : i = 1
    · subst e
      refine holds_of (x := κ.x) (s := (κ.k.s.1, 0)) (γ := 0) rfl fun g => ?_
      have := side ⟨g, g.2.trans_eq (congrArg List.length underS2_eq).symm⟩
      rw [Fin.getElem_fin, List.getElem_of_eq underS2_eq] at this
      exact this
    · refine holds_of (x := κ.x) (s := κ.k.s) (γ := κ.k.γ) rfl fun g => ?_
      have := (tagged main (t := .inl (i, g)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨i, (others i e).1, List.mem_map.2 ⟨g, List.mem_range.2 g.2, rfl⟩⟩))))).1
      rw [rowAt, List.getD_eq_getElem _ _ g.2] at this
      rw [(others i e).2]
      exact this
  · obtain ⟨⟨v, -, zero, e⟩, hr⟩ := tagged main (t := .inr (.inl b)) (mem_tags.1 b)
    have := (((Two.Rows.phases_held _ hr).2 κ.x κ.k.s κ.k.γ).1 b rfl).1
    rw [← e, zero ⟨b, rfl⟩, elt_zero, sub_zero, ← map_mul] at this
    exact fun p hp => dvd_of_cut ((Two.Rows.eq_iff hr ..).1 this p hp)
  · obtain ⟨⟨v, a, -, e⟩, hr⟩ := tagged main (t := .inr (.inr (.inl i))) (mem_tags.2.1 i)
    have := ((Two.Rows.phases_held _ hr).2 κ.x κ.k.s κ.k.γ).2 i rfl
    rw [← e, ← map_pow, ← map_mul] at this
    refine ⟨v, a, fun p hp => ?_⟩
    have := dvd_of_cut ((Two.Rows.eq_iff hr ..).1 this p hp)
    rw [mul_sub, sub_sub, add_comm (_ * RingSk.element v)] at this
    simpa only [Hidden.phase, hidden, pairAt, Bool.false_eq_true, if_false] using this
  · obtain ⟨h, hr⟩ := tagged main (t := .inr (.inr (.inr ()))) mem_tags.2.2
    obtain ⟨v, a, dvd⟩ := h.limbs hr
    refine ⟨v, a, fun p hp => ?_⟩
    have := dvd p hp
    rw [show (rowAt (.inr (.inr (.inr ())))).limb κ.x κ.k.s κ.k.γ p = RingSk.element (Pi.single 0 (padded κ.k.γ)) * roundedQuotient P4
      from by simp only [rowAt, Row.limb]] at this
    simpa only [Hidden.phase, hidden, pairAt, Bool.false_eq_true, if_false] using this
  · refine tight_of (x := κ.x) (s := κ.k.s) (γ := κ.k.γ) rfl fun g => ?_
    have := (tagged main (t := .inl (5, g)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨5, by decide, List.mem_map.2 ⟨g, List.mem_range.2 g.2, rfl⟩⟩))))).1
    rw [rowAt, List.getD_eq_getElem _ _ g.2] at this
    exact this
end Graupel.Proof.Noise.Tail
