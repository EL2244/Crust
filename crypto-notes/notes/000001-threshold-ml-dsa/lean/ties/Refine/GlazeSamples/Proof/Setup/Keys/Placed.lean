import Refine.GlazeSamples.Proof.Setup.Keys.Honest
import Refine.GlazeSamples.Proof.Honest
/-! # Keys on the places of an honest pair -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Places
open Rust Classical Finset
open GlazeLasting.Trees (grown)
open GlazeLasting.Setup (Agree)
open GlazeLasting.Draws (chain)

theorem value_lin (V : ℕ → List ℕ) (a b k : ℕ → ℤ) (d : ℤ) (place : ℕ) (h : ∀ i < 9984, k i = d * a i - b i) :
    Inner.value V 39 k place ≡ d * Inner.value V 39 a place - Inner.value V 39 b place [ZMOD Q2] := by
  unfold Inner.value
  refine (Int.mod_modEq ..).trans (Int.ModEq.trans ?_ (((Int.mod_modEq ..).symm.mul_left d).sub (Int.mod_modEq ..).symm))
  rw [mul_sum, ← sum_sub_distrib]
  refine (fun e : _ = _ => e ▸ Int.ModEq.refl _) (sum_congr rfl fun u hu => ?_)
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.1 hu; have := mem_range.1 hs; have : place % 256 < 256 := Nat.mod_lt _ (by norm_num)
  split_ifs
  · rw [h _ (by omega)]; ring
  · rw [h _ (by omega)]; ring

theorem flat_get {α : Type} [Inhabited α] (f : ℕ → ℕ → α) (n k c j : ℕ) (hc : c < k) (hj : j < n) :
    ((List.range k).flatMap fun c => (List.range n).map (f c))[n * c + j]! = f c j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have len : ((List.range k).flatMap fun c => (List.range n).map (f c)).length = n * k := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · have : n * c + j < n * k := by nlinarith
      rw [← ih h]; simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
    · simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega), len]; simp [hj]

/-- What hold leaves, if it passes. -/
theorem held_shape [moulin_core.Ext] {sid j h c s m l y} (e : (hold grown sid j h c s m l).run = some (.ok y)) :
    ∃ C S V, Packed.readCounters (20 * 294) (m.drop Shape.keys) = some C ∧ Packed.readSamples 148 8207 l = some S ∧ vectors sid j = some V ∧
      ∀ i, y.keys.table i = Tags.key onQ (y.digits (i / 8207)) S[i % 8207]! (Inner.table V 39 all y.keys.long i) C[294 * (i / 8207) + i % 8207 / 28]! := by
  unfold hold at e
  cases hC : Packed.readCounters (20 * 294) (m.drop Shape.keys) <;> rw [hC] at e
  · cases e
  cases hS : Packed.readSamples 148 8207 l <;> rw [hS] at e
  · cases e
  dsimp only at e
  unfold GlazeLasting.need at e
  split_ifs at e <;> try cases e
  cases hV : vectors sid j <;> rw [hV] at e
  · cases e
  obtain rfl := Except.ok.inj (Option.some.inj e)
  exact ⟨_, _, _, rfl, rfl, rfl, fun i => rfl⟩

attribute [local irreducible] listOf put Tags.counters in
/-- What commit leaves, if it passes. -/
theorem made_shape [moulin_core.Ext] {o : Own} {sid key j h strings x m c} (e : commit grown o sid key j h strings = .ok (x, m, c)) :
    let y := Inner.dithered o.V 39 all x.long key "dt" h
    m.length = Shape.keys ∧ c = Tags.counters onQ 8207 y o.rests ∧
      ∀ i, x.table i = Tags.tag onQ (y i) (Tags.counter onQ 8207 (fun v => y (i / 8207 * 8207 + v)) o.rests (i % 8207 / 28)) := by
  unfold commit at e
  generalize Mldsa.read (GlazeLasting.Draws.stream key "root" h) 0 1280 = R at e
  simp only [Fair.roots_at R (show 0 < 2 by omega), Fair.roots_at R (show 1 < 2 by omega), GlazeLasting.need] at e
  split_ifs at e with fit
  swap
  · cases e
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using e
  refine ⟨?_, rfl, fun i => rfl⟩
  rw [List.length_append, List.length_append, Fair.grow_length, Fair.grow_length, GlazeLasting.Setup.Honest.flat_size (n := 17560) fun τ => by
    rw [List.length_append, Fair.put_length, Wide.Own.packWide_length, listOf, List.length_map, List.length_range], List.length_range]
  rfl

theorem places_len : (Inner.places all).length = 8207 := by simp [Inner.places, all]
theorem places_at {v : ℕ} (hv : v < 8207) : (Inner.places all)[v]! = v := by
  have : Inner.places all = List.range' 0 8207 := by simp only [Inner.places, all, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [this, getElem!_pos _ _ (by rw [List.length_range']; exact hv), List.getElem_range']; omega
theorem bitsQ : onQ.bits = 148 := by decide +kernel

attribute [local irreducible] listOf put Tags.counters Packed.samples Packed.readSamples in
theorem table_fits [moulin_core.Ext] {sid key j h values o listed strings p x m c y}
    (mine : own sid j key values = some (o, listed)) (agree : Agree 220 strings p) (made : commit grown o sid key j h strings = .ok (x, m, c))
    (ran : (hold grown sid j h p.choices p.strings (m ++ Packed.counters c) listed).run = some (.ok y)) (col v : ℕ) (hc : col < 20) (hv : v < 8207)
    (hd : |y.digits col| ≤ 1024)
    (near : |y.digits col * (chain key "er" 0 6 70400 8207)[v]! - (chain key "dt" (20 * h + col) 11 (305 * 10 ^ 6) 8207)[v]!| ≤ 47 * 10 ^ 9) :
    y.keys.table (col * 8207 + v) = x.table (col * 8207 + v) + y.digits col * values[v]! := by
  obtain ⟨V, hV, ho⟩ := Option.map_eq_some_iff.1 mine
  obtain ⟨C, S, V', eC, eS, eV, tab⟩ := held_shape ran
  obtain rfl : V = V' := Option.some.inj (hV.symm.trans eV)
  obtain ⟨lm, ec, tg⟩ := made_shape made
  have H := Fair.honest o sid key j h strings p x m c listed _ agree made (by rw [eS]; rfl) ran
  obtain ⟨y', e', -, long⟩ := H.resolve_left (by simp)
  obtain rfl := Except.ok.inj e'
  have fit := Fair.counters_fit 8207 (Inner.dithered o.V 39 all x.long key "dt" h) o.rests
  rw [← ec] at fit
  rw [List.drop_left' lm, show 20 * 294 = c.length from fit.1.symm, Packed.claim.2.1.2.2.1 c fit.2] at eC
  obtain rfl := Option.some.inj eC
  have d1 : (col * 8207 + v) / 8207 = col := by omega
  have d2 : (col * 8207 + v) % 8207 = v := by omega
  generalize hos : (fun i : ℕ => (chain key "os" 0 1 0 9984)[i]!) = os at ho
  generalize her : (fun i : ℕ => (chain key "er" 0 6 70400 8207)[i]!) = er
  have her' (i : ℕ) : (chain key "er" 0 6 70400 8207)[i]! = er i := by rw [← her]
  simp only [her'] at ho near
  obtain ⟨e1, e2⟩ := Prod.mk.inj ho
  have oV : o.V = V := by rw [← e1]
  have oS : o.secret = os := by rw [← e1]
  have oR : o.rests = fun v => (Packed.committed onQ (Inner.table V 39 all os v) values[v]! (er v)).2 := by rw [← e1]
  generalize hcm : (fun v => Packed.committed onQ (Inner.table V 39 all os v) values[v]! (er v)) = cm
  have hcm' (v) : Packed.committed onQ (Inner.table V 39 all os v) values[v]! (er v) = cm v := by rw [← hcm]
  have fits (v) := Packed.claim.2.2 onQ (.inr rfl) (Inner.table V 39 all os v) values[v]! (er v)
  simp only [hcm', bitsQ] at fits e2
  have rd := Packed.claim.2.1.1 148 (listOf 8207 fun v => (cm v).1.toNat) (fun z hz => by
    rw [listOf] at hz
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
    have := fits u; omega)
  rw [e2, show (listOf 8207 fun v => (cm v).1.toNat).length = 8207 by rw [listOf, List.length_map, List.length_range], eS] at rd
  have eS' : S = listOf 8207 fun v => (cm v).1.toNat := Option.some_inj.1 rd
  rw [eS'] at tab
  have sv : (((listOf 8207 fun v => (cm v).1.toNat)[v]! : ℕ) : ℤ) = (cm v).1 := by
    rw [listOf, GlazeLasting.Setup.Honest.range_at _ hv, Int.toNat_of_nonneg (fits v).1]
  have cv : (c : List ℕ)[294 * col + v / 28]! = Tags.counter onQ 8207 (fun u => Inner.dithered V 39 all x.long key "dt" h (col * 8207 + u)) o.rests (v / 28) := by
    rw [ec, oV, Tags.counters]; exact flat_get (fun c => Tags.counter onQ 8207 (fun u => Inner.dithered V 39 all x.long key "dt" h (c * 8207 + u)) o.rests) 294 20 col (v / 28) hc (by omega)
  rw [tab, tg, d1, d2, sv, cv, oV, oR]
  have T := Tags.honest onQ (.inr rfl) 8207 (Inner.table V 39 all os) er (fun u => Inner.table V 39 all x.long (col * 8207 + u))
    (fun u => (chain key "dt" (20 * h + (col * 8207 + u) / (Inner.places all).length) 11 (305 * 10 ^ 6) (Inner.places all).length)[(col * 8207 + u) % (Inner.places all).length]!)
    (fun u => Inner.table V 39 all y.keys.long (col * 8207 + u)) (values[·]!) (y.digits col) hd v hv (by
      simp only [Inner.table, places_len, d1, d2, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv]
      refine value_lin V _ _ _ _ _ fun i hi => ?_
      have := long col hc i hi
      rw [oS] at this
      simpa using this) (by simp only [places_len, d1, d2]; exact near)
  simp only [hcm'] at T ⊢
  exact T
theorem placed : Placed := by
  intro _ sid key j h values o listed strings p x m c y mine agree made ran col hc v hv near
  obtain ⟨-, -, V, -, -, eV, -⟩ := held_shape ran
  obtain ⟨z, e, d⟩ := Fair.ends (h := h) (ch := p.choices) (st := p.strings) (m := m ++ Packed.counters c) (l := listed) (show (vectors sid j).isSome by rw [eV]; rfl)
  have : z = .ok y := Option.some.inj (e.symm.trans ((Fair.unlink ran).resolve_left (by simp)))
  exact table_fits mine agree made ran col v hc hv (d y this ▸ Fair.digit_size agree.1 hc) near
end Refine.GlazeSamples.Keys.Places
