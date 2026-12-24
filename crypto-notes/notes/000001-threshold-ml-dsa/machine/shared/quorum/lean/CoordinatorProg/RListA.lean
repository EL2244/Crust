import CoordinatorProg.RBase
/-! Rows that are collected, and names in the order of positions. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

section
variable {p : Nat} [FermatPrime p] {pt : Place → Zp p} {G : List Place} {e : Place → List (Zp p)} {n : Nat}
/-- The rows and points of G stand at the start of a and x. -/
def Heap (a x : Vec) (pt : Place → Zp p) (G : List Place) (n : Nat) (e : Place → List (Zp p)) : Prop :=
  ∀ v, v < G.length → rd x v = (pt G[v]!).val ∧ ∀ t, t < n → rd a (n * v + t) = ((e G[v]!).getD t 0).val
theorem Heap.snoc (h : Heap a x pt G n e) {v : Place} {y c : Nat} (hc : c = G.length) (hb : IsV b n ((e v).getD · 0)) (ha : n * c + n ≤ a.size)
    (hx : c < x.size) (hy : y = (pt v).val) : Heap (splice a (n * c) b) (wr x c y) pt (G ++ [v]) n e := by
  subst hc
  intro w hw
  have sb := hb.size
  rw [List.length_append, List.length_singleton] at hw
  by_cases c : w < G.length
  · have e1 : (G ++ [v])[w]! = G[w]! := by simp [List.getElem?_append_left c]
    have : n * w + n ≤ n * G.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ c
    rw [e1, rd_wr_ne (by omega)]
    exact ⟨(h w c).1, fun t ht => by rw [rd_splice_out (by omega)]; exact (h w c).2 t ht⟩
  · obtain rfl : w = G.length := by omega
    have e1 : (G ++ [v])[G.length]! = v := by simp
    rw [e1, rd_wr_same hx]
    exact ⟨hy, fun t ht => by rw [rd_splice_add (by omega) (by omega)]; exact hb.get ht⟩
theorem Heap.grid (h : Heap a x pt G n e) {c : Nat} (hc : c = G.length) (ha : c * n ≤ a.size) (hx : c ≤ x.size) :
    Grid (slice a 0 (c * n)) G n e ∧ IsPts (slice x 0 c) pt G := by
  subst hc
  refine ⟨⟨size_slice (by omega), fun z hz => ?_⟩, size_slice (by omega), fun v hv => by rw [rd_slice_lt hv, Nat.zero_add]; exact (h v hv).1⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero fun c => by subst c; omega
  have := (h (z / n) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz))).2 (z % n) (Nat.mod_lt _ n0)
  rw [Nat.div_add_mod] at this
  rw [rd_slice_lt hz, Nat.zero_add]; exact this
theorem lw_words {f g : Nat → Zp p} (ha : a.size = 8 * n ∧ Bnd a 256 ∧ Wd 8 a 0 n f) (hb : b.size = 8 * n ∧ Bnd b 256 ∧ Wd 8 b 0 n g) :
    a = b ↔ ∀ t, t < n → f t = g t := by
  refine ⟨fun e t ht => val_inj (by rw [← ha.2.2.2 t ht, ← hb.2.2.2 t ht, e]), fun e => vec_ext (by omega) fun z hz => ?_⟩
  have w : ∀ {c : Vec} {r : Nat → Zp p}, c.size = 8 * n ∧ Bnd c 256 ∧ Wd 8 c 0 n r → rd c z = (le 8 (r (z / 8)).val).getD (z % 8) 0 := fun {c r} h => by
    have l : (slice c (8 * (z / 8)) 8).toList.length = 8 := by rw [length_toList', size_slice (by omega)]
    have q := le_num (b := (slice c (8 * (z / 8)) 8).toList) (fun y hy => h.2.1.slice.mem hy) (n := 8) (by omega)
    rw [le_slice_zero (Nat.le_refl _), List.take_of_length_le (by omega), ← Nat.zero_add (8 * (z / 8)), h.2.2.2 _ (by omega)] at q
    rw [q, getD_toList, rd_slice_lt (by omega)]; congr 1; omega
  rw [w ha, w hb, e _ (by omega)]
end

theorem lw_ext {α : Type} {z : α} {l l' : List α} {n : Nat} (h : l.length = n) (h' : l'.length = n) :
    l = l' ↔ ∀ t, t < n → l.getD t z = l'.getD t z :=
  ⟨fun e _ _ => e ▸ rfl, fun e => List.ext_getElem (by omega) fun t a b => by
    have := e t (by omega)
    simpa [List.getD_eq_getElem?_getD, a, b] using this⟩
theorem lw_filter (H : Hd o s hd) (hu : u < s.S.length) (P : Place → Bool) :
    (s.S.take (u + 1)).filter P = (s.S.take u).filter P ++ if P (s.at u) then [s.at u] else [] := by
  rw [H.take hu, List.filter_append]; simp [List.filter_cons]
theorem lw_fresh (H : Hd o s hd) (hu : u < s.S.length) : s.at u ∉ s.S.take u := fun c => by
  have := (H.nodup.1.sublist (List.take_sublist (u + 1) _))
  rw [H.take hu, List.nodup_append] at this
  exact this.2.2 _ c _ (List.mem_singleton.2 rfl) rfl
theorem lw_partySlot (H : Hd o s hd) (hu : u < s.S.length) (q : Place → Prop) : (D.brand (s.S.take u) q).partySlot (s.at u) = D.partySlot (s.at u) :=
  if_neg fun c => lw_fresh H hu c.1
theorem lw_yes (H : Hd o s hd) (hu : u < s.S.length) {q : Place → Prop} (S : PartySlots s (D.brand (s.S.take u) q) sec) (c : q (s.at u)) :
    PartySlots s (D.brand (s.S.take (u + 1)) q) (wr sec (262144 * u + 5) 1) := by
  refine (S.name H hu).congr fun v _ => ?_
  rw [lw_partySlot H hu, H.take hu]
  show (if _ then _ else _) = if _ then _ else if _ then _ else _
  by_cases e : s.at v = s.at u
  · rw [e, if_pos rfl, if_pos ⟨by simp, c⟩]
  · rw [if_neg e]; simp only [List.mem_append, List.mem_singleton, e, or_false]
theorem lw_no (H : Hd o s hd) (hu : u < s.S.length) {q : Place → Prop} (S : PartySlots s (D.brand (s.S.take u) q) sec) (c : ¬ q (s.at u)) :
    PartySlots s (D.brand (s.S.take (u + 1)) q) sec := by
  refine S.congr fun v _ => ?_
  rw [H.take hu]
  show (if _ then _ else _) = if _ then _ else _
  by_cases e : s.at v = s.at u
  · rw [e, if_neg fun z => c z.2, if_neg fun z => c z.2]
  · simp only [List.mem_append, List.mem_singleton, e, or_false]
theorem lw_start (S : PartySlots s D sec) (q : Place → Prop) : PartySlots s (D.brand (s.S.take 0) q) sec :=
  S.congr fun _ _ => by simp [PhaseCoord.brand]
theorem lw_brand {X X' : List Place} {q q' : Place → Prop} {v : Place} (e : v ∈ X ∧ q v ↔ v ∈ X' ∧ q' v) :
    (D.brand X q).partySlot v = (D.brand X' q').partySlot v := by
  by_cases c : v ∈ X ∧ q v
  · exact (if_pos c).trans (if_pos (e.1 c)).symm
  · exact (if_neg c).trans (if_neg fun z => c (e.2 z)).symm
theorem lw_one {p : Prop} {_ : Decidable p} : bit p = 1 ↔ p := bit_eq_one
theorem lw_entAt (H : Hd o s hd) (hk : k < 5) : entAt k + 8 * cap s k ≤ 98304 := by
  have := H.sizes.2.1; have := (H.sizes.2.2.2.1 k).2.1
  unfold entAt cap; split <;> omega
/-- The entry of list k at position u, as a slice. -/
theorem lw_entry (H : Hd o s hd) (S : PartySlots s D sec) (hk : k < 5) (hu : u < s.S.length) :
    let c := slice sec (262144 * u + entAt k) (8 * s.len k)
    (c.size = 8 * s.len k ∧ Bnd c 256 ∧ Wd 8 c 0 (s.len k) ((entry s D k (s.at u)).getD · 0)) ∧
      (has D k (s.at u) → (entry s D k (s.at u)).length = s.len k) := by
  have g := S.2.2 u hu
  have e1 := lw_entAt H hk
  have e2 := (H.sizes.2.2.2.1 k).2.2
  have e3 := H.ok
  have e4 := S.1
  refine ⟨⟨size_slice (by omega), S.2.1.slice, ?_⟩, fun c => ?_⟩
  · rw [partySlot_slice (by omega)]
    have w := (((g.data.ent k hk).sub (k := 0) (m := s.len k) (by omega)).slice (u := entAt k) (l := 8 * s.len k) (by omega) (by omega)
      (by rw [g.data.size]; omega))
    rw [show entAt k + 8 * 0 - entAt k = 0 by omega] at w
    exact w.congr fun t ht => by simp [Out.entry, List.getD_eq_getElem?_getD, List.getElem?_take, ht]
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 c.2
    rw [Out.entry, he, Option.getD_some, List.length_take, (g.ok.ent k e he).2]; omega
theorem Lists.of {D' : PhaseCoord} (L : Lists s D cb) (e : D'.C = D.C) : Lists s D' cb := by
  unfold Lists ListAt val at *; rw [e]; exact L
theorem lw_upd (D : PhaseCoord) (k : Nat) : upd D.C k (D.C k) = D.C := funext fun j => by unfold upd; split <;> simp [*]
theorem St.partySlot (G : St s D st) (g : Place → PartySlot) : St s { D with partySlot := g } st := ⟨G.size, G.bnd, G.nums, G.chalIx, G.known⟩
theorem St.known' (G : St s D st) (hk : k < 5) {y : Option (FP → List FP)} {v : Nat} (e : v = y.isSome.toNat) :
    St s { D with C := upd D.C k y } (wr st (8 + k) v) := by
  have z : ∀ t, t < 8 → rd (wr st (8 + k) v) t = rd st t := fun t ht => rd_wr_ne (by omega)
  have sz := G.size
  refine ⟨by rw [size_wr, sz], G.bnd.wr (by rw [e]; cases y.isSome <;> decide), ?_, G.chalIx, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [z, Nat.reduceLT]; exact G.nums
  · show _ = (upd D.C k y j).isSome.toNat
    unfold upd; split
    · next c => rw [c, rd_wr_same (by omega), e]
    · rw [rd_wr_ne (by omega)]; exact G.known.1 j hj
  · exact (if_neg (by omega)).trans (G.known.2 j hj)
theorem Lists.set (H : Hd o s hd) (L : Lists s D cb) (hk : k < 5) {y : Option (FP → List FP)} (hb : b.size = 10320 ∧ Bnd b 256)
    (g : ListAt s { D with C := upd D.C k y } k b 0) : Lists s { D with C := upd D.C k y } (splice cb (10320 * k) b) := by
  have sz := L.1
  refine ⟨by rw [size_splice, sz], L.2.1.splice hb.2, fun j hj => ?_⟩
  by_cases e : j = k
  · subst e
    exact ⟨g.1, fun u hu => by have := (g.2 u hu).splice (a := cb) (u := 10320 * j) (by omega); rwa [Nat.zero_add] at this⟩
  · have c : upd D.C k y j = D.C j := if_neg e
    refine ⟨fun g h => (L.2.2 j hj).1 g (c.symm.trans h), fun u hu => ?_⟩
    have r := (L.row H hj hu).2
    unfold val; dsimp only; rw [c]
    exact ((L.2.2 j hj).2 u hu).keep size_splice fun z z1 z2 => rd_splice_out (by omega)
end Threshold.RPf
