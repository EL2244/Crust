import MoulinProg.KDef
import MoulinProg.KDealCode
/-! Frames, and the places of dealers, receivers and seeded parties. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem Does.all {ι : Type} [Nonempty ι] {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {Q : ι → Nat → (Nat → Vec) → Prop}
    (h : ∀ c, q.Does O xs bs (Q c)) : q.Does O xs bs fun r out => ∀ c, Q c r out := fun tr => by
  have h' := fun c => h c tr
  have h0 := h' (Classical.choice inferInstance)
  unfold wp at h' h0 ⊢
  revert h' h0
  generalize Lang.den O q.body _ tr = z
  rcases z with ⟨_ | a, t⟩
  · exact fun _ h0 => h0
  · intro h' h0
    obtain ⟨e, r, v, _⟩ := h0
    refine ⟨e, r, v, fun c => ?_⟩
    obtain ⟨_, r', v', k⟩ := h' c
    have : r' = r := by unfold Lang.Val at v v'; exact Option.some.inj (v'.symm.trans v)
    exact this ▸ k
theorem Only.w {p : Nat} [FermatPrime p] {a b : Vec} {rs s o n} {f : Nat → Zp p} (h : Only a b rs) (w : Wd s a o n f)
    (d : ∀ r ∈ rs, o + s * n ≤ r.1 ∨ r.2 ≤ o) : Wd s b o n f :=
  w.keep h.1 fun k h1 h2 => h.2.2 k fun r hr => by have := d r hr; omega
theorem Only.has {a b : Vec} {rs o x} (h : Only a b rs) (w : Has a o x) (d : ∀ r ∈ rs, o + x.length ≤ r.1 ∨ r.2 ≤ o) : Has b o x :=
  w.keep h.1 fun k h1 h2 => h.2.2 k fun r hr => by have := d r hr; omega
theorem Only.trans {a b c : Vec} {rs rs' ts} (h : Only a b rs) (h' : Only b c rs') (d : ∀ r ∈ rs ++ rs', r.2 ≤ r.1 ∨ ∃ t ∈ ts, t.1 ≤ r.1 ∧ r.2 ≤ t.2) :
    Only a c ts := by
  refine ⟨h'.1.trans h.1, h'.2.1, fun n hn => ?_⟩
  have k : ∀ r ∈ rs ++ rs', n < r.1 ∨ r.2 ≤ n := fun r hr => by
    rcases d r hr with e | ⟨t, ht, e⟩
    · omega
    · have := hn t ht; omega
  rw [h'.2.2 n fun r hr => k r (List.mem_append_right _ hr), h.2.2 n fun r hr => k r (List.mem_append_left _ hr)]
theorem Only.refl {a : Vec} (h : Bnd a 256) (rs) : Only a a rs := ⟨rfl, h, fun _ _ => rfl⟩
theorem Only.splice {a b : Vec} {o} (ha : Bnd a 256) (hb : Bnd b 256) (_ : o + b.size ≤ a.size) : Only a (Lang.splice a o b) [(o, o + b.size)] :=
  ⟨size_splice, ha.splice hb, fun _ hn => rd_splice_out (hn _ (List.mem_singleton.2 rfl))⟩

/-- Start and length of the circle, and the end of the receivers. -/
def gO (R : Par) (kept : Bool) : Nat := if R.kind = .reshare ∧ kept then R.S.length else 0
def gL (R : Par) (kept : Bool) : Nat := if R.kind = .reshare ∧ kept then R.N.length else R.D.length
def gE (R : Par) (kept : Bool) : Nat := if R.kind = .reshare ∧ kept then R.places.length else (R.recv kept).length
theorem IsGeo.get {R : Par} {kept : Bool} {g : Vec} (h : IsGeo R kept g) : g.size = 7 ∧ rd g 0 = R.D.length ∧ rd g 1 = R.wd ∧ rd g 2 = gO R kept ∧
    rd g 3 = gL R kept ∧ rd g 4 = R.deg kept ∧ rd g 5 = gO R kept ∧ rd g 6 = gE R kept :=
  ⟨size_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h⟩
theorem kSorted_len {l : List Place} (h : l.Pairwise (· < ·)) {lo : Nat} (hl : ∀ i ∈ l, lo ≤ i.val ∧ i.val < lo + 128) : l.length ≤ 128 := by
  have hn : (l.map fun i => i.val - lo).Nodup := nodup_map_of_injOn _ (h.imp fun {a b} x e => by subst e; exact absurd x (Fin.lt_irrefl _))
    fun a ha b hb e => Fin.ext (by have := hl a ha; have := hl b hb; omega)
  have := List.Nodup.length_le_of_subset hn (l₂ := List.range 128) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; have := hl a ha; exact List.mem_range.2 (by omega)
  simpa using this
theorem circle_pos {n e u dg : Nat} (hu : u < n) (he : e + 1 ≤ 128 * n) (hd : dg < n) :
    (∃ t, t ≤ dg ∧ (e + 1 + t) % n = u) ↔ (u + 128 * n - e - 1) % n ≤ dg := by
  constructor
  · rintro ⟨t, ht, h⟩
    have : (u + 128 * n - e - 1) % n = t := mod_inj_of_lt (a := e + 1) (Nat.mod_lt _ (by omega)) (by omega) (by
      rw [Nat.add_mod_mod, show e + 1 + (u + 128 * n - e - 1) = u + n * 128 by omega, Nat.add_mul_mod_self_left, h, Nat.mod_eq_of_lt hu])
    omega
  · intro h
    exact ⟨_, h, by rw [Nat.add_mod_mod, show e + 1 + (u + 128 * n - e - 1) = u + n * 128 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]⟩

/-- The geometry of an unpacked run. -/
structure Geo (R : Par) : Prop where
  len : R.S.length ≤ 128 ∧ R.N.length ≤ 128 ∧ R.places.length = R.S.length + R.N.length ∧ 2 * R.f + 1 ≤ R.D.length ∧ R.D.length ≤ R.S.length ∧
    1 ≤ R.f ∧ R.wd = R.D.length - R.f ∧ (R.kind ≠ .reshare → R.D.length = 2 * R.f + 1 ∧ R.N = []) ∧ (R.kind = .reshare → R.D = R.S)
  sorted : R.places.Pairwise (· < ·)
  D : R.D = R.places.take R.D.length
  num : ∀ kept, 3 ≤ gL R kept ∧ gL R kept ≤ 128 ∧ 2 * R.deg kept + 1 ≤ gL R kept ∧ gO R kept + gL R kept ≤ gE R kept ∧ gE R kept ≤ R.places.length ∧
    gE R kept - gO R kept ≤ 128 ∧ R.deg kept ≤ 63
  recv : ∀ kept, R.recv kept = (R.places.take (gE R kept)).drop (gO R kept)
  circ : ∀ kept : Bool, (if R.kind = .reshare ∧ kept then R.N else R.D) = (R.places.drop (gO R kept)).take (gL R kept)
  side : ∀ kept, (∀ j ∈ R.recv kept, j.val < 128) ∨ ∀ j ∈ R.recv kept, 128 ≤ j.val
theorem geo {R : Par} (up : ¬ R.pk) (ok : R.Ok) : Geo R := by
  have s1 : R.S.length ≤ 128 := kSorted_len ok.S_sorted (lo := 0) fun i hi => by have := ok.S_old i hi; omega
  have f1 := ok.f_pos; have f2 := ok.f_le; have f3 := ok.S_len
  by_cases k : R.kind = .reshare
  · obtain ⟨a, b, c, d, -⟩ := ok.N_ok k
    have s2 : R.N.length ≤ 128 := kSorted_len b (lo := 128) fun i hi => ⟨c i hi, by omega⟩
    have eD : R.D = R.S := if_pos k
    refine ⟨⟨s1, s2, by simp [Par.places], by rw [eD]; omega, by rw [eD], f1, rfl, fun h => absurd k h, fun _ => eD⟩,
      List.pairwise_append.2 ⟨ok.S_sorted, b, fun x hx y hy => by have := ok.S_old x hx; have := c y hy; exact Fin.lt_def.2 (by omega)⟩,
      by rw [eD]; simp [Par.places], fun kept => ?_, fun kept => ?_, fun kept => ?_, fun kept => ?_⟩ <;> cases kept <;>
      simp [gO, gL, gE, Par.recv, Par.deg, Par.places, k, eD]
    all_goals first | omega | exact Or.inl ok.S_old | exact Or.inr c | (rw [List.take_of_length_le (by simp), List.drop_left])
  · have eN := ok.N_nil k up
    have eD : R.D = R.S.take (2 * R.f + 1) := if_neg k
    have lD : R.D.length = 2 * R.f + 1 := by rw [eD, List.length_take]; omega
    refine ⟨⟨s1, by simp [eN], by simp [Par.places], by omega, by omega, f1, rfl, fun _ => ⟨lD, eN⟩, fun h => absurd h k⟩,
      by simp [Par.places, eN, ok.S_sorted], by rw [lD, eD]; simp [Par.places, eN], fun kept => ?_, fun kept => ?_, fun kept => ?_, fun kept => ?_⟩ <;>
      cases kept <;> simp [gO, gL, gE, Par.recv, Par.deg, Par.places, k, eN, lD]
    all_goals first | omega | exact eD | exact Or.inl ok.S_old | exact Or.inl fun j hj => ok.S_old j (List.mem_of_mem_take (eD ▸ hj))
namespace Geo
variable {R : Par} (G : Geo R)
include G
theorem nodup : R.places.Nodup := G.sorted.imp fun {a b} x e => by subst e; exact absurd x (Fin.lt_irrefl _)
omit G in
theorem at_eq {k : Nat} (hk : k < R.places.length) : R.places[k]! = R.places[k] := getElem!_pos ..
theorem inj {k e : Nat} (hk : k < R.places.length) (he : e < R.places.length) : R.places[k]! = R.places[e]! ↔ k = e := by
  rw [at_eq hk, at_eq he]; exact List.getElem_inj G.nodup
theorem mem_range {k a b : Nat} (hk : k < R.places.length) : R.places[k]! ∈ (R.places.take b).drop a ↔ a ≤ k ∧ k < b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, e⟩
    simp only [List.length_drop, List.length_take] at hn
    rw [List.getElem_drop, List.getElem_take, ← at_eq, G.inj (by omega) hk] at e
    omega
  · intro h
    refine ⟨k - a, by simp; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_take, ← at_eq]; congr 1; omega
theorem mem_recv {kept : Bool} {k : Nat} (hk : k < R.places.length) : R.places[k]! ∈ R.recv kept ↔ gO R kept ≤ k ∧ k < gE R kept := by
  rw [G.recv, G.mem_range hk]
theorem mem_D {k : Nat} (hk : k < R.places.length) : R.places[k]! ∈ R.D ↔ k < R.D.length := by
  have := G.mem_range (a := 0) (b := R.D.length) hk
  rw [List.drop_zero, ← G.D] at this; simpa using this
theorem D_le : R.D.length ≤ R.places.length := by have := G.len; omega
theorem D_at {e : Nat} (he : e < R.D.length) : R.D[e]! = R.places[e]! := by
  have := G.D_le
  rw [getElem!_pos R.D e he, at_eq (by omega)]
  exact (List.getElem_of_eq G.D he).trans List.getElem_take
theorem idx_D {e : Nat} (he : e < R.D.length) : R.D.idxOf R.places[e]! = e := by
  rw [← G.D_at he, getElem!_pos R.D e he]
  exact (G.D ▸ G.nodup.sublist (List.take_sublist _ _) : R.D.Nodup).idxOf_getElem e he
theorem seeded_eq (kept : Bool) {e : Nat} (he : e < R.D.length) : R.seeded kept R.places[e]! =
    tab (R.deg kept + 1) fun t => R.places[gO R kept + (e + 1 + t) % gL R kept]! := by
  have n := G.num kept
  have l : ((R.places.drop (gO R kept)).take (gL R kept)).length = gL R kept := by simp; omega
  rw [Par.seeded, G.circ, G.idx_D he, circle_eq_map (by omega), tab]
  refine List.map_congr_left fun t _ => ?_
  have := Nat.mod_lt (e + 1 + t) (show 0 < gL R kept by omega)
  rw [List.getElem_take, List.getElem_drop, ← at_eq]; simp only [l]
theorem mem_seeded {kept : Bool} {e k : Nat} (he : e < R.D.length) (hk : k < R.places.length) : R.places[k]! ∈ R.seeded kept R.places[e]! ↔
    gO R kept ≤ k ∧ k < gO R kept + gL R kept ∧ (k - gO R kept + 128 * gL R kept - e - 1) % gL R kept ≤ R.deg kept := by
  have n := G.num kept; have := G.len
  have m := fun t => Nat.mod_lt (e + 1 + t) (show 0 < gL R kept by omega)
  rw [G.seeded_eq kept he, tab, List.mem_map]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [G.inj (by have := m t; omega) hk] at h
    have := m t
    exact ⟨by omega, by omega, (circle_pos (by omega) (by omega) (by omega)).1 ⟨t, by have := List.mem_range.1 ht; omega, by omega⟩⟩
  · rintro ⟨a, b, c⟩
    obtain ⟨t, ht, h⟩ := (circle_pos (by omega) (by omega) (by omega)).2 c
    exact ⟨t, List.mem_range.2 (by omega), by rw [h]; congr 1; omega⟩
theorem seeded_facts (kept : Bool) {i : Place} (hi : i ∈ R.D) :
    R.seeded kept i ⊆ R.recv kept ∧ (R.seeded kept i).Nodup ∧ (R.seeded kept i).length = R.deg kept + 1 ∧ i ∉ R.seeded kept i := by
  have n := G.num kept; have := G.len; have := G.D_le
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hi
  have e1 : R.D[e] = R.places[e]! := (getElem!_pos R.D e he).symm.trans (G.D_at he)
  have m := fun t => Nat.mod_lt (e + 1 + t) (show 0 < gL R kept by omega)
  rw [e1]
  refine ⟨fun x hx => ?_, ?_, by rw [G.seeded_eq kept he]; simp [tab], fun h => ?_⟩
  · rw [G.seeded_eq kept he] at hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    have := m t
    exact (G.mem_recv (by omega)).2 (by omega)
  · rw [G.seeded_eq kept he]
    refine nodup_map_of_injOn _ List.nodup_range fun s hs t ht h => ?_
    rw [G.inj (by have := m s; omega) (by have := m t; omega)] at h
    exact mod_inj_of_lt (a := e + 1) (n := gL R kept) (by have := List.mem_range.1 hs; omega) (by have := List.mem_range.1 ht; omega) (by omega)
  · obtain ⟨a, b, c⟩ := (G.mem_seeded he (by omega)).1 h
    obtain ⟨t, ht, h⟩ := (circle_pos (n := gL R kept) (u := e - gO R kept) (by omega) (by omega) (by omega)).2 c
    have z : gO R kept = 0 := by
      unfold gO at a ⊢; split
      · rw [if_pos ‹_›] at a; omega
      · rfl
    rw [z, Nat.sub_zero] at h
    have := mod_inj_of_lt (a := e) (n := gL R kept) (s := 1 + t) (t := 0) (by omega) (by omega) (by
      rw [← Nat.add_assoc, h, Nat.add_zero, Nat.mod_eq_of_lt (by omega)])
    omega
theorem partner (up : ¬ R.pk) {i j : Place} (hj : j ∈ R.places) (hn : j ≠ i) (h : i ∈ R.D ∨ j ∈ R.D) : j ∈ partners R i := by
  unfold partners
  rw [List.mem_filter]
  refine ⟨?_, by simpa using hn⟩
  split
  · exact hj
  · rename_i k; rcases h with h | h
    · exact absurd (.inl h) k
    · exact h
theorem recv_sub (kept : Bool) : R.recv kept ⊆ R.places := by
  rw [G.recv]; exact fun x hx => List.mem_of_mem_take (List.mem_of_mem_drop hx)
end Geo
theorem Params.kat {R : Par} {i : Place} {hd : Vec} (h : Params R i hd) {k : Nat} (hk : k < R.places.length) : rd hd (16 + k) = (R.places[k]!).val := by
  rw [h.places.get (by simpa using hk), Geo.at_eq hk]; simp [List.getD, hk]
theorem Params.pos {R : Par} {i : Place} {hd : Vec} (h : Params R i hd) : rd hd 10 < R.places.length ∧ R.places[rd hd 10]! = i := by
  have := List.idxOf_lt_length_of_mem h.me
  rw [h.par.2.2.2.2.2.2.2.2]; exact ⟨this, (Geo.at_eq this).trans (List.getElem_idxOf this)⟩
theorem pt_val {p : Nat} [FermatPrime p] (hp : Md p) (j : Place) : j.val % 128 + 1 = (ptZ p j).val :=
  (val_nat (by rcases hp with h | h <;> omega)).symm
end Threshold.JPf
