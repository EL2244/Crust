import MoulinProg.OFormD
/-! Erasure, and the return of nonces. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {U : Setup} {P : SP} {V I : List Nat} {pub hd sx ks : Vec} {e d x : Nat}

theorem er_args {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {R : Nat → (Nat → Vec) → Prop} (h : q.Does O xs bs R) :
    ∀ xs' bs', xs' = xs → bs' = bs → q.Does O xs' bs' R := fun _ _ a b => a ▸ b ▸ h
theorem Rests.none {R : Par} {as ts ns : List Nat} (b : Bnd sx 256) : Rests R as ts ns 0 0 sx sx := ⟨rfl, b, fun _ _ _ _ _ => rfl⟩
/-- One more range is set to zero. -/
theorem Rests.wipe {R : Par} {as ts ns : List Nat} {s : Vec} {y n : Nat} (h : Rests R as ts ns 0 0 sx s)
    (g : ∀ z, y ≤ z → z < y + n → (∃ a ∈ as, inAtt R.K a z) ∨ (∃ u ∈ ts, inKit R u z) ∨ ∃ m ∈ ns, inExt R m z) :
    Rests R as ts ns 0 0 sx (splice s y (zeros n)) := by
  refine ⟨size_splice.trans h.1, h.2.1.splice (Bnd.zeros (by decide)), fun z a b c d => ?_⟩
  rw [rd_splice_out, h.2.2 z a b c d]
  rw [size_zeros]
  refine Classical.byContradiction fun q => ?_
  rcases g z (by omega) (by omega) with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
  · exact a u h1 h2
  · exact b u h1 h2
  · exact c u h1 h2
theorem Rests.more {R : Par} {as ts ns bs : List Nat} {s s' : Vec} {a : Nat} (h : Rests R as ts ns 0 0 sx s) (g : Rests R [a] [] [] 0 0 s s') (ha : a ∈ bs)
    (hb : ∀ z ∈ as, z ∈ bs) : Rests R bs ts ns 0 0 sx s' :=
  ⟨g.1.trans h.1, g.2.1, fun z p q r t => (g.2.2 z (fun u hu => by rw [List.mem_singleton.1 hu]; exact p a ha) nofun nofun t).trans
    (h.2.2 z (fun u hu => p u (hb u hu)) q r t)⟩
theorem burn_spec {a : Nat} (c : HCtx U P hd sx) (ha : a < P.hd.K) : j_burn.Does O [a] [sx, hd] fun _ out => Rests (U.par P.hd) [a] [] [] 0 0 sx (out 0) := by
  obtain ⟨hK, hT, h1, h2, h3, h4, h5⟩ := batch_places c.ok c.batch.1
  have n5 := c.nums.2.2.1
  have eK : (U.par P.hd).K = P.hd.K := rfl
  obtain ⟨r1, r2, r3⟩ := c.room
  have sh := c.par.size
  rw [eK] at hK h1 h2
  vc_start
  vc
  rw [size_zeros] at sz_sx' sz_sx'_0
  rw [sz_sx', sz_sx'_0]
  exact ((Rests.none r3).wipe fun z _ _ => .inl ⟨a, List.mem_singleton_self _, .inl (by omega)⟩).wipe
    fun z _ _ => .inl ⟨a, List.mem_singleton_self _, .inr (by omega)⟩
theorem spent_spec (c : HCtx U P hd sx) (h : Ent U P V I pub e) :
    j_spent.Does O [e] [sx, pub, hd] fun _ out => Rests (U.par P.hd) [] (kitsOf V I) [phNo I] 0 0 sx (out 0) := by
  obtain ⟨hK, hT, h1, h2, h3, h4, h5⟩ := batch_places c.ok c.batch.1
  have n7 := c.nums.2.2.2.1
  have n7' := c.nums.2.2.2.2.2.2.1
  obtain ⟨r1, r2, r3⟩ := c.room
  have sh := c.par.size
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s1, s2, -, -, s5⟩ := h.set
  obtain ⟨-, l1, l2, l3, -⟩ := h.shape
  obtain ⟨-, m2, m3⟩ := h.small
  have ex : 8 * xs (U.par P.hd) = 80 + 480 * rd hd 7 := by rw [n7, xs]; omega
  have ey : 8 * xs (U.par P.hd) * (phNo I + 1) ≤ 8 * xs (U.par P.hd) * 24 := Nat.mul_le_mul_left _ m3
  have ez : 8 * xs (U.par P.hd) * (phNo I + 1) = 8 * xs (U.par P.hd) * phNo I + 8 * xs (U.par P.hd) := Nat.mul_succ ..
  have cT := kitat_spec O c
  have cE := extat_spec O c (n := phNo I) (by omega)
  vc_start
  vc_for Rests (U.par P.hd) [] (kitsOf V I) [phNo I] 0 0 sx₀ sx
  · exact Rests.none r3
  · have lk : k < (kitsOf V I).length := by omega
    have ga := has_at s5 lk
    have mk : rd pub (e + 28 + k) ∈ kitsOf V I := ga ▸ List.getElem_mem _
    have ak := m2 _ mk
    vc_call cT
    vc
    rw [size_slice (by omega)]
    exact inv.wipe fun z _ _ => .inr (.inl ⟨_, mk, by unfold inKit; omega⟩)
  · vc_call er_args O cE _ _ (by rw [s2]) rfl
    vc
    rw [size_slice (by omega)]
    exact inv.wipe fun z _ _ => .inr (.inr ⟨_, List.mem_singleton_self _, by unfold inExt; omega⟩)
theorem erase_spec (c : HCtx U P hd sx) (h : Ent U P V I pub e) :
    j_erase.Does O [e] [sx, pub, hd] fun _ out => Rests (U.par P.hd) (nonces I) (kitsOf V I) [phNo I] 0 0 sx (out 0) := by
  have sh := c.par.size
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s1, -, -, s4, -⟩ := h.set
  obtain ⟨-, l1, l2, -⟩ := h.shape
  have m1 := h.small.1
  vc_start
  vc_call spent_spec O c h
  have g := h_j_spent
  vc_for Rests (U.par P.hd) (nonces I) (kitsOf V I) [phNo I] 0 0 sx_0 sx
  · exact ⟨g.1, g.2.1, fun z _ q r t => g.2.2 z nofun q r t⟩
  · have lk : k < (nonces I).length := by omega
    have ga := has_at s4 lk
    have mk : rd pub (e + 24 + k) ∈ nonces I := ga ▸ List.getElem_mem _
    vc_call burn_spec O (c.keep ⟨inv.1, inv.2.1⟩) (m1 _ mk)
    vc
    exact inv.more h_j_burn mk fun _ z => z
  · vc
    exact inv
theorem er_code {s : Vec} {k : Nat} (bs : Bnd s 256) (hk : 2 * k + 1 < s.size) (hs : s.size < 2 ^ 40) :
    j_code.Does O [k] [s] fun r _ => r = rd s (2 * k) + 256 * rd s (2 * k + 1) := by
  have a := bs (2 * k)
  have b := bs (2 * k + 1)
  vc_start
  vc
  rfl
theorem er_at {a : Vec} {y k : Nat} : ∀ {I : List Nat}, Has a y (I.flatMap (Moulin.le 2)) → k < I.length → I.getD k 0 < 65536 →
    rd a (y + 2 * k) + 256 * rd a (y + 2 * k + 1) = I.getD k 0 := by
  induction k generalizing y with
  | zero =>
    rintro (_ | ⟨c, I⟩) h hk hc
    · cases hk
    · rw [List.flatMap_cons, has_append] at h
      have u := has_at h.1 (k := 0) (by simp [Moulin.le, tab])
      have v := has_at h.1 (k := 1) (by simp [Moulin.le, tab])
      simp only [Moulin.le, tab, List.getElem_map, List.getElem_range, Nat.add_zero] at u v
      simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at hc ⊢
      omega
  | succ k ih =>
    rintro (_ | ⟨c, I⟩) h hk hc
    · cases hk
    · rw [List.flatMap_cons, has_append, show (Moulin.le 2 c).length = 2 by simp [Moulin.le, tab]] at h
      have := ih h.2 (by simpa using hk) (by simpa using hc)
      rw [List.getD_cons_succ, ← this, show y + 2 * (k + 1) = y + 2 + 2 * k by omega]
theorem er_nonce {k : Nat} (hk : k < (nonces I).length) : (nonces I).length + 1 = I.length ∧ (nonces I)[k] = I.getD k 0 % 32 ∧ I.getD k 0 ∈ I.dropLast := by
  have l : (nonces I).length = I.length - 1 := by simp [nonces]
  have e : I.dropLast[k]'(by simp; omega) = I.getD k 0 := by
    rw [List.getElem_dropLast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨by omega, ?_, e ▸ List.getElem_mem _⟩
  simp only [nonces, List.getElem_map, e]
theorem er_back {j c : Nat} : c ∈ E2E.back I j ↔ ∃ k, j / 2 < k ∧ k < (nonces I).length ∧ c = I.getD k 0 + 32 ∧ c < 1024 := by
  have l : (nonces I).length = I.dropLast.length := by simp [nonces]
  have e : ∀ k (h : k < I.dropLast.length), I.dropLast[k] = I.getD k 0 := fun k h => by
    rw [List.getElem_dropLast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h; omega)]; rfl
  rw [E2E.back, List.mem_filter, List.mem_map, decide_eq_true_eq, l]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at hi
    exact ⟨j / 2 + 1 + i, by omega, by omega, by rw [List.getElem_drop, e], h⟩
  · rintro ⟨k, h1, h2, rfl, h⟩
    refine ⟨⟨_, List.getElem_mem (l := I.dropLast.drop (j / 2 + 1)) (n := k - (j / 2 + 1)) (by rw [List.length_drop]; omega), ?_⟩, h⟩
    rw [List.getElem_drop, e, show j / 2 + 1 + (k - (j / 2 + 1)) = k by omega]
theorem return_spec {t j : Nat} {φ : RPhase} (c : HCtx U P hd sx) (h : Shown U P V pub) (hs : 104704 ≤ pub.size ∧ Bnd pub 256)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false) (hj : j < 256) :
    j_return.Does O [entry t, j / 2] [pub, sx, hd] fun _ out => (out 0).size = pub.size ∧ Bnd (out 0) 256 ∧
      (∀ z, z < 13312 ∨ 14368 ≤ z → rd (out 0) z = rd pub z) ∧
      (∀ c, c < 1056 → rd (out 0) (13312 + c) = if c ∈ returns (used P) P.unused φ.I j then 1 else rd pub (13312 + c)) ∧
      Rests (U.par P.hd) (burnt P φ.I j) [] [] 0 0 sx (out 1) := by
  have sh := c.par.size
  have en := (h.place (batch_places c.ok c.batch.1).1 hs hφ.1).2.2.2.2
  have ap := (h.apart.shape φ (List.mem_of_getElem? hφ.1)).2.2.2.2.2.2 hφ.2
  have cd := h.codes
  generalize entry t = e at en
  generalize φ.I = I at en ap
  obtain ⟨a1, a2, a3, bp⟩ := en.at'
  obtain ⟨s1, -, s3, s4, -⟩ := en.set
  obtain ⟨shp, l1, l2, -⟩ := en.shape
  have m1 := en.small.1
  have lt : ∀ k, k < (nonces I).length → I.getD k 0 < 1024 := fun k hk => shp.2.2.2.2.2.1 _ (er_nonce hk).2.2
  have inj : ∀ k k', k < (nonces I).length → k' < (nonces I).length → I.getD k 0 % 32 = I.getD k' 0 % 32 → k = k' := fun k k' a b g =>
    (List.getElem_inj (h₀ := a) (h₁ := b) shp.2.2.2.2.2.2).1 (by rw [(er_nonce a).2.1, (er_nonce b).2.1, g])
  obtain ⟨Ret, hR⟩ : ∃ Ret : Nat → Prop, ∀ k, Ret k ↔ j / 2 < k ∧ I.getD k 0 + 32 < 1024 ∧ rd pub (13312 + (I.getD k 0 + 32)) = 0 := ⟨_, fun _ => Iff.rfl⟩
  have z0 : ∀ c, c < 1056 → (rd pub (13312 + c) = 0 ↔ c ∉ used P ∧ c ∉ P.unused) := fun c hc => by
    rw [cd c hc]; split
    · simp [*]
    · split <;> simp [*]
  have mr : ∀ c, c ∈ returns (used P) P.unused I j ↔ c ∈ P.unused ∨ ∃ k, k < (nonces I).length ∧ Ret k ∧ c = I.getD k 0 + 32 := fun c => by
    rw [returns, List.mem_append, List.mem_filter, er_back, decide_eq_true_eq]
    refine or_congr_right ⟨fun ⟨⟨k, a, b, d, f⟩, g⟩ => ⟨k, b, (hR k).2 ⟨a, d ▸ f, d ▸ (z0 c (by omega)).2 g⟩, d⟩, fun ⟨k, a, b, d⟩ => ?_⟩
    have := (hR k).1 b
    exact ⟨⟨k, this.1, a, d, d ▸ this.2.1⟩, (z0 c (by omega)).1 (d ▸ this.2.2)⟩
  have bu : ∀ k (hk : k < (nonces I).length), ¬ Ret k → (nonces I)[k] ∈ burnt P I j := fun k hk g => by
    refine List.mem_filter.2 ⟨List.getElem_mem _, decide_eq_true fun c hc lc q => ?_⟩
    rcases (mr c).1 hc with u | ⟨k', a, b, d⟩
    · exact ap c u lc (q ▸ List.getElem_mem _)
    · rw [(er_nonce hk).2.1] at q
      exact g (inj k' k a hk (by omega) ▸ b)
  have r3 := c.room.2.2
  have cx := c
  clear en h hφ c
  obtain ⟨i, hi⟩ : ∃ i, i = j / 2 := ⟨_, rfl⟩
  have i8 : i < 128 := by omega
  rw [← hi] at hR ⊢
  generalize burnt P I j = Bn at bu ⊢
  vc_start
  vc_for Bnd pub 256 ∧ (∀ z, rd pub z = if ∃ u, u < k ∧ Ret u ∧ z = 13312 + (I.getD u 0 + 32) then 1 else rd pub₀ z) ∧
    Rests (U.par P.hd) Bn [] [] 0 0 sx₀ sx
  · exact ⟨bp, fun z => (if_neg fun ⟨_, g, _⟩ => by omega).symm, Rests.none r3⟩
  · obtain ⟨b1, i1, i2⟩ := inv
    have far : ∀ z, 14368 ≤ z → rd pub z = rd pub_0 z := fun z hz => by
      rw [i1, if_neg fun ⟨u, _, g, q'⟩ => by have := ((hR u).1 g).2.1; omega]
    have lk : k < (nonces I).length := by omega
    have lc := lt k lk
    have ec := er_at s3 (k := k) (by have := (er_nonce lk).1; omega) (by omega)
    have ga := has_at s4 lk
    have same : rd pub (13312 + (I.getD k 0 + 32)) = rd pub_0 (13312 + (I.getD k 0 + 32)) := by
      rw [i1, if_neg fun ⟨u, a, _, q'⟩ => by have := inj u k (by omega) lk (by omega); omega]
    vc_call er_code O (s := slice pub (e + 8) 10) (k := k) b1.slice (by rw [size_slice (by omega)]; omega) (by rw [size_slice (by omega)]; omega)
    rw [rd_slice_lt (by omega), rd_slice_lt (by omega), far _ (by omega), far _ (by omega), ← Nat.add_assoc, ec] at h_j_code
    have ek : rd pub (e + 24 + k) = (nonces I)[k] := (far _ (by omega)).trans ga
    vc_step 2
    have hc' : c = I.getD k 0 + 32 := by omega
    vc_cut back_2 = bit (Ret k)
    · vc_split
      · vc
        refine bit_congr ?_
        rw [hR, hc', same]
        exact ⟨fun g => ⟨by omega, by omega, g⟩, fun g => g.2.2⟩
      · vc
        first
        | exact (bit_neg fun g => by have := (hR k).1 g; omega).symm
        | (rw [hback_2]; exact (bit_neg fun g => by have := (hR k).1 g; omega).symm)
    vc_split
    · have rk : Ret k := by rwa [hcut, bit_eq_one] at hc
      have := (hR k).1 rk
      vc
      refine ⟨b1.wr (by decide), fun z => ?_, i2⟩
      rw [rd_wr, i1]
      by_cases g : z = 13312 + c
      · rw [if_pos ⟨g, by omega⟩, if_pos ⟨k, by omega, rk, by omega⟩]
      · rw [if_neg fun x => g x.1]
        refine ite_congr (propext ⟨fun ⟨u, a, b⟩ => ⟨u, by omega, b⟩, fun ⟨u, a, b⟩ => ⟨u, ?_, b⟩⟩) (fun _ => rfl) fun _ => rfl
        refine Nat.lt_of_le_of_ne (by omega) fun x => g ?_
        rw [b.2, x, hc']
    · have rk : ¬ Ret k := by rwa [hcut, bit_eq_one] at hc
      vc_call burn_spec O (cx.keep ⟨i2.1, i2.2.1⟩) (a := rd pub (e + 24 + k)) (ek ▸ m1 _ (List.getElem_mem _))
      vc
      refine ⟨b1, fun z => ?_, i2.more h_j_burn (ek ▸ bu k lk rk) fun _ x => x⟩
      rw [i1]
      refine ite_congr (propext ⟨fun ⟨u, a, b⟩ => ⟨u, by omega, b⟩, fun ⟨u, a, b⟩ => ⟨u, ?_, b⟩⟩) (fun _ => rfl) fun _ => rfl
      exact Nat.lt_of_le_of_ne (by omega) fun x => rk (x ▸ b.1)
  · obtain ⟨b1, i1, i2⟩ := inv
    vc
    refine ⟨sz_pub, b1, fun z hz => ?_, fun y hy => ?_, i2⟩
    · rw [i1, if_neg fun ⟨u, _, g, q'⟩ => by have := ((hR u).1 g).2.1; omega]
    · rw [i1, s1]
      by_cases g : ∃ u, u < (nonces I).length ∧ Ret u ∧ 13312 + y = 13312 + (I.getD u 0 + 32)
      · obtain ⟨u, a, b, q'⟩ := id g
        rw [if_pos g, if_pos ((mr y).2 (.inr ⟨u, a, b, by omega⟩))]
      · rw [if_neg g]
        split
        · next m =>
          rcases (mr y).1 m with u | ⟨u, a, b, q'⟩
          · rw [cd y hy, if_pos u]
          · exact absurd ⟨u, a, b, by omega⟩ g
        · rfl
end Threshold.JPf
