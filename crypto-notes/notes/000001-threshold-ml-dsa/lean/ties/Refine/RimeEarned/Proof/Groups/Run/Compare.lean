import Refine.RimeEarned.Proof.Groups.Run.State
/-! # Round 2 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
omit [rime_earned.Ext] in section
variable (φ) (u : Run) (b listed : Bytes)
/-- What round 2 reads from party j: the link, the box, the head of both hashes, the test of the tag and the opened box. -/
def gotOf (j : ℕ) : Bytes × Bytes := ((u.piece b j).take 1568, φ.dec (kemSeed u.seed) ((u.piece b j).take 1568))
def boxOf (j : ℕ) : Bytes := part (u.piece b j) 1568 (32 * (handed u.d.ρ j u.k.i).length)
def headOf (j : ℕ) : List Bytes := linked u.d.did j u.k.i (part listed (64 * j) 64) (gotOf φ u b j)
def Tagged (j : ℕ) : Prop := (u.piece b j).drop (1568 + (boxOf u b j).length) = first (Hk "tag" (headOf φ u b listed j ++ [boxOf u b j])) 32
def plainOf (j : ℕ) : Bytes := xorBytes (first (Hk "pad" (headOf φ u b listed j)) (boxOf u b j).length) (boxOf u b j)
def seedOf (H : ℕ) : Bytes := if dealer u.d.ρ H = u.k.i then u.k.shared H else
  part (plainOf φ u b listed (dealer u.d.ρ H)) (32 * (handed u.d.ρ (dealer u.d.ρ H) u.k.i).idxOf H) 32
def second : Run := { u with listed, k := { u.k with shared := seedOf φ u b listed, sid := u.d.view listed } }
theorem compare_eq : u.compare φ b = u.list b >>= fun listed => need (∀ j ∈ u.others, Tagged φ u b listed j) .nobody >>= fun _ =>
    pure (second φ u b listed, u.draw 0 0 64 ++ u.others.flatMap fun j => (second φ u b listed).same u.k.i j j (gotOf φ u b j)) := rfl
variable {φ u b listed}
theorem idxOf_map {f : ℕ → ℕ} {t : ℕ} : ∀ P : List ℕ, (∀ x ∈ P, f x = f t → x = t) → (P.map f).idxOf (f t) = P.idxOf t
  | [], _ => rfl
  | x :: P, h => by
    have : (f x == f t) = (x == t) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨h x List.mem_cons_self, fun e => by rw [e]⟩
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, this, idxOf_map P fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem part_part {α : Type} (b : List α) {a w c n : ℕ} (h : c + n ≤ w) : part (part b a w) c n = part b (a + c) n := by
  simp only [part, List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
theorem width_one {d : Description} {j i : ℕ} (h : j ≠ i) : d.width 1 j i = 1568 + 32 * (handed d.ρ j i).length + 32 := by
  rw [Description.width, if_neg (by omega), if_pos rfl]
theorem width_self (d : Description) (n i : ℕ) : d.width n i i = 0 := if_pos (.inl rfl)
/-- The places of the seeds that j deals, among those that i holds. -/
def placesOf (ρ : Row) (i j : ℕ) : List ℕ := (List.range (holding ρ (2 ^ i)).length).filter fun t => dealer ρ (holding ρ (2 ^ i))[t]! = j
theorem places_handed (ρ : Row) (i j : ℕ) : (placesOf ρ i j).map ((holding ρ (2 ^ i))[·]!) = handed ρ j i := by
  rw [handed_from, ← places_map]; rfl
theorem places_length (ρ : Row) (i j : ℕ) : (placesOf ρ i j).length = (handed ρ j i).length := by rw [← places_handed, List.length_map]
theorem width_total {d : Description} (h3 : Three d.ρ) {i : ℕ} (hi : i < d.ρ.N) : ∑ l ∈ range d.ρ.N, d.width 1 l i +
    (1600 + 32 * (handed d.ρ i i).length) = 1600 * d.ρ.N + 32 * (holding d.ρ (2 ^ i)).length := by
  have c := count_all (holding d.ρ (2 ^ i)) (dealer d.ρ) d.ρ.N fun H hH => (dealer_mem h3 (mem_held.1 hH).1).1
  simp only [← handed_from] at c
  have e (l : ℕ) : 1600 + 32 * (handed d.ρ l i).length = d.width 1 l i + if l = i then 1600 + 32 * (handed d.ρ l i).length else 0 := by
    by_cases q : l = i
    · rw [if_pos q, q, width_self, Nat.zero_add]
    · rw [if_neg q, width_one q]; omega
  have := sum_congr (s₁ := range d.ρ.N) rfl fun l _ => e l
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 hi), ← mul_sum, c, sum_const, card_range, smul_eq_mul] at this
  omega
end
variable {x : groups.run.KeyGen} {u : Run}
theorem places_call {ρ : Row} {i : ℕ} (v : alloc.vec.Vec Usize) (hv : nats v.val = (holding ρ (2 ^ i)).map (dealer ρ)) (j : Usize) :
    groups.run.dealt_by (alloc.vec.Vec.deref v) j ⦃ r => nats r.val = placesOf ρ i j.val ⦄ := by
  have lv : v.val.length = (holding ρ (2 ^ i)).length := by simpa using congrArg List.length hv
  refine spec_mono (dealt_by_call _ j) fun r hr => ?_
  rw [hr, deref_val, lv, hv]
  refine List.filter_congr fun t ht => ?_
  rw [List.mem_range] at ht
  rw [getElem!_pos _ t (by simpa using ht), getElem!_pos _ t ht, List.getElem_map]
theorem spread_call (s : groups.copies.Seeds) (src : alloc.vec.Vec Usize) (hn : (nats src.val).Nodup)
    (hp : ∀ t ∈ nats src.val, t < s.shared.val.length) (v : alloc.vec.Vec U8) {z : Bytes} (hv : bytes v.val = z)
    (hz : z.length = 32 * src.val.length) : groups.run.KeyGen.unseal_loop ⟨0#usize, src.len⟩ s src v
      ⦃ r => r.own = s.own ∧ r.shared.val.length = s.shared.val.length ∧ ∀ t, bytes (r.shared.val[t]!).val =
        if t ∈ nats src.val then part z (32 * (nats src.val).idxOf t) 32 else bytes (s.shared.val[t]!).val ⦄ := by
  have big := v.property
  have lv := length_of hv
  unfold groups.run.KeyGen.unseal_loop
  refine index_loop _ (fun k (r : groups.copies.Seeds) => r.own = s.own ∧ r.shared.val.length = s.shared.val.length ∧
    ∀ t, bytes (r.shared.val[t]!).val = if t ∈ (nats src.val).take k then part z (32 * (nats src.val).idxOf t) 32
      else bytes (s.shared.val[t]!).val) _ _ _ _ (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro a it it' r ha en ⟨h1, h2, h3⟩
    have ha : a.val < src.val.length := by simpa using ha
    have ha' : a.val < (nats src.val).length := by simpa using ha
    simp only [groups.run.KeyGen.unseal_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    refine spec_bind (vec_index src a ha) fun t ht => ?_
    have et : (nats src.val)[a.val]! = t.val := by rw [ht, nats_get]
    have lt := hp _ (et ▸ get_mem ha')
    refine spec_bind (Signed.vec_write r.shared t (by omega)) fun ⟨key, back⟩ ⟨_, hback⟩ => ?_
    simp only [uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (vec_part hv i1 i3 (n := 32) (by omega) (by omega)) fun w hw => spec_bind (copy_into key hw (part_length _ (by omega)))
      fun w' hw' => (spec_ok _).2 ⟨_, rfl, h1, by simp [hback, h2], fun y => ?_⟩
    dsimp only
    rw [hback, get_set _ _ _ _ (by omega), take_succ_get _ _ ha', et]
    by_cases q : y = t.val
    · rw [if_pos q, hw', if_pos (by simp [q]), q, ← et, getElem!_pos (nats src.val) _ ha', hn.idxOf_getElem, e1]
    · rw [if_neg q, h3]; simp [q]
  · rintro it it' r en h
    simp only [groups.run.KeyGen.unseal_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem unseal_call (C : Laws φ) (hd : IsDesc x.d u.d) (hi : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (hk : bytes x.kem.val = kemSeed u.seed)
    (hs : nats x.dealers.val = (holding u.d.ρ (2 ^ u.k.i)).map (dealer u.d.ρ)) {listed} (hl : bytes x.listed.val = listed ∧ listed.length = 64 * u.d.ρ.N)
    (hr : u.round = 1) (ls : x.seeds.shared.val.length = (holding u.d.ρ (2 ^ u.k.i)).length) (b : Slice U8) (j : Usize)
    (hj : j.val < u.d.ρ.N ∧ j.val ≠ u.k.i) (r : groups.public.Reader) (ha : r.at.val = 64 * u.d.ρ.N + ∑ l ∈ range j.val, u.d.width 1 l u.k.i)
    (hb : r.at.val + u.d.width 1 j.val u.k.i ≤ b.val.length) (got : alloc.vec.Vec groups.run.Link) (hg : got.val.length ≤ 32) :
    groups.run.KeyGen.unseal x r b j got ⦃ y => (y.1 = true ↔ Tagged φ u (bytes b.val) listed j.val) ∧
      (∃ s, y.2.1 = { x with seeds := s } ∧ s.own = x.seeds.own ∧ s.shared.val.length = x.seeds.shared.val.length ∧
        ∀ t < (holding u.d.ρ (2 ^ u.k.i)).length, bytes (s.shared.val[t]!).val = if dealer u.d.ρ (holding u.d.ρ (2 ^ u.k.i))[t]! = j.val
          then seedOf φ u (bytes b.val) listed (holding u.d.ρ (2 ^ u.k.i))[t]! else bytes (x.seeds.shared.val[t]!).val) ∧
      y.2.2.1.at.val = r.at.val + u.d.width 1 j.val u.k.i ∧
      ∃ l, y.2.2.2.val = got.val ++ [l] ∧ (bytes l.ct.val, bytes l.ss.val) = gotOf φ u (bytes b.val) j.val ⦄ := by
  have := @usize_big
  have := b.property
  have n25 : u.d.ρ.N ≤ 25 := by have := hd.cls.three.nums; omega
  have w := width_one (d := u.d) hj.2
  have pc : u.piece (bytes b.val) j.val = part (bytes b.val) r.at.val (u.d.width 1 j.val u.k.i) := by rw [Run.piece, hr, ha]
  have km := kem_val
  unfold groups.run.KeyGen.unseal
  refine spec_bind (places_call _ hs j) fun src hsrc => ?_
  have lsrc : src.val.length = (handed u.d.ρ j.val u.k.i).length := by rw [← nats_length, hsrc, places_length]
  refine spec_bind (take_call r b _ (by omega)) fun ⟨s1, r1⟩ ⟨t1, t2⟩ => spec_bind (vec_bytes rfl) fun ct hct => ?_
  rw [t1, bytes_part, km, show part (bytes b.val) r.at.val 1568 = (gotOf φ u (bytes b.val) j.val).1 by
    rw [gotOf, pc, ← Nat.add_zero r.at.val, ← part_part _ (w := u.d.width 1 j.val u.k.i) (by omega)]; rfl] at hct
  step as ⟨i1, e1⟩
  have e1 : i1.val = 32 * (handed u.d.ρ j.val u.k.i).length := by simpa [lsrc] using e1
  refine spec_bind (take_call r1 b i1 (by omega)) fun ⟨box, r2⟩ ⟨t3, t4⟩ => spec_bind (take_call r2 b 32#usize (by simp; omega))
    fun ⟨sent, r3⟩ ⟨t5, t6⟩ => ?_
  have lb : box.val.length = 32 * (handed u.d.ρ j.val u.k.i).length := by rw [t3, part_len (by omega), e1]
  have hbox : bytes box.val = boxOf u (bytes b.val) j.val := by rw [t3, bytes_part, boxOf, pc, part_part _ (by omega), t2, km, e1]
  have lbox : (boxOf u (bytes b.val) j.val).length = 32 * (handed u.d.ρ j.val u.k.i).length := by rw [← hbox, bytes_length, lb]
  have hsent : bytes sent.val = (u.piece (bytes b.val) j.val).drop (1568 + (boxOf u (bytes b.val) j.val).length) := by
    rw [t5, bytes_part, t4, t2, km, e1, pc, lbox, w, part, part, List.drop_take, List.drop_drop]
    congr 1; · simp
    congr 1; omega
  have lct : ct.val.length = 1568 := by rw [length_of hct, gotOf, pc, List.length_take, part_len (by simp; omega)]; omega
  refine spec_bind (C.dec _ _ (by simpa using lct)) fun ss hss => ?_
  rw [deref_val, hk, hct] at hss
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (vec_part hl.1 i2 i4 (n := 64) (by omega) (by omega)) fun cm hcm => ?_
  have head : linked (bytes x.d.did.val) j.val x.i.val (bytes cm.val) (bytes (alloc.vec.Vec.deref ct).val, bytes ss.val) =
      headOf φ u (bytes b.val) listed j.val := by rw [hd.did, hi.1, hcm, deref_val, hct, hss, e2]; rfl
  simp only [lift, bind_tc_ok, whole_index, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (keyed_call _ "tag" (by rw [Array.val_to_slice]; decide) (by simp) _ j x.i (by omega) (by omega) cm _ ss) fun x0 h0 =>
    spec_bind (h0.with box) fun x1 h1 => spec_bind (secret_call h1 _) fun tag htag =>
    spec_bind (keyed_call _ "pad" (by rw [Array.val_to_slice]; decide) (by simp) _ j x.i (by omega) (by omega) cm _ ss) fun x2 h2 =>
    spec_bind (stream_call h2 _) fun pad hpad => ?_
  rw [head, hbox] at htag
  rw [head, show box.len.val = (boxOf u (bytes b.val) j.val).length by simp [lb, lbox]] at hpad
  refine spec_bind (cover_call _ box (by show pad.val.length = _; rw [length_of hpad, first_length, lbox, lb])) fun pl ⟨p1, p2⟩ => ?_
  have p1 : bytes pl.val = plainOf φ u (bytes b.val) listed j.val := by rw [p1, hbox]; exact congrArg (xorBytes · _) hpad
  have nd : (nats src.val).Nodup := hsrc ▸ List.nodup_range.filter _
  refine spec_bind (spread_call x.seeds src nd (fun t ht => by rw [hsrc] at ht; rw [ls]; exact List.mem_range.1 (List.mem_filter.1 ht).1)
    ⟨pl⟩ p1 (by rw [plainOf, xor_length, first_length, min_self, lbox, lsrc])) fun s ⟨s1, s2, s3⟩ => ?_
  step as ⟨got', hgot⟩
  refine spec_bind (same_bytes (arr_bytes htag) hsent) fun f hf => (spec_ok _).2 ⟨hf.trans eq_comm, ⟨s, rfl, s1, s2, fun t ht => ?_⟩,
    by show r3.at.val = _; simp at t6; omega, _, hgot, by rw [hct, hss]; rfl⟩
  rw [s3, hsrc]
  have mem : t ∈ placesOf u.d.ρ u.k.i j.val ↔ dealer u.d.ρ (holding u.d.ρ (2 ^ u.k.i))[t]! = j.val := by simp [placesOf, ht]
  refine if_congr mem rfl rfl |>.trans (if_ctx_congr Iff.rfl (fun q => ?_) fun _ => rfl)
  rw [seedOf, q, if_neg hj.2, ← places_handed, idxOf_map]
  intro y hy e
  have hy := List.mem_range.1 (List.mem_filter.1 hy).1
  rw [getElem!_pos _ y hy, getElem!_pos _ t ht] at e
  exact (held_nodup _ _).getElem_inj_iff.1 e
theorem opens_call (C : Laws φ) (h : After1 x u) (hr : u.round = 1) (v : alloc.vec.Vec U8) {listed}
    (hl : bytes v.val = listed ∧ listed.length = 64 * u.d.ρ.N) (b : Slice U8)
    (hb : b.val.length = 64 * u.d.ρ.N + ∑ l ∈ range u.d.ρ.N, u.d.width 1 l u.k.i) (e a : Usize) (he : e.val = u.d.ρ.N - 1)
    (ha : a.val = 64 * u.d.ρ.N) (got : alloc.vec.Vec groups.run.Link) (hg : got.val = []) :
    groups.run.KeyGen.compare_loop0 ⟨0#usize, e⟩ { x with listed := v } b ⟨a⟩ got true ⦃ y =>
      (∃ s, y.1 = { x with listed := v, seeds := s } ∧ s.own = x.seeds.own ∧
        s.shared.val.map (bytes ·.val) = (holding u.d.ρ (2 ^ u.k.i)).map (seedOf φ u (bytes b.val) listed)) ∧
      Links y.2.1.val u.d.ρ.N u.k.i (gotOf φ u (bytes b.val)) ∧ (y.2.2 = true ↔ ∀ j ∈ u.others, Tagged φ u (bytes b.val) listed j) ⦄ := by
  have n25 : 19 ≤ u.d.ρ.N ∧ u.d.ρ.N ≤ 25 := by have := h.desc.cls.three.nums; omega
  have hi := h.party
  have ls : x.seeds.shared.val.length = (holding u.d.ρ (2 ^ u.k.i)).length := by simpa using congrArg List.length h.shared
  have old (t : ℕ) (ht : t < (holding u.d.ρ (2 ^ u.k.i)).length) : bytes (x.seeds.shared.val[t]!).val = u.k.shared (holding u.d.ρ (2 ^ u.k.i))[t]! := by
    have := congrArg (·[t]?) h.shared
    simpa [ht, ls, getElem!_pos x.seeds.shared.val t (ls ▸ ht), getElem!_pos (holding u.d.ρ (2 ^ u.k.i)) t ht] using this
  unfold groups.run.KeyGen.compare_loop0
  refine index_loop _ (fun k (y : groups.run.KeyGen × groups.public.Reader × alloc.vec.Vec groups.run.Link × Bool) =>
    (∃ s, y.1 = { x with listed := v, seeds := s } ∧ s.own = x.seeds.own ∧ s.shared.val.length = x.seeds.shared.val.length ∧
      ∀ t < (holding u.d.ρ (2 ^ u.k.i)).length, bytes (s.shared.val[t]!).val = if dealer u.d.ρ (holding u.d.ρ (2 ^ u.k.i))[t]! < other u.k.i k
        then seedOf φ u (bytes b.val) listed (holding u.d.ρ (2 ^ u.k.i))[t]! else u.k.shared (holding u.d.ρ (2 ^ u.k.i))[t]!) ∧
    y.2.1.at.val = 64 * u.d.ρ.N + ∑ l ∈ range (other u.k.i k), u.d.width 1 l u.k.i ∧ Links y.2.2.1.val (k + 1) u.k.i (gotOf φ u (bytes b.val)) ∧
    (y.2.2.2 = true ↔ ∀ c < k, Tagged φ u (bytes b.val) listed (other u.k.i c))) _ _ _ _ (by simp)
    ⟨⟨_, rfl, rfl, rfl, fun t ht => ?_⟩, by rw [show (0#usize).val = 0 from rfl, other_zero (u.d.width 1 · u.k.i) (width_self ..)]; exact ha,
      ⟨by simp [hg], by simp⟩, by simp⟩ ?_ ?_
  · rw [old t ht]
    split_ifs with c
    · rw [seedOf, if_pos (by revert c; simp only [other, show (0#usize).val = 0 from rfl]; split_ifs <;> omega)]
    · rfl
  · rintro c it it' ⟨_, r, g, f⟩ hc en ⟨⟨s, rfl, s1, s2, s3⟩, h2, ⟨g1, g2⟩, h4⟩
    dsimp only at h2 g1 g2 h4
    have oc := other_lt (i := u.k.i) (show c.val < u.d.ρ.N - 1 by omega)
    have up : ∑ l ∈ range (other u.k.i c.val + 1), u.d.width 1 l u.k.i ≤ ∑ l ∈ range u.d.ρ.N, u.d.width 1 l u.k.i :=
      sum_le_sum_of_subset (range_subset_range.2 oc.1)
    rw [sum_range_succ] at up
    simp only [groups.run.KeyGen.compare_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (other_call _ c (by omega)) fun j hj => ?_
    have hj : j.val = other u.k.i c.val := hi.1 ▸ hj
    refine spec_bind (unseal_call (x := { x with listed := v, seeds := s }) C h.desc hi h.kem h.dealers hl hr (s2.trans ls) b j (hj ▸ oc) r
      (hj ▸ h2) (by rw [hj]; omega) g (by omega)) fun ⟨f', x', r', g'⟩ ⟨k1, ⟨s', k2, k3, k4, k5⟩, k6, l, k7, k8⟩ => (spec_ok _).2
      ⟨_, rfl, ⟨s', k2, k3.trans s1, k4.trans s2, fun t ht => ?_⟩, ?_, ⟨by simp [show g'.val = _ from k7, g1], fun y hy => ?_⟩, ?_⟩
    · rw [k5 t ht, hj]
      dsimp only
      rw [s3 t ht]
      generalize (holding u.d.ρ (2 ^ u.k.i))[t]! = H
      by_cases q : dealer u.d.ρ H = u.k.i
      · simp [seedOf, q]
      · by_cases q' : dealer u.d.ρ H = other u.k.i c.val
        · rw [if_pos q', if_pos (by rw [q']; unfold other; split_ifs <;> omega)]
        · rw [if_neg q']; exact if_congr (by revert q'; unfold other; split_ifs <;> omega) rfl rfl
    · show r'.at.val = _
      rw [show r'.at.val = _ from k6, h2, other_sum (u.d.width 1 · u.k.i) (width_self ..), hj, Nat.add_assoc]
    · show ∃ z, g'.val[y]? = some z ∧ _
      rw [show g'.val = _ from k7]
      by_cases q : y = c.val
      · exact ⟨l, by simp [q, ← show g.val.length = c.val from g1], by rw [k8, hj, q]⟩
      · rw [List.getElem?_append_left (by simp at g1 hy; omega)]; exact g2 y (by simp at hy ⊢; omega)
    · show (f && f') = true ↔ _
      rw [Bool.and_eq_true, h4, show f' = true ↔ _ from k1, Nat.forall_lt_succ_right, hj]
  · rintro it it' ⟨_, r, g, f⟩ en ⟨⟨s, rfl, s1, s2, s3⟩, -, h3, h4⟩
    simp only [groups.run.KeyGen.compare_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ⟨s, rfl, s1, List.ext_getElem (by simp [s2, ls]) fun t a1 a2 => ?_⟩, by rwa [he, Nat.sub_add_cancel (by omega)] at h3,
      h4.trans ?_⟩
    · have ht : t < (holding u.d.ρ (2 ^ u.k.i)).length := by simpa using a2
      have := s3 t ht
      rw [he, other_last hi.2, if_pos (dealer_mem h.desc.cls.three (mem_held.1 (get_mem ht)).1).1, getElem!_pos (holding u.d.ρ (2 ^ u.k.i)) t ht,
        getElem!_pos s.shared.val t (by omega)] at this
      simpa using this
    · rw [Run.others, others_eq hi.2, he]; simp
theorem roots_call {k : Seeds} {src} (hd : IsDesc x.d u.d) (hi : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (hs : bytes x.sid.val = u.k.sid)
    (i : Usize) (ei : i.val = u.k.i) (hk : Knows src i x.seeds k) (e1 : k.ρ = u.d.ρ ∧ k.i = u.k.i) (e2 : ∀ G, k.root G = u.k.root G)
    (lr : x.roots.val.length = u.d.ρ.N - 1) (got : alloc.vec.Vec groups.run.Link) {y} (hg : Links got.val u.d.ρ.N u.k.i y) (e : Usize)
    (he : e.val = u.d.ρ.N - 1) (out : alloc.vec.Vec U8) {pre} (ho : bytes out.val = pre) (lo : pre.length = 64) :
    groups.run.KeyGen.compare_loop1 ⟨0#usize, e⟩ x.d.bytes x.d.class x.d.did x.d.dealt x.i x.round x.kem x.run x.identity x.hedge x.held
      x.dealers x.seeds x.sent x.roots x.own x.listed x.sid x.salt x.rho x.sums x.share x.drawn x.opening x.guard i got src out
      ⦃ z => Roots { x with roots := z.1 } u ∧ bytes z.2.val = pre ++ u.others.flatMap fun j => u.same u.k.i j j (y j) ⦄ := by
  have nums := hd.cls.three.nums
  have n25 : u.d.ρ.N ≤ 25 := by omega
  unfold groups.run.KeyGen.compare_loop1
  refine index_loop _ (fun c (z : alloc.vec.Vec (Array U8 64#usize) × alloc.vec.Vec U8) => z.1.val.length = u.d.ρ.N - 1 ∧
    (∀ a < c, bytes (z.1.val[a]!).val = u.root (other u.k.i a)) ∧ z.2.val.length = 64 + 32 * c ∧
    bytes z.2.val = pre ++ ((List.range c).map (other u.k.i)).flatMap fun j => u.same u.k.i j j (y j)) _ _ _ _ (by simp)
    ⟨lr, by simp, by rw [length_of ho, lo]; rfl, by simp [ho]⟩ ?_ ?_
  · rintro a it it' ⟨w, o⟩ ha en ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have oa := other_lt (i := u.k.i) (show a.val < u.d.ρ.N - 1 by omega)
    simp only [groups.run.KeyGen.compare_loop1.body, en, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut, whole_index]
    refine spec_bind (pair_call { x with roots := w } (by show x.i.val < 32; omega) a (by omega)) fun G hG => ?_
    have hG : G.val = 2 ^ u.k.i ||| 2 ^ other u.k.i a.val := hi.1 ▸ hG
    refine spec_bind (root_spec hk G ?_) fun root hroot => ?_
    · rw [e1.1, e1.2, hG, size_or (bits_ext fun v => by simp [Nat.testBit_two_pow]; omega), size_pow (by omega), size_pow (by omega)]
      exact ⟨Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) hi.2) (Nat.pow_lt_pow_right (by norm_num) oa.1), by simp, by omega⟩
    rw [e2, hG] at hroot
    refine spec_bind (Signed.vec_write w a (by omega)) fun ⟨key, back⟩ ⟨_, hback⟩ => ?_
    simp only [uncurry_apply_pair]
    refine spec_bind (copy_into key (arr_bytes hroot) (arr_length hroot)) fun s hs' => ?_
    have now : bytes ((back (key.from_slice s)).val[a.val]!).val = u.root (other u.k.i a.val) := by
      rw [hback, get_set _ _ _ _ (by omega), if_pos rfl, hs']; rfl
    refine spec_bind (other_call { x with roots := back (key.from_slice s) } a (by omega)) fun j hj => ?_
    have hj : j.val = other u.k.i a.val := hi.1 ▸ hj
    obtain ⟨l, l1, l2⟩ := hg.2 a.val (by omega)
    have lg := hg.1
    clear nums
    step as ⟨l', hl'⟩
    obtain rfl : l' = l := by rw [hl']; exact (List.getElem?_eq_some_iff.1 l1).2
    refine spec_bind (same_of_call (x := { x with roots := back (key.from_slice s) }) hd hs i j a (by omega) (by omega)
      (by show _ < (back _).val.length; rw [hback, List.length_set]; omega) now l') fun z hz => ?_
    rw [l2, ei, hj] at hz
    refine spec_bind (extend_bytes h4 (arr_bytes hz) (by rw [← length_of h4, arr_length hz]; simp; omega)) fun o' ho' => (spec_ok _).2
      ⟨_, rfl, by simp [hback, h1], fun c hc => ?_, ?_, by rw [ho', List.range_succ]; simp⟩
    · by_cases q : c = a.val
      · exact q ▸ now
      · show bytes ((back _).val[c]!).val = _
        rw [hback, get_set _ _ _ _ (by omega), if_neg q, h2 c (by omega)]
    · show o'.val.length = _
      rw [length_of ho', List.length_append, ← length_of h4, arr_length hz, h3]; simp; omega
  · rintro it it' ⟨w, o⟩ en ⟨h1, h2, -, h4⟩
    simp only [groups.run.KeyGen.compare_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ⟨h1, he ▸ h2⟩, by rw [Run.others, others_eq hi.2, ← he]; exact h4⟩
theorem compare_call (C : Laws φ) (h : After1 x u) (hr : u.round = 1) (b : Slice U8) :
    groups.run.KeyGen.compare x b ⦃ r x' => Steps After2 x (u.compare φ (bytes b.val)) r x' ⦄ := by
  have := @usize_big
  have hi := h.party
  have h3 := h.desc.cls.three
  have tot := width_total h3 hi.2
  have top := held_le h3 (2 ^ u.k.i)
  have lh : x.held.len.val = (holding u.d.ρ (2 ^ u.k.i)).length := by rw [vec_len_val, ← nats_length, h.held]
  have km := kem_val
  rw [compare_eq, Run.list, Run.sized, hr]
  unfold groups.run.KeyGen.compare Steps
  refine spec_bind (n_call h.desc) fun n ⟨hn, n1, n2⟩ => spec_bind (places_call _ h.dealers x.i) fun v hv => ?_
  have lv : v.len.val = (handed u.d.ρ u.k.i u.k.i).length := by rw [vec_len_val, ← nats_length, hv, places_length, hi.1]
  have le : (handed u.d.ρ u.k.i u.k.i).length ≤ (holding u.d.ρ (2 ^ u.k.i)).length := handed_from .. ▸ List.length_filter_le ..
  step as ⟨o, eo⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have : i4.val * i5.val = 1600 * i5.val := by rw [e4, km]
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  split_ifs with c
  · rw [need_neg (by have := (ne_len b i9).1 c; omega)]; exact (spec_ok _).2 rfl
  have hb : b.val.length = 64 * u.d.ρ.N + ∑ l ∈ range u.d.ρ.N, u.d.width 1 l u.k.i := by
    have := mt (ne_len b i9).2 c; simp at this; omega
  rw [need_pos (by simpa using hb), ok_bind]
  refine spec_bind (list_call h.desc hi h.mine b (by omega)) fun ⟨r, x1⟩ ⟨⟨lst, e1, hl⟩, g⟩ => ?_
  subst e1
  rcases cases_of g with ⟨_, _, rfl, g', -⟩ | ⟨_, rfl, g'⟩ <;> rw [g']
  swap
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]; exact (spec_ok _).2 rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ok_bind, pure_ok, pure, Except.pure]
  generalize hL : (bytes b.val).take (64 * u.d.ρ.N) = listed at hl
  have ll : listed.length = 64 * u.d.ρ.N := by rw [← hL]; simp; omega
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  refine spec_bind (opens_call C h hr lst ⟨hl, ll⟩ b hb i12 i10 (by omega) (by omega) _ rfl) fun ⟨x2, got, fine⟩ ⟨⟨s, e2, s1, s2⟩, hg, hf⟩ => ?_
  dsimp only at e2
  subst e2
  simp only [uncurry_apply_pair]
  split_ifs with f
  swap
  · rw [need_neg fun q => f (hf.2 q)]; exact (spec_ok _).2 rfl
  rw [need_pos (hf.1 f), ok_bind]
  step as ⟨w, hw⟩
  refine spec_bind (view_call h.desc _) fun sid hsid => spec_bind (source_new h.desc.cls sid _) fun src hsrc => ?_
  rw [deref_val, hl] at hsid
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  refine spec_bind (draw_call _ _ _ _ (by simp)) fun w1 h1 => ?_
  simp only [whole_index, bind_tc_ok]
  have h1 : bytes w1.val = u.draw 0 0 64 := by rw [h1]; exact congrArg (fun z => first (Hk "draw" [z, _, _]) 64) h.run
  refine spec_bind (extend_bytes (x := []) rfl (arr_bytes h1) (by rw [arr_length h1]; simp)) fun o1 ho => ?_
  step as ⟨i16, e16⟩
  have row := h.row
  refine spec_bind (roots_call (x := { x with listed := lst, seeds := s, kem := w, sid := sid }) (u := second φ u (bytes b.val) listed)
    (k := { (second φ u (bytes b.val) listed).k with salt := bytes (Array.repeat 64#usize 0#u8).val }) h.desc hi hsid x.i hi.1
    ⟨by show IsSource src u.k.ρ (u.d.view listed) _; rw [row, ← hsid]; exact hsrc, ⟨hi.1, by show u.k.i < u.k.ρ.N; rw [row]; exact hi.2⟩,
      s1 ▸ h.own, by show _ = (holding u.k.ρ _).map _; rw [row]; exact s2⟩ ⟨row, rfl⟩ (fun _ => rfl) h.roots got hg i16 (by show _ = u.d.ρ.N - 1; omega) o1 ho
    (by simpa using arr_length h1)) fun ⟨w2, o2⟩ ⟨r1, r2⟩ => ?_
  exact spec_bind (waiting_call _ (by exact h.guard.1)) fun g hg => (spec_ok _).2 ⟨r2,
    ⟨⟨h.desc, row, hi, h.identity, h.hedge, h.held, h.dealers, s1 ▸ h.own, s2⟩, h.run, h.sent, ⟨hl, ll⟩, hsid, r1, h.sums, h.guard.1, hg⟩, rfl⟩
end Rn
end Refine.RimeEarned.Groups
