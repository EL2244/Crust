import Refine.RimeEarned.Proof.Groups.Run.State
/-! # Round 1 -/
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
variable {x : groups.run.KeyGen} {u : Run}
omit [rime_earned.Ext] in section
/-- The seeds that the party of u deals, its links, and its part for j. -/
def dealtSeed (u : Run) (H : ℕ) : Bytes :=
  if dealer u.d.ρ H = u.k.i then u.draw 1 ((holding u.d.ρ (2 ^ u.k.i)).idxOf H) 32 else zeros 32
def parcel (φ : Fns) (u : Run) (cm : Bytes) (j : ℕ) : Bytes :=
  let l := φ.enc (u.d.kem j) (u.draw 2 j 32); let y := linked u.d.did u.k.i j cm l; let plain := (handed u.d.ρ u.k.i j).flatMap (dealtSeed u)
  let box := xorBytes (first (Hk "pad" y) plain.length) plain
  l.1 ++ box ++ first (Hk "tag" (y ++ [box])) 32
theorem bind_ok {α β : Type} {s : Except Why α} {f : α → Except Why β} {b : β} (h : s >>= f = .ok b) : ∃ a, s = .ok a ∧ f a = .ok b := by
  cases s with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem valid_of {b : Bytes} {d : Description} (h : forRuns φ b = .ok d) : ∀ j < d.ρ.N, φ.valid (d.kem j) := by
  unfold forRuns at h
  obtain ⟨d', g, e⟩ := bind_ok h
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain rfl : d' = d := Except.ok.inj e
  replace h := g
  rw [describe_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨ρ, -, h⟩ := bind_ok (f := fun ρ => keyTests φ ⟨b, ρ, num b 1 1 = 2⟩) h
  unfold keyTests at h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  · next none =>
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain rfl := Except.ok.inj h
    exact fun j hj => by simpa using List.find?_eq_none.1 none j (List.mem_range.2 hj)
theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {l : List α} {j : ℕ} (h : j < l.length) : (l.map f)[j]! = f l[j]! := by
  rw [getElem!_pos (l.map f) j (by simpa using h), getElem!_pos l j h, List.getElem_map]
end
theorem seal_loop_call (s : groups.copies.Seeds) (places : alloc.vec.Vec Usize) (hp : ∀ a ∈ nats places.val, a < s.shared.val.length)
    (hl : places.val.length ≤ 53130) (pad : alloc.vec.Vec U8) (lp : pad.val.length = 32 * places.val.length) :
    groups.run.KeyGen.seal_loop ⟨0#usize, places.len⟩ s places pad
      ⦃ r => bytes r.val = xorBytes (bytes pad.val) ((nats places.val).flatMap fun a => bytes (s.shared.val[a]!).val) ⦄ := by
  have := @usize_big
  unfold groups.run.KeyGen.seal_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => ∃ A : List U8, A.length = 32 * k ∧ r.val = A ++ pad.val.drop (32 * k) ∧
    (((nats places.val).take k).flatMap fun a => bytes (s.shared.val[a]!).val).length = 32 * k ∧
    bytes A = xorBytes ((bytes pad.val).take (32 * k)) (((nats places.val).take k).flatMap fun a => bytes (s.shared.val[a]!).val))
    _ _ _ _ (by simp) ⟨[], rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro a it it' r ha e ⟨A, a1, a2, a3, a4⟩
    have ha : a.val < places.val.length := by simpa using ha
    have lr : r.val.length = pad.val.length := by rw [a2, List.length_append, List.length_drop]; omega
    unfold groups.run.KeyGen.seal_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    step as ⟨t, back, ht, lt, hback⟩
    refine spec_bind (vec_index places a ha) fun y hy => spec_bind (vec_index _ y (hp _ (by
      rw [hy, ← nats_get]; exact get_mem (by simpa using ha)))) fun z hz => ?_
    have et : t.val = part pad.val (32 * a.val) 32 := by
      rw [ht, a2, List.slice, hi, h2, h1, List.drop_left' a1, part]; congr 1; omega
    have l32 : t.val.length = 32 := by rw [et, part_len (by omega)]
    refine spec_bind (cover_call t _ (by rw [l32]; simp)) fun w ⟨w1, w2⟩ => (spec_ok _).2 ⟨_, rfl, A ++ w.val, by simp [a1, w2, l32]; omega, ?_, ?_, ?_⟩
    · rw [hback, vec_setSlice_val, setSlice_fit _ _ _ (by omega), hi, a2, List.take_left' a1, w2, l32, ← List.drop_drop, List.drop_left' a1, List.drop_drop,
        Nat.mul_succ]
    · rw [take_succ_get _ _ (by simpa using ha), List.flatMap_append, List.length_append, a3]; simp; omega
    · rw [take_succ_get _ _ (by simpa using ha), List.flatMap_append, List.flatMap_singleton, bytes_append, a4, w1, Nat.mul_succ,
        List.take_add, xor_append (by rw [a3, List.length_take, bytes_length]; omega), et, bytes_part, nats_get, ← hy, ← hz]
      simp [part]
  · rintro it it' r e ⟨A, a1, a2, a3, a4⟩
    unfold groups.run.KeyGen.seal_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at a2 a4
    rw [a2, List.drop_of_length_le (by omega), List.append_nil, a4, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]
theorem seal_call (C : Laws φ) (h : IsDesc x.d u.d) (hi : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (hr : bytes x.run.val = u.run)
    (hh : nats x.held.val = holding u.d.ρ (2 ^ u.k.i)) (hs : x.seeds.shared.val.map (bytes ·.val) = (holding u.d.ρ (2 ^ u.k.i)).map (dealtSeed u))
    (j : Usize) (hj : j.val < u.d.ρ.N) (hv : φ.valid (u.d.kem j.val)) (dealt : Slice Usize)
    (hd : nats dealt.val = (List.range (holding u.d.ρ (2 ^ u.k.i)).length).filter fun a => dealer u.d.ρ (holding u.d.ρ (2 ^ u.k.i))[a]! = u.k.i)
    (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 30) : groups.run.KeyGen.seal x j dealt out ⦃ l r =>
      (bytes l.ct.val, bytes l.ss.val) = φ.enc (u.d.kem j.val) (u.draw 2 j.val 32) ∧
      bytes r.val = bytes out.val ++ parcel φ u (bytes x.own.val) j.val ∧ r.val.length ≤ out.val.length + 2 ^ 21 ⦄ := by
  have := @usize_big
  have h3 := h.cls.three
  have hN : u.d.ρ.N ≤ 25 := by have := h3.nums.1; omega
  have hl := held_le h3 (2 ^ u.k.i)
  have lh : x.held.val.length = (holding u.d.ρ (2 ^ u.k.i)).length := by rw [← hh, nats_length]
  have ls : x.seeds.shared.val.length = (holding u.d.ρ (2 ^ u.k.i)).length := by simpa using congrArg List.length hs
  unfold groups.run.KeyGen.seal
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (kem_spec h j hj) fun ek ⟨e1, e2⟩ => spec_bind (draw_call _ x _ j (by omega)) fun w hw =>
    spec_bind (C.enc ek w e2 (e1 ▸ hv)) fun ⟨ct, ss⟩ ⟨c1, c2⟩ => ?_
  have c1 : ct.val.length = 1568 := c1
  have c2 : (bytes ct.val, bytes ss.val) = φ.enc (u.d.kem j.val) (u.draw 2 j.val 32) := by rw [← e1, Run.draw, ← hr]; exact hw ▸ c2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (held_by_call _ dealt (fun a m => by
    rw [hd] at m; rw [deref_val, lh]; exact List.mem_range.1 (List.mem_of_mem_filter m)) j (by omega)) fun pl hpl => ?_
  rw [deref_val, hh, hd, List.filter_filter] at hpl
  have inside : ∀ a ∈ nats pl.val, a < (holding u.d.ρ (2 ^ u.k.i)).length := fun a m => by
    rw [hpl] at m; exact List.mem_range.1 (List.mem_of_mem_filter m)
  have lp : pl.val.length ≤ 53130 := by
    rw [← nats_length, hpl]; exact (List.length_filter_le _ _).trans (by simpa using hl)
  have em : (nats pl.val).map ((holding u.d.ρ (2 ^ u.k.i))[·]!) = handed u.d.ρ u.k.i j.val := by
    rw [hpl, handed_to h3, List.filter_filter]
    exact places_map _ fun H => H.testBit j.val && decide (dealer u.d.ρ H = u.k.i)
  have ef : ((nats pl.val).flatMap fun a => bytes (x.seeds.shared.val[a]!).val) = (handed u.d.ρ u.k.i j.val).flatMap (dealtSeed u) := by
    rw [← em, List.flatMap_map]
    exact List.flatMap_congr fun a m => by
      rw [← map_get (dealtSeed u) (inside a m), ← hs, map_get _ (ls ▸ inside a m)]
  have lf : ((handed u.d.ρ u.k.i j.val).flatMap (dealtSeed u)).length = 32 * pl.val.length := by
    rw [← ef, ← nats_length]
    induction nats pl.val with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  refine spec_bind (keyed_call _ "pad" (by rw [Array.val_to_slice]; decide) (by simp) _ x.i j (by omega) (by omega) _ _ ss) fun x0 h0 => ?_
  step as ⟨n, hn⟩
  have hn : n.val = 32 * pl.val.length := by simpa using hn
  refine spec_bind (stream_call h0 n) fun pad hp => spec_bind (seal_loop_call x.seeds pl (ls ▸ inside) lp pad
    (by rw [length_of hp, first_length, hn])) fun box hb =>
    spec_bind (keyed_call _ "tag" (by rw [Array.val_to_slice]; decide) (by simp) _ x.i j (by omega) (by omega) _ _ ss) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind (secret_call h2 _) fun tag ht => ?_
  simp only [deref_val, Array.val_to_slice, h.did, hi.1, c2] at hp ht
  rw [hp, ef, hn, ← lf] at hb
  have lb : box.val.length = 32 * pl.val.length := by rw [length_of hb, xor_length, first_length, lf, min_self]
  refine spec_bind (extend_bytes rfl (deref_bytes rfl) (by simp; omega)) fun o1 g1 =>
    spec_bind (extend_bytes g1 (deref_bytes rfl) (by simp; omega)) fun o2 g2 =>
    spec_bind (extend_bytes g2 (arr_bytes rfl) (by simp; omega)) fun o3 g3 => (spec_ok _).2 ⟨c2, ?_, ?_⟩
  · rw [g3, ht, hb, parcel, ← c2]; simp only [List.append_assoc]; rfl
  · rw [length_of g3]; simp; omega
/-- The state before round 1. -/
structure Blank (x : groups.run.KeyGen) (u : Run) : Prop where
  (desc : IsDesc x.d u.d) (party : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (round : x.round.val = 1) (kem : bytes x.kem.val = kemSeed u.seed)
  (run : bytes x.run.val = u.run) (identity : bytes x.identity.val = identitySeed u.seed)
  (held : nats x.held.val = holding u.d.ρ (2 ^ u.k.i)) (dealers : nats x.dealers.val = (holding u.d.ρ (2 ^ u.k.i)).map (dealer u.d.ρ))
  (shared : x.seeds.shared.val = List.replicate (seeds u.d.ρ) (Array.repeat 32#usize 0#u8)) (sent : x.sent.val = [])
  (roots : x.roots.val.length = u.d.ρ.N - 1) (sums : x.sums.val.length = 15 * (u.d.ρ.N - 1)) (share : x.share.val.length ≤ 15)
theorem blank_call {dx} (h : IsDesc dx u.d) (seed fresh : Array U8 64#usize) (i : Usize) (count : U32) (hi : i.val = u.k.i ∧ u.k.i < u.d.ρ.N)
    (hs : bytes seed.val = u.seed) (hr : u.run = first (Hk "run" [u.seed, u.d.did, le 2 u.k.i, le 4 count.val, bytes fresh.val]) 64) :
    groups.run.KeyGen.blank dx seed i count fresh ⦃ (Blank · u) ⦄ := by
  have := @usize_big
  have h3 := h.cls.three
  have hN : 19 ≤ u.d.ρ.N ∧ u.d.ρ.N ≤ 25 := by have := h3.nums.1; omega
  unfold groups.run.KeyGen.blank groups.copies.Seeds.blank
  simp only [wipe.Wiped.new, lift, bind_assoc, bind_tc_ok]
  refine spec_bind (class_n h.cls) fun n hn => spec_bind (class_polys h.cls) fun both hb => spec_bind (class_h h.cls) fun hh eh =>
    spec_bind (holders_spec h3 n hh i hn eh (hi.1 ▸ hi.2)) fun held hheld =>
    spec_bind (hk_spec _ "run" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind (number_call i (by omega)) fun a ha => spec_bind (h2.with _) fun x3 h3' =>
    spec_bind (h3'.with _) fun x4 h4 => spec_bind (h4.with _) fun x5 h5 => spec_bind (kem_seed_spec seed) fun km hkm =>
    spec_bind (secret_call h5 _) fun run hrun => spec_bind (identity_seed_spec seed) fun id hid => ?_
  rw [hi.1] at hheld ha
  refine spec_bind (dealers_call h3 n hn _ fun H m => by rw [deref_val, hheld] at m; exact (mem_held.1 m).1) fun dl hdl =>
    spec_bind (class_seeds h.cls) fun sn hsn => spec_bind (copies_of _ (fun _ => rfl) _ sn) fun sh hsh => ?_
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  refine spec_bind (Signed.rows_spec _ (fun _ => rfl) _ i3) fun rt hrt => ?_
  step as ⟨i4, e4⟩
  have : i4.val * both.val ≤ 24 * 15 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, e5⟩
  refine spec_bind (Signed.rows_spec _ (fun _ => rfl) _ i5) fun sm hsm => (spec_ok _).2
    ⟨h, hi, rfl, hs ▸ hkm, ?_, hs ▸ hid, hheld, by rw [hdl, deref_val, hheld], hsn ▸ hsh, rfl, by show rt.val.length = _; omega,
      by show sm.val.length = _; rw [hsm, e5, e4, hb, hn, mul_comm], Nat.zero_le _⟩
  simp only [List.nil_append, List.cons_append, Array.val_to_slice, ha, hs, h.did, u32_to_le] at hrun
  exact hrun.trans hr.symm
/-- The run after round 1. -/
def begun (φ : Fns) (u : Run) : Run := { u with
  k := { u.k with own := u.draw 6 0 32, shared := dealtSeed u }, sent := fun j => φ.enc (u.d.kem j) (u.draw 2 j 32),
  own := u.d.coin u.k.i (u.draw 0 0 64) }
theorem first_call (C : Laws φ) (h : Blank x u) (row : u.k.ρ = u.d.ρ) (hv : ∀ j < u.d.ρ.N, φ.valid (u.d.kem j)) : groups.run.KeyGen.first x
    ⦃ out x' => x'.round.val = 1 ∧ After1 x' (begun φ u) ∧
      bytes out.val = (begun φ u).own ++ u.others.flatMap (parcel φ u (begun φ u).own) ⦄ := by
  have := @usize_big
  have h3 := h.desc.cls.three
  have nums := h3.nums.1
  have hi := h.party
  have hl := held_le h3 (2 ^ u.k.i)
  have ls := Deal.holding_length h3 hi.2
  have ld : x.dealers.val.length = (holding u.d.ρ (2 ^ u.k.i)).length := by rw [← nats_length, h.dealers, List.length_map]
  unfold groups.run.KeyGen.first
  simp only [lift, bind_tc_ok, whole_index, ct.open]
  refine spec_bind (n_call h.desc) fun n ⟨hn, n1, n2⟩ => spec_bind (dealt_by_call _ x.i) fun dealt hd =>
    spec_bind (draw_call _ x _ _ (by simp)) fun w hw => spec_bind (draw_call _ _ _ _ (by simp)) fun w1 hw1 =>
    spec_bind (draw_call _ _ _ _ (by simp)) fun w2 hw2 => spec_bind (coin_call h.desc x.i (by omega) _) fun cm hcm => ?_
  have hd : nats dealt.val = (List.range (holding u.d.ρ (2 ^ u.k.i)).length).filter
      fun a => dealer u.d.ρ (holding u.d.ρ (2 ^ u.k.i))[a]! = u.k.i := by
    rw [hd, deref_val, ld, h.dealers, hi.1]
    exact List.filter_congr fun a m => by rw [map_get _ (List.mem_range.1 m)]
  have inside : ∀ a ∈ nats dealt.val, a < (holding u.d.ρ (2 ^ u.k.i)).length := fun a m => by
    rw [hd] at m; exact List.mem_range.1 (List.mem_of_mem_filter m)
  have lde : dealt.val.length ≤ 53130 := by rw [← nats_length, hd]; exact (List.length_filter_le _ _).trans (by simpa using hl)
  simp only [h.run] at hw hw1 hw2
  have hcm : bytes cm.val = (begun φ u).own := by rw [hcm, Array.val_to_slice, hw2, hi.1]; rfl
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (Array U8 32#usize) =>
    r.val.map (bytes ·.val) = (holding u.d.ρ (2 ^ u.k.i)).map (dealtSeed u)) ?_ fun sh hsh => ?_
  · unfold groups.run.KeyGen.first_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 32#usize)) => r.val.length = (holding u.d.ρ (2 ^ u.k.i)).length ∧
      ∀ a < r.val.length, bytes (r.val[a]!).val = if a ∈ (nats dealt.val).take k then u.draw 1 a 32 else zeros 32) _ _ _ _ (by simp)
      ⟨by rw [h.shared, ls, List.length_replicate], fun a ha => by
        rw [h.shared] at ha ⊢
        rw [getElem!_pos (List.replicate _ _) a ha, List.getElem_replicate, if_neg (by simp)]; exact zeros_bytes _⟩ ?_ ?_
    · rintro a it it' y ha e ⟨a1, a2⟩
      have ha : a.val < dealt.val.length := by simpa using ha
      have lt := inside _ (get_mem (j := a.val) (by simpa using ha))
      rw [nats_get] at lt
      unfold groups.run.KeyGen.first_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, Array.to_slice_mut, whole_index]
      refine spec_bind (vec_index dealt a ha) fun p hp => spec_bind (draw_call _ _ _ p (by rw [hp]; omega)) fun sd hsd =>
        spec_bind (vec_index dealt a ha) fun p' hp' => spec_bind (Signed.vec_write y p' (by rw [hp']; omega)) fun ⟨o, back⟩ ⟨_, hback⟩ =>
        spec_bind (copy_into o (arr_bytes hsd) (arr_length hsd)) fun t ht => (spec_ok _).2 ⟨_, rfl, by simp [hback, a1], fun c hc => ?_⟩
      have hc : c < y.val.length := by simpa [hback] using hc
      rw [hback, get_set _ _ _ _ (by rw [hp']; omega), take_succ_get _ _ (by simpa using ha), nats_get, hp']
      by_cases z : c = (dealt.val[a.val]!).val
      · rw [if_pos z, if_pos (by simp [z]), ht, z, hp, h.run]; rfl
      · rw [if_neg z, a2 c hc]; simp only [List.mem_append, List.mem_singleton, z, or_false]
    · rintro it it' y e ⟨a1, a2⟩
      unfold groups.run.KeyGen.first_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ext_get (by simpa using a1) fun a ha => ?_⟩
      have ha : a < y.val.length := by simpa using ha
      rw [map_get _ ha, map_get _ (a1 ▸ ha), a2 a ha, List.take_of_length_le (by simp), hd, dealtSeed,
        getElem!_pos (holding _ _) a (a1 ▸ ha), (held_nodup _ _).idxOf_getElem]
      simp only [List.mem_filter, List.mem_range, a1 ▸ ha, getElem!_pos, decide_eq_true_iff, true_and]
  unfold capped.ext.KEM
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  have : i1.val * i2.val ≤ 24 * 1600 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  refine spec_bind (class_h h.desc.cls) fun i5 e5 => ?_
  have : i5.val ≤ 5 := by omega
  step as ⟨i6, e6⟩
  have : i6.val * dealt.val.length ≤ 160 * 53130 := Nat.mul_le_mul (by omega) lde
  step as ⟨i8, e8⟩
  have : i8.val ≤ 160 * 53130 := by simp at e8; omega
  step as ⟨i9, e9⟩
  refine spec_bind (extend_bytes (x := []) rfl (arr_bytes hcm) (by rw [← hcm]; simp)) fun o1 g1 => ?_
  step as ⟨i10, e10⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec groups.run.Link × alloc.vec.Vec U8 => Links r.1.val u.d.ρ.N u.k.i (begun φ u).sent ∧
    bytes r.2.val = (begun φ u).own ++ u.others.flatMap (parcel φ u (begun φ u).own)) ?_ fun ⟨v, out⟩ ⟨r1, r2⟩ =>
      spec_bind (waiting_call _ (by exact h.share)) fun g hg => (spec_ok _).2 ⟨h.round,
        ⟨⟨h.desc, row, hi, h.identity, hw, h.held, h.dealers, hw1, hsh⟩, h.kem, h.run, hcm, r1, h.roots, h.sums, h.share, hg⟩, r2⟩
  unfold groups.run.KeyGen.first_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec groups.run.Link × alloc.vec.Vec U8) => Links r.1.val (k + 1) u.k.i (begun φ u).sent ∧
    bytes r.2.val = (begun φ u).own ++ ((List.range k).map (other u.k.i)).flatMap (parcel φ u (begun φ u).own) ∧
    r.2.val.length ≤ 2 ^ 21 * (k + 1)) _ _ _ _ (by simp)
    ⟨⟨by rw [h.sent]; rfl, by simp⟩, by simpa using g1, by rw [length_of g1, ← hcm]; simp⟩ ?_ ?_
  · rintro a it it' ⟨v, out⟩ ha e ⟨⟨a0, a1⟩, a2, a3⟩
    dsimp only at a0 a1 a2 a3
    have ha : a.val < u.d.ρ.N - 1 := by omega
    have lt := other_lt (i := u.k.i) ha
    unfold groups.run.KeyGen.first_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (other_call _ a (by omega)) fun j hj => ?_
    have hj : j.val = other u.k.i a.val := hi.1 ▸ hj
    refine spec_bind (seal_call (u := u) C (by exact h.desc) (by exact hi) (by exact h.run) (by exact h.held) (by exact hsh) j (hj ▸ lt.1) (hv _ (hj ▸ lt.1)) _ (by rw [deref_val]; exact hd) out
      (by omega)) fun ⟨l, o⟩ ⟨b1, b2, b3⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    simp only [Nat.add_sub_cancel] at a0 a1
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ⟨by simp [hv', a0], fun c hc => ?_⟩, ?_, by dsimp only at b3 ⊢; omega⟩
    · by_cases z : c = a.val
      · exact ⟨l, by rw [hv', z, ← a0]; simp, by rw [z, ← hj]; exact b1⟩
      · obtain ⟨l', q1, q2⟩ := a1 c (by omega)
        exact ⟨l', by rw [hv', List.getElem?_append_left (by omega), q1], q2⟩
    · rw [List.range_succ, List.map_append, List.flatMap_append, ← List.append_assoc, ← a2, List.map_singleton, List.flatMap_singleton,
        ← hj, ← hcm]; exact b2
  · rintro it it' ⟨v, out⟩ e ⟨a1, a2, _⟩
    unfold groups.run.KeyGen.first_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by rwa [show i10.val + 1 = u.d.ρ.N by omega] at a1, ?_⟩
    rw [Run.others, others_eq hi.2, ← hn, ← e10]; exact a2
theorem start_call (C : Laws φ) (s) (d : Slice U8) (count : U32) (fresh) : groups.run.KeyGen.start s d count fresh
    ⦃ (Gives (Sends Stands) · (Run.start φ (bytes s.val) (bytes d.val) count.val (bytes fresh.val))) ⦄ := by
  unfold groups.run.KeyGen.start Run.start
  refine spec_bind (for_runs_spec C d) fun r hr => try_then hr residual_err fun dx y ey hy =>
    spec_bind (party_of_spec C hy s) fun r1 hr1 => try_then hr1 residual_err fun i j _ ⟨ei, lt⟩ => ?_
  have no {p : Prop} {g : Unit → Except Why (Run × Bytes)} (c : ¬ p) : (ok (.Err Abort.Refused) : Result (Res (groups.run.KeyGen × alloc.vec.Vec U8)))
      ⦃ (Gives (Sends Stands) · (need p .refused >>= g)) ⦄ := by rw [need_neg c]; exact (spec_ok _).2 rfl
  dsimp only
  split_ifs with c0
  · exact no fun p => by rw [c0] at p; simp at p
  unfold groups.run.RUNS
  step as ⟨top, ht, _⟩
  have ht : top.val = 2 ^ 20 := by rw [ht]; simp [U32.size, U32.numBits]
  split_ifs with c1
  · exact no fun p => by have : top.val < count.val := c1; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun b hb => ?_
  split_ifs with c2
  · exact no fun p => p.2.2.1 (hb.1 c2)
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes rfl)) fun b1 hb1 => ?_
  split_ifs with c3
  · exact no fun p => p.2.2.2 (hb1.1 c3)
  rw [need_pos ⟨Nat.pos_of_ne_zero fun z => c0 (UScalar.eq_of_val_eq z), by have : ¬ top.val < count.val := c1; omega,
    fun z => c2 (hb.2 z), fun z => c3 (hb1.2 z)⟩, ok_bind]
  let u : Run := ⟨y, bytes s.val, first (Hk "run" [bytes s.val, y.did, le 2 j, le 4 count.val, bytes fresh.val]) 64, 1,
    ⟨y.ρ, [], [], j, [], fun _ => []⟩, fun _ => ([], []), [], [], [], [], [], 0⟩
  exact spec_bind (blank_call (u := u) hy s fresh i count ⟨ei, lt⟩ rfl rfl) fun x hx => spec_bind (first_call C hx rfl (valid_of ey))
    fun ⟨m, x'⟩ ⟨a1, a2, a3⟩ => (spec_ok _).2 ⟨⟨a1, .inl ⟨rfl, a2⟩⟩, a3⟩
end Rn
end Refine.RimeEarned.Groups
