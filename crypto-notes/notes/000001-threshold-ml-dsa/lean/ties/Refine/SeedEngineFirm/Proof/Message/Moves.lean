import Refine.SeedEngineFirm.Proof.Party.Base
import Refine.SeedEngine.Proof.Dot.Join
/-! # Sums on parts and on points modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Terms Parts
variable {ring : Batch.Ring} {c : ℕ} {v : Vec}

/-- The vector that bytes or values give in a ring. -/
def ofBytes : Batch.Ring → ℕ → Bytes → Vec
  | .Bit, c, b => bitsOf c (number b)
  | _, c, b => wholeK c b
def ofNats : Batch.Ring → ℕ → List ℕ → Vec
  | .Residue, _, l => residuesOf l
  | .F, c, l => wholeF c l
  | .Short, _, l => .ten (l.map Nat.cast)
  | .P26, c, l => .p26 (pList c l)
  | .Z n, _, l => numbersOf n.val l
  | .L n, c, l => .two n.val (wholeL n.val c l)
  | _, _, _ => .none

theorem moved_bytes {x y : alloc.vec.Vec U8} {b : Bytes} (plus : Bool) (h : IsPart ring c (.Bytes x) v) (hb : b.length = x.val.length)
    (hy : bytes y.val = xorBytes (bytes x.val) b) : IsPart ring c (.Bytes y) (v.move plus (ofBytes ring c b)) := by
  have len : y.val.length = x.val.length := by simpa [xorBytes, hb] using congrArg List.length hy
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rfl⟩ := h
    refine ⟨len.trans hx, ?_⟩
  · rw [hy, number_xor (by simp [hb]), ofBytes, bitsOf, bitsOf, bitsOf, move_k, zip_range]
    simp only [Nat.testBit_xor, bitK_xor]
  · rw [hy, ofBytes, wholeK, wholeK, wholeK, move_k, zip_range]
    · refine congrArg Vec.k (List.map_congr_left fun a _ => ?_)
      rw [xorBytes, List.drop_zipWith, List.take_zipWith, ← xorBytes, kOf_xor (by simp [hb])]
    · nofun
theorem moved_values {x y : alloc.vec.Vec U32} {l : List ℕ} (plus : Bool) (h : IsPart ring c (.Values x) v) (hb : l.length = x.val.length)
    (hl : ∀ a ∈ l, a < q) (hy : nats y.val = moved q plus (nats x.val) l) : IsPart ring c (.Values y) (v.move plus (ofNats ring c l)) := by
  have l3 : l.length = (nats x.val).length := by rw [hb, nats_length]
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    refine ⟨?_, fun z hz => moved_lt plus (nats x.val) l _ (hy ▸ List.mem_map_of_mem hz), ?_⟩
    · rw [← nats_length, hy, moved_length plus l3, nats_length, hx]
  · rw [hy, move_q plus hl, ofNats]
  · rw [hy, move_f plus l3 hl, ofNats]
theorem moved_short {x y : alloc.vec.Vec U32} {l : List ℕ} (plus : Bool) (h : IsPart ring c (.Short x) v) (hb : l.length = x.val.length)
    (hl : ∀ a ∈ l, a < 1021) (hy : nats y.val = moved 1021 plus (nats x.val) l) :
    IsPart ring c (.Short y) (v.move plus (ofNats ring c l)) := by
  have l3 : l.length = (nats x.val).length := by rw [hb, nats_length]
  have ly : y.val.length = x.val.length := by rw [← nats_length, hy, moved_len plus l3, nats_length]
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, rx, rfl⟩ := h
    refine ⟨ly.trans hx, fun z hz => moved_under plus (by norm_num) (nats x.val) l _ (hy ▸ List.mem_map_of_mem hz), ?_⟩
  · rw [map_resS, map_resS, hy, casts_moved plus (ZMod.natCast_self 1021) l3 hl, ← move_ten, ofNats]
  · rw [ofNats, pList_rows (by rw [nats_length, hx]), pList_rows (hb.trans hx), pList_rows (by rw [nats_length, ly, hx]), hy,
      rows_moved plus Rabin.cast_p_zero l3 hl, move_p26]
theorem moved_wide {x y : alloc.vec.Vec U64} {k : Usize} {l : List ℕ} (plus : Bool) (h : IsPart ring c (.Wide x k) v)
    (hb : l.length = x.val.length) (hl : ∀ a ∈ l, a < 2 ^ 64) (hy : nats y.val = moved (2 ^ 64) plus (nats x.val) l) :
    IsPart ring c (.Wide y k) (v.move plus (ofNats ring c l)) := by
  have l3 : l.length = (nats x.val).length := by rw [hb, nats_length]
  have ly : y.val.length = x.val.length := by rw [← nats_length, hy, moved_len plus l3, nats_length]
  cases ring <;> try exact h.elim
  all_goals
    obtain ⟨hx, ⟨rfl, h1, h2⟩, rfl⟩ := h
    refine ⟨ly.trans hx, ⟨rfl, h1, h2⟩, ?_⟩
  · rw [hy, ofNats, Codes.numbersOf_eq, Codes.numbersOf_eq, Codes.numbersOf_eq, move_two, casts_moved plus (two_64 h2) l3 hl]
  · rw [hy, ofNats, move_two]
    exact congrArg _ (rows_moved plus (two_64 h2) l3 hl (genL k.val) 256 c).symm

/-- Words that hold sums or differences modulo 2^64. -/
theorem moved_words {x y : List U64} {l : List ℕ} (plus : Bool) (h1 : y.length = x.length) (lb : l.length = x.length)
    (h : ∀ j < x.length, (y[j]!).val = (if plus then (x[j]!).val + l[j]! else (x[j]!).val + (2 ^ 64 - l[j]!)) % 2 ^ 64) :
    nats y = moved (2 ^ 64) plus (nats x) l := by
  refine List.ext_getElem (by simp [moved, h1, lb]) fun j j1 j2 => ?_
  have hj : j < x.length := by simpa [h1] using j1
  have := h j hj
  rw [getElem!_pos y _ (by omega), getElem!_pos x _ hj, getElem!_pos l _ (by omega)] at this
  simpa only [moved, nats, List.getElem_map, List.getElem_zipWith] using this
theorem add64 (a b : U64) : (core.num.U64.wrapping_add a b).val = (a.val + b.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq, Scalar.size_eq]; rfl
theorem sub64 (a b : U64) : (core.num.U64.wrapping_sub a b).val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, Scalar.size_eq]; rfl
theorem lt64 (l : List U64) : ∀ a ∈ nats l, a < 2 ^ 64 := nats_lt' fun a _ => a.bv.isLt

theorem join_wide_spec (x y : Slice U64) (h : y.val.length = x.val.length) :
    terms.join_wide x y ⦃ r => nats r.val = moved (2 ^ 64) true (nats x.val) (nats y.val) ⦄ := by
  unfold terms.join_wide terms.join_wide_loop
  refine spec_mono (write_loop (·.val) _ (fun j (z : U64) => z.val = ((x.val[j]!).val + (y.val[j]!).val) % 2 ^ 64) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.join_wide_loop.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [lift, bind_tc_ok]
    step as ⟨s', hs⟩
    refine ⟨_, _, rfl, by simp [hs]; rfl, ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, add64]
  · rintro it it' s e
    simp [terms.join_wide_loop.body, e]
  · rintro r ⟨l, p, -⟩
    exact moved_words true l (by simpa using h) fun j hj => by rw [Residue.nats_get]; exact p j (by simpa using hj)

/-- Values that meet an addition lane by lane. -/
theorem moved_zip {M : ℕ} {x y r : List U32} (h : y.length = x.length) (hy : ∀ a ∈ y, a.val < M) (l : r.length = x.length)
    (g : ∀ a ∈ r, a.val < M) (e : r.map (fun a => ((a.val : ℕ) : ZMod M)) =
      List.zipWith (· + ·) (x.map fun a => ((a.val : ℕ) : ZMod M)) (y.map fun a => ((a.val : ℕ) : ZMod M))) :
    nats r = moved M true (nats x) (nats y) := by
  refine moved_of_vals true l (by simpa using h) (nats_lt' hy) fun j hj => ⟨get_all (G := fun a : U32 => a.val < M) g (by omega), ?_⟩
  have := congrArg (·[j]?) e
  rw [Residue.nats_get, getElem!_pos r _ (by omega), getElem!_pos x _ hj, getElem!_pos y _ (by omega)]
  simpa [List.getElem?_zipWith, hj, show j < r.length by omega, show j < y.length by omega] using this

/-- join adds two parts of one ring. -/
theorem join_spec {a b u} (hr : ring ≠ .P ∧ ring ≠ .Six ∧ ring ≠ .Large ∧ ring ≠ .Large6) (ha : IsPart ring c a v) (hb : IsPart ring c b u) :
    terms.Part.join a b ⦃ r => IsPart ring c r (v.add u) ⦄ := by
  have bytes {x y} (ha : IsPart ring c (.Bytes x) v) (l : y.val.length = x.val.length) (e : u = ofBytes ring c (bytes y.val)) :
      terms.Part.join (.Bytes x) (.Bytes y) ⦃ r => IsPart ring c r (v.add u) ⦄ :=
    spec_bind (Dots.xor_vec _ _ l) fun r hr => (spec_ok _).2 (e ▸ moved_bytes true ha (by simpa using l) hr)
  have values {x y : alloc.vec.Vec U32} (ha : IsPart ring c (.Values x) v) (l : y.val.length = x.val.length) (rx : Red x.val) (ry : Red y.val)
      (e : u = ofNats ring c (nats y.val)) : terms.Part.join (.Values x) (.Values y) ⦃ r => IsPart ring c r (v.add u) ⦄ :=
    spec_bind (Dots.zip_vec addQ _ _ rx ry l) fun r ⟨l', g, hr⟩ => (spec_ok _).2
      (e ▸ moved_values true ha (by simpa using l) (nats_lt' ry) (moved_zip l ry l' g hr))
  have short {x y : alloc.vec.Vec U32} (ha : IsPart ring c (.Short x) v) (l : y.val.length = x.val.length) (rx : RedS x.val) (ry : RedS y.val)
      (e : u = ofNats ring c (nats y.val)) : terms.Part.join (.Short x) (.Short y) ⦃ r => IsPart ring c r (v.add u) ⦄ :=
    spec_bind (Dots.zip_vec Dots.addS _ _ rx ry l) fun r ⟨l', g, hr⟩ => (spec_ok _).2
      (e ▸ moved_short true ha (by simpa using l) (nats_lt' ry) (moved_zip l ry l' g hr))
  have wide {x y k k'} (ha : IsPart ring c (.Wide x k) v) (l : y.val.length = x.val.length)
      (e : u = ofNats ring c (nats y.val)) : terms.Part.join (.Wide x k) (.Wide y k') ⦃ r => IsPart ring c r (v.add u) ⦄ := by
    simp only [terms.Part.join, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (join_wide_spec x.slice y.deref (by rw [deref_val]; exact l)) fun r hr => (spec_ok _).2 ?_
    rw [deref_val] at hr
    exact e ▸ moved_wide (y := ⟨r⟩) true ha (by simpa using l) (lt64 _) hr
  cases ring <;> cases a <;> cases b <;> first | exact ha.elim | exact hb.elim | skip
  · exact bytes ha (hb.1.trans ha.1.symm) hb.2
  · exact values ha (hb.1.trans ha.1.symm) ha.2.1 hb.2.1 hb.2.2
  · exact bytes ha (hb.1.trans ha.1.symm) hb.2
  · exact values ha (hb.1.trans ha.1.symm) ha.2.1 hb.2.1 hb.2.2
  · exact wide ha (hb.1.trans ha.1.symm) hb.2.2
  · exact wide ha (hb.1.trans ha.1.symm) hb.2.2
  · exact (hr.1 rfl).elim
  · exact (hr.2.1 rfl).elim
  · exact short ha (hb.1.trans ha.1.symm) ha.2.1 hb.2.1 (hb.2.2.trans (by rw [map_resS]; rfl))
  · exact short ha (hb.1.trans ha.1.symm) ha.2.1 hb.2.1 hb.2.2
  · exact (hr.2.2.1 rfl).elim
  · exact (hr.2.2.2 rfl).elim

/-- add_wide adds as many words, or none. -/
theorem add_wide_spec (x : alloc.vec.Vec U64) (y : Slice U64) (h : y.val.length = x.val.length) :
    run.firm.add_wide (.Wide x) y ⦃ r => ∃ z, r = .Wide z ∧ nats z.val = moved (2 ^ 64) true (nats x.val) (nats y.val) ⦄ := by
  unfold run.firm.add_wide run.firm.add_wide_loop
  refine spec_bind (write_loop (·.val) _ (fun j (z : U64) => z.val = ((x.val[j]!).val + (y.val[j]!).val) % 2 ^ 64) _ x (by simp [h]) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.firm.add_wide_loop.body, e, bind_tc_ok]
    have : i.val < y.val.length := by simpa using hi
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [lift, bind_tc_ok]
    step as ⟨_, back, _, hs⟩
    refine ⟨_, _, rfl, by simp [hs]; rfl, ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, add64]
  · rintro it it' s e
    simp [run.firm.add_wide_loop.body, e]
  · rintro r ⟨l, p, -⟩
    exact (spec_ok _).2 ⟨r, rfl, moved_words true l (by simpa using h) fun j hj => by
      rw [Residue.nats_get]; exact p j (by simpa [h] using hj)⟩
theorem add_none (d : store.Data) (y : Slice U64) (h : y.val = []) : run.firm.add_wide d y ⦃ r => r = d ⦄ := by
  unfold run.firm.add_wide
  split <;> try exact (spec_ok _).2 rfl
  unfold run.firm.add_wide_loop
  refine spec_bind (index_loop _ (fun _ z => z = _) (fun z => z = _) _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp [h] at hi) ?_)
    fun z e => (spec_ok _).2 (by rw [e])
  rintro it it' s e rfl
  simp [run.firm.add_wide_loop.body, e]
/-- On points modulo 2^n. -/
theorem add_points {m : ℕ} {n : Usize} {d} (hn : n.val ≤ 41) (hd : IsPoints m (.Z n) c d v) (y : Slice U64) (h : y.val.length = m * c) {u}
    (hu : ∀ l, v = .two n.val l → v.add u = .two n.val (List.zipWith (· + ·) l (pointsZ m n.val m c y.val))) :
    run.firm.add_wide d y ⦃ r => IsPoints m (.Z n) c r (v.add u) ⦄ := by
  obtain ⟨x, rfl, lx, rfl⟩ := hd
  refine spec_mono (add_wide_spec x y (h.trans lx.symm)) ?_
  rintro _ ⟨z, rfl, e⟩
  have l3 : (nats y.val).length = (nats x.val).length := by simp [h, lx]
  refine ⟨z, rfl, by rw [← nats_length, e, moved_len true l3, nats_length, lx], ?_⟩
  rw [hu _ rfl, pointsZ, pointsZ, pointsZ, Codes.zip_range, e]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp only [along, moved_get true (two_64 hn) l3 (lt64 _), pm, if_true, add_mul, Finset.sum_add_distrib]

theorem copy_spec {d : store.Data} (h : (∃ x, d = .Words x) ∨ (∃ x, d = .Residues x) ∨ ∃ x, d = .Wide x) : firm.mirror.copy d ⦃ r => r = d ⦄ := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp only [firm.mirror.copy] <;> rw [vecClone_eq _ (fun _ => rfl) x, bind_tc_ok] <;> exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Proof.Message
