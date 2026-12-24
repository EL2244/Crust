import MoulinProg.KDealA
/-! Contracts: places, geometry, seeded rows. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The two kinds, with their numbers. -/
theorem kKinds {R : Par} (up : ¬ R.pk) (ok : R.Ok) : (R.kind = .keygen ∧ kindOf R = 1) ∨ (R.kind = .reshare ∧ kindOf R = 3) := by
  unfold kindOf
  cases h : R.kind
  · exact .inl ⟨rfl, rfl⟩
  · exact absurd ⟨h, (ok.K_ok h).2⟩ up
  · exact .inr ⟨rfl, rfl⟩
theorem ndeal_le {c w : Nat} (h : 2 ≤ w) : 2 * ndeal c w ≤ c + 1 := by
  unfold ndeal
  have a := Nat.div_mul_le_self (c + w - 1) w
  generalize (c + w - 1) / w = x at *
  rcases x with _ | x
  · omega
  · have := Nat.mul_le_mul_left x h
    rw [Nat.succ_mul] at a; omega
/-- The counts of the deals. -/
theorem kNums (R : Par) : R.M2 = 338 ∧ nsq R = 22628 ∧ (R.kind = .keygen → R.cntP false = 63302 ∧ R.cntP true = 4277 ∧ R.cntQ false = 32 ∧
      R.cntQ true = 3958 ∧ outP R = 5604 ∧ outQ R = 3926 ∧ prK R = 22847 ∧ rlK R = 42646 ∧ outEnd R = 68728 ∧ oE R = oC R + 382080) ∧
    (R.kind = .reshare → R.cntP false = 32 ∧ R.cntP true = 3984 ∧ R.cntQ false = 64 ∧ R.cntQ true = 1824 ∧ outP R = 3968 ∧ outQ R = 1792 ∧
      prK R = 0 ∧ rlK R = 0 ∧ outEnd R = 47104 ∧ oE R = oC R) := by
  have a1 : R.M2 = 338 := rfl
  have a2 : R.nsm = 31814 := rfl
  have a3 : R.nP = 4265 := rfl
  have a4 : R.nq = 3926 := rfl
  have a5 : nsq R = 22628 := rfl
  have a6 : nprod R = 45475 := rfl
  have a7 : nrel R = 42646 := rfl
  refine ⟨a1, a5, fun h => ?_, fun h => ?_⟩
  · have nr : ¬ R.kind = .reshare := by rw [h]; exact nofun
    have nb : ¬ R.kind = .batch := by rw [h]; exact nofun
    have op : outP R = 5604 := by simp only [outP, h]
    have oq : outQ R = 3926 := by simp only [outQ, h]
    exact ⟨by rw [Par.cntP, if_neg nr, if_neg Bool.false_ne_true, Par.c1]; omega, by rw [Par.cntP, if_neg nr, if_pos rfl]; omega,
      by rw [Par.cntQ, if_neg nr, if_neg Bool.false_ne_true], by rw [Par.cntQ, if_neg nr, if_pos rfl]; omega, op, oq,
      by rw [prK, if_neg nr]; omega, by rw [rlK, if_neg nr]; omega, by rw [outEnd, if_neg nb, kitAt]; omega, by rw [oE, if_neg nr, chkSec]; omega⟩
  · have nb : ¬ R.kind = .batch := by rw [h]; exact nofun
    have op : outP R = 3968 := by simp only [outP, h]
    have oq : outQ R = 1792 := by simp only [outQ, h]
    exact ⟨by rw [Par.cntP, if_pos h, if_neg Bool.false_ne_true], by rw [Par.cntP, if_pos h, if_pos rfl],
      by rw [Par.cntQ, if_pos h, if_neg Bool.false_ne_true], by rw [Par.cntQ, if_pos h, if_pos rfl], op, oq,
      by rw [prK, if_pos h], by rw [rlK, if_pos h], by rw [outEnd, if_neg nb, kitAt]; omega, by rw [oE, if_pos h]; omega⟩
theorem counts {R : Par} (up : ¬ R.pk) (ok : R.Ok) : R.cntP false ≤ 63302 ∧ R.cntP true ≤ 4277 ∧ R.cntQ false ≤ 64 ∧ R.cntQ true ≤ 3958 ∧
    R.M2 = 338 ∧ outP R ≤ 5604 ∧ outQ R ≤ 3926 ∧ prK R ≤ 22847 ∧ rlK R ≤ 42646 ∧ outEnd R ≤ 68728 ∧ 8192 ≤ outEnd R := by
  obtain ⟨a, -, b, c⟩ := kNums R
  rcases kKinds up ok with ⟨h, -⟩ | ⟨h, -⟩
  · have := b h; omega
  · have := c h; omega
theorem IsD.all {R : Par} {d : Vec} (h : IsD R d) : d.size = 18 ∧ rd d 0 = oA R ∧ rd d 1 = oB R ∧ rd d 2 = oQ0 R ∧ rd d 3 = oQ1 R ∧ rd d 4 = oX R ∧
    rd d 5 = oY R ∧ rd d 6 = oZ R ∧ rd d 7 = oC R ∧ rd d 8 = 292960 ∧ rd d 9 = 972 ∧ rd d 10 = R.M2 ∧ rd d 11 = oN R ∧ rd d 12 = R.cntP false ∧
    rd d 13 = R.cntP true ∧ rd d 14 = R.cntQ false ∧ rd d 15 = R.cntQ true ∧ rd d 16 = nsq R ∧ rd d 17 = oE R :=
  ⟨size_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h,
    rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h,
    rd_of_toList h⟩
theorem kBit_congr {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) : bit a = bit b := by unfold bit; simp [h]
theorem kStrm {p : Nat} [FermatPrime p] {o : Ops} (hO : Tied O o) (hp : Md p) {ks : Vec} (hk : ks.size = 85672) {l : E2E.Lab} {x y j : Place}
    {f : Nat → Zp p} (h : Src o (rkAt ks j) (.strm l x y (decide (p = 8380417))) f) {u xv yv jv b : Nat} (e1 : u = labByte l) (e2 : xv = x.val)
    (e3 : yv = y.val) (e4 : jv = j.val) (hb : b < 8192) (a : Vec) (ha : a.size = 512) :
    j_strm.Does O [u, xv, yv, p, b] [a, slice ks (18088 + 64 * jv) 64] fun _ out => IsV (out 0) 512 fun t => f (512 * b + t) := by
  subst e1 e2 e3 e4
  exact strm_spec O hO hp ha (size_slice (by omega)) (by rw [toList_slice]; exact h) hb
section
variable {R : Par} {i : Place} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd)
include up ok hh
/-- The numbers of the layout: all places are below 2^30. -/
theorem places_small : oE R < 2 ^ 30 ∧ mxK R < 2 ^ 28 ∧ R.places.length ≤ 256 ∧ R.D.length ≤ 128 ∧ R.places.Nodup ∧ R.D <+: R.places ∧
    (i ∈ R.D ↔ rd hd 10 < R.D.length) ∧ (R.kind ≠ .reshare → R.D.length = 2 * R.f + 1 ∧ R.places = R.S) := by
  have G := geo up ok; have c := counts up ok; have l := G.len
  refine ⟨?_, ?_, by omega, by omega, G.nodup, G.D ▸ List.take_prefix _ _, ?_, fun h => ⟨(l.2.2.2.2.2.2.2.1 h).1, ?_⟩⟩
  · simp only [oE, oC, oN, oZ, oY, oX, oQ1, oQ0, oB, oA, chkSec]; split <;> omega
  · have w : 2 ≤ R.wd := by omega
    have a1 := ndeal_le (c := R.cntP false) w; have a2 := ndeal_le (c := R.cntP true) w
    have a3 := ndeal_le (c := R.cntQ false) w; have a4 := ndeal_le (c := R.cntQ true) w
    have b1 : (R.D.length - R.f - 1) * ndeal (R.cntP false) R.wd ≤ 2300328 := by
      have := Nat.div_mul_le_self (R.cntP false + R.wd - 1) R.wd
      have := Nat.mul_le_mul_right (ndeal (R.cntP false) R.wd) (show R.D.length - R.f - 1 ≤ R.wd by omega)
      rw [Nat.mul_comm R.wd] at this; unfold ndeal at *; omega
    have b2 := Nat.mul_le_mul (show R.D.length - R.f - 1 ≤ 128 by omega) (show ndeal (R.cntQ false) R.wd ≤ 33 by omega)
    have b3 : (R.places.length - R.f - 1) * (6 * ndeal (R.cntP true) R.wd + 3 * ndeal (R.cntQ true) R.wd) ≤ 150000000 := by
      by_cases k : R.kind = .reshare
      · have : R.cntP true = 3984 ∧ R.cntQ true = 1824 := by simp [Par.cntP, Par.cntQ, k]
        exact Nat.le_trans (Nat.mul_le_mul (show _ ≤ 256 by omega) (show _ ≤ 20000 by omega)) (by decide)
      · have : R.N.length = 0 := by rw [(l.2.2.2.2.2.2.2.1 k).2]; rfl
        exact Nat.le_trans (Nat.mul_le_mul (show _ ≤ 126 by omega) (show _ ≤ 1165000 by omega)) (by decide)
    unfold mxK
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm _ 3]
    omega
  · rw [← G.mem_D hh.pos.1, hh.pos.2]
  · simp [Par.places, (l.2.2.2.2.2.2.2.1 h).2]
theorem offK_spec {d : Vec} (h : d.size = 18) : j_offK.Does O [] [d, hd] fun _ out => IsD R (out 0) := by
  have e1 := hh.par.1
  have sz := hh.size; have bh := hh.bnd
  have m2 := (kNums R).1
  have f : (rd hd 1 = 1 ∧ oA R = 68728 ∧ R.cntP false = 63302 ∧ R.cntP true = 4277 ∧ R.cntQ false = 32 ∧ R.cntQ true = 3958 ∧ nsq R = 22628 ∧
      prK R = 22847 ∧ rlK R = 42646 ∧ oE R = oC R + 382080) ∨
      (rd hd 1 = 3 ∧ oA R = 47104 ∧ R.cntP false = 32 ∧ R.cntP true = 3984 ∧ R.cntQ false = 64 ∧ R.cntQ true = 1824 ∧ nsq R = 22628 ∧
      prK R = 0 ∧ rlK R = 0 ∧ oE R = oC R) := by
    obtain ⟨-, a, b, c⟩ := kNums R
    have z : oA R = outEnd R := rfl
    rcases kKinds up ok with ⟨k, e⟩ | ⟨k, e⟩
    · have := b k; exact .inl (by omega)
    · have := c k; exact .inr (by omega)
  vc_start
  vc
  all_goals try (vc_split <;> vc)
  all_goals first | omega | skip
  all_goals
    refine toList_of_rd (by simp [h]) fun n hn => ?_
    simp only [size_wr, h] at hn
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
      n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    all_goals simp [rd_wr, h]
    all_goals (simp only [oC, oN, oZ, oY, oX, oQ1, oQ0, oB] at *; omega)
theorem kgeo_spec {g : Vec} (h : g.size = 7) (kept : Bool) : j_kgeo.Does O [kept.toNat] [g, hd] fun _ out => IsGeo R kept (out 0) := by
  obtain ⟨e1, -, e3, e4, -, -, e7, e8, -⟩ := hh.par
  have sz := hh.size; have bh := hh.bnd; have l := (geo up ok).len
  have t : (if rd hd 1 = 3 then rd hd 7 else 2 * rd hd 3 + 1) = R.D.length ∧ (rd hd 1 = 3 ↔ R.kind = .reshare) := by
    rcases kKinds up ok with ⟨k, e⟩ | ⟨k, e⟩
    · simp [e1, e, e3, k, (l.2.2.2.2.2.2.2.1 (by simp [k])).1]
    · simp [e1, e, e7, k, l.2.2.2.2.2.2.2.2 k]
  obtain ⟨t1, t2⟩ := t
  have kb : kept.toNat ≤ 1 := by cases kept <;> decide
  vc_start
  vc
  all_goals
    rw [t1]
    refine toList_of_rd (by simp [h]) fun n hn => ?_
    simp only [size_wr, h] at hn
    by_cases k : R.kind = .reshare <;> cases kept <;> simp [t2, k] at hc <;>
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    all_goals simp [rd_wr, h, k, Par.deg, Par.recv, e3, e4, e7, e8, l.2.2.1, l.2.2.2.2.2.2.1]
    all_goals (rw [l.2.2.2.2.2.2.2.2 k])
omit up ok hh in
theorem _root_.Threshold.JCode.j_seeded.spec (g : Vec) (e k : Nat) (h : g.size = 7) (h2 : rd g 2 ≤ 256) (h3 : 2 ≤ rd g 3 ∧ rd g 3 ≤ 128) (he : e < 256) (hk : k < 256) :
    j_seeded.Does O [e, k] [g] fun r _ => r = bit (rd g 2 ≤ k ∧ k < rd g 2 + rd g 3 ∧ (k - rd g 2 + 128 * rd g 3 - e - 1) % rd g 3 ≤ rd g 4) := by
  vc_start
  vc_step 1
  vc_split
  · vc
    exact kBit_congr (by omega)
  · vc
    exact (bit_neg (by omega)).symm
theorem sends_spec {g : Vec} {kept : Bool} (h : IsGeo R kept g) {e k : Nat} (he : e < R.places.length) (hk : k < R.places.length) :
    j_sends.Does O [e, k] [g] fun r _ => r = bit (R.Sends kept R.places[e]! R.places[k]!) := by
  have G := geo up ok; have n := G.num kept; have l := G.len
  obtain ⟨g7, g0, -, g2, g3, g4, g5, g6⟩ := h.get
  have s : R.Sends kept R.places[e]! R.places[k]! ↔ e < rd g 0 ∧ rd g 5 ≤ k ∧ k < rd g 6 ∧ k ≠ e ∧
      ¬ (rd g 2 ≤ k ∧ k < rd g 2 + rd g 3 ∧ (k - rd g 2 + 128 * rd g 3 - e - 1) % rd g 3 ≤ rd g 4) := by
    rw [Par.Sends, G.mem_D he, G.mem_recv hk, Ne, G.inj hk he, g0, g2, g3, g4, g5, g6]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b.1, b.2, c, fun x => d ((G.mem_seeded a hk).2 x)⟩
    · rintro ⟨a, b, b', c, d⟩; exact ⟨a, ⟨b, b'⟩, c, fun x => d ((G.mem_seeded a hk).1 x)⟩
  vc_start
  vc
  rw [kBit_congr s, h_j_seeded]
  by_cases a : rd g 2 ≤ k ∧ k < rd g 2 + rd g 3 ∧ (k - rd g 2 + 128 * rd g 3 - e - 1) % rd g 3 ≤ rd g 4 <;>
    by_cases b : ((e < rd g 0 ∧ rd g 5 ≤ k) ∧ k < rd g 6) ∧ k ≠ e
  · rw [bit_pos a, bit_pos b, bit_neg fun c => c.2.2.2.2 a]; rfl
  · rw [bit_pos a, bit_neg b, bit_neg fun c => c.2.2.2.2 a]; rfl
  · rw [bit_neg a, bit_pos b, bit_pos ⟨b.1.1.1, b.1.1.2, b.1.2, b.2, a⟩]; rfl
  · rw [bit_neg a, bit_neg b, bit_neg fun c => b ⟨⟨⟨c.1, c.2.1⟩, c.2.2.1⟩, c.2.2.2.1⟩]; rfl
theorem sizeK_spec {res : Vec} (h : res.size = 4) : j_sizeK.Does O [] [res, hd] fun _ out =>
    (out 0).size = 4 ∧ rd (out 0) 0 = 384 ∧ rd (out 0) 1 = esK R ∧ rd (out 0) 2 = mxK R := by
  obtain ⟨-, -, e3, -, -, -, e7, e8, -⟩ := hh.par
  have sz := hh.size; have bh := hh.bnd; have l := (geo up ok).len; have c := counts up ok; have pl := places_small up ok hh
  vc_start
  vc_call (fun (d : Vec) (hd' : d.size = 18) => offK_spec O up ok hh hd')
  vc_call (fun (g : Vec) (hg : g.size = 7) => (show j_kgeo.Does O [0] [g, hd] fun _ out => IsGeo R false (out 0) from kgeo_spec O up ok hh hg false))
  obtain ⟨-, g0, g1, -⟩ := h_j_kgeo.get
  obtain ⟨-, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17⟩ := h_j_offK.all
  have w : 2 ≤ R.wd := by omega
  have a1 := ndeal_le (c := R.cntP false) w; have a2 := ndeal_le (c := R.cntP true) w
  have a3 := ndeal_le (c := R.cntQ false) w; have a4 := ndeal_le (c := R.cntQ true) w
  have e : oA R ≤ oE R := by simp only [oE, oC, oN, oZ, oY, oX, oQ1, oQ0, oB]; omega
  have q1 : (rd d 12 + rd g 1 - 1) / rd g 1 = ndeal (R.cntP false) R.wd := by rw [d12, g1]; rfl
  have q2 : (rd d 13 + rd g 1 - 1) / rd g 1 = ndeal (R.cntP true) R.wd := by rw [d13, g1]; rfl
  have q3 : (rd d 14 + rd g 1 - 1) / rd g 1 = ndeal (R.cntQ false) R.wd := by rw [d14, g1]; rfl
  have q4 : (rd d 15 + rd g 1 - 1) / rd g 1 = ndeal (R.cntQ true) R.wd := by rw [d15, g1]; rfl
  have u1 := Nat.mul_le_mul (show rd g 0 - rd hd 3 - 1 ≤ 256 by omega) (show 6 * ndeal (R.cntP false) R.wd + 3 * ndeal (R.cntQ false) R.wd ≤ 2 ^ 30 by omega)
  have u2 := Nat.mul_le_mul (show rd hd 7 + rd hd 8 - rd hd 3 - 1 ≤ 256 by omega)
    (show 6 * ndeal (R.cntP true) R.wd + 3 * ndeal (R.cntQ true) R.wd ≤ 2 ^ 30 by omega)
  vc
  all_goals simp only [q1, q2, q3, q4] at *
  all_goals first | omega | skip
  refine ⟨by simp [h], by simp [rd_wr, h], by simp [rd_wr, h, d17, d0, esK], ?_⟩
  rw [rd_wr_same (by simp [h]), mxK, ← g0, ← e3, l.2.2.1, ← e7, ← e8, ← ha]
  split <;> omega
variable {p : Nat} [FermatPrime p] (hp : Md p) {o : Ops} (hO : Tied O o) {ks g : Vec} {kept : Bool} {st : E2E.Lab → Place → Place → Nat → Zp p}
  (hk : ks.size = 85672) (bk : Bnd ks 256) (hl : Lanes o R i ks st) (hg : IsGeo R kept g)
include hg
/-- The seeded place number t of the own deal. -/
theorem kSeedAt (hi : i ∈ R.D) {t : Nat} (ht : t ≤ R.deg kept) : rd g 2 + (rd hd 10 + 1 + t) % rd g 3 < R.places.length ∧
    (R.seeded kept i)[t]! = R.places[rd g 2 + (rd hd 10 + 1 + t) % rd g 3]! := by
  have G := geo up ok; have n := G.num kept
  obtain ⟨-, -, -, g2, g3, -⟩ := hg.get
  have := Nat.mod_lt (rd hd 10 + 1 + t) (show 0 < gL R kept by omega)
  have e := G.seeded_eq kept ((places_small up ok hh).2.2.2.2.2.2.1.1 hi)
  rw [hh.pos.2] at e
  rw [g2, g3, e]
  exact ⟨by omega, by simp [tab, Nat.lt_succ_of_le ht]⟩
include hp
theorem seedpts_spec {x : Vec} (hi : i ∈ R.D) (h : x.size = R.deg kept + 1) :
    j_seedpts.Does O [] [x, hd, g] fun _ out => IsPts (out 0) (ptZ p) (R.seeded kept i) ∧ Distinct (ptZ p) (R.seeded kept i) ∧
      (R.seeded kept i).length = R.deg kept + 1 := by
  have G := geo up ok; have n := G.num kept; have l := G.len
  obtain ⟨g7, -, -, g2, g3, -⟩ := hg.get
  obtain ⟨s1, s2, s3, -⟩ := G.seeded_facts kept hi
  have sz := hh.size; have bh := hh.bnd
  vc_start
  vc_for Fill x x₀ (fun t => (ptZ p (R.seeded kept i)[t]!).val) t
  · exact Fill.start
  · obtain ⟨a, b⟩ := kSeedAt up ok hh hg hi (t := t) (by omega)
    vc
    refine inv.wr (by omega) ?_
    rw [b, ← pt_val hp, ← hh.kat a, Nat.add_assoc]
  · vc
    exact ⟨by unfold IsPts IsV; rw [s3]; exact (inv.cast (by omega)).is (by omega), distinct_pt hp s2 ((G.side kept).imp (fun h j hj => h j (s1 hj)) fun h j hj => h j (s1 hj)), s3⟩
include hO hk bk hl
theorem seedrows_spec {V : Vec} {b : Nat} (hi : i ∈ R.D) (h : V.size = 32768) (bV : Bnd V p) (hb : b < 8192) :
    j_seedrows.Does O [kept.toNat, p, b] [V, hd, ks, g] fun _ out => (out 0).size = 32768 ∧ Bnd (out 0) p ∧
      ∀ t, t ≤ R.deg kept → ∀ n, n < 512 → rd (out 0) (512 * t + n) = (st (.point kept) i (R.seeded kept i)[t]! (512 * b + n)).val := by
  have G := geo up ok; have n := G.num kept; have l := G.len
  obtain ⟨g7, -, -, g2, g3, g4, -⟩ := hg.get
  obtain ⟨s1, s2, s3, s4⟩ := G.seeded_facts kept hi
  have sz := hh.size; have bh := hh.bnd; have e2 := hh.par.2.1
  have kb : kept.toNat = labByte (.point kept) := by cases kept <;> rfl
  have kb' : kept.toNat ≤ 1 := by cases kept <;> decide
  generalize eF : (fun u n : Nat => (st (.point kept) i (R.seeded kept i)[u]! (512 * b + n)).val) = F
  have hF : ∀ u n : Nat, (st (.point kept) i (R.seeded kept i)[u]! (512 * b + n)).val = F u n := fun u n => by rw [← eF]
  vc_start
  vc_for Bnd V p ∧ ∀ u, u < t → u ≤ rd g 4 → ∀ n, n < 512 → rd V (512 * u + n) = F u n
  · exact ⟨bV, nofun⟩
  · vc_split
    · obtain ⟨a, e⟩ := kSeedAt up ok hh hg hi (t := t) (by omega)
      have m : (R.seeded kept i)[t]! ∈ R.seeded kept i := by rw [getElem!_pos _ t (by omega)]; exact List.getElem_mem _
      have pa := G.partner up (i := i) (G.recv_sub kept (s1 m)) (fun x => s4 (by rw [x] at m; exact m)) (.inl hi)
      vc_step 1
      have ej : j = ((R.seeded kept i)[t]!).val := by rw [hj, e, ← hh.kat a, Nat.add_assoc]
      have src := (hl _ pa (.point kept) (by cases kept <;> simp [laneLabels])).1
      vc_call (kStrm O hO hp hk src kb e2 ej ej hb)
      vc
      refine ⟨inv.1.splice h_j_strm.bnd, fun u hu hd n hn => ?_⟩
      by_cases z : u = t
      · subst z
        rw [rd_splice_add (by omega) (by omega), h_j_strm.get hn, hF]
      · rw [rd_splice_out (by omega)]; exact inv.2 u (by omega) hd n hn
    · vc
      exact ⟨inv.1, fun u hu hd => inv.2 u (by omega) hd⟩
  · vc
    exact ⟨by omega, inv.1, fun t ht n hn => (inv.2 t (by omega) (by omega) n hn).trans (hF _ _).symm⟩
end
end Threshold.JPf
