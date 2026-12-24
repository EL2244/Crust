import CallerProg.Run
/-! The entry that starts a process. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem nine {s : Vec} (h : s.size = 9) : s.toList = [rd s 0, rd s 1, rd s 2, rd s 3, rd s 4, rd s 5, rd s 6, rd s 7, rd s 8] := toList_eq_map h
theorem c_shape.spec (e : Nat) (s inp hd c : Vec) (x : Args) (k : Task) (C : Sizes) (he : x.entry = e) (hi : x.inp = inp.toList) (h0 : s = zeros 9)
    (sd : hd.size = 8) (sc : c.size = 4) (bi : Bnd inp 256) (bd : Bnd hd 256) (bc : Bnd c 256) (hl : e ≠ 1 → 68 ≤ inp.size) (h4 : 1 ≤ e ∧ e ≤ 4)
    (hc' : e = 2 ∨ e = 3 → C = Sizes.read c.toList ∧ C.Fit) (h1 : e = 1 ∨ e = 4 → (slice hd 0 4).toList = (sizesOf k.own).head)
    (h2 : e = 3 ∨ e = 4 → (slice hd 4 4).toList = (sizesOf k.other).head) :
    c_shape.Does O [e] [s, inp, hd, c] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧ shape x k C = if r = 1 then some (out 0).toList else none := by
  subst h0
  have a1 : e = 1 ∨ e = 4 → rd hd 1 = 192 + (sizesOf k.own).f ∧ rd hd 2 = (sizesOf k.own).N := fun y =>
    ⟨(rd_slice_lt (o := 0) (j := 1) (n := 4) (by omega)).symm.trans (rd_of_toList (h1 y)), (rd_slice_lt (o := 0) (j := 2) (n := 4) (by omega)).symm.trans (rd_of_toList (h1 y))⟩
  have a2 : e = 3 ∨ e = 4 → rd hd 5 = 192 + (sizesOf k.other).f ∧ rd hd 6 = (sizesOf k.other).N := fun y =>
    ⟨(rd_slice_lt (o := 4) (j := 1) (n := 4) (by omega)).symm.trans (rd_of_toList (h2 y)), (rd_slice_lt (o := 4) (j := 2) (n := 4) (by omega)).symm.trans (rd_of_toList (h2 y))⟩
  have a3 : e = 2 ∨ e = 3 → rd c 1 = 192 + C.f ∧ rd c 2 = C.N := fun y => by
    obtain ⟨rfl, f⟩ := hc' y
    have := f.1
    simp only [Sizes.read, getD_toList, and_true] at this ⊢; omega
  have bz : Bnd (zeros 9) 256 := Bnd.zeros (by decide)
  have := bi 65; have := bi 66; have := bi 67; have := bd 1; have := bd 2; have := bd 5; have := bd 6; have := bc 1
  unfold shape
  simp only [he, hi, getD_toList, length_toList']
  vc_start
  vc_step 1
  vc_split
  · obtain ⟨b1, b2⟩ := a1 (by omega)
    vc
    subst hc
    exact ⟨by omega, ((bz.wr (by omega)).wr (by omega)).wr (by omega), by rw [if_pos rfl, nine (by simp)]; simp [rd_wr, b1, b2]⟩
  vc_split
  · obtain ⟨b1, b2⟩ := a3 (by omega)
    have := hl (by omega)
    vc
    rotate_right
    · exact (bit_eq_one.1 hc).1.1.1.2
    all_goals
      rw [← (hc' (by omega)).1] at h_c_least
      obtain rfl : e = 2 := by omega
    · have y := bit_eq_one.1 hc
      refine ⟨bit_le, (((((bz.wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega), ?_⟩
      rw [if_pos hc, nine (by simp)]
      exact (if_pos (by omega)).trans (by simp [rd_wr, b1])
    · exact ⟨bit_le, bz, (if_neg fun y => hc (bit_pos (by omega))).trans (if_neg hc).symm⟩
  vc_split
  · obtain ⟨b1, b2⟩ := a3 (by omega)
    obtain ⟨b3, b4⟩ := a2 (by omega)
    have := hl (by omega)
    vc
    rw [← (hc' (by omega)).1] at h_c_least
    subst hc
    refine ⟨bit_le, ((((bz.wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega), ?_⟩
    refine ite_congr (propext (by rw [bit_eq_one]; omega)) (fun _ => ?_) fun _ => rfl
    rw [nine (by simp)]; simp [rd_wr, b1, b3, b4]
  · obtain ⟨b1, b2⟩ := a1 (by omega)
    obtain ⟨b3, b4⟩ := a2 (by omega)
    have := hl (by omega)
    vc
    rw [h2 (by omega), read_head] at h_c_least
    obtain rfl : e = 4 := by omega
    refine ⟨bit_le, ((((bz.wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega)).wr (by omega), ?_⟩
    refine ite_congr (propext (by rw [bit_eq_one]; omega)) (fun _ => ?_) fun _ => rfl
    rw [nine (by simp)]; simp [rd_wr, b1, b2, b3]
theorem c_form.spec (e : Nat) (a pub ek h hd fp g : Vec) (sa : a.size = 138 + EK + FP + 2 * DESC) (hs : pub.size = SHEET) (se : ek.size = EK)
    (sh : h.size = 128) (sd : hd.size = 8) (sf : fp.size = FP) (sg : g.size = 9) (bp : Bnd pub 256) (bd : Bnd hd 256)
    (h1 : e = 1 ∨ e = 4 → rd hd 2 ≤ 128) (h2 : e = 3 ∨ e = 4 → rd hd 6 ≤ 128) :
    c_form.Does O [e] [a, pub, ek, h, hd, fp, g] fun r out => r ≤ a.size ∧ (out 0).toList.take r =
      1 :: g.toList ++ h.toList ++ ek.toList ++ (if e = 2 ∨ e = 3 then fp.toList else [rd pub fMe]) ++
      (if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (12 + EK * rd hd 2)).toList else []) ++
      (if e = 3 ∨ e = 4 then (slice pub (oDesc2 + 8) (12 + EK * rd hd 6)).toList else []) := by
  obtain ⟨D, hD⟩ : ∃ D, D = DESC := ⟨_, rfl⟩
  generalize hx : (if e = 2 ∨ e = 3 then fp.toList else [rd pub fMe]) = x
  generalize hy : (if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (12 + EK * rd hd 2)).toList else []) = y
  generalize hz : (if e = 3 ∨ e = 4 then (slice pub (oDesc2 + 8) (12 + EK * rd hd 6)).toList else []) = z
  sheet at sa hs se sf hx hy hz hD
  have k0 : (splice (splice (splice (wr a 0 1) 1 g) 10 h) 138 ek).toList.take (138 + ek.size) = 1 :: g.toList ++ h.toList ++ ek.toList := by
    rw [take_put rfl (by simp; omega), take_put (by omega) (by simp; omega), take_put (by omega) (by simp; omega), take_wr_succ (by omega)]; rfl
  generalize 1 :: g.toList ++ h.toList ++ ek.toList = w at k0 ⊢
  simp only [se, Nat.reduceAdd] at k0
  vc_start
  vc_step 5
  vc_cut n + 2 * D ≤ a.size ∧ a.toList.take n = w ++ x
  · vc
    · exact ⟨by simp; omega, by rw [take_put (by omega) (by simp; omega), k0, ← hx, if_pos hc]⟩
    · exact ⟨by simp; omega, by rw [take_wr_succ (by simp; omega), k0, ← hx, if_neg hc]⟩
  obtain ⟨c1, c2⟩ := hcut
  vc_cut n + D ≤ a.size ∧ a.toList.take n = w ++ x ++ y
  · vc
    · exact ⟨by simp; omega, by rw [take_put (by omega) (by omega), c2, ← hy, if_pos hc, hl1]⟩
    · exact ⟨by omega, by rw [c2, ← hy, if_neg hc, List.append_nil]⟩
  obtain ⟨c3, c4⟩ := hcut
  vc_cut n ≤ a.size ∧ a.toList.take n = w ++ x ++ y ++ z
  · vc
    · exact ⟨by simp; omega, by rw [take_put (by omega) (by omega), c4, ← hz, if_pos hc, hl2]⟩
    · exact ⟨by omega, by rw [c4, ← hz, if_neg hc, List.append_nil]⟩
  vc
  exact ⟨by omega, hcut.2⟩

theorem Has.head {o : Side} {pub hd : Vec} {p : Nat} (h : Has o pub p hd) (s : hd.size = 4) : o.isSome ∧ hd.toList = (sizesOf o).head ∧ rd hd 2 ≤ 128 ∧
    descOf o = (slice pub (p + 8) (12 + EK * rd hd 2)).toList := by
  obtain ⟨n, t, rfl, a, b⟩ := h
  have e : rd hd 2 = n.own.N := rd_of_toList a
  exact ⟨rfl, a, e ▸ b.small.2.2.1, e ▸ rfl⟩
theorem both {z a b : Vec} {m k : Nat} (ha : m = a.size) (hk : k = m + b.size) (h : k ≤ z.size) :
    (slice (splice (splice z 0 a) m b) 0 k).toList = a.toList ++ b.toList := by
  rw [← take_toList, take_put hk (by rwa [size_splice]), take_put (by omega) (by omega), List.take_zero, List.nil_append]
/-- The state after the tests that precede the key file: the task k has passed, and h and hd hold its hashes and heads. -/
def Passed (x : Args) (k : Task) (pub h hd : Vec) : Prop :=
  task x = some k ∧ ¬(x.entry ≠ 2 ∧ x.at fYes ≠ sha3 (line x k)) ∧
  ((k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other))) ∧
  (slice h 0 128).toList = markedOf x k.own ++ markedOf x k.other ∧
  (if x.entry = 1 ∨ x.entry = 4 then Has k.own pub oDesc (slice hd 0 4) else k.own = none) ∧
  (if x.entry = 3 ∨ x.entry = 4 then Has k.other pub oDesc2 (slice hd 4 4) else k.other = none)
theorem c_start.answers : Answers c_start (Test.shows .start) (Test.reply .start) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_start.Gives _ _ (Said pub (showsSecret priv.toList ++ showsStored (args pub inp msg priv coins) coins.toList) (start (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have hi : x.inp = inp.toList := hx ▸ rfl
  have hm : x.msg = msg.toList := hx ▸ rfl
  have hv : x.priv = priv.toList := hx ▸ rfl
  have hk : x.coins = coins.toList := hx ▸ rfl
  clear hx
  have e0 := (head_eq hp).1
  have e1 : x.number = num (slice pub 32 8).toList := congrArg num (at_eq hp fNumber)
  have e2 : x.other = num (slice pub 338 8).toList := by rw [Args.other, at_eq hp, cut_toList, slice_slice (by decide)]; rfl
  have e3 : x.at fNow = (slice pub 48 8).toList := at_eq hp fNow
  have e4 : x.at fText = (slice pub 64 64).toList := at_eq hp fText
  have e5 : mark x = (slice pub 0 ML).toList := by rw [mark, hp, take_toList]
  have e6 : x.at fYes = (slice pub 128 64).toList := at_eq hp fYes
  have e7 : x.byte fMe = rd pub 40 := byte_eq hp fMe
  have o2 : SHEET = SHEET := rfl
  conv at o2 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have bz : ∀ n, Bnd (zeros n) 256 := fun _ => Bnd.zeros (by decide)
  have no : task x = none → start x = none := fun y => by unfold start; rw [y]; rfl
  have tk : task x = (guard (pub.size = SHEET ∧ rd pub 336 ∈ [1, 2, 3, 4] ∧ (rd pub 336 ≠ 1 → rd inp 67 ≤ 128 ∧ 68 + rd inp 67 ≤ inp.size)) : Option Unit).bind fun _ =>
      (secret (mark x) priv.toList).bind fun s => (guard (s.index = rd pub 40 ∧ s.text = (slice pub 64 64).toList) : Option Unit).bind fun _ =>
      (if rd pub 336 = 2 then some (none, none) else sides x s.ek).bind fun y => some ⟨s.ek, s.sk, y.1, y.2⟩ := by
    unfold task; rw [hp, hi, hv, e0, e4, e7, getD_toList, length_toList', length_toList']; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tk
  simp only [ML] at e5
  vc_start
  vc_step 1
  · vc
    exact Said.no (shown := []) List.nil_prefix (no (by rw [tk, guard_neg (by omega)]; rfl)) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  vc_step 3
  · vc
    exact Said.no (shown := []) List.nil_prefix (no (by rw [tk, guard_neg (by omega)]; rfl)) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  vc_step 1
  vc_cutE tr = [] ∧ pub = pub₀ ∧ (e ≠ 1 → rd inp 67 ≤ 128 ∧ 68 + rd inp 67 ≤ inp.size)
  · vc
    iterate 2 exact Said.no (shown := []) List.nil_prefix (no (by rw [tk, guard_neg (by omega)]; rfl)) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
    all_goals exact ⟨rfl, by omega⟩
  obtain ⟨rfl, rfl, c1⟩ := hcut
  rw [guard_pos (by omega), Option.bind_some, e5, ← he] at tk
  vc_step 1
  obtain ⟨rfl, s1, s2, s3, s4⟩ := h_c_secret
  simp only [EK, SK, ML, Nat.reduceAdd] at s3 s4
  rw [s4] at tk
  vc_step 2
  · vc
    refine Said.no (List.prefix_append ..) (no ?_) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by omega)]; simp)
    rw [tk]; split
    · rw [Option.bind_some, guard_neg fun y => by dsimp only at y; have := h_c_same.trans (bit_pos (vec_eq.2 y.2)); omega]; rfl
    · rfl
  rw [if_pos (by omega), Option.bind_some, guard_pos (by dsimp only; exact ⟨by omega, vec_eq.1 (Classical.not_not.1 fun y => by have := h_c_same.trans (bit_neg y); omega)⟩),
    Option.bind_some] at tk
  dsimp only at tk
  replace s3 := s3 (by omega)
  vc_step 1
  vc_cutE tr = tr₀ ∧ pub = pub₀ ∧ Bnd hd 256 ∧ ∃ k, Passed x k pub h hd ∧ k.ek = (slice s 0 EK).toList ∧ k.sk = (slice priv EK SK).toList
  · vc_split
    · have ee : rd pub 336 = 1 ∨ rd pub 336 = 3 ∨ rd pub 336 = 4 := by omega
      vc_call (c_run.spec O _ _ _ pub inp (slice s 0 EK) x hp hi rfl rfl rfl (by omega) (size_slice (by simp only [EK]; omega)) ee (by omega) li bp bi s2.slice)
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h_c_run
      rw [if_neg hc] at tk
      vc_step 1
      · vc
        exact Said.no (List.prefix_append ..) (no (by rw [tk, (r5 hc).2]; rfl)) (r5 hc).1 rfl (by rw [slice_wr_one (by omega)]; simp)
      obtain ⟨A, B, g1, g2, g3, g4, g5, g6, g7, g8⟩ := r6 (by omega)
      rw [g1, Option.bind_some] at tk
      vc_step 3
      have := eight h_c_num.2
      have := eight h_c_num_0.2
      vc_step 2
      generalize hK : Task.mk _ _ _ _ = k at tk
      have k1 : k.own = A := hK ▸ rfl
      have k2 : k.other = B := hK ▸ rfl
      have ln : (slice t 0 l).toList = line x k := by
        rw [h_c_line.2.2, line, k1, k2, e0, e1, e2, e5, hi, g4, g5, g6, he, h_c_num.1, h_c_num_0.1]
      have hy : y.toList = sha3 (line x k) := by rw [h_c_sha3.1, List.append_nil, ln]
      have l6 := h_c_line.1
      have by_ := h_c_sha3.2
      vc_step 2
      · vc
        refine Said.yes (List.prefix_append ..) (out := 2 :: hashOf k.own ++ hashOf k.other ++ sha3 (line x k) ++ line x k) (sec := []) ?_ ?_
        · unfold start
          rw [tk, Option.bind_eq_bind, Option.bind_some, if_pos ⟨by omega, fun z => bit_eq_zero.1 (h_c_same.symm.trans hc) (vec_eq.2 (by rw [hy, ← z, e6]))⟩]; rfl
        · rw [← take_toList, take_put (by omega) (by simp; omega), take_put (by omega) (by simp; omega), take_put (by omega) (by simp; omega),
            take_wr_succ (by omega), ln, hy, k1, k2, ← g2, ← g3, toList_split (a := q) (n := 64) (m := 64) sz_q]
          simp
      have p2 : ¬(x.entry ≠ 2 ∧ x.at fYes ≠ sha3 (line x k)) := fun z =>
        z.2 (by rw [e6, ← hy]; exact (vec_eq.1 (Classical.not_not.1 fun w => hc (h_c_same.trans (bit_neg w)))).symm)
      have nb : ¬((k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other))) →
          start x = none := fun z => by unfold start; rw [tk, Option.bind_eq_bind, Option.bind_some, if_neg p2, guard_neg z]; rfl
      have o3 : oBound = oBound ∧ oBound2 = oBound2 := ⟨rfl, rfl⟩
      conv at o3 => congr <;> rhs <;> simp only [places, EK, PK, Nat.reduceAdd]
      rw [hp, k1, k2, ← g2, ← g3, o3.1, o3.2] at nb
      rw [← he] at g7 g8
      have s7 : A.isSome ↔ e ≠ 3 := by
        split at g7
        · rw [g7]; exact ⟨nofun, fun y => absurd ‹_› y⟩
        · exact ⟨fun _ => ‹_›, fun _ => (g7.head (size_slice (by omega))).1⟩
      have s8 : B.isSome ↔ e ≠ 1 := by
        split at g8
        · rw [g8]; exact ⟨nofun, fun y => absurd ‹_› y⟩
        · exact ⟨fun _ => ‹_›, fun _ => (g8.head (size_slice (by omega))).1⟩
      vc_step 1
      vc_cutE tr = tr₀ ∧ pub = pub₀ ∧ (A.isSome → Bound (file pub.toList oBound 128) (slice q 0 64).toList)
      · vc
        · exact Said.no (List.prefix_append ..) (nb fun z => bit_eq_zero.1 (h_c_bound.symm.trans hc) (z.1 (s7.2 (by omega)))) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by omega)]; simp)
        · exact ⟨rfl, fun _ => o3.1 ▸ Classical.not_not.1 fun w => hc (h_c_bound.trans (bit_neg w))⟩
        · exact ⟨rfl, fun z => absurd (s7.1 z) hc⟩
      obtain ⟨rfl, rfl, b1⟩ := hcut
      have fin : (B.isSome → Bound (file pub.toList oBound2 128) (slice q 64 64).toList) →
          ∃ k, Passed x k pub h hd ∧ k.ek = (slice s 0 EK).toList ∧ k.sk = (slice priv EK SK).toList := fun b2 => by
        refine ⟨k, ⟨tk, p2, by rw [hp, k1, k2, ← g2, ← g3]; exact ⟨b1, b2⟩, ?_, ?_, ?_⟩, by rw [← hK], by rw [← hK]⟩
        · rw [k1, k2, ← g4, ← g5]; exact toList_slice_add (n := 64) (m := 64)
        · rw [e0, ← he, k1]; split <;> split at g7 <;> first | exact g7 | omega
        · rw [e0, ← he, k2]; split <;> split at g8 <;> first | exact g8 | omega
      vc
      · exact Said.no (List.prefix_append ..) (nb fun z => bit_eq_zero.1 (h_c_bound.symm.trans hc) (z.2 (s8.2 (by omega)))) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by omega)]; simp)
      · exact ⟨rfl, r4, fin fun _ => o3.2 ▸ Classical.not_not.1 fun w => hc (h_c_bound.trans (bit_neg w))⟩
      · exact ⟨rfl, r4, fin fun z => absurd (s8.1 z) hc⟩
    · vc
      rw [if_pos (by omega), Option.bind_some] at tk
      refine ⟨rfl, bz _, _, ⟨tk, fun y => y.1 (by omega), ⟨nofun, nofun⟩, ?_, (if_neg (by omega)).mpr rfl, (if_neg (by omega)).mpr rfl⟩, by simp only [EK], by simp only [EK, SK]⟩
      rw [slice_zeros (by omega), toList_zeros]; rfl
  obtain ⟨rfl, rfl, bd, K, ⟨p1, p2, p3, p4, p5, p6⟩, p7, p8⟩ := hcut
  have st : start x = (if e = 2 ∨ e = 3 then stored x (slice inp 0 64).toList msg.toList coins.toList else some ([rd pub 40], [])).bind fun s =>
      (shape x K (Sizes.read (s.1.drop (FP - 5)))).bind fun h => (guard (Later (file pub.toList oPeriod 72) (num (slice pub 48 8).toList)) : Option Unit).bind fun _ =>
      some (1 :: h ++ markedOf x K.own ++ markedOf x K.other ++ (K.ek ++ s.1 ++ descOf K.own ++ descOf K.other), K.sk ++ s.2) := by
    unfold start
    rw [p1, Option.bind_eq_bind, Option.bind_some, if_neg p2, guard_pos p3, hp, hi, hm, hk, e0, e3, e7, take_toList, ← he]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rfl
  simp only [SK, EK] at p8
  vc_step 2
  vc_cutE pub = pub₀ ∧ Bnd fp 256 ∧ k ≤ b.size ∧ ∃ sh S S', sh <+: showsSecret priv.toList ++ showsStored x coins.toList ∧ tr = sh.map .reveal ∧
    (if e = 2 ∨ e = 3 then stored x (slice inp 0 64).toList msg.toList coins.toList else some ([rd pub 40], [])) = some (S, S') ∧
    S = (if e = 2 ∨ e = 3 then fp.toList else [rd pub fMe]) ∧ (slice b 0 k).toList = K.sk ++ S' ∧
    (e = 2 ∨ e = 3 → (Sizes.read (slice fp (FP - 5) 4).toList).Fit)
  · vc_split
    · have h23 := hc
      vc_call (c_stored.spec O _ coins pub (slice inp 0 64) msg x hp size_zeros (by omega) (size_slice (by omega)) (bz _) bc bp bi.slice bm)
      obtain ⟨rfl, d1, d2, d3, d4⟩ := h_c_stored
      rw [if_pos hc] at st
      vc_step 1
      · vc
        exact Said.no List.prefix_rfl (by rw [st, d4, if_neg hc]; rfl) (c := 22 - 6 * ok) (by omega) rfl (by rw [slice_wr_one (by omega)]; simp)
      obtain ⟨d3, d5⟩ := d3 (by omega)
      simp only [FP, FS, Nat.reduceAdd] at d3 d4
      vc
      refine ⟨rfl, d2, by simp, _, _, _, List.prefix_rfl, by simp, (if_pos h23).trans (d4.trans (if_pos (by omega))), (if_pos h23).symm, ?_, fun _ => d5⟩
      rw [p8]
      exact both (by omega) (by omega) (by rw [size_zeros]; omega)
    · vc
      refine ⟨rfl, bz _, by simp, _, _, _, List.prefix_append .., by simp, if_neg hc, (if_neg hc).symm, ?_, fun z => absurd z hc⟩
      rw [p8, List.append_nil]
      exact congrArg _ (slice_splice_same (by omega) (by rw [size_zeros]; omega))
  obtain ⟨rfl, bf, kb, sh, S, S', q1, rfl, q2, q3, q4, q5⟩ := hcut
  rw [q2, Option.bind_some] at st
  dsimp only at st
  rw [e0, ← he] at p5 p6
  have u1 : e = 1 ∨ e = 4 → _ := fun z => ((if_pos z).mp p5).head (size_slice (by omega))
  have u2 : e = 3 ∨ e = 4 → _ := fun z => ((if_pos z).mp p6).head (size_slice (by omega))
  have u3 : e = 2 ∨ e = 3 → Sizes.read (S.drop (FP - 5)) = Sizes.read (slice fp (FP - 5) 4).toList := fun z => by
    rw [q3, if_pos z, drop_toList]
    simp only [Sizes.read, getD_toList, FP, Nat.reduceSub]
    rw [rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega),
      rd_slice_lt (by omega), rd_slice_lt (by omega)]
  vc_call (c_shape.spec O e _ inp hd (slice fp (FP - 5) 4) x K (Sizes.read (S.drop (FP - 5))) (e0.trans he.symm) hi rfl sz_hd (size_slice (by simp only [FP]; omega))
    bi bd bf.slice (by omega) (by omega) (fun z => ⟨u3 z, by rw [u3 z]; exact q5 z⟩) (fun z => (u1 z).2.1) fun z => (u2 z).2.1)
  obtain ⟨g1, g2, g3⟩ := h_c_shape
  rw [g3] at st
  vc_step 1
  · vc
    exact Said.no q1 (by rw [st, if_neg (by omega)]; rfl) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by omega)]; simp)
  rw [if_pos (by omega), Option.bind_some] at st
  have o4 : oPeriod = oPeriod := rfl
  conv at o4 => rhs; simp only [places, EK, PK, Nat.reduceAdd]
  rw [o4] at st
  vc_step 4
  · vc
    exact Said.no q1 (by rw [st, guard_neg (h_c_num.1 ▸ bit_eq_zero.1 (h_c_later.symm.trans hc))]; rfl) (c := 23) (by decide) rfl (by rw [slice_wr_one (by omega)]; simp)
  rw [guard_pos (h_c_num.1 ▸ Classical.not_not.1 fun w => hc (h_c_later.trans (bit_neg w))), Option.bind_some] at st
  have v1 : rd (slice hd 0 4) 2 = rd hd 2 := rd_slice_lt (by omega)
  have v2 : rd (slice hd 4 4) 2 = rd hd 6 := rd_slice_lt (by omega)
  rw [v1] at u1; rw [v2] at u2
  vc_step 1
  vc_call (c_form.spec O e a pub (slice s 0 EK) (slice h 0 128) hd fp g sz_a (by omega) (size_slice (by simp only [EK]; omega)) (size_slice (by omega)) sz_hd sz_fp sz_g
    bp bd (fun z => (u1 z).2.2.1) fun z => (u2 z).2.2.1)
  obtain ⟨f1, f2⟩ := h_c_form
  vc
  refine Said.yes q1 st ?_
  have w1 : descOf K.own = if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (12 + EK * rd hd 2)).toList else [] := by
    split
    · exact (u1 ‹_›).2.2.2
    · rw [if_neg ‹_›] at p5; rw [p5]; rfl
  have w2 : descOf K.other = if e = 3 ∨ e = 4 then (slice pub (oDesc2 + 8) (12 + EK * rd hd 6)).toList else [] := by
    split
    · exact (u2 ‹_›).2.2.2
    · rw [if_neg ‹_›] at p6; rw [p6]; rfl
  rw [q4, ← take_toList, f2, p4, p7, q3, w1, w2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
end Threshold.CCode
