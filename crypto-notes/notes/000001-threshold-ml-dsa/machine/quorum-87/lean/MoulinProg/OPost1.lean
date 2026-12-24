import MoulinProg.OKey3
import MoulinProg.OKey4
import MoulinProg.OKey5
import MoulinProg.OJudge
import MoulinProg.OLoad
/-! A message with its tags, and the step that writes the stored share. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem pairwise_len {l : List Place} (h : l.Pairwise (· < ·)) {lo hi : Nat} (hb : ∀ j ∈ l, lo ≤ j.val ∧ j.val < hi) : l.length ≤ hi - lo := by
  induction l generalizing lo with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have a := List.pairwise_cons.1 h
    have := ih a.2 (lo := x.val + 1) fun j hj => ⟨a.1 j hj, (hb j (List.mem_cons_of_mem _ hj)).2⟩
    have := hb x List.mem_cons_self
    simp only [List.length_cons]; omega
/-- The set and the degree of the rounds of a key generation or a batch. -/
structure Old (U : Setup) (P : SP) : Prop where
  G : (P.at U).G = (U.par P.hd).S
  take : (U.par P.hd).places.take (U.par P.hd).S.length = (U.par P.hd).S
  f : (P.at U).f = (U.par P.hd).f
  len : (U.par P.hd).S.length ≤ (U.par P.hd).places.length ∧ (U.par P.hd).S.length ≤ 128 ∧ 1 ≤ (U.par P.hd).f ∧ (U.par P.hd).f ≤ 63 ∧
    2 * (U.par P.hd).f + 1 ≤ (U.par P.hd).S.length ∧ (U.par P.hd).places.length ≤ 256
  dist : ∀ {p : Nat} [FermatPrime p], Md p → Distinct (ptZ p) (U.par P.hd).S
theorem old_of {U : Setup} {P : SP} (ok : (U.par P.hd).Ok) (hs : (U.par P.hd).places.Pairwise (· < ·)) (hk : P.hd.kind ≠ .reshare) : Old U P where
  G := if_neg hk
  take := by simp [Par.places]
  f := if_neg hk
  len := ⟨by simp [Par.places], pairwise_len ok.S_sorted (lo := 0) fun j hj => ⟨Nat.zero_le _, ok.S_old j hj⟩, ok.f_pos, ok.f_le, ok.S_len,
    pairwise_len hs (lo := 0) fun j _ => ⟨Nat.zero_le _, j.isLt⟩⟩
  dist hp := distinct_pt hp (ok.S_sorted.imp fun h => Fin.ne_of_lt h) (.inl ok.S_old)
theorem plain_ent (v : E2E.Vec) (t : List (Place × Bytes)) : plain ({ ent := v }, t) [] = List.replicate 64 0 ++ (body v ++ tagBytes t) := by
  simp [plain, encM, body, Vec.nil, encP, encQ, tagBytes]
theorem plain_sum (v : E2E.Vec) : plain ({ sum := v }, []) [] = List.replicate 64 0 ++ body v := by
  simp [plain, encM, body, Vec.nil, encP, encQ]
theorem post_word {hd : Vec} {x : Nat} : Num.le (slice hd x 8).toList 0 8 = word hd x := le_slice_zero (Nat.le_refl _)
theorem post_pt (hp : Md p) (j : Place) : (ptZ p j).val = j.val % 128 + 1 := val_nat (by rcases hp with h | h <;> omega)
theorem lenP_le (n : Nat) : lenP n ≤ 6 * n := by unfold lenP; omega
theorem post_zeros {a : Vec} {x n : Nat} (h : x + n ≤ a.size) : Has (splice a x (zeros n)) x (List.replicate n 0) := by
  have := Has.splice (a := a) (b := zeros n) (o := x) (by simpa using h)
  rwa [toList_zeros] at this

theorem groups_half {f n m : Nat} (hf : 1 ≤ f) (h : n ≤ 2 * m) : groups f n ≤ m := by
  have := Nat.le_mul_of_pos_right m hf
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add]; omega
theorem one_list (b : Nat) : (wr (zeros 1) 0 b).toList = [b] := toList_of_rd (by simp) fun i hi => by
  rw [size_wr, size_zeros] at hi
  rw [show i = 0 by omega, rd_wr_same (by simp)]; rfl
theorem syms_p {f : Nat} {v : E2E.Vec} (h : v.q = []) (j : Place) : body (syms f v j) =
    encZ (tab (groups f v.p.length) fun t => sym f v.p.length (v.p.getD · 0) t (ptZ Fields.P j)) ∧ (syms f v j).Len (groups f v.p.length, 0) := by
  refine ⟨?_, by simp [syms, tab], by simp [syms, tab, h, groups_zero]⟩
  rw [encZ_P, body, show (syms f v j).q = [] by simp [syms, tab, h, groups_zero]]
  exact List.append_nil _
theorem syms_q {f : Nat} {v : E2E.Vec} (h : v.p = []) (j : Place) : (syms f v j).Len (0, groups f v.q.length) :=
  ⟨by simp [syms, tab, h, groups_zero], by simp [syms, tab]⟩
theorem syms_len (f : Nat) (v : E2E.Vec) (j : Place) : (syms f v j).Len (groups f v.p.length, groups f v.q.length) := by
  simp [syms, tab, Vec.Len]
theorem syms_body (f : Nat) (v : E2E.Vec) (j : Place) : body (syms f v j) =
    encZ (tab (groups f v.p.length) fun t => sym f v.p.length (v.p.getD · 0) t (ptZ Fields.P j)) ++
      encZ (tab (groups f v.q.length) fun t => sym f v.q.length (v.q.getD · 0) t (ptZ Fields.q j)) := by
  rw [encZ_P, encZ_Q]; rfl
theorem has_y {a : Vec} {x : Nat} {y : Y} (h : Has a x (bytesOf y)) : (slice a x 64).toList = bytesOf y := by
  have := h.slice
  rwa [E2E.PF.bytesOf_length] at this

variable {o : Ops} (T : Tied O o) {U : Setup} {P : SP} {ep es mx : Nat} {px sx res hd ks : Vec} {th : Y}
include T
attribute [local irreducible] plain splice slice wr zeros word lenP
theorem say_spec {name : Tn} {v : E2E.Vec} {b s x z np nq u : Nat} (c : Hdr (U.par P.hd) P.i ep es mx hd px sx) (g : Old U P)
    (hk : ks.size = 85672 ∧ Bnd ks 256) (pk : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt ks j = P.pk j) (ht : Has hd 544 (bytesOf th))
    (hn : encTn name = [b] ∧ TnOk name ∧ b < 256) (hl : v.Len (np, nq)) (hs : s ≤ 1) (h1 : s = 1 → np ≤ 3840 ∧ nq ≤ 65536 ∧ (P.hd.kind ≠ .batch → np = 0 ∧ nq ≤ 2048))
    (h0 : s = 0 → lenP np + 3 * nq ≤ holdLen hd) (hu : u = holdAt hd) (hy : z = word hd 288 + x) (hv : Has sx (z + 64) (body v))
    (hr : res.size = 4 ∧ rd res 0 = x ∧ x ≤ 40000) :
    j_say.Does O [b, np, nq, s, z, u] [sx, res, hd, ks] fun _ out => (∀ n, word hd 288 + 290000 ≤ n → rd (out 0) n = rd sx n) ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      (∀ n, n < word hd 288 → n < holdAt hd ∨ holdAt hd + holdLen hd ≤ n → rd (out 0) n = rd sx n) ∧
      Said { ent := v } (tagsFor o U P th name fun j => if s = 1 then syms (P.at U).f v j else v)
        (if s = 1 then syms (P.at U).f v P.i else v) x hd (out 0) (out 1) := by
  obtain ⟨rfl, rfl⟩ : v.p.length = np ∧ v.q.length = nq := hl
  have e := c.eng
  have sh := c.size
  have bh := c.bnd
  have bs := c.bsx
  have pr := c.par
  have gl := g.len
  have lb := length_body v
  have lp := lenP_le v.p.length
  have hf := hold_facts c
  rw [← hu] at hf ⊢
  obtain ⟨H, hH⟩ : ∃ H, H = holdLen hd := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = if rd hd 1 % 2 = 0 then 225000 else 40000 := ⟨_, rfl⟩
  rw [← hH] at hf h0
  have hc' : u + H ≤ word hd 288 ∧ ((u = 0 ∧ H = 8192 ∧ B = 40000 ∧ (s = 1 → v.p.length = 0 ∧ v.q.length ≤ 2048)) ∨ (8192 ≤ u ∧ H = 110592 ∧ B = 225000)) := by
    by_cases kb : (U.par P.hd).kind = .batch
    · have := hf.2.2 kb
      rw [if_pos (hf.1.2 kb)] at hB
      omega
    · have := hf.2.1 kb
      have t8 : 8192 ≤ kitAt (U.par P.hd) := by unfold kitAt; omega
      rw [if_neg (mt hf.1.1 kb)] at hB
      exact ⟨by omega, .inl ⟨by omega, by omega, hB, fun z => (h1 z).2.2 kb⟩⟩
  clear hf
  have lv : lenP v.p.length + 3 * v.q.length + 4160 ≤ B ∧ lenP v.p.length + 3 * v.q.length ≤ 217000 ∧ v.p.length ≤ 65536 ∧ v.q.length ≤ 65536 ∧
      (u = 0 → lenP v.p.length + 3 * v.q.length ≤ 17000) := by
    by_cases z : s = 0
    · have := h0 z; unfold lenP at *; omega
    · have := h1 (by omega); unfold lenP at *; omega
  have sl := fun j => syms_len (U.par P.hd).f v j
  have ls : s = 1 → lenP (groups (U.par P.hd).f v.p.length) + 3 * groups (U.par P.hd).f v.q.length ≤ H := fun z => by
    have a := h1 z
    have gp : groups (U.par P.hd).f v.p.length ≤ 1920 := groups_half gl.2.2.1 (by omega)
    have gq : groups (U.par P.hd).f v.q.length ≤ 32768 := groups_half gl.2.2.1 (by omega)
    have g0 : v.p.length = 0 → groups (U.par P.hd).f v.p.length = 0 := fun z => by rw [z, groups_zero]
    have g1 : v.q.length ≤ 2048 → groups (U.par P.hd).f v.q.length ≤ 1024 := fun z => groups_half gl.2.2.1 (by omega)
    unfold lenP; omega
  have lsb : ∀ j, (body (syms (U.par P.hd).f v j)).length = lenP (groups (U.par P.hd).f v.p.length) + 3 * groups (U.par P.hd).f v.q.length :=
    fun j => by rw [length_body, (sl j).1, (sl j).2]
  have ls0 := lsb 0
  obtain ⟨L, hL⟩ : ∃ L, L = tagsFor o U P th name fun j => if s = 1 then syms (P.at U).f v j else v := ⟨_, rfl⟩
  rw [← hL, ← hH]
  have eG : (U.par P.hd).places.take (rd hd 7) = (P.at U).G := by rw [pr.2.2.2.2.2.2.1, g.take, g.G]
  have lz : lenZ 16291530649 v.p.length = lenP v.p.length := lenZ_P _
  have z48 : (slice sx z 64).size = 64 := size_slice (by omega)
  have hv' : Has (splice sx z (zeros 64)) (z + 64) (body v) := hv.keep size_splice fun k h1 _ => rd_splice_out (by rw [size_zeros]; omega)
  obtain ⟨r1, r2, r3⟩ := hr
  obtain ⟨sk, bk⟩ := hk
  obtain ⟨bf, hbf⟩ : ∃ bf, bf = if u = 0 then z + 60000 else u := ⟨_, rfl⟩
  have bf' : (u = 0 ∧ bf = z + 60000) ∨ (u ≠ 0 ∧ bf = u) := by split at hbf <;> omega
  have ot := otags_spec O T (R := U.par P.hd) (name := name) (s := s) (buf := bf) (x := z + 64 + (body v).length) (nm := wr (zeros 1) 0 b)
    (n := rd hd 7) c.toParams ⟨gl.2.2.1, gl.2.2.2.1⟩ (by omega) ⟨sk, bk⟩ (has_y ht) ⟨by rw [one_list, hn.1], hn.2.1⟩ hv'
    (bs.splice (Bnd.zeros (by decide))) (by omega) hs (fun z => by have := ls z; rw [size_splice]; omega)
    (by rw [size_splice]; omega) (by rw [eG]; exact pk)
  rw [hbf] at ot
  vc_start
  vc_step 4
  rw [z48]
  obtain rfl : l = (body v).length := by omega
  vc_call ot
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h_j_otags
  rw [← hbf] at a6
  rw [eG, ← g.f, show mkTags o P th _ = L from hL.symm] at a1 a2 a5
  have s01 : s = 0 ∨ (s = 1 ∧ (body (syms (U.par P.hd).f v 0)).length ≤ H) := by
    by_cases z : s = 0
    · exact .inl z
    · exact .inr ⟨by omega, by have := ls (by omega); omega⟩
  have hv1 := hv'.keep a3 fun k h1 h2 => a6 k (.inl h2) (by omega)
  have tx := Has.append.2 ⟨(post_zeros (a := _) (x := z) (n := 64) (by omega)).keep a3 fun k _ h2 => by
    rw [List.length_replicate] at h2; exact a6 k (.inl (by omega)) (by omega), by rw [List.length_replicate]; exact Has.append.2 ⟨hv1, a5⟩⟩
  rw [← plain_ent] at tx
  have lt := congrArg List.length (plain_ent v L)
  simp only [List.length_append, List.length_replicate] at lt
  rw [size_splice] at a3
  have fr : ∀ n, n < word hd 288 → n < u ∨ u + H ≤ n → rd sx n = rd sx_0 n := fun n hn h' =>
    (a6 n (.inl (by omega)) (by omega)).trans (rd_splice_out (by omega))
  have ft : ∀ n, word hd 288 + 290000 ≤ n → rd sx n = rd sx_0 n := fun n hn => (a6 n (.inr (by omega)) (by omega)).trans
    (rd_splice_out (by rw [size_zeros]; omega))
  vc_step 1
  vc_split
  · have s0 : s = 0 := by simpa using hc
    have := h0 s0
    vc_call move_spec O hv1 a4 (by omega) (by omega) (by omega)
    obtain ⟨k1, k2, k3⟩ := h_j_move
    vc
    rw [if_neg (show ¬ s = 1 by omega)]
    refine ⟨fun n h => (k1.2 n (by omega)).trans (ft n h), k1.1.trans a3, k2, fun n h1 h2 => (k1.2 n (by omega)).trans (fr n h1 h2), ?_,
      ⟨hu ▸ k3, by omega⟩, ⟨by simp [r1], by simp [rd_wr, r1, r2], ?_, by simp [rd_wr, r1], by simp [rd_wr, r1]⟩, ?_⟩
    · rw [← hy]; exact tx.keep k1.1 fun k h1 _ => k1.2 k (by omega)
    · simp [rd_wr, r1]; omega
    · omega
  · have s1 : s = 1 := by have : ¬ s = 0 := by simpa using hc
                          omega
    have l1 := ls s1
    have ev : (ptZ Fields.P P.i).val = rd hd 2 % 2 ^ 7 + 1 := by rw [post_pt Md.P, pr.2.1]
    have ew : (ptZ Fields.q P.i).val = rd hd 2 % 2 ^ 7 + 1 := by rw [post_pt Md.q, pr.2.1]
    have lz2 : lenZ Fields.P (groups (U.par P.hd).f v.p.length) = lenP (groups (U.par P.hd).f v.p.length) := lenZ_P _
    have lz3 : lenZ Fields.q (groups (U.par P.hd).f v.q.length) = 3 * groups (U.par P.hd).f v.q.length := lenZ_Q _
    have lz4 : lenZ 16291530649 (groups (U.par P.hd).f v.p.length) = lenP (groups (U.par P.hd).f v.p.length) := lenZ_P _
    have hv2 : Has sx (z + 64) (encZ v.p) ∧ Has sx (z + 64 + (encZ v.p).length) (encZ v.q) := by
      rw [encZ_P, encZ_Q]; exact Has.append.1 hv1
    rw [length_encZ, show lenZ Fields.P v.p.length = lenP v.p.length from lenZ_P _] at hv2
    have gP : (v.p.length + rd hd 3) / (rd hd 3 + 1) = groups (U.par P.hd).f v.p.length := by rw [pr.2.2.1]; rfl
    have gQ : (v.q.length + rd hd 3) / (rd hd 3 + 1) = groups (U.par P.hd).f v.q.length := by rw [pr.2.2.1]; rfl
    have sp := symbols_spec O Md.P (dst := u) (f := (U.par P.hd).f) (y := ptZ Fields.P P.i) hv2.1 a4 ⟨gl.2.2.1, gl.2.2.2.1⟩ (by omega)
      (by omega) (by omega) (by omega)
    rw [ev, ← pr.2.2.1] at sp
    vc_step 2
    vc_call sp
    obtain ⟨k1, k2, k3⟩ := h_j_symbols
    rw [pr.2.2.1] at k1 k3
    have s2 := k1.1
    have sq := symbols_spec O Md.q (dst := u + lenP (groups (U.par P.hd).f v.p.length)) (f := (U.par P.hd).f) (y := ptZ Fields.q P.i)
      (hv2.2.keep k1.1 fun k _ _ => k1.2 k (by omega)) k2 ⟨gl.2.2.1, gl.2.2.2.1⟩ (by omega) (by omega) (by omega) (by omega)
    rw [ew, ← pr.2.2.1] at sq
    have e4 := ot_groups_le (f := (U.par P.hd).f) v.p.length
    have e2 : lenZ 16291530649 ((v.p.length + rd hd 3) / (rd hd 3 + 1)) = lenP (groups (rd hd 3) v.p.length) := lenZ_P _
    have e5 : lenZ 16291530649 ((v.p.length + rd hd 3) / (rd hd 3 + 1)) = lenP (groups (U.par P.hd).f v.p.length) := by rw [e2, pr.2.2.1]
    have e6 := ot_groups_le (f := (U.par P.hd).f) v.q.length
    vc_step 1
    obtain ⟨rfl, b1⟩ := h_j_bytes
    vc_step 1
    obtain ⟨rfl, b2⟩ := h_j_bytes
    rw [← e2, ← lz] at sq
    vc_call sq
    obtain ⟨m1, m2, m3⟩ := h_j_symbols
    rw [e2, pr.2.2.1] at m1 m3
    have ho : Has sx u (body (syms (U.par P.hd).f v P.i)) := by
      rw [syms_body]
      refine Has.append.2 ⟨k3.keep m1.1 fun k _ h2 => m1.2 k (.inl ?_), ?_⟩
      · rw [length_encZ, ot_length_tab] at h2; omega
      · rw [length_encZ, ot_length_tab, lz2]; exact m3
    have lo := lsb P.i
    vc
    rw [if_pos s1, g.f]
    refine ⟨fun n h => (m1.2 n (by omega)).trans ((k1.2 n (by omega)).trans (ft n h)), m1.1.trans (k1.1.trans a3), m2,
      fun n h1 h2 => (m1.2 n (by omega)).trans ((k1.2 n (by omega)).trans (fr n h1 h2)), ?_,
      ⟨hu ▸ ho, by omega⟩, ⟨by simp [r1], by simp [rd_wr, r1, r2], ?_, ?_, ?_⟩, ?_⟩
    · rw [← hy]; exact (tx.keep k1.1 fun k h1 _ => k1.2 k (by omega)).keep m1.1 fun k h1 _ => m1.2 k (by omega)
    · simp [rd_wr, r1]; omega
    · rw [(sl _).1]; simp [rd_wr, r1, gP]
    · rw [(sl _).2]; simp [rd_wr, r1, gQ]
    · omega
end Threshold.JPf
