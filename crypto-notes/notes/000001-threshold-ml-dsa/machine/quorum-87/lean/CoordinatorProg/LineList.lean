import CoordinatorProg.LineCells
/-! The entry l_list. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}
variable {pub sec inp msg priv coins : Vec}

def Listing (pub : Vec) (r : Bytes) (l : Events) : Prop := ∃ s, l = [.commit (pub.toList, s), .reply r []]
theorem ls_all {l : List Place} {P : Place → Prop} : (∀ k, k < l.length → P l[k]!) ↔ ∀ i ∈ l, P i :=
  ⟨fun h i hi => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi; exact getElem!_pos l k hk ▸ h k hk,
    fun h k hk => getElem!_pos l k hk ▸ h _ (List.getElem_mem hk)⟩
theorem list_off (sp : pub.size = 2 ^ 19) (bp : Bnd pub 256) (si : inp.size = 2) (bi : Bnd inp 256) (h : rd pub 0 ≠ 19 ∨ 23766 ≤ rd inp 0 + 256 * rd inp 1 ∨
    msg.size ≠ 64 * rd pub 71 ∨ priv.size ≠ 64 * rd pub 71 ∨ coins.size ≠ 9 * rd pub 71) :
    l_list.Gives O [pub, sec, inp, msg, priv, coins] (Listing pub []) := by
  vc_start
  vc_step 3
  · vc; exact ⟨_, rfl⟩
  · omega
theorem list_on {m : Nat} [FermatPrime m] (T : Tied O o) (hm : Md m) (h : BRep c B pub) (e19 : B.round = 19) (ss : sec.size = 2 ^ 25 ∧ Bnd sec 256)
    (si : inp.size = 2) (bi : Bnd inp 256) {v d : Nat} (hv : rd inp 0 + 256 * rd inp 1 = v ∧ v < 23766)
    (hd' : (v < 1920 ∧ m = Fields.P ∧ d = 2) ∨ (1920 ≤ v ∧ m = Fields.q ∧ d = 3)) (hl : lenZ m d = 9)
    (h1 : msg.size = 64 * c.R.S.length ∧ Bnd msg 256) (h2 : priv.size = 64 * c.R.S.length ∧ Bnd priv 256) (h3 : coins.size = 9 * c.R.S.length ∧ Bnd coins 256)
    {e : Place → Option (List (Zp m))} {z : Place → Bytes}
    (hz : ∀ i, z i = (o.ro (.key (cut msg.toList (64 * c.R.S.idxOf i) 64) (.stream (B.ths 19) i false))).take (73 + (9 * v - 6 * (v / 23765))))
    (he : ∀ i, Got' (e i) d (xorB (cut coins.toList (9 * c.R.S.idxOf i) 9) ((z i).drop (64 + (9 * v - 6 * (v / 23765)))))) :
    l_list.Gives O [pub, sec, inp, msg, priv, coins]
      (Listing pub (if ∀ i ∈ c.R.S, (z i).take 64 = cut priv.toList (64 * c.R.S.idxOf i) 64 then offs' c (ptZ m) d e else [])) := by
  obtain ⟨sp, bp⟩ := h.size
  obtain ⟨n1, n2, n3, n4, -, lo, -⟩ := h.fine.nums
  have G := nt_old h.fine 0
  have ds : Distinct (ptZ m) c.R.S := G.dist hm
  have r0 := h.round.1
  have q7 : rd pub 71 = c.R.S.length := (rd_slice_lt (o := 64) (n := 608) (j := 7) (by omega)).symm.trans h.hd.1.par.2.2.2.2.2.2.1
  have ix : ∀ k, k < c.R.S.length → c.R.S.idxOf c.R.S[k]! = k := fun k hk => by rw [getElem!_pos c.R.S k hk]; exact ds.nodup.idxOf_getElem k hk
  have pv : ∀ i ∈ c.R.S, (ptZ m i).val = i.val + 1 := fun i hi => by
    have := lo i (List.mem_append_left _ hi)
    have := hm.lp_rng
    rw [ptZ, placePt, val_nat (by omega)]; omega
  have d3 : 2 ≤ d ∧ d ≤ 3 := by omega
  have wd : c.R.S.length * d ≤ 128 * 3 := Nat.mul_le_mul (by omega) d3.2
  obtain ⟨v1, v2⟩ := hv
  have s1 := h1.1; have s2 := h2.1; have s3 := h3.1
  vc_start
  vc_step 3
  · omega
  obtain rfl : w = c.R.S.length := by omega
  obtain rfl : u = v := by omega
  vc
  vc_call head_spec O h (by omega) size_zeros
  obtain ⟨⟨pr, -, -, -, th⟩, -⟩ := h_l_head
  have bh := pr.bnd
  have q3 := pr.par.2.2.1
  vc
  obtain ⟨rfl, rfl⟩ : n = d ∧ p = m := by
    rcases hd' with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · rw [hn, hp, bit_neg (by omega), if_pos a]; exact ⟨rfl, rfl⟩
    · rw [hn, hp, bit_pos a, if_neg (by omega)]; exact ⟨rfl, rfl⟩
  clear hd' hn hp hc
  vc_call cells_spec O T hm (e := e) h.fine pr (e19 ▸ th) size_zeros ss h1 h2 h3 (by omega) ⟨d3.2, hl⟩ (fun _ => rfl)
    fun k hk => by have := he c.R.S[k]!; rwa [hz, ix k hk] at this
  obtain ⟨c1, c2⟩ := h_l_cells
  replace c1 : r = bit (∀ i ∈ c.R.S, (z i).take 64 = cut priv.toList (64 * c.R.S.idxOf i) 64 ∧ (e i).isSome = true) :=
    c1.trans (bit_congr (Iff.trans (forall₂_congr fun k hk => by rw [hz, ix k hk]) ls_all))
  vc_split
  rotate_left
  · have := c1 ▸ bit_le
    vc
    · refine ⟨_, congrArg (fun x => [_, Ev.reply x []]) ?_⟩
      split
      · next a =>
        unfold offs'
        split
        · rw [if_neg fun b => hc_0 (c1.trans (bit_pos fun i hi => ⟨a i hi, b i hi⟩))]
        · rfl
      · rfl
    · omega
  have ok := bit_eq_one.1 (c1.symm.trans hc)
  rw [if_pos fun i hi => (ok i hi).1, offs']
  have PT := points_spec O hm (x := Lang.zeros c.R.S.length) (o := 0) pr (by rw [size_zeros]; omega) (by omega)
  rw [size_zeros, List.drop_zero, show c.R.places.take c.R.S.length = c.R.S from G.take] at PT
  vc_call PT
  have gr : Grid (slice a 0 (c.R.S.length * n)) c.R.S n fun i => (e i).getD [] := ⟨size_slice (by omega), fun y hy => by
    dsimp only
    rw [rd_slice_lt hy, Nat.zero_add, ← c2 hc (y / n) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)) (y % n) (Nat.mod_lt _ (by omega)), Nat.div_add_mod]⟩
  have SF := sift_spec O hm (d := c.R.f) (need := 2 * c.R.f + 1) ds (fun i hi q => by have := pv i hi; rw [q, Zp.val_zero] at this; omega) (by omega)
    (fun i hi => by obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 (ok i hi).2; rw [el]; exact ((he i).2 l el).1) (by omega) (by omega) h_j_points gr
  rw [← q3] at SF
  vc_call SF
  rw [q3] at h_r_sift
  obtain ⟨-, -, g1, g2, g3⟩ := h_r_sift
  vc
  · rw [g2.1 hc]; exact ⟨_, rfl⟩
  cases ed : decode (ptZ p) c.R.f (2 * c.R.f + 1) n c.R.S fun i => (e i).getD [] with
  | none => exact absurd (g2.2 ed) hc
  | some g =>
  dsimp only
  rw [if_pos fun i hi => (ok i hi).2]
  vc_for ∀ j, j < k → rd out j = bit (e c.R.S[j]! ≠ some (g (ptZ p c.R.S[j]!)))
  · nofun
  · have mem : c.R.S[k]! ∈ c.R.S := getElem!_pos c.R.S k hi_k ▸ List.getElem_mem hi_k
    have pk : rd hd (16 + k) = c.R.S[k]!.val := by
      rw [pr.at (k := k) (by omega), getElem!_pos c.R.S k hi_k]; exact congrArg Fin.val (List.getElem_append_left hi_k)
    vc
    intro j hj
    rw [rd_wr]
    split
    · next q =>
      obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 (ok _ mem).2
      have := (g3 g ed).2 _ mem
      rw [el, pv _ mem, ← pk] at this
      replace this : some l = some (g (ptZ p c.R.S[k]!)) ↔ ∃ t, t < (slice x' 0 r).size ∧ rd (slice x' 0 r) t = rd hd (16 + k) + 1 := by
        rw [Option.some.injEq, size_slice (by omega)]
        exact this.trans (exists_congr fun t => and_congr_right fun ht => by rw [rd_slice_lt ht, Nat.zero_add])
      rw [q.1, el, h_r_in]
      by_cases y : some l = some (g (ptZ p c.R.S[k]!))
      · rw [bit_pos (this.1 y), bit_neg fun n => n y]; rfl
      · rw [bit_neg fun n => y (this.2 n), bit_pos y]; rfl
    · exact inv j (by omega)
  · vc
    refine ⟨_, congrArg (fun x => [_, Ev.reply x []]) ?_⟩
    rw [toList_slice_map (by omega)]
    refine List.ext_getElem (by simp) fun j a b => ?_
    have lt : j < c.R.S.length := by simpa using a
    rw [List.getElem_map, List.getElem_map, List.getElem_range, Nat.zero_add, inv j lt, getElem!_pos c.R.S j lt]
    exact bit_inst
theorem ls_got {m n : Nat} [FermatPrime m] {enc : List (Zp m) → Bytes} (e : ∀ l, encZ l = enc l) (b : Bytes) :
    Got' (if h : ∃ x : List (Zp m), x.length = n ∧ enc x = b then some (choose h) else none) n b := by
  unfold Got'
  simp only [e]
  split
  · next h => exact ⟨fun _ => rfl, fun l q => by cases q; exact choose_spec h⟩
  · next h => exact ⟨fun q => absurd q h, nofun⟩
omit O in
theorem line_list : ∀ O o, Tied O o → ∀ x (z : Store) u s h t, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes s → IsBytes h → IsBytes t →
    Out.Did z (marks O l_list [z.1, z.2, Moulin.le 2 u, s, h, t]) (x.elim [] fun x => listed19 o x.1 x.2 (u % 2 ^ 16) s h t) (·.1 = z.1) := by
  intro O o T x z u s hs t h lz bz bs bh bt
  have bb := fun {l : Bytes} (h : IsBytes l) => Bnd.toArray (by decide) h
  suffices k : l_list.Gives O [z.1.toArray, z.2.toArray, (Moulin.le 2 u).toArray, s.toArray, hs.toArray, t.toArray]
      (Listing z.1.toArray (x.elim [] fun x => listed19 o x.1 x.2 (u % 2 ^ 16) s hs t)) by
    obtain ⟨b, e⟩ := Proc.Gives.marks (ins := [z.1, z.2, Moulin.le 2 u, s, hs, t]) rfl k
    rw [e]; exact bk_did rfl
  have eu : rd (Moulin.le 2 u).toArray 0 + 256 * rd (Moulin.le 2 u).toArray 1 = u % 2 ^ 16 := by
    show u / 256 ^ 0 % 256 + 256 * (u / 256 ^ 1 % 256) = _
    omega
  cases x with
  | none => exact list_off O (rep_none h).1 (rep_none h).2.1 rfl (bb (le_bytes 2 u)) (.inl (by rw [(rep_none h).2.2]; decide))
  | some x =>
    replace h : BRep x.1 x.2 z.1.toArray := h
    rw [Option.elim_some, listed19]
    by_cases g : x.2.round = 19 ∧ u % 2 ^ 16 < 23766 ∧ s.length = 64 * x.1.R.S.length ∧ hs.length = 64 * x.1.R.S.length ∧ t.length = 9 * x.1.R.S.length
    · obtain ⟨g1, g2, g3, g4, g5⟩ := g
      simp only [g1, g2, g3, g4, g5, true_and, ite_not]
      by_cases q : u % 2 ^ 16 < 1920
      · rw [if_pos q]
        exact list_on O T Md.P h g1 ⟨lz, bb bz⟩ rfl (bb (le_bytes 2 u)) ⟨eu, g2⟩ (.inl ⟨q, rfl, rfl⟩) (lenZ_P 2) ⟨g3, bb bs⟩ ⟨g4, bb bh⟩ ⟨g5, bb bt⟩
          (fun _ => rfl) fun _ => ls_got encZ_P _
      · rw [if_neg q]
        exact list_on O T Md.q h g1 ⟨lz, bb bz⟩ rfl (bb (le_bytes 2 u)) ⟨eu, g2⟩ (.inr ⟨by omega, rfl, rfl⟩) (lenZ_Q 3) ⟨g3, bb bs⟩ ⟨g4, bb bh⟩ ⟨g5, bb bt⟩
          (fun _ => rfl) fun _ => ls_got encZ_Q _
    · rw [if_pos fun y => g ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩]
      refine list_off O h.size.1 h.size.2 rfl (bb (le_bytes 2 u)) ?_
      rw [eu, h.round.1, (rd_slice_lt (o := 64) (n := 608) (j := 7) (by omega)).symm.trans h.hd.1.par.2.2.2.2.2.2.1]
      simp only [List.size_toArray]
      omega
end Threshold.JPf.Ln
