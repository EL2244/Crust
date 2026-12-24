import CoordinatorProg.LineTell
/-! The entry l_load. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {op : Ops} {lot : Lot} {B : Ledger} {i : Place}

theorem half_spec {p : Nat} [FermatPrime p] (hp : Md p) {t own inp ix hd : Vec} {n s : Nat} {e : Place → List (Zp p)} (f : Fine lot) (h : Params lot.R i hd)
    (hn : n ≤ 32768 ∧ lenZ p n ≤ 98304) (st : t.size = lenZ p n ∧ Bnd t 256) (ho : own.toList = encZ (e i) ∧ (e i).length = n)
    (hi : ix.size = 1288 ∧ Bnd inp 256 ∧ inp.size < 2 ^ 40) (he : ∀ j ∈ lot.R.S, j ≠ i → (e j).length = n ∧ Has inp (rd ix (776 + j.val) + s) (encZ (e j))) :
    l_half.Does O [n, s, p] [t, own, inp, ix, hd] fun r _ => r ≤ 2 ∧ (r ≠ 0 ↔ FitAll (ptZ p) lot.R.f lot.R.S e 0 n) ∧
      (r ≠ 0 → (r = 1 ↔ t.toList = encZ (tab n (valAt (ptZ p) lot.R.S e)))) := by
  have G : Old lot.U (bareP lot i) := old_of f.ok.1 f.sorted (by rw [show (bareP lot i).hd.kind = .batch from f.ok.2.2.1]; decide)
  have sh := h.size
  have bh := h.bnd
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨s1, bt⟩ := st
  obtain ⟨i1, i2, i3⟩ := hi
  vc_start
  vc_call unpack_spec O hp (n := n) (l := e i) size_zeros (by rw [size_of_toList ho.1, length_encZ, ho.2]) (Nat.le_of_eq ho.2.symm) (ho.1 ▸ List.prefix_refl _) (by omega)
  vc_call fits_old O hp (U := lot.U) (P := bareP lot i) (e := e) h G (by decide) i1 i2 i3 size_zeros (by omega) (by
    rw [G.G]
    intro k hk
    by_cases c : (lot.U.par (bareP lot i).hd).S[k] = (bareP lot i).i
    · rw [if_pos ⟨rfl, c⟩, c]
      exact ⟨Nat.le_of_eq ho.2.symm, Nat.le_of_eq h_j_unpack.size.symm, fun t ht => h_j_unpack.get ht⟩
    · simp only [c, and_false, if_false, ite_self]
      exact ⟨Nat.le_of_eq (he _ (List.getElem_mem hk) c).1.symm, (he _ (List.getElem_mem hk) c).2⟩)
  rw [G.G, G.f] at h_j_fits
  obtain ⟨f1, f2, f3⟩ : ok = bit (FitAll (ptZ p) lot.R.f lot.R.S e 0 n) ∧ Bnd v' p ∧ (ok = 1 → IsV v' n (valAt (ptZ p) lot.R.S e)) := h_j_fits
  have v1 := IsV.of_bnd (p := p) sz_v' f2
  vc_call pack_spec O hp v1 size_zeros (by omega)
  have bb := packed_bnd h_j_pack
  vc_call same.spec O b' t (by omega) bb bt
  have := h_same ▸ bit_le
  have := f1 ▸ bit_le
  vc
  by_cases q : FitAll (ptZ p) lot.R.f lot.R.S e 0 n
  · rw [bit_pos q] at f1
    rw [← show b'.toList = encZ (tab n (valAt (ptZ p) lot.R.S e)) by
      rw [h_j_pack]; exact congrArg _ (tab_same fun k hk => by rw [(f3 f1).get hk, nat_val]), Array.toList_inj, f1]
    exact ⟨by omega, ⟨fun _ => q, fun _ => by omega⟩, fun _ => ⟨fun x => (bit_eq_one.1 (h_same.symm.trans (by omega))).symm, fun x => by rw [bit_pos x.symm] at h_same; omega⟩⟩
  · rw [f1, bit_neg q]
    exact ⟨by omega, ⟨fun x => by omega, fun x => absurd x q⟩, fun x => by omega⟩
attribute [local irreducible] strip in
theorem load_some (T : Tied O op) (z : Store) (pub sec inp msg priv coins : Vec) (k : Nat) (sum : Bytes) (r : BRep lot B pub) (ss : sec.size = 2 ^ 25)
    (bs : Bnd sec 256) (bi : Bnd inp 256) (em : msg.toList = k :: sum) (bm : Bnd msg 256) (bv : Bnd priv 256) (bc : Bnd coins 256) :
    l_load.Gives O [pub, sec, inp, msg, priv, coins] fun l => Out.Did z l
      [bit (Unloaded op lot B (lot.at k) inp.toList sum priv.toList coins.toList)] (·.1 = pub.toList) := by
  have f := r.fine
  obtain ⟨sp, bp⟩ := r.size
  obtain ⟨n1, n2, n3, n4, nd, -⟩ := f.nums
  have r0 := r.round.1
  have p7 := r.hd.1.par.2.2.2.2.2.2.1
  rw [rd_slice_lt (by omega)] at p7
  dsimp only [Nat.reduceAdd] at p7
  have sm : msg.size = sum.length + 1 := size_of_toList em
  have m0 : rd msg 0 = k := rd_of_toList em
  have off : ∀ (s : Vec) {p : Prop} {_ : Decidable p}, ¬ p → Out.Did z [.commit (pub.toList, s.toList), .reply (Lang.zeros 1).toList []] [bit p] (·.1 = pub.toList) :=
    fun s _ _ h => by rw [bit_neg h]; exact y_did rfl
  have inS : ∀ h : k < lot.R.places.length, (lot.at k ∈ lot.R.S ↔ k < lot.R.S.length) := fun h => by
    rw [(Pk.pos_iff f.ok.2.1 f.ok.1 ((y_at f).2 h)).1, (bk_at f h).2, (Pk.task_eq f.ok.2.1 f.ok.1).2.2.2.2.1]
  unfold Unloaded
  dsimp only
  rw [length_toList' (a := priv)]
  vc_start
  vc_step 1
  · vc
    exact off _ fun x => by have := (inS ((y_at f).1 (List.mem_append_left _ x.2.1))).1 x.2.1; omega
  have me := (inS (by omega)).2 (by omega)
  have ik := (bk_at f (k := k) (by omega)).2
  vc_step 1
  vc_call (head_spec O r (by omega) size_zeros)
  obtain ⟨⟨a1, -, -, -, a2⟩, -⟩ := h_l_head
  rw [show B.round = 20 by omega] at a2
  generalize lot.at k = i at *
  have bhd := a1.bnd
  obtain ⟨-, p2, p3, -, -, -, q7, -⟩ := a1.par
  have g1 : lot.lens.1 ≤ 1920 := groups_half n4 (by omega)
  have g2 : lot.lens.2 ≤ 32768 := groups_half n4 (by omega)
  vc_step 2
  obtain rfl : g = lot.lens.1 := by rw [hg]; try rw [p3]
                                    rfl
  obtain rfl : h = lot.lens.2 := by rw [hh]; try rw [p3]
                                    rfl
  vc_call (j_lenp.spec O _ (by omega))
  subst h_j_lenp
  have lp : lenP lot.lens.1 ≤ 8640 := by unfold lenP; omega
  vc_step 1
  · vc
    exact off _ fun ⟨_, _, _, x, _, _, v, _, _, v1, v2, _⟩ => by
      have := congrArg List.length v2
      rw [length_body, v1.1, v1.2, length_toList' (a := coins)] at this; omega
  vc_step 1
  have F := j_form.spec O lot.R i _ hd 0 lot.R.S.length lot.lens.1 lot.lens.2 1552 64 lot.R.S.length a1 f.sorted rfl (by omega) (.inr rfl) (by omega)
  rw [if_neg (by decide), show span lot.R 0 lot.R.S.length = lot.R.S by simp [span, Par.places]] at F
  rw [← q7] at F
  vc_call F
  rw [q7] at h_j_form
  have P : IsPlan (lot.spread i) pl := h_j_form
  vc_call (j_read.spec O _ _ pl inp size_zeros P bi)
  obtain ⟨-, c2, c3⟩ := h_j_read
  vc_step 1
  · vc
    exact off _ fun ⟨_, _, _, _, _, _, _, x, _⟩ => by rw [x, bit_pos (by simp)] at c2; omega
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (Classical.byContradiction fun x => hc (c2.trans (bit_neg x)))
  have L := c3 y ey
  have lj : ∀ j ∈ lot.R.S, j ≠ i → (y.1.x.prv.sym j).Len lot.lens := fun j a b => by
    have := (L.fits.2.2.2.2.1 j).2.2.2.1
    rwa [show (lot.spread i).sym j = lot.lens from if_pos (List.mem_filter.2 ⟨a, decide_eq_true b⟩)] at this
  simp only [ey, Option.some.injEq, exists_and_left, exists_eq_left']
  vc_step 1
  vc_call (tied_spec O T (B := B) (n := 19) a1 P L ⟨rfl, .inr rfl, by show _ < lot.R.S.length; omega⟩ ⟨Keyed.y64 (r.ths 19 (by omega)), Keyed.y64 (r.ths 20 (by omega))⟩)
  vc_step 1
  generalize lot.lens = n at *
  obtain ⟨g, h⟩ := n
  dsimp only at *
  have ed : (slice priv (64 * rd hd 7 - 64) (64 + lenP g + 3 * h)).toList = cut priv.toList (64 * (lot.R.S.length - 1)) (64 + (lenP g + 3 * h)) := by
    rw [toList_slice, q7, cut, Nat.mul_sub_one, Nat.add_assoc]
  have el := size_of_toList ed
  have es : (slice msg 1 64).toList = sum := by rw [toList_slice, em, List.drop_one, List.tail_cons, List.take_of_length_le (by omega)]
  generalize cut priv.toList (64 * (lot.R.S.length - 1)) (64 + (lenP g + 3 * h)) = ct at *
  have C := j_cover.spec O T (B.ths 20) i (some false) ct (splice sec 0 (slice priv (64 * rd hd 7 - 64) (64 + lenP g + 3 * h))) (slice msg 1 64) (slice hd 544 64) 0
    ⟨size_slice (by omega), bm.slice⟩ (Keyed.y64 a2) ⟨ed ▸ Has.splice (by omega), by omega⟩ (bs.splice bv.slice) (by rw [size_splice]; omega)
  rw [show wtByte (some false) = 0 from rfl, es, show xorB _ _ = strip op sum (B.ths 20) i false ct by rw [strip], ← el, sz_sec', ← p2] at C
  vc_call C
  obtain ⟨-, bt, d3, -⟩ := h_j_cover
  have ls := y_strip (o := op) (i := i) sum (B.ths 20) false ct
  generalize strip op sum (B.ths 20) i false ct = tx at *
  have st : sec.size = 2 ^ 25 := by omega
  have cs : ∀ a b, a + b ≤ tx.length → (slice sec a b).toList = cut tx a b := fun a b q => by rw [← d3.2, fc_cut _ q, Nat.zero_add, toList_slice]; rfl
  have e48 : slice sec 0 64 = Lang.zeros 64 ↔ tx.take 64 = Out.zeros 64 := by rw [← Array.toList_inj, cs _ _ (by omega), toList_zeros]; rfl
  have sc : coins.size = lenP g + 3 * h := by omega
  have ev : Rd.SegP coins 0 g 0 16291530649 ∧ Rd.SegQ coins (lenP g) h ↔ ∃ v : E2E.Vec, v.Len (g, h) ∧ body v = coins.toList := by
    refine ⟨fun ⟨⟨a, a1, a2, _⟩, b, b1, b2⟩ => ⟨⟨a, b⟩, ⟨a1, b1⟩, (Fm.has_all (has_append.2 ⟨a2, by rwa [length_encP, a1, Nat.zero_add]⟩)
      (by rw [List.length_append, length_encP, length_encQ, a1, b1, sc])).symm⟩, fun ⟨v, v1, v2⟩ => ?_⟩
    have q : Has coins 0 (encP v.p ++ encQ v.q) := Has.of_slice (n := coins.size) (by rw [slice_all rfl, ← v2]; rfl) (by omega)
    rw [has_append, length_encP, v1.1, Nat.zero_add] at q
    exact ⟨⟨_, v1.1, q.1, fun x _ => ⟨Nat.zero_le _, valP_lt x⟩⟩, _, v1.2, q.2⟩
  clear C F
  vc_step 1
  vc_call (j_okp.spec O _ _ _ _ (size_slice (by omega)) (by omega) bc.slice (by omega))
  vc_call (j_okq.spec O _ _ (size_slice (by omega)) (by omega) bc.slice)
  rw [bit_congr (Rd.segP_slice (by omega))] at h_j_okp
  rw [bit_congr (Rd.segQ_slice (by omega))] at h_j_okq
  subst h_l_tied h_same h_j_okp h_j_okq
  vc_step 1
  · vc
    simp only [Fm.bit_and, bit_eq_zero, and_assoc, e48, ev] at hc
    refine off _ ?_
    exact fun ⟨_, _, _, _, x1, x2, v, x3, x4, _⟩ => hc ⟨x2, x1, v, x3, x4⟩
  simp only [Fm.bit_and, bit_eq_zero, and_assoc, e48, ev, Classical.not_not] at hc
  obtain ⟨x2, x1, v, x3, x4⟩ := hc
  obtain ⟨e, he⟩ : ∃ e : Place → E2E.Vec, e = fun j => if j = i then v else y.1.x.prv.sym j := ⟨_, rfl⟩
  have ei : e i = v := by rw [he]; exact if_pos rfl
  have ot : ∀ j ∈ lot.R.S, j ≠ i → (e j).Len (g, h) ∧ HasV inp (rd ix (776 + j.val)) (e j) := fun j a b => by
    rw [show e j = y.1.x.prv.sym j by rw [he]; exact if_neg b]
    exact ⟨lj j a b, (L.parts j).2.2.2.1⟩
  have q : Has coins 0 (encP v.p ++ encQ v.q) := Has.of_slice (n := coins.size) (by rw [slice_all rfl, ← x4]; rfl) (by omega)
  rw [has_append, length_encP, x3.1, Nat.zero_add] at q
  have q1 := q.1.slice
  have q2 := q.2.slice
  rw [length_encP, x3.1] at q1
  rw [length_encQ, x3.2] at q2
  vc_step 1
  vc_call half_spec O Md.P (n := g) (e := fun j => (e j).p) f a1 ⟨by omega, by rw [lenZ_P]; omega⟩ ⟨by rw [lenZ_P]; exact size_slice (by omega), bt.slice⟩
    ⟨by rw [ei, encZ_P]; exact q1, by rw [ei]; exact x3.1⟩ ⟨L.size, bi, L.small⟩ fun j a b => ⟨(ot j a b).1.1, by rw [encZ_P]; exact (ot j a b).2.1⟩
  obtain ⟨u1, u2, u3⟩ := h_l_half
  vc_call half_spec O Md.q (n := h) (s := lenP g) (e := fun j => (e j).q) f a1 ⟨by omega, by rw [lenZ_Q]; omega⟩ ⟨by rw [lenZ_Q]; exact size_slice (by omega), bt.slice⟩
    ⟨by rw [ei, encZ_Q]; exact q2, by rw [ei]; exact x3.2⟩ ⟨L.size, bi, L.small⟩ fun j a b => ⟨(ot j a b).1.2, by
      have := (ot j a b).2.2; rw [(ot j a b).1.1] at this; rw [encZ_Q]; exact this⟩
  obtain ⟨w1, w2, w3⟩ := h_l_half
  rw [cs _ _ (by omega), encZ_P] at u3
  rw [cs _ _ (by omega), encZ_Q] at w3
  have sp' : tx.drop 64 = cut tx 64 (lenP g) ++ cut tx (64 + lenP g) (3 * h) := by
    rw [cut, cut, ← List.drop_drop, ← List.take_add, List.take_of_length_le (by rw [List.length_drop]; omega)]
  have fin : 2 ≤ a * b ↔ FitV lot.R.f lot.R.S e (g, h) ∧ tx.drop 64 ≠ body (valV lot.R.S e (g, h)) := by
    have m : 2 ≤ a * b ↔ (a ≠ 0 ∧ b ≠ 0) ∧ ¬ (a = 1 ∧ b = 1) := by
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> omega
    refine m.trans ((and_congr_right fun x => not_congr ((and_congr (u3 x.1) (w3 x.2)).trans ?_)).trans (and_congr_left' (and_congr u2 w2)))
    rw [sp']
    exact ⟨fun x => by rw [x.1, x.2]; rfl, fun x => List.append_inj x (by
      rw [← cs _ _ (by omega), length_toList', size_slice (by omega), length_encP]; simp [valV, tab])⟩
  have : a * b ≤ 2 * 2 := Nat.mul_le_mul u1 w1
  vc
  rw [tell_no, bit_congr (fin.trans ⟨fun x => ⟨by omega, me, by omega, by omega, x1, x2, v, x3, x4, he ▸ x⟩, fun ⟨_, _, _, _, _, _, v', y1, y2, x⟩ => by
    obtain rfl := body_inj y1 x3 (y2.trans x4.symm)
    exact he ▸ x⟩ : _ ↔ B.round = 20 ∧ i ∈ lot.R.S ∧ sum.length = 64 ∧ priv.size = 96 * (lot.R.S.length - 1) + 64 + (lenP g + 3 * h) ∧
      tx.take 64 = Out.zeros 64 ∧ Bound op lot B i 19 y ∧ ∃ v : E2E.Vec, v.Len (g, h) ∧ body v = coins.toList ∧
        FitV lot.R.f lot.R.S (fun j => if j = i then v else y.1.x.prv.sym j) (g, h) ∧
          tx.drop 64 ≠ body (valV lot.R.S (fun j => if j = i then v else y.1.x.prv.sym j) (g, h)))]
  exact y_did rfl
theorem line_load : ∀ O o, Tied O o → ∀ x (z : Store) r k s a t, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes r → k < 256 → IsBytes s → IsBytes a → IsBytes t →
    Out.Did z (marks O l_load [z.1, z.2, r, k :: s, a, t]) [bit (∃ y, x = some y ∧ Unloaded o y.1 y.2 (y.1.at k) r s a t)] (·.1 = z.1) := by
  intro O o T x z r k s a t g sz bz br hk bs ba bt
  have bm : Bnd (k :: s).toArray 256 := Bnd.toArray (by decide) (List.forall_mem_cons.2 ⟨hk, bs⟩)
  refine y_marks rfl ?_
  cases x with
  | none =>
    have p0 := y_zero (o := o) (z := z) g.2.2
    have sp : z.1.toArray.size = 2 ^ 19 := g.1
    have sm : (k :: s).toArray.size = s.length + 1 := rfl
    rw [bit_neg (by simp)]
    vc_start
    vc_step 1
    · vc; exact y_did rfl
    · omega
  | some x =>
    simp only [Option.some.injEq, exists_eq_left']
    exact load_some O T z _ _ r.toArray _ a.toArray t.toArray k s g sz (Bnd.toArray (by decide) bz) (Bnd.toArray (by decide) br) rfl bm
      (Bnd.toArray (by decide) ba) (Bnd.toArray (by decide) bt)
end Threshold.JPf.Ln
