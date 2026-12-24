import MoulinProg.SStartJ0
import MoulinProg.SReadA
import MoulinProg.OTags
/-! The start of a resharing at a new party. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

namespace Sj
theorem band {p q : Prop} {i : Decidable p} {j : Decidable q} : @bit p i &&& @bit q j = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem bit0 {p : Prop} {i : Decidable p} : @bit p i = 0 ↔ ¬ p := bit_eq_zero
theorem core {os : Ops} (T : Tied O os) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} (inp msg priv coins : Vec)
    (g : Given W d d' i .join seed hedge ek ek' file x inp.toList coins.toList) (a b : Nat)
    (lm : msg.toList = ek i ++ ([i.val] ++ comDescrOf W d ek ++ comDescrOf W d' ek')) (lp : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ []) :
    j_joine.Gives O [Lang.zeros a, Lang.zeros b, inp, msg, priv, coins] (Started W h os d d' i .join seed hedge ek ek' file a b inp.toList coins.toList) := by
  obtain ⟨f1, f2, f3, f4, -, f5, f6⟩ := h d
  obtain ⟨f1', f2', f3', f4', -, f5', f6'⟩ := h d'
  unfold Com.least at f3 f6 f3' f6'
  have hi := g.hi
  obtain ⟨r1, r2, r3⟩ := comDescr_at h g.h1
  obtain ⟨r1', r2', r3'⟩ := comDescr_at h g.h2
  have e0 := g.h1 _ hi
  have bM : Bnd msg 256 := Pf.bnd_of_bytes lm (bytes_app e0.2 (bytes_app (bytes_app (fun z hz => by rw [List.mem_singleton.1 hz]; omega) r2) r2'))
  have sm : msg.size = 1593 + 1568 * (W d).N + 1568 * (W d').N := by
    rw [← length_toList', lm]; simp only [List.length_append, e0.1, r1, r1', List.length_singleton]; omega
  have all : Has msg 0 (ek i ++ ([i.val] ++ comDescrOf W d ek ++ comDescrOf W d' ek')) := by
    rw [← lm]; exact ⟨by rw [length_toList']; omega, by rw [cut, List.drop_zero, List.take_length]⟩
  rw [has_append, has_append, has_append, e0.1, List.length_append, r1] at all
  obtain ⟨m0, ⟨mi, m1⟩, m2⟩ := all
  have m1 : Has msg 1569 (comDescrOf W d ek) := m1
  have m2 : Has msg (1581 + 1568 * (W d).N) (comDescrOf W d' ek') := by
    rw [show 1581 + 1568 * (W d).N = 0 + 1568 + ([i.val].length + (12 + 1568 * (W d).N)) by rw [List.length_singleton]; omega]; exact m2
  obtain ⟨w, ew0⟩ : ∃ w, w = Moulin.bound os (comDescrOf W d ek) := ⟨_, rfl⟩
  have wl : w < 2 ^ 512 := ew0 ▸ Sb.bound_lt os _
  have sro : (slice msg 1569 (12 + 1568 * (W d).N)).toList = comDescrOf W d ek := by have := m1.slice; rwa [r1] at this
  have vi : rd msg 1568 = i.val := (has_iff.1 mi).2 0 (Nat.zero_lt_succ _)
  have q1 := (r3 msg _ m1).1
  have q2 := (r3' msg _ m2).1
  have w1 := (has_iff.1 q1).2
  have w2 := (has_iff.1 q2).2
  rw [length_head] at w1 w2
  have vT : rd msg (1569 + 8) = (W d).T := w1 8 (by decide)
  have vf0 : rd msg (1569 + 9) = 192 + (W d).f := w1 9 (by decide)
  have vN0 : rd msg (1569 + 10) = (W d).N := w1 10 (by decide)
  have vb : rd msg (1569 + 11) = (W d).b := w1 11 (by decide)
  have vf : rd msg 1578 = 192 + (W d).f := vf0
  have vN : rd msg 1579 = (W d).N := vN0
  have v' : ∀ o, o = 1581 + 1568 * (W d).N → rd msg (o + 8) = (W d').T ∧ rd msg (o + 9) = 192 + (W d').f ∧ rd msg (o + 10) = (W d').N :=
    fun o e => e ▸ ⟨w2 8 (by decide), w2 9 (by decide), w2 10 (by decide)⟩
  have vb' : ∀ o, o = 1581 + 1568 * (W d).N → rd msg (o + 11) = (W d').b := fun o e => e ▸ w2 11 (by decide)
  have n1 := (has_append.1 (head_eq d ▸ q1)).1
  have n2 := (has_append.1 (head_eq d' ▸ q2)).1
  have md : (slice msg 1569 8).toList = Moulin.le 8 d.val := by have := n1.slice; rwa [length_le] at this
  have md' : (slice msg (1581 + 1568 * (W d).N) 8).toList = Moulin.le 8 d'.val := by have := n2.slice; rwa [length_le] at this
  have D1 : Num.le (slice msg 1569 8).toList 0 8 = d.val := (le_slice_zero (Nat.le_refl _)).trans ((Rd.has_le bM d.isLt).1 n1).2
  have D2 : Num.le (slice msg (1581 + 1568 * (W d).N) 8).toList 0 8 = d'.val := (le_slice_zero (Nat.le_refl _)).trans ((Rd.has_le bM d'.isLt).1 n2).2
  have mh : (slice msg 1569 12).toList = Moulin.head W d := by have := q1.slice; rwa [length_head] at this
  clear w1 w2 r3 r3' n1 n2 r2 r2' r1 r1' mi q1 q2
  have ld := Kem.length_dk g.hs.1
  have sp : priv.size = 1632 := by
    rw [← length_toList', lp, secretOf]; simp only [List.length_append, List.length_take, List.length_drop, ld, g.hh.1, List.length_nil]; omega
  have db := Kem.dk_bytes g.hs.2
  have bp : Bnd priv 256 := Pf.bnd_of_bytes lp (bytes_app (bytes_app (bytes_app (Kem.bytes_take db _) (Kem.bytes_drop db _)) g.hh.2) nofun)
  have bi : Bnd inp 256 := Pf.bnd_of_bytes rfl g.bi
  have bc : Bnd coins 256 := Pf.bnd_of_bytes rfl g.bc
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have si := setIs_iff (h d') inp.toList 8736
  clear ld db lm
  have tm : (192 + (W d').f) % 64 = (W d').f := by omega
  by_cases S : ¬ SetIs inp.toList (max (W d').T (2 * (W d').f + 1)) (W d').N 8736
  · have no : ∀ w, taskOf .join i.val d d' (W d) (W d') file inp.toList w = none := fun _ => by
      by_cases C : Cond (W d') d d' inp.toList
      · exact none2 (keyIn_none fun k kl e => S (si.2 ⟨C.1, by show (rest _).length = _; rw [← e]; exact (keyBytes_bytes k).2.1 kl⟩))
      · exact none1 C
    vc_start
    vc_step 2
    · exact absurd (h_j_used.trans rd_zeros) hc
    clear hc h_j_used
    vc
    all_goals first
      | exact refused no
      | omega
      | (exfalso; rw [h_j_set, h_j_quorum, (v' o (by omega)).1, (v' o (by omega)).2.1, (v' o (by omega)).2.2, tm, bit_neg S, Nat.and_zero] at hc; exact hc rfl)
  have S := Classical.not_not.1 S
  obtain ⟨so, sd⟩ := si.1 S
  have t1 := S.1
  have t2 := S.2.1
  rw [length_toList'] at t1
  rw [length_toList', gd] at t2
  have sl := sorted_len so.1 so.2.1
  have s4 := so.2.2.2
  rw [gd] at s4
  vc_start
  vc_step 2
  · exact absurd (h_j_used.trans rd_zeros) hc
  clear hc h_j_used
  vc
  · exfalso; omega
  · have := h_j_comok.trans (bit_pos (by omega))
    exfalso; omega
  · obtain ⟨u1, u2, u3⟩ := v' o (by omega)
    rw [h_j_comok, h_j_set, h_j_quorum, u1, u2, u3, tm, vb' o (by omega)] at hc
    simp only [band, bit0] at hc
    exact absurd ⟨⟨by omega, by omega⟩, S⟩ hc
  have eo : o = 1581 + 1568 * (W d).N := by omega
  obtain ⟨o1, o2, o3⟩ := v' o eo
  rw [← eo] at md' D2
  have es : (slice inp 68 m).toList = Moulin.setOf inp.toList := by rw [toList_slice, Moulin.setOf, gd, hm]
  have sr : (slice inp (68 + m) 8736).toList = rest inp.toList := by
    rw [toList_slice, List.take_of_length_le (by rw [hm, ← s4]; exact Nat.le_of_eq sd), hm, ← s4]; rfl
  have sr2 : rest inp.toList = (slice inp (68 + m) 2592).toList ++ (slice inp (2660 + m) 6144).toList := by
    rw [← sr, show 2660 + m = 68 + m + 2592 by omega]; exact toList_slice_add (n := 2592) (m := 6144)
  have z1 : (slice inp (68 + m) 2592).size = 2592 := size_slice (by omega)
  have z2 : (slice inp (2660 + m) 6144).size = 6144 := size_slice (by omega)
  have parts : ∀ k : Key, keyBytes k = rest inp.toList → k.pk = (slice inp (68 + m) 2592).toList ∧ encQ k.t = (slice inp (2660 + m) 6144).toList :=
    fun k e => List.append_inj (e.trans sr2) (by rw [(keyBytes_bytes k).2.2, length_toList', z1])
  vc_call (j_okq.spec O (slice inp (2660 + m) 6144) 2048 z2 (by decide) bi.slice)
  vc
  · rw [hok, h_j_okq, h_load64_0.1, h_load64.1, D1, D2] at hc
    simp only [band, bit0] at hc
    refine refused fun _ => ?_
    by_cases C : Cond (W d') d d' inp.toList
    · obtain ⟨-, c1, c2, c3, c4⟩ := C
      rw [gd] at c1 c2 c3
      refine none2 (keyIn_none fun k kl e => hc ⟨⟨by rw [c1, c2, c3]; rfl, c4⟩, k.t, kl, ?_⟩)
      rw [(parts k e).2]
      exact ⟨by rw [length_toList']; omega, by rw [cut, List.drop_zero, List.take_length]⟩
    · exact none1 C
  rw [hok, h_j_okq, h_load64_0.1, h_load64.1, D1, D2] at hc
  simp only [band, bit0, Classical.not_not] at hc
  obtain ⟨⟨c0, lt⟩, tl, ll, hl⟩ := hc
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, ← gd, ← gd, ← gd] at c0
  have C : Cond (W d') d d' inp.toList := ⟨so, c0.1.1, c0.1.2, c0.2, lt⟩
  have el : (slice inp (2660 + m) 6144).toList = encQ tl := by
    rw [← hl.2, cut, List.drop_zero, List.take_of_length_le (by rw [length_encQ, ll, length_toList', z2])]
  obtain ⟨ρ, eρ⟩ : ∃ ρ : Rho, (slice inp (68 + m) 32).toList = rhoBytes ρ := by
    have bb : ∀ z ∈ (slice inp (68 + m) 32).toList, z < 256 := fun _ hz => bi.slice.mem hz
    have a1 := Sb.num_lt bb
    have a2 := Sb.le_num bb
    rw [length_toList', size_slice (by omega)] at a1 a2
    exact ⟨⟨_, Nat.lt_of_lt_of_eq a1 (by decide)⟩, a2.symm⟩
  vc_call (pkof_spec O (k := ⟨ρ, tl⟩) size_zeros eρ el ll)
  have bk : Bnd pk 256 := Pf.bnd_of_bytes h_j_pkof fun z hz => (keyBytes_bytes ⟨ρ, tl⟩).1 z (List.mem_append_left _ hz)
  vc_step 2
  · vc
    rw [h_same] at hc
    simp only [bit0] at hc
    refine refused fun _ => none2 (keyIn_none fun k kl e => hc (Array.toList_inj.1 ?_))
    obtain ⟨p1, p2⟩ := parts k e
    obtain ⟨ρ', t'⟩ := k
    obtain rfl : t' = tl := encQ_inj (kl.trans ll.symm) (p2.trans el)
    have er : rhoBytes ρ = rhoBytes ρ' := by
      rw [← eρ, show (slice inp (68 + m) 32).toList = (slice inp (68 + m) 2592).toList.take 32 by rw [toList_slice, toList_slice, List.take_take]; rfl, ← p1, Key.pk_eq]
      exact List.take_left' (by simp [rhoBytes, tab])
    rw [h_j_pkof, ← p1]
    exact congrArg (Sig.Stock.pkEncode · (Key.t1 ⟨ρ, t'⟩)) er
  rw [h_same] at hc
  simp only [bit0, Classical.not_not] at hc
  have kb : keyBytes ⟨ρ, tl⟩ = rest inp.toList := by rw [sr2, ← hc, h_j_pkof, el]; rfl
  obtain ⟨k, ek0⟩ := keyIn_has (k := ⟨ρ, tl⟩) ll
  rw [kb] at ek0
  obtain ⟨kl, kr⟩ := keyIn_some ek0
  have nd : ((slice inp 68 m).toList ++ (List.range (rd msg 1579)).map (128 + ·)).Nodup := by
    rw [es]
    refine List.nodup_append.2 ⟨so.1.imp fun h => Nat.ne_of_lt h, (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega)), fun x hx z hz => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    have := so.2.1 x hx
    omega
  vc_step 1
  vc_call (j_partySlot.spec O _ (slice inp 68 m) (rd msg 1579) (128 + rd msg 1568) size_zeros (Bnd.zeros (by decide)) bi.slice
    ⟨Nat.le_trans size_slice_le (by omega), by omega⟩ nd)
  dsimp only at h_j_partySlot
  rw [es, vN, vi, if_pos (List.mem_append_right _ (List.mem_map.2 ⟨i.val, List.mem_range.2 hi, rfl⟩))] at h_j_partySlot
  obtain ⟨u1, u2, u3, u4, u5⟩ := h_j_partySlot
  have lL : (Moulin.setOf inp.toList ++ (List.range (W d).N).map (128 + ·)).length ≤ 256 := by
    rw [List.length_append, List.length_map, List.length_range]; omega
  have pl : pos < 256 := by
    rw [u5]; exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_append_right _ (List.mem_map.2 ⟨i.val, List.mem_range.2 hi, rfl⟩))) lL
  vc
  obtain ⟨v1, v2, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, v3⟩ := h_j_params
  have s11 : (slice msg 1569 12).size = 12 := size_slice (by omega)
  have kp : ∀ k, k < 336 → rd (wr (splice hd 336 (slice msg 1569 12)) 348 (rd msg 1568)) k = rd hd k := fun k hk => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  have gs : (wr (splice hd 336 (slice msg 1569 12)) 348 (rd msg 1568)).size = 608 := by rw [size_wr, size_splice, v1]
  have gb : Bnd (wr (splice hd 336 (slice msg 1569 12)) 348 (rd msg 1568)) 256 := (v2.splice bM.slice).wr (bM _)
  have gh : Has (wr (splice hd 336 (slice msg 1569 12)) 348 (rd msg 1568)) 336 (Moulin.head W d ++ [i.val]) := by
    refine has_append.2 ⟨mh ▸ (Has.splice (a := hd) (by omega)).keep size_wr fun k _ hk => rd_wr_ne (by rw [length_toList'] at hk; omega), ?_⟩
    rw [length_head]
    exact has_iff.2 ⟨by rw [gs]; simp, fun k hk => by
      obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      exact (rd_wr_same (by rw [size_splice]; omega)).trans vi⟩
  generalize wr (splice hd 336 (slice msg 1569 12)) 348 (rd msg 1568) = G at kp gs gb gh ⊢
  have p3 : Has G 16 (Moulin.setOf inp.toList ++ (List.range (W d).N).map (128 + ·)) :=
    u3.keep (by rw [gs, u1]) fun k h1 h2 => (kp k (by omega)).trans (v3 k (by omega))
  have vS : (task w d d' inp.toList k).S.map (·.val) = Moulin.setOf inp.toList := toFin_val fun x hx => Nat.lt_of_lt_of_le (so.2.1 x hx) f4'
  have lS : (task w d d' inp.toList k).S.length = m := (List.length_map _).trans (by omega)
  have tok : TaskOk (task w d d' inp.toList k) := ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, wl, d'.isLt, d.isLt, by omega,
    fun k' e => by cases e; exact kl⟩
  have TS := task_spec O (task w d d' inp.toList k) (some (yAt inp.toList 0)) (Lang.zeros 6464) G (slice msg o 8) (slice msg 1569 8) (slice inp 0 64)
    (slice inp (68 + m) 8736) 1 rfl gs gb tok (by omega) ⟨(kp 5 (by omega)).trans a5, (kp 6 (by omega)).trans a6⟩ (vS ▸ (has_append.1 p3).1) md' md
    (size_slice (by omega)) (size_slice (by omega)) (.inr ⟨rfl, _, k, rfl, Sb.bytesOf_yAt bi (by omega), rfl, sr.trans kr.symm⟩)
  rw [show [kindByte (task w d d' inp.toList k).kind, wByte (task w d d' inp.toList k), (task w d d' inp.toList k).S.length, 1] = [54, 0, m, 1] from
    congrArg (fun n => [54, 0, n, 1]) lS] at TS
  vc_call TS
  obtain ⟨w1, w2, w3⟩ := h_j_task
  vc_call (Sb.bound_spec O T (task w d d' inp.toList k) (some (yAt inp.toList 0)) (comDescrOf W d ek) _ (slice msg 1569 (o - 1569)) _ nofun ew0
    (by rw [show o - 1569 = 12 + 1568 * (W d).N by omega]; exact sro) (by rw [size_slice (by omega)]; omega) w1 w2 w3)
  obtain ⟨_, w2, w3⟩ := h_j_bound
  obtain ⟨e4, op⟩ := opening (o := os) (hd := G) (tk := slice tk 0 l) (per := num (coins.toList.drop 64)) (sd := yAt coins.toList 0) h wl g C kl bM m0 m1 m2 bp lp gs gb
    ⟨(kp 1 (by omega)).trans a1, (kp 2 (by omega)).trans (by omega), (kp 3 (by omega)).trans (by omega), (kp 4 (by omega)).trans (by omega),
      (kp 5 (by omega)).trans a5, (kp 6 (by omega)).trans a6, (kp 7 (by omega)).trans (by omega), (kp 8 (by omega)).trans (a8.trans vN),
      (kp 9 (by omega)).trans a9, (kp 10 (by omega)).trans (a10.trans u5)⟩ p3
    ⟨by rw [kp 11 (by omega), v3 11 (by omega), u4 11 (by omega), rd_zeros], by rw [kp 12 (by omega), v3 12 (by omega), u4 12 (by omega), rd_zeros]⟩
    gh (sr.trans kr.symm) w3 ⟨Nat.le_trans size_slice_le w2, Pf.bnd_of_bytes w3 (encTask_bytes tok _)⟩ rfl
  rw [← eo] at op
  vc_call (open_spec O T W (setup W h) (d, i) (task w d d' inp.toList k) (some (yAt inp.toList 0)) seed hedge (keyAt .join ek ek') file a b (o + 12) 1581
    (Lang.zeros a) (Lang.zeros b) G (slice inp (68 + m) 8736) (slice tk 0 l) msg priv coins _ rfl op rfl rfl bc)
  obtain ⟨y0, y4⟩ := h_j_open.acts (e := .join) (by simp)
  obtain ⟨y1, y2, y3, -⟩ := h_j_open
  vc_step 1
  have ew : load64_r_3 = word hd 272 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  have bl : load64_r_3 < 1099511627776 := by omega
  rw [← ew] at y0 y4
  vc
  · unfold Started
    rw [some1 ek0 C, g.he, if_neg (show ¬ Moulin.Entry.join = .leave from nofun), ← ew0]
    rw [e4] at y4
    dsimp only at y4 ⊢
    simp only [List.append_assoc, List.nil_append, List.cons_append] at y4 ⊢
    rw [hspot]
    split at y4
    · next z => rw [if_pos (by exact z)]; exact y4
    · next z => rw [if_neg (by exact z)]; exact y4
  all_goals first | omega | exact y0 | (rw [hspot]; exact y0) | (have := @bit_le (n ≠ 0) _; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ this) (by omega))
end Sj
theorem join_gives {o : Ops} (T : Tied O o) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .join seed hedge ek ek' file x inp coins)
    (a b : Nat) : j_joine.Gives O [Lang.zeros a, Lang.zeros b, inp.toArray, (ek i ++ x.1).toArray,
      (secretOf (Kem.keyGen seed).2 hedge ++ x.2).toArray, coins.toArray] (Started W h o d d' i .join seed hedge ek ek' file a b inp coins) := by
  obtain rfl := Option.some.inj g.hg
  exact Sj.core O T h inp.toArray _ _ coins.toArray g a b rfl rfl
end Threshold.JPf
