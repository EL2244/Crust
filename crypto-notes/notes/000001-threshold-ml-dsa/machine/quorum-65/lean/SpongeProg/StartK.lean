import SpongeProg.Open
import MoulinProg.SStartK
/-! The start of a key generation. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
variable [Kit] (O : Oracle)

theorem kg_tail {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} {inp cs : Bytes} {msg priv hd kt tk : Vec} {w : Nat} (wl : w < 2 ^ 512)
    (g : Given W d d' i .keygen seed hedge ek ek' file x inp cs) (bm : Bnd msg 256) (m0 : Has msg 0 (ek i))
    (me : ∀ j, j < (W d).N → Has msg (1197 + 1184 * j) (ek j)) (bv : Bnd priv 256) (hv : priv.toList = secretOf (keyGen seed).2 hedge)
    (sh : hd.size = 608) (bh : Bnd hd 256)
    (p1 : rd hd 1 = 1 ∧ rd hd 2 = i.val ∧ rd hd 3 = (W d).f ∧ rd hd 4 = (W d).f ∧ rd hd 5 = 0 ∧ rd hd 6 = 0 ∧
      rd hd 7 = (W d).N ∧ rd hd 8 = 0 ∧ rd hd 9 = 1 ∧ rd hd 10 = (List.range (W d).N).idxOf i.val)
    (p2 : rd hd 11 = 0 ∧ rd hd 12 = 0) (p3 : Has hd 16 (List.range (W d).N)) (p4 : Has hd 336 (Moulin.head W d ++ [i.val]))
    (k1 : kt.size = 6560 ∧ Bnd kt 256) (tk1 : tk.toList = encTask (kgHead w d (W d).N) none) (tk2 : tk.size ≤ 4928) {r : RAns K × SP}
    (hr : r = hello o (setup W h) (d, i) (kgHead w d (W d).N) none (num (cs.drop 64)) (yAt cs 0)
      (keyGen seed).1 (keyGen seed).2 hedge (keyAt .keygen ek ek') file) :
    r.2.i = oldId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .keygen ek ek') file hd kt tk msg priv 1197 1197 := by
  obtain ⟨f1, f2, f3, f0, f4, f5, f6⟩ := fit_nums (h d)
  obtain ⟨g1, g2, g3⟩ := setup_f h d
  have e1 : r.2.p = (d.val, i) := by rw [hr]; rfl
  have e2 : r.2.hd = kgHead w d (W d).N := by rw [hr]; rfl
  have e3 : r.2.name = none := by rw [hr]; rfl
  have nw : decide ((kgHead w d (W d).N).kind = .reshare ∧ (d.val, i).1 = (kgHead w d (W d).N).newDesc) = false :=
    decide_eq_false fun z => nomatch z.1
  have e4 : r.2.i = oldId i := by rw [hr]; simp only [hello, nw]; rfl
  have lt : ∀ x ∈ List.range (W d).N, x < 128 := fun x hx => Nat.lt_of_lt_of_le (List.mem_range.1 hx) f4
  have ln : (toFin (List.range (W d).N)).length = (W d).N := by simp [toFin]
  have H : PA.HeadOk (setup W h) r.2.hd := by
    rw [e2]
    refine ⟨toFin_sorted List.pairwise_lt_range lt, fun j hj => (show j.val < ((setup W h).com d).N by rw [g2]; exact List.mem_range.1 ((mem_toFin lt).1 hj)), ?_, fun _ => ?_, nofun, nofun⟩
    · exact sizes_run h d nofun (ln.symm ▸ (h d).2.2.1 :)
    · refine (List.map_inj_right fun _ _ => Fin.ext).1 ?_
      show (toFin (List.range (W d).N)).map (·.val) = ((setup W h).com d).parties.map (·.val)
      rw [toFin_val lt, parties_val (by omega), g2]
  have nr : r.2.hd.kind ≠ .reshare := by rw [e2]; exact nofun
  have kk : r.2.hd.kind = .keygen := by rw [e2]; rfl
  have ok : TaskOk r.2.hd := by
    rw [e2]; exact ⟨(by decide : 0 < 256), (by decide : 0 < 256), wl, d.isLt, d.isLt, by show (toFin (List.range (W d).N)).length < 256; omega, nofun⟩
  have ad : Adm W (setup W h) r.2 := adm_of h e1 g.hi H ok (.inl ⟨nr, by rw [e2]; rfl, by rw [e2]; rfl,
    by rw [e2]; exact (mem_toFin lt).2 (List.mem_range.2 g.hi), e4⟩) (fun c => absurd kk c) (fun _ => ⟨e3, by rw [e2]; rfl⟩) fun c => absurd kk c
  have q1 : ((setup W h).par r.2.hd).places.map (·.val) = List.range (W d).N := by
    rw [places_val, if_neg nr, List.append_nil, e2]; exact toFin_val lt
  have lS := length_S (setup W h) r.2.hd
  have eW : r.2.hd.W = r.2.hd.S := W_eq (by rw [kk]; exact nofun)
  have sS : r.2.hd.S.length = (W d).N := by rw [e2]; exact ln
  have pS : ((setup W h).par r.2.hd).places = ((setup W h).par r.2.hd).S := by
    rw [Par.places, List.eq_nil_of_length_eq_zero (l := ((setup W h).par r.2.hd).N) (by rw [lS.2, if_neg nr, eW]; omega), List.append_nil]
  have kp : keyPlaces ((setup W h).par r.2.hd) r.2.i = ((setup W h).par r.2.hd).places.filter (· ≠ r.2.i) := by rw [pS, e2]; rfl
  have all : ∀ j ∈ ((setup W h).par r.2.hd).places, j ≠ r.2.i → j ∈ keyPlaces ((setup W h).par r.2.hd) r.2.i := fun j a b => by
    rw [kp]; exact List.mem_filter.2 ⟨a, decide_eq_true b⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := p1
  refine ⟨e4, ad, ⟨ad.me, sh, bh, ⟨by rw [a1, e2]; rfl, by rw [a2, e4]; rfl, by rw [a3, e2]; exact g1.symm, by rw [a4, e2]; exact g1.symm,
    by rw [a5, e2]; rfl, by rw [a6, e2]; rfl, by rw [a7, lS.1, eW, sS], by rw [a8, lS.2, if_neg nr, eW]; omega,
    by rw [a10, idxOf_val, q1, e4]; rfl⟩, q1.symm ▸ p3⟩, ⟨a9, p2⟩, by rw [e1, show (d.val, i).1 = d.val from rfl, ofNat_val]; exact p4,
    ⟨k1.1, k1.2, fun k e => by rw [e2] at e; cases e⟩,
    ⟨by rw [e2, e3]; exact tk1, tk2, Pf.bnd_of_bytes tk1 (encTask_bytes (e2 ▸ ok) _)⟩, ⟨g.hs, g.hh⟩,
    ⟨bm, g.he ▸ m0, by decide, by decide, fun j hj => ?_⟩, ⟨bv, none, by rw [hv]; exact (List.append_nil _).symm, .inr ⟨rfl, all, fun c => absurd kk c⟩⟩,
    fun z e => by rw [e1]; exact (g.hf z e).1, fun j a b c => absurd (all j a b) c, fun c => absurd kk c⟩
  rw [kp] at hj
  have jn : j.val < (W d).N := List.mem_range.1 (q1 ▸ List.mem_map.2 ⟨j, (List.mem_filter.1 hj).1, rfl⟩)
  have ka : keyAt .keygen ek ek' j = ek j.val := by
    rw [keyAt, if_pos ⟨⟨nofun, fun c => by omega⟩, nofun⟩, Nat.mod_eq_of_lt (by omega)]
  rw [ka, ekOff, if_neg (by omega)]
  exact ⟨(g.h1 _ jn).1, me _ jn⟩
theorem keygen_core {o : Ops} (T : Tied O o) (hN : Near O) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} (inp msg priv coins : Vec)
    (g : Given W d d' i .keygen seed hedge ek ek' file x inp.toList coins.toList) (a b : Nat)
    (hm : msg.toList = ek i ++ i.val :: comDescrOf W d ek) (hv : priv.toList = secretOf (keyGen seed).2 hedge) :
    j_keygene.Gives O [Lang.zeros a, Lang.zeros b, inp, msg, priv, coins]
      (Started W h o d d' i .keygen seed hedge ek ek' file a b inp.toList coins.toList) := by
  obtain ⟨f1, f2, f3, f0, f4, f5, f6⟩ := fit_nums (h d)
  have hi := g.hi
  have oe := g.h1 i hi
  obtain ⟨ro1, ro2, ro3⟩ := comDescr_at h g.h1
  have sm : msg.size = 1197 + 1184 * (W d).N := by rw [← length_toList', hm, List.length_append, List.length_cons, oe.1, ro1]; omega
  have bm : Bnd msg 256 := Pf.bnd_of_bytes hm (bytes_app oe.2 (bytes_cons (by omega) ro2))
  have all : Has msg 0 msg.toList := ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  rw [hm, Has.append, oe.1, show i.val :: comDescrOf W d ek = [i.val] ++ comDescrOf W d ek from rfl, Has.append] at all
  obtain ⟨m0, m1, m2⟩ := all
  obtain ⟨m3, m4⟩ := ro3 msg 1185 m2
  have r3 : rd msg 1184 = i.val := m1.get (k := 0) (by simp)
  have m5 := m3
  rw [head_eq, Has.append, length_le] at m5
  have r0 : rd msg 1193 = (W d).T := m5.2.get (k := 0) (by simp)
  have r1 : rd msg 1194 = 192 + (W d).f := m5.2.get (k := 1) (by simp)
  have r4 : rd msg 1196 = (W d).b := m5.2.get (k := 3) (by simp)
  have r5 : rd msg 1194 % 2 ^ 6 = (W d).f := by omega
  have r2 : rd msg 1195 = (W d).N := m5.2.get (k := 2) (by simp)
  have mh : (slice msg 1185 12).toList = Moulin.head W d := by have := m3.slice; rwa [length_head] at this
  have md : (slice msg 1185 8).toList = Moulin.le 8 d.val := by have := m5.1.slice; rwa [length_le] at this
  have sv : priv.size = 1248 := by rw [← length_toList', hv, (secret_parts g.hs.1 g.hh.1).1]
  have bv : Bnd priv 256 := Pf.bnd_of_bytes hv (bytes_app (bytes_app (Kem.bytes_take (Kem.dk_bytes g.hs.2) _)
    (Kem.bytes_drop (Kem.dk_bytes g.hs.2) _)) g.hh.2)
  have bc : Bnd coins 256 := Pf.bnd_of_bytes rfl g.bc
  have lt : ∀ x ∈ List.range (W d).N, x < 128 := fun x hx => Nat.lt_of_lt_of_le (List.mem_range.1 hx) f4
  obtain ⟨w, ew⟩ : ∃ w, w = Moulin.bound o (comDescrOf W d ek) := ⟨_, rfl⟩
  have wl : w < 2 ^ 512 := ew ▸ Sb.bound_lt o _
  have sr : (slice msg 1185 (12 + 1184 * (W d).N)).toList = comDescrOf W d ek := by have := m2.slice; rwa [ro1] at this
  have ln : (kgHead w d (W d).N).S.length = (W d).N := by simp [kgHead, toFin]
  vc_start
  vc_step 2
  · exact absurd (h_j_used.trans rd_zeros) hc
  clear hc h_j_used
  vc_step 2
  · have ne : inp.toList ≠ [] := fun c => by have := size_of_toList c; simp only [List.length_nil] at this; omega
    vc
    unfold Started
    rw [show taskOf .keygen i d d' (W d) (W d') file inp.toList _ = none from if_neg ne]
    exact idle_blank ..
  have ie : inp.toList = [] := List.eq_nil_of_length_eq_zero (by rw [length_toList']; omega)
  vc
  · rw [h_j_comok, bit_pos (by simp only [Nat.reduceAdd]; omega)] at hc; omega
  vc_for Fill set set₀ (fun k => k) k
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  have is := inv.is sz_set
  have bs : Bnd set 256 := is.bnd (by decide) fun k hk => by omega
  have es : (slice set 0 m).toList = List.range (W d).N := by
    rw [(is.slice (o := 0) (m := m) (by omega)).toList, hm, r2]; simp
  vc_call (j_partySlot.spec O _ (slice set 0 m) 0 (rd msg 1184) size_zeros (Bnd.zeros (by decide)) bs.slice
    ⟨Nat.le_trans size_slice_le (by omega), by decide⟩ (by rw [es, List.range_zero, List.map_nil, List.append_nil]; exact List.nodup_range))
  rw [es, List.range_zero, List.map_nil, List.append_nil, r3] at h_j_partySlot
  obtain ⟨u1, u2, u3, u4, u5⟩ := h_j_partySlot
  rw [if_pos (List.mem_range.2 hi)] at u5
  have pp : pos < 256 := by have := List.idxOf_le_length (a := i.val) (l := List.range (W d).N); rw [List.length_range] at this; omega
  vc
  obtain ⟨v1, v2, v3, v4⟩ := h_j_params
  have sl : (slice msg 1185 12).size = 12 := size_slice (by omega)
  have D1 : ∀ k, k < 336 → rd (wr (splice hd 336 (slice msg 1185 12)) 348 (rd msg 1184)) k = rd hd k := fun k hk => by
    rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
  have D2 : Has (wr (splice hd 336 (slice msg 1185 12)) 348 (rd msg 1184)) 336 (Moulin.head W d ++ [i.val]) := by
    rw [has_append, length_head]
    refine ⟨(mh ▸ Has.splice (a := hd) (o := 336) (b := slice msg 1185 12) (by omega)).keep size_wr fun k _ hk => rd_wr_ne (by
      rw [length_head] at hk; omega), has_iff.2 ⟨by simp only [size_wr, size_splice, List.length_singleton]; omega, fun k hk => ?_⟩⟩
    rw [show k = 0 by simpa using hk, rd_wr_same (by rw [size_splice]; omega), r3]; rfl
  have D3 : Bnd (wr (splice hd 336 (slice msg 1185 12)) 348 (rd msg 1184)) 256 := (v2.splice bm_0.slice).wr (bm_0 _)
  have D4 : (wr (splice hd 336 (slice msg 1185 12)) 348 (rd msg 1184)).size = 608 := by rw [size_wr, size_splice, v1]
  generalize wr (splice hd 336 (slice msg 1185 12)) 348 (rd msg 1184) = H at *
  have D5 : Has H 16 (List.range (W d).N) := has_move u3 (by rw [List.length_range]; omega) fun k hk => by
    rw [List.length_range] at hk; rw [D1 _ (by omega), v4 _ (by omega)]
  have D6 : rd H 11 = 0 ∧ rd H 12 = 0 := by
    rw [D1 11 (by omega), D1 12 (by omega), v4 11 (by omega), v4 12 (by omega), u4 11 (by omega), u4 12 (by omega), rd_zeros, rd_zeros]; exact ⟨rfl, rfl⟩
  rw [← D1 1 (by omega), ← D1 2 (by omega), ← D1 3 (by omega), ← D1 4 (by omega), ← D1 5 (by omega), ← D1 6 (by omega), ← D1 7 (by omega),
    ← D1 8 (by omega), ← D1 9 (by omega), ← D1 10 (by omega), r3, r5, hm, r2, u5] at v3
  have ok : TaskOk (kgHead w d (W d).N) := ⟨(by decide : 0 < 256), (by decide : 0 < 256), wl, d.isLt, d.isLt, by omega, nofun⟩
  have ts := task_spec O (kgHead w d (W d).N) none _ H (slice msg 1185 8) (slice msg 1185 8) (Lang.zeros 64) (Lang.zeros 6560) 0 rfl D4 D3
    ok (by omega) ⟨v3.2.2.2.2.1, v3.2.2.2.2.2.1⟩ ((toFin_val lt).symm ▸ D5) md md size_zeros size_zeros (.inl ⟨rfl, rfl, rfl⟩)
  rw [ln, ← r2, ← hm] at ts
  vc_call (show j_task.Does O [56, 0, m, 0] _ _ from ts)
  obtain ⟨x1, x2, x3⟩ := h_j_task
  rw [hm, r2] at x3
  vc_call (Sb.bound_spec O T (kgHead w d (W d).N) none (comDescrOf W d ek) _ (slice msg 1185 (12 + 1184 * m)) _ nofun ew (by rw [hm, r2]; exact sr)
    (by rw [size_slice (by omega)]; omega) x1 x2 x3)
  obtain ⟨x1, x2, x3⟩ := h_j_bound
  obtain ⟨y1, y2⟩ := kg_tail (o := o) h wl g bm_0 m0 m4 bv hv D4 D3 v3 D6 D5 D2 ⟨size_zeros, Bnd.zeros (by decide)⟩ x3
    (Nat.le_trans size_slice_le x2) rfl
  vc_call (open_spec O T hN W (setup W h) (d, i) (kgHead w d (W d).N) none seed hedge (keyAt .keygen ek ek') file a b 1197 1197 _ _ H _ _ msg priv coins _ rfl y2
    rfl rfl bc)
  have z := h_j_open.acts (e := .keygen) (by simp)
  obtain ⟨z1, z2, z3, -⟩ := h_j_open
  vc_step 1
  have l2 : load64_r = word hd 272 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  rw [← l2] at z z3
  have z4 : bit (n ≠ 0) * (104704 + load64_r) < 2 ^ 42 := by unfold bit; split <;> omega
  have z5 := z.1
  vc
  · unfold Started
    rw [show taskOf .keygen i d d' (W d) (W d') file inp.toList (Moulin.bound o (if Moulin.Entry.keygen = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) =
      some (kgHead w d (W d).N, none) from ew ▸ if_pos ie, g.he]
    rw [y1] at z
    simpa only [hspot, length_toList', List.nil_append, List.append_assoc, List.cons_append, reduceCtorEq, if_false] using z.2
theorem keygen_gives {o : Ops} (T : Tied O o) (hN : Near O) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .keygen seed hedge ek ek' file x inp coins)
    (a b : Nat) : j_keygene.Gives O [Lang.zeros a, Lang.zeros b, inp.toArray, (ek i ++ x.1).toArray,
      (secretOf (keyGen seed).2 hedge ++ x.2).toArray, coins.toArray] (Started W h o d d' i .keygen seed hedge ek ek' file a b inp coins) := by
  have hg := g.hg
  simp only [Moulin.given, Option.some.injEq] at hg
  subst hg
  exact keygen_core O T hN h inp.toArray _ _ coins.toArray g a b rfl (List.append_nil _)
end Threshold.JPf.Ora
