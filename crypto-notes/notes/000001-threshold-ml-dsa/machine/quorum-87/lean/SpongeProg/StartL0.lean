import SpongeProg.OpenA
import MoulinProg.SStartL0
import MoulinProg.SStartJ0
/-! The tasks of a resharing. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
variable [Kit]

theorem leave_tail {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} {inp msg priv coins hd tk : Vec} {w : Nat} (wl : w < 2 ^ 512)
    (g : Given W d d' i .leave seed hedge ek ek' (some y) x inp.toList coins.toList) (c : LeaveIs (W d) i d d' y inp.toList) (bm : Bnd msg 256)
    (m0 : Has msg 0 (ek i)) (mk : (slice msg 1632 8736).toList = keyBytes y.key) (mr : ∀ j, j < (W d').N → Has msg (10381 + 12 + 1568 * j) (ek' j))
    (bv : Bnd priv 256) (hv : priv.toList = secretOf (keyGen seed).2 hedge ++ fileSec W (d, i) y) (sh : hd.size = 608) (bh : Bnd hd 256)
    (p1 : rd hd 1 = 3 ∧ rd hd 2 = i.val ∧ rd hd 3 = (W d).f ∧ rd hd 4 = (W d').f ∧ rd hd 5 = 0 ∧ rd hd 6 = 0 ∧ rd hd 7 = (Moulin.setOf inp.toList).length ∧
      rd hd 8 = (W d').N ∧ rd hd 9 = 1 ∧ rd hd 10 = (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)).idxOf i.val)
    (p2 : rd hd 11 = 0 ∧ rd hd 12 = 0) (p3 : Has hd 16 (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)))
    (p4 : Has hd 336 (Moulin.head W (Fin.ofNat _ d.val) ++ [i.val]))
    (tk1 : tk.toList = encTask (leaveHead w d d' y inp.toList) (some y.name)) (tk2 : tk.size ≤ 6464) {r : RAns K × SP}
    (hr : r = hello o (setup W h) (d, i) (leaveHead w d d' y inp.toList) (some y.name) (num (coins.toList.drop 64)) (yAt coins.toList 0)
      (keyGen seed).1 (keyGen seed).2 hedge (keyAt .leave ek ek') (some y)) :
    r.2.i = oldId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .leave ek ek') (some y) hd (slice msg 1632 8736) tk msg priv 0 10393 := by
  have hy := (g.hf y rfl).1
  obtain ⟨⟨s1, s2, s3, s4⟩, me, -, -, -, dd, -⟩ := c
  obtain ⟨f1, f2, f3, f0, f4, _⟩ := fit_nums (h d)
  obtain ⟨_, _, _, _, f4', _⟩ := fit_nums (h d')
  obtain ⟨g1, g2, g3⟩ := setup_f h d
  obtain ⟨g1', g2', -⟩ := setup_f h d'
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (s2 x hx) f4
  have ln : (toFin (Moulin.setOf inp.toList)).length = (Moulin.setOf inp.toList).length := List.length_map _
  have sl := sorted_len s1 s2
  have e1 : r.2.p = (d.val, i) := by rw [hr]; rfl
  have e2 : r.2.hd = leaveHead w d d' y inp.toList := by rw [hr]; rfl
  have e3 : r.2.name = some y.name := by rw [hr]; rfl
  have nw : decide ((leaveHead w d d' y inp.toList).kind = .reshare ∧ (d.val, i).1 = (leaveHead w d d' y inp.toList).newDesc) = false :=
    decide_eq_false fun z => Nat.ne_of_lt dd z.2
  have e4 : r.2.i = oldId i := by rw [hr]; simp only [hello, nw]; rfl
  have e5 : r.2.i ∈ ((setup W h).par r.2.hd).S → r.2.share = y.share := fun m => by
    rw [e4, e2] at m; rw [hr]; simp only [hello, nw]; exact if_pos m
  generalize r.2 = P at *
  have kr : P.hd.kind = .reshare := by rw [e2]; rfl
  have H : PA.HeadOk (setup W h) P.hd := by
    rw [e2]
    refine ⟨toFin_sorted s1 lt, fun j hj => g2 ▸ s2 _ ((mem_toFin lt).1 hj), ?_, nofun, nofun, fun _ => Nat.ne_of_lt dd⟩
    exact sizes_run h d nofun (ln.symm ▸ s3 :)
  have ok : TaskOk P.hd := e2 ▸ leave_ok d d' wl hy.key (by omega)
  have ad := adm_of h e1 g.hi H ok (.inr (.inl ⟨kr, by rw [e2]; rfl, by rw [e2]; exact (mem_toFin lt).2 me, e4⟩))
    (fun _ => ⟨by rw [e3]; rfl, by rw [e2]; rfl⟩) (fun e => by rw [kr] at e; cases e) fun _ m => e5 m ▸ hy.share
  have eS : ((setup W h).par P.hd).S = (toFin (Moulin.setOf inp.toList)).map oldId := by rw [e2]; rfl
  have eN : ((setup W h).par P.hd).N = ((setup W h).com d').parties.map newId := by rw [e2]; rfl
  have mS : P.i ∈ ((setup W h).par P.hd).S := by rw [eS, e4]; exact mem_old.2 ((mem_toFin lt).2 me)
  have kp : keyPlaces ((setup W h).par P.hd) P.i = ((setup W h).par P.hd).N := by
    unfold keyPlaces; rw [show ((setup W h).par P.hd).kind = .reshare from kr]; exact if_pos mS
  have q1 : ((setup W h).par P.hd).places.map (·.val) = Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·) := by
    rw [places_val, if_pos kr, e2, ← g2']; exact congrArg (· ++ _) (toFin_val lt)
  have lS := length_S (setup W h) P.hd
  have kl := (keyBytes_bytes y.key).2.1 hy.key
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := p1
  refine ⟨e4, ad, ⟨ad.me, sh, bh, ⟨by rw [a1, e2]; rfl, by rw [a2, e4]; rfl, by rw [a3, ← g1, e2]; rfl, by rw [a4, ← g1', e2]; rfl, by rw [a5, e2]; rfl,
    by rw [a6, e2]; rfl, by rw [a7, eS, List.length_map, ln], by rw [a8, lS.2, if_pos kr, ← g2', e2]; rfl, by rw [a10, idxOf_val, q1, e4]; rfl⟩, q1.symm ▸ p3⟩,
    ⟨a9, p2⟩, by rw [e1]; exact p4, ⟨by rw [← length_toList', mk, kl], bm.slice, fun k e => by rw [e2] at e; cases e; exact mk⟩,
    ⟨by rw [e2, e3]; exact tk1, tk2, Pf.bnd_of_bytes tk1 (encTask_bytes (e2 ▸ ok) _)⟩, ⟨g.hs, g.hh⟩,
    ⟨bm, g.he ▸ m0, by decide, by decide, fun j hj => ?_⟩, ⟨bv, some y, by rw [e1]; exact hv, .inl rfl⟩,
    fun z e => by cases e; rw [e1]; exact hy, fun j hj ne nk => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  · rw [kp, eN] at hj
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    have lj : j'.val < (W d').N := by rw [← g2']; simpa [Cmt.parties] using hj'
    have v : (newId j').val = 128 + j'.val := rfl
    have ka : keyAt .leave ek ek' (newId j') = ek' j'.val := by
      rw [keyAt, if_neg fun z => z.2 rfl, v, show (128 + j'.val) % 128 = j'.val by omega]
    rw [ka, ekOff, v, if_pos (by omega), Nat.add_sub_cancel_left]
    exact ⟨(g.h2 _ lj).1, mr _ lj⟩
  · rw [kp] at nk
    have := (List.mem_append.1 hj).resolve_right nk
    rw [eS] at this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 this
    exact ⟨a, rfl, by rw [e1, show (d.val, i).1 = d.val from rfl, comAt_val]; exact s2 _ ((mem_toFin lt).1 ha),
      by rw [e1]; exact fun e => ne (by rw [e, e4])⟩
namespace Sj
open Threshold.JPf.Sj
theorem refused {W h o} {d d' : Num} {i seed hedge ek ek' file a b inp coins} (e : ∀ w, taskOf .join i.val d d' (W d) (W d') file inp w = none) :
    Started W h o d d' i .join seed hedge ek ek' file a b inp coins [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := by
  unfold Started
  rw [e]
  exact idle_blank _ _ _ a b
theorem opening {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {w : Nat} (wl : w < 2 ^ 512) {d d' : Num} {i : Fin 128} {seed hedge : Bytes} {ek ek' : Nat → Bytes}
    {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .join seed hedge ek ek' file x inp coins) {k : Key} {per : Nat} {sd : Y}
    (C : Cond (W d') d d' inp) (hk : k.t.length = 2048) {hd kt tk msg priv : Vec} (bm : Bnd msg 256) (m0 : Has msg 0 (ek i))
    (m1 : Has msg 1569 (comDescrOf W d ek)) (m2 : Has msg (1581 + 1568 * (W d).N) (comDescrOf W d' ek')) (bp : Bnd priv 256)
    (hp : priv.toList = secretOf (keyGen seed).2 hedge ++ []) (s1 : hd.size = 608) (s2 : Bnd hd 256)
    (s3 : rd hd 1 = 3 ∧ rd hd 2 = 128 + i.val ∧ rd hd 3 = (W d').f ∧ rd hd 4 = (W d).f ∧ rd hd 5 = 0 ∧ rd hd 6 = 0 ∧ rd hd 7 = (Moulin.setOf inp).length ∧
      rd hd 8 = (W d).N ∧ rd hd 9 = 1 ∧ rd hd 10 = (Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·)).idxOf (128 + i.val))
    (s4 : Has hd 16 (Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·))) (s5 : rd hd 11 = 0 ∧ rd hd 12 = 0)
    (s6 : Has hd 336 (Moulin.head W d ++ [i.val])) (k1 : kt.toList = keyBytes k) (t1 : tk.toList = encTask (task w d d' inp k) (some (yAt inp 0)))
    (t2 : tk.size ≤ 6464 ∧ Bnd tk 256) {r : RAns K × SP} (hr : r = hello o (setup W h) (d, i) (task w d d' inp k) (some (yAt inp 0)) per sd
      (keyGen seed).1 (keyGen seed).2 hedge (keyAt .join ek ek') file) :
    r.2.i = newId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .join ek ek') file hd kt tk msg priv (1581 + 1568 * (W d).N + 12) 1581 := by
  obtain ⟨⟨c1, c2, c3, c4⟩, -, -, -, lt⟩ := C
  obtain ⟨f1, f2, f3, f4, -⟩ := h d
  obtain ⟨f1', f2', f3', f4', -⟩ := h d'
  have Pi : r.2.i = newId i := by rw [hr]; exact if_pos (by simp [task])
  have Ph : r.2.hd = task w d d' inp k := by rw [hr]; rfl
  have Pp : r.2.p = (d.val, i) := by rw [hr]; rfl
  have Pn : r.2.name = some (yAt inp 0) := by rw [hr]; rfl
  have vS : (toFin (Moulin.setOf inp)).map (·.val) = Moulin.setOf inp := toFin_val fun x hx => by have := c2 x hx; omega
  have lS : (toFin (Moulin.setOf inp)).length = (Moulin.setOf inp).length := List.length_map _
  have l128 := sorted_len c1 c2
  obtain ⟨u1, u2, u3⟩ := setup_f h d
  obtain ⟨u1', u2', u3'⟩ := setup_f h d'
  have H : PA.HeadOk (setup W h) (task w d d' inp k) := ⟨(List.pairwise_map (f := Fin.val) (R := (· < ·)) (l := toFin (Moulin.setOf inp))).1 (by rw [vS]; exact c1),
    fun j hj => u2' ▸ c2 _ (vS ▸ List.mem_map_of_mem hj), sizes_run h d' nofun (lS.symm ▸ c3 :), nofun, nofun,
    fun _ => Nat.ne_of_lt lt⟩
  have ok : TaskOk (task w d d' inp k) := ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, wl, d'.isLt, d.isLt, by show (toFin (Moulin.setOf inp)).length < 256; omega,
    fun k' e => by cases e; exact hk⟩
  have notS : newId i ∉ ((setup W h).par (task w d d' inp k)).S := fun c => by
    have : 128 + i.val < 128 := (PA.par_ok H).S_old _ c
    omega
  have adm : Adm W (setup W h) r.2 := adm_of h Pp g.hi (Ph ▸ H) (Ph ▸ ok) (.inr (.inr ⟨by rw [Ph]; rfl, by rw [Ph]; rfl, Pi⟩))
    (fun _ => by rw [Ph, Pn]; exact ⟨rfl, rfl⟩) (fun c => by rw [Ph] at c; cases c) fun _ c => by rw [Ph, Pi] at c; exact absurd c notS
  have pv : ((setup W h).par (task w d d' inp k)).places.map (·.val) = Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·) := by
    rw [places_val, if_pos (show (task w d d' inp k).kind = .reshare from rfl)]
    exact congr (congrArg _ vS) (congrArg (fun n => (List.range n).map (128 + ·)) u2)
  have kp : keyPlaces ((setup W h).par (task w d d' inp k)) (newId i) = ((setup W h).par (task w d d' inp k)).places.filter (· ≠ newId i) := if_neg notS
  have all : ∀ j ∈ ((setup W h).par (task w d d' inp k)).places, j ≠ newId i → j ∈ keyPlaces ((setup W h).par (task w d d' inp k)) (newId i) :=
    fun j hj ne => kp ▸ List.mem_filter.2 ⟨hj, by simpa using ne⟩
  obtain ⟨n1, n2⟩ := length_S (setup W h) (task w d d' inp k)
  rw [W_eq (t := task w d d' inp k) nofun] at n1
  rw [if_pos (show (task w d d' inp k).kind = .reshare from rfl)] at n2
  have me := adm.me
  refine ⟨Pi, adm, ?_, ⟨s3.2.2.2.2.2.2.2.2.1, s5⟩, by rw [Pp, ofNat_val]; exact s6, ?_, by rw [Ph, Pn]; exact ⟨t1, t2⟩, ⟨g.hs, g.hh⟩, ?_, ?_,
    fun y e => Pp ▸ (g.hf y e).1, ?_, ?_⟩ <;> rw [Ph] at * <;> try rw [Pi] at *
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10⟩ := s3
    exact ⟨me, s1, s2, ⟨a1, a2, a3.trans u1'.symm, a4.trans u1.symm, a5, a6, a7.trans (lS.symm.trans n1.symm), a8.trans (u2.symm.trans n2.symm),
      by rw [a10, idxOf_val, pv]; rfl⟩, pv ▸ s4⟩
  · obtain ⟨b1, b2, -⟩ := keyBytes_bytes k
    exact ⟨by rw [← length_toList', k1, b2 hk], Pf.bnd_of_bytes k1 b1, fun k' e => by cases e; exact k1⟩
  · refine ⟨bm, g.he ▸ m0, by omega, by decide, fun j hj => ?_⟩
    have hv : j.val ∈ Moulin.setOf inp ++ (List.range (W d).N).map (128 + ·) := pv ▸ List.mem_map_of_mem (List.mem_filter.1 (kp ▸ hj)).1
    rcases List.mem_append.1 hv with c | c
    · have := c2 _ c
      have e : keyAt .join ek ek' j = ek' j.val := by rw [keyAt, if_neg (by simp; omega), Nat.mod_eq_of_lt (by omega)]
      rw [e, ekOff, if_neg (by omega)]
      exact ⟨(g.h2 _ this).1, ((comDescr_at h g.h2).2.2 msg _ m2).2 _ this⟩
    · obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
      have := List.mem_range.1 hz
      have e : keyAt .join ek ek' j = ek z := by rw [keyAt, if_pos (by simp; omega), show j.val % 128 = z by omega]
      rw [e, ekOff, if_pos (by omega), show j.val - 128 = z by omega]
      exact ⟨(g.h1 _ this).1, ((comDescr_at h g.h1).2.2 msg _ m1).2 _ this⟩
  · exact ⟨bp, none, hp, .inr ⟨rfl, all, fun _ => notS⟩⟩
  · exact fun j hj ne c => absurd (all j hj ne) c
  · exact fun _ c => absurd c notS
end Sj
end Threshold.JPf.Ora
