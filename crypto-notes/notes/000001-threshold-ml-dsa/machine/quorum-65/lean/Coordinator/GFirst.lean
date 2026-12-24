import Coordinator.GRun
/-! The first reply, and close. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem fs_call {U : Setup} {P : SP} {R : Par} (eR : U.par P.hd = R) (me : P.i = i) (a : i ∈ R.places) (kb : P.hd.kind = .batch) (z : P.cts = [] ∧ P.t = .init ∧
    P.dead = false ∧ P.rid = none) (ns : Place → Y) (hn : ns i = P.nonce) : let rc := R.places.map fun _ => (o.ro (.key [] (.rcpt (.cts []) []))).y
    let rid := pubH o (.rid P.hd P.name (R.places.map ns)); let th := pubH o (.first rid (R.places.map ns) rc)
    let rk := (partners R i).map fun j => (j, derive o (P.pk j) (.run rid (lo i j) (hi i j)))
    let sd := (if i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed th i c)
    ∃ (J : Join) (s : RunSt), J = ⟨fun _ => true, Spec.fetch o R i rid P.pk rk, P.share⟩ ∧ s.join i = some J ∧ s.tr i = [] ∧ s.dead i = false ∧
      call o U P .first (flatY (R.places.map ns) ++ flatY rc) [] = (.msg (R.send (view (alone R i).C P.ω i J) J.key i []) []
        (sd.zipIdx.map (fun c => (o.ro (.key c.1 (.seedHash P.nonce i c.2))).take 192) ++
          rk.map fun y => (o.ro (.key y.2 (.rkHash rid (lo i y.1) (hi i y.1)))).take 192),
        { P with rk := rk, seeds := sd, rid := some rid, rc := rc, th := th, round := 2, t := s }, none) := by
  intro rc rid th rk sd
  obtain ⟨z1, z2, z3, z4⟩ := z
  have l1 : (flatY (R.places.map ns)).length = 64 * R.places.length := by rw [len_flatY, List.length_map]
  have l3 : rc.length = R.places.length := List.length_map _
  have n1 : ∀ j ∈ R.places, yAt (flatY (R.places.map ns) ++ flatY rc) (64 * R.places.idxOf j) = ns j := fun j hj => by
    have := yAt_flat (R.places.map ns) [] (flatY rc) (k := R.places.idxOf j) (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hj)
    rw [getD_idx _ hj] at this
    simpa using this
  have r1 : (tab R.places.length fun k => yAt (flatY (R.places.map ns) ++ flatY rc) (64 * R.places.length + 1088 * 0 + 64 * k)) = rc := by
    conv => rhs; rw [← Hon.tab_getD rc (fun _ => 0), l3]
    refine List.map_congr_left fun k hk => ?_
    have := yAt_flat rc (flatY (R.places.map ns)) [] (k := k) (by rw [l3]; exact List.mem_range.1 hk)
    rwa [List.append_nil, l1] at this
  obtain ⟨s, st, t1⟩ := Hon.join_step R P.ω ⟨fun _ => true, Spec.fetch o R i rid P.pk rk, P.share⟩ a
  refine ⟨_, s, rfl, t1.1, t1.2.1, t1.2.2, ?_⟩
  unfold call
  simp only [z1, z3, z4, eR, List.length_nil, r1, Bool.false_eq_true, if_false, Option.isSome_none]
  rw [if_neg (by rw [List.length_append, l1, len_flatY, l3]; omega)]
  unfold Spec.first
  simp only [z1, z2, eR, me, kb, List.map_nil, List.find?_nil, Option.map_none, Option.getD_none, true_and, if_true, List.map_congr_left n1]
  rw [if_neg (not_not_intro ⟨l3, map_idxOf _ a, (n1 i a).trans hn⟩), st, z3]
theorem first_step (g : Ctx o x) (a : i ∈ x.c.R.places) (b : x.hon i) : ∃ t, Sat o x 2 i (proc o x 2 i) t := by
  obtain ⟨-, kb, pk, -, -, i17, -, -, -, -, np, -⟩ := g.par
  have kp : ∀ j, keyPlaces x.c.R j = [] := fun j => by unfold keyPlaces; rw [kb]
  have hd : (x.C.start o x.c.U i).2.hd = x.c.hd := g.hd
  have eR : x.c.U.par (x.C.start o x.c.U i).2.hd = x.c.R := by rw [hd]; rfl
  have ct : (x.C.start o x.c.U i).2.cts = [] := by rw [start_cts', g.hd, show x.c.U.par x.c.hd = x.c.R from rfl, kp]; rfl
  have m1 : yAt (x.msg o 1 i) 0 = (x.C.start o x.c.U i).2.nonce := by
    rw [show x.msg o 1 i = outOf (x.C.start o x.c.U i).1 from if_pos b, start_out]; exact yAt_bytes ..
  obtain ⟨J, s, j1, j2, j3, j4, e⟩ := fs_call (o := o) eR (g.start a) a (by rw [hd]; exact g.kind) ⟨ct, rfl, rfl, rfl⟩ (fun j => yAt (x.msg o 1 j) 0) m1
  have rl : (x.run o 1).2.2 = coordinatorFirst o x.c.U x.c.hd x.C.name (x.msg o 1) := rfl
  simp only [coordinatorFirst, show x.c.U.par x.c.hd = x.c.R from rfl, kp, List.map_nil, List.flatten_nil, List.append_nil] at rl
  have rs : x.rs o 2 = _ := congrArg (·.1) rl
  obtain ⟨p1, p2⟩ := took (o := o) (Nat.le_refl 1) ((g.hears 1 i).2 ((g.speaks 2 i).2 a)) b
  rw [rl] at p1 p2
  have p1 : proc o x 2 i = _ := p1.trans (congrArg (·.2.1) e)
  have p2 : x.msg o 2 i = _ := p2.trans (congrArg (outOf ·.1) e)
  have mt : partners x.c.R i = x.mates 2 i := by rw [g.mates, partners, if_pos (.inr pk)]; rfl
  have to : (runForm x.c.R 0 i).to = [] := fc_to pk a 0
  have fm : formAt x.c.R 2 i = runForm x.c.R 0 i := if_pos (by omega)
  rw [hd, show (x.C.start o x.c.U i).2.name = x.C.name from rfl, mt] at p1 p2
  have sl : (proc o x 2 i).seeds.length = x.c.seedNo i ∧ ∀ z ∈ (proc o x 2 i).seeds, Octs 64 z := by
    rw [p1]
    refine ⟨?_, fun z m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact octs_take _ _⟩
    rw [List.length_map, Lot.seedNo, np]
    split <;> rfl
  have ft := send_text g a (view (alone x.c.R i).C (x.C.start o x.c.U i).2.ω i J) J.key (tr := []) (by decide) nofun sl (tg := []) ⟨to.symm, nofun⟩
  dsimp only at ft
  have nc : x.c.nonce (x.ledger o 2) i = (x.C.start o x.c.U i).2.nonce := (getD_idx _ a _).trans m1
  have ns := (SR.send_seeds (R := x.c.R) (i := i) (v := view (alone x.c.R i).C (x.C.start o x.c.U i).2.ω i J) J.key []).resolve_right fun u => nomatch u.2.2.1
  rw [if_pos ns] at ft
  have out : x.msg o 2 i = Text.enc ⟨[], { x.c.R.send (view (alone x.c.R i).C (x.C.start o x.c.U i).2.ω i J) J.key i [] with seeds := [] }, []⟩ ++
      bindsOf o x.c (x.ledger o 2) i (proc o x 2 i).seeds (proc o x 2 i).rk := by
    rw [p2, bindsOf, nc, show (x.ledger o 2).rid = (x.rs o 2).rid from rfl, p1, rs]; rfl
  have rk : (proc o x 2 i).rk = (x.mates 2 i).map fun j => (j, derive o (x.key o i j) (.run (x.rs o 2).rid (lo i j) (hi i j))) := by rw [p1, rs]; rfl
  have eJ : J = ⟨fun _ => true, Spec.fetch o x.c.R i (x.rs o 2).rid (proc o x 2 i).pk (proc o x 2 i).rk, (proc o x 2 i).share⟩ := by
    rw [j1, p1, rs, hd, mt]; rfl
  have es : (proc o x 2 i).t = s ∧ (proc o x 2 i).ω = zeroOm ∧ (proc o x 2 i).share = J.key := by rw [j1, p1]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨_, by rw [p1], by rw [p1]; exact g.start a, by rw [p1, rs], by rw [p1]; rfl, by rw [p1]; rfl, by rw [p1], by rw [p1, rs], fm ▸ ft,
    by rw [fm, to]; rfl, (if_pos rfl).mpr out, ⟨rk, sl⟩, ?_, fun _ => ?_, fun z => absurd z (by decide), fun _ => ?_, nofun⟩
  · rw [Mixed.binds, out]
    refine List.drop_left' ?_
    rw [List.length_append, binds_len, sl.1, rk, List.length_map, (g.len ((g.speaks 2 i).2 a)).1, boundOf, if_neg (by decide), Nat.add_comm (x.c.seedNo i),
      Nat.add_sub_cancel]
  · rw [p1, rs]
    exact ⟨rfl, j4, by dsimp only; rw [j3]; rfl, rfl, J, j2, by rw [j1], fun z => absurd rfl z⟩
  · dsimp only
    rw [← eJ, es.1, es.2.1, es.2.2, j3]
    exact ⟨j2, rfl, rfl, rfl, rfl, (if_pos ns).symm⟩
theorem first_len (g : Ctx o x) (a : i ∈ x.c.R.places) (b : x.hon i) : (x.msg o 1 i).length = 64 := by
  have _ := a
  rw [show x.msg o 1 i = outOf (x.C.start o x.c.U i).1 from if_pos b, start_out, start_cts', g.hd, show x.c.U.par x.c.hd = x.c.R from rfl, keyPlaces, g.par.2.1]
  exact (List.length_append).trans (len_bytes _)
theorem Sat.shut {P : SP} (h3 : 3 ≤ n) (h : Sat o x n i P t) : Shut o x n i (x.msg o n) (x.rs o n).th false := by
  have e := h.out
  rw [if_neg (by omega), h.th] at e
  exact ⟨P, _, _, h.me, h.pk, by simpa only [Bool.false_eq_true, false_or] using e.1⟩
theorem Sat.close (g : Ctx o x) (h2 : 2 ≤ n) (a : i ∈ x.c.R.places) (b : x.hon i) (h : Sat o x n i (proc o x n i) t) : let d := x.told o n
    if n ≤ 17 then Shut o x 2 i d (x.rs o 2).rid true ∧ IsBytes (d i) ∧ 128 * (x.mates 2 i).length < (d i).length else d i = [] := by
  intro d
  have _ := a
  have e : d i = outOf (call o x.c.U (proc o x n i) .close [] []).1 := if_pos b
  generalize proc o x n i = P at h e
  unfold call at e
  rw [if_neg (by rw [h.alive]; nofun)] at e
  by_cases c : n ≤ 18
  case neg =>
    obtain ⟨-, cs, z, -⟩ := h.post (by omega)
    simp only [h.rid, z] at e
    rw [if_neg (by omega)]; exact e
  obtain ⟨c1, c2, c3, -⟩ := h.eng c
  have l := congrArg List.length c3
  rw [List.length_map, (g.keeps h2).2.2.1, Hon.SF.ltab] at l
  have mt : x.c.R.places.filter (· ≠ i) = x.mates 2 i := (g.mates 2 i).symm
  simp only [h.rid, c1, if_true, Spec.close, h.hd, h.me, g.kind, c2, l, show x.c.U.par x.c.hd = x.c.R from rfl, g.par.2.2.2.1, mt] at e
  split
  case isFalse => rw [if_pos (by simp; omega)] at e; exact e
  rw [if_neg (by simp; omega)] at e
  have k : ∀ z ∈ P.seeds ++ P.rk.map (·.2), IsBytes z := fun z m => (List.mem_append.1 m).elim (fun m => (h.run.2.2 z m).2) fun m => by
    rw [h.run.1, List.map_map] at m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact (octs_take _ _).2
  refine ⟨⟨P, _, _, h.me, h.pk, by simpa only [true_or, if_true] using e⟩, ?_, ?_⟩
  · rw [e]
    refine ib_app (ib_app (ib_flat fun y m => ?_) fun y m => ?_) (xor_bytes (ib_app (ib_app (fun y m => ?_) fun y m => ?_) ?_) (octs_take _ _).2)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (octs_take _ _).2
    · obtain ⟨u, m, q⟩ := List.mem_flatten.1 m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (octs_take _ _).2 y q
    · rw [List.eq_of_mem_replicate m]; decide
    · obtain ⟨u, m, q⟩ := List.mem_flatten.1 m; exact k u m y q
    · rw [show encM ({}, []) = [] by simp [encM, body, encP, encQ, Vec.nil]]; exact ib_nil
  · have := (sealed_parts (o := o) (P := P) (x.rs o 2).rid true (x.mates 2 i) (x.mates 2 i) ({}, []) (P.seeds ++ P.rk.map (·.2))).1
    rw [e, this, plain, List.length_append, List.length_append, List.length_replicate]
    omega
end Threshold.Moulin.Out.G
