import Moulin.JCallD
/-! The reply to round 1. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP} {H : Hs} {s : RWorld K} {h : Nat} {e : Entry} {inp msg : Bytes}

theorem zip_find {α β : Type} (l : List α) (g : α → β) (p : α → Bool) :
    ((l.zip (l.map g)).find? fun x => p x.1).map (·.2) = (l.find? p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases c : p a <;> simp [List.find?_cons, c, ← ih]
theorem v_fetch (R : Par) (i : Place) (rid : Y) {pk : Place → Nat} {pk' : Place → Bytes} {rk : List (Place × Nat)} {rk' : List (Place × Bytes)}
    (h1 : ∀ j ∈ R.S, j ≠ i → At b (pk j) (pk' j)) (h2 : ∀ x ∈ rk, x.2 < b.1.vals.length) (h3 : rk.map (fun x => (x.1, b.1.val x.2)) = rk') :
    Val L Ω (RO.fetch R i rid pk rk) b (Spec.fetch (opsOf Ω E) R i rid pk' rk') := by
  unfold RO.fetch Spec.fetch
  dsimp only
  generalize hc : (List.flatMap _ rk ++ _ : List (Nat × Lab × Place × Place)) = cH
  generalize hd : (List.flatMap _ rk' ++ _ : List (Bytes × Lab × Place × Place)) = cB
  have lt : ∀ c ∈ cH, c.1 < b.1.vals.length := fun c hx => by
    rw [← hc] at hx
    rcases List.mem_append.1 hx with a | a
    · obtain ⟨x, x1, x2⟩ := List.mem_flatMap.1 a
      have : c.1 = x.2 := by
        rcases List.mem_append.1 x2 with y | y
        · obtain ⟨l, -, y⟩ := List.mem_flatMap.1 y
          simp only [List.mem_cons, List.not_mem_nil, or_false] at y
          rcases y with rfl | rfl <;> rfl
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 y; rfl
      exact this ▸ h2 x x1
    · split at a
      · obtain ⟨j, j1, rfl⟩ := List.mem_map.1 a
        exact (h1 j (List.mem_filter.1 j1).1 (of_decide_eq_true (List.mem_filter.1 j1).2)).lt
      · cases a
  have eq : cB = cH.map fun c => (b.1.val c.1, c.2) := by
    rw [← hc, ← hd, ← h3, List.map_append, List.flatMap_map, List.map_flatMap]
    congr 1
    · split
      · rw [List.map_map]
        exact List.map_congr_left fun j j1 => by
          simp only [Function.comp, (h1 j (List.mem_filter.1 j1).1 (of_decide_eq_true (List.mem_filter.1 j1).2)).val]
      · rfl
  subst eq
  let g := fun (m : Bool) (c : Nat × Lab × Place × Place) => (opsOf Ω E).ro (.key (b.1.val c.1)
    (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 m else .strm c.2.1 c.2.2.1 c.2.2.2 m))
  have key : ∀ m l a c, ((cH.zip (cH.map (g m))).find? fun x => x.1.2 = (l, a, c)).map (·.2) =
      ((cH.map fun c => (b.1.val c.1, c.2)).find? fun x => x.2 = (l, a, c)).map fun x =>
        (opsOf Ω E).ro (.key x.1 (if l = .late then .late rid a c m else .strm l a c m)) := fun m l a c => by
    rw [zip_find cH (g m) fun x => x.2 = (l, a, c), List.find?_map, Option.map_map]
    cases f : cH.find? fun x => x.2 = (l, a, c) with
    | none => rw [show cH.find? ((fun x => decide (x.2 = (l, a, c))) ∘ fun c => (b.1.val c.1, c.2)) = none from f]; rfl
    | some x =>
      rw [show cH.find? ((fun x => decide (x.2 = (l, a, c))) ∘ fun c => (b.1.val c.1, c.2)) = some x from f]
      have z : x.2 = (l, a, c) := of_decide_eq_true (List.find?_some (p := fun x : Nat × Lab × Place × Place => decide (x.2 = (l, a, c))) f)
      simp only [Option.map_some, Function.comp, g, z]
  refine (Yields.eachv (g := g false) cH fun c hx _ k => v_eval (E := E) ((At.of_lt (lt c hx)).ext k.ext) _).bindv fun b1 g1 =>
    (Yields.eachv (g := g true) cH fun c hx _ k => v_eval (E := E) ((At.of_lt (lt c hx)).ext (g1.trans k).ext) _).map ?_
  rintro _ _ _ rfl
  simp only [key]
  rfl

theorem ok_nodup {R : Par} (h : R.Ok) : R.places.Nodup := by
  have s : R.S.Nodup := h.S_sorted.imp fun c => Fin.ne_of_lt c
  by_cases c : R.kind = .reshare
  · refine List.nodup_append.2 ⟨s, (h.N_ok c).2.1.imp fun c => Fin.ne_of_lt c, fun x hx y hy d => ?_⟩
    have := h.S_old x hx; have := (h.N_ok c).2.2.1 y hy; rw [d] at *; omega
  · by_cases d : R.pk
    · exact (h.P_ok d).2.2.1.imp fun c => Fin.ne_of_lt c
    · rw [Par.places, h.N_nil c d, List.append_nil]; exact s
theorem map_idxOf {α β : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (f : Nat → β) : l.map (fun j => f (l.idxOf j)) = tab l.length f :=
  List.ext_getElem (by simp [tab]) fun n h1 h2 => by
    simp only [List.getElem_map, tab, List.getElem_range]
    rw [h.idxOf_getElem]
theorem join_msg (R : Par) (ω : Om) {i : Place} (h : i ∈ R.places) (J : Join) : ∃ m, ((alone R i).step ω .init (.join i J)).1 = .msg m := by
  have z : ¬ (([] : List Reply).length = (alone R i).stop i ∧ (alone R i).keeps i) := fun c => by
    have := c.1
    unfold Par.stop at this
    repeat' split at this
    all_goals simp at this
  simp only [Par.step]
  rw [if_pos ⟨h, by simp [alone], rfl⟩]
  unfold Par.emit
  dsimp only
  rw [if_neg z]
  exact ⟨_, rfl⟩

section
variable (o : Ops) (U : Setup) (P : SP) (cts : Place → Bytes)
/-- The pairwise keys after round 1. -/
noncomputable def newKeys : List (Place × Bytes) :=
  P.cts.map fun x => (x.1, pairKey o x.2.2 (bytesOf (K.dec P.dk (cts x.1))) P.i x.1
    (if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name)))
    (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))
noncomputable def pkUp (j : Place) : Bytes := (((newKeys o P cts).find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
noncomputable def rkUp (rid : Y) : List (Place × Bytes) :=
  (partners (U.par P.hd) P.i).map fun j => (j, derive o (pkUp o P cts j) (.run rid (lo P.i j) (hi P.i j)))
end
theorem partners_sub {R : Par} {i j : Place} (h : j ∈ partners R i) : j ∈ R.places ∧ j ≠ i := by
  have a := List.mem_filter.1 h
  refine ⟨?_, of_decide_eq_true a.2⟩
  have c := a.1
  split at c
  · exact c
  · refine S_sub' R ?_
    unfold Par.D at c
    split at c
    · exact c
    · exact List.mem_of_mem_take c
theorem y_keysUp (hI : SInv U P) (hB : Box U b (lift P H) P) (c1 : s.rids.length < L.n) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) :
    let o := opsOf Ω E; let nl := (U.par P.hd).places.map ns; let rid := pubH o (.rid P.hd P.name nl)
    Yields L Ω (keysUp U L.cap s (lift P H) ns cts rc) b fun u b' =>
      if ¬ (rc.length = (U.par P.hd).places.length ∧ rc[(U.par P.hd).places.idxOf P.i]? =
        some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧ ns P.i = P.nonce) then u = none
      else ∃ pk rk, u = some (rid, pubH o (.first rid nl rc), pk, rk) ∧ (∀ j ∈ (U.par P.hd).places, j ≠ P.i → At b' (pk j) (pkUp o P cts j)) ∧
        (∀ x ∈ rk, x.2 < b'.1.vals.length) ∧ rk.map (fun x => (x.1, b'.1.val x.2)) = rkUp o U P cts rid ∧
        ∃ x, look b'.1.ro (.pub (.rid P.hd P.name nl)) = some x ∧ x.y = rid := by
  intro o nl rid
  have ec : (lift P H).cts.map (fun x => cts x.1) = P.cts.map fun x => cts x.1 := by rw [← hB.cts.1, List.map_map]; rfl
  refine (Yields.eachv _ fun y _ _ _ => v_note y).bindv fun b1 g1 => (v_ro (E := E) _).bindv fun b2 g2 => ?_
  by_cases c : rc.length = (U.par P.hd).places.length ∧ rc[(U.par P.hd).places.idxOf P.i]? =
      some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧ ns P.i = P.nonce
  case neg => rw [if_pos (by rw [ec]; exact c)]; exact .ret (by rw [if_pos c])
  rw [if_neg (by rw [ec]; exact fun d => d c)]
  refine (y_hashP (E := E) _).bind ?_
  rintro _ b3 g3 ⟨rfl, hx⟩
  rw [if_neg fun d => Nat.not_le.2 c1 d.2]
  refine (v_hashP (E := E) _).bindv fun b4 g4 => (v_hashP (E := E) _).bindv fun b5 g5 => ?_
  have B := hB.grow ((((g1.trans g2).trans g3).trans g4).trans g5).ext
  obtain ⟨ek, hdk⟩ := B.dk
  refine (Yields.eachp (g := fun x : Place × Bytes × Nat => (x.1, pairKey o (b5.1.val x.2.2) (bytesOf (K.dec P.dk (cts x.1))) P.i x.1
      (if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name)))
      (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))) H.cts fun x hx b6 g6 =>
    (y_dec (g6.ext.keys _ _ hdk) _).bind fun y b7 g7 a =>
      (y_pair (E := E) ((At.of_lt (B.cts.2 x hx)).ext (g6.trans g7).ext) a _ _ _ _ _).map fun _ _ _ a => ⟨rfl, a⟩).bind ?_
  rintro new b6 g6 ⟨n1, n2⟩
  have n3 : new.map (fun y => (y.1, b6.1.val y.2)) = newKeys o P cts := by
    rw [n2, newKeys, ← B.cts.1, List.map_map]; rfl
  have kp : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → At b6 (((new.find? fun x => x.1 = j).map (·.2)).getD (H.pk j)) (pkUp o P cts j) := by
    intro j j1 j2
    rw [pkUp, ← n3, List.find?_map]
    cases f : new.find? fun x => x.1 = j with
    | some x =>
      rw [show new.find? ((fun x => decide (x.1 = j)) ∘ fun y => (y.1, b6.1.val y.2)) = some x from f]
      exact At.of_lt (n1 x (List.mem_of_find?_eq_some f))
    | none =>
      rw [show new.find? ((fun x => decide (x.1 = j)) ∘ fun y => (y.1, b6.1.val y.2)) = none from f]
      refine (B.pk j j1 j2 (.inr fun d => ?_)).ext g6.ext
      have z : new.map (·.1) = P.cts.map (·.1) := by
        have := congrArg (List.map Prod.fst) n3
        rw [newKeys, List.map_map, List.map_map] at this
        exact this
      rw [← hI.keyed, ← z] at d
      obtain ⟨y, y1, y2⟩ := List.mem_map.1 d
      exact List.find?_eq_none.1 f y y1 (decide_eq_true y2)
  refine (Yields.eachp (g := fun j => (j, derive o (pkUp o P cts j) (.run rid (lo P.i j) (hi P.i j)))) _ fun j hj b7 g7 =>
    (y_derive (E := E) ((kp j (partners_sub hj).1 (partners_sub hj).2).ext g7.ext) _).map fun _ _ _ a => ⟨rfl, a.1⟩).map ?_
  rintro rk b7 g7 ⟨r1, r2⟩
  rw [if_neg fun d => d c]
  obtain ⟨x, x1, x2⟩ := hx
  exact ⟨_, rk, rfl, fun j j1 j2 => (kp j j1 j2).ext g7.ext, r1, r2, x, (((g4.trans g5).trans g6).trans g7).ext.ro _ _ x1, x2⟩
theorem zipIdx_val {α : Type} (l : List Nat) (v : Nat → Bytes) (f : Bytes → Nat → α) :
    l.zipIdx.map (fun c => f (v c.1) c.2) = (l.map v).zipIdx.map fun c => f c.1 c.2 := by
  rw [List.zipIdx_map, List.map_map]; rfl
theorem y_binds (hB : Box U b (lift P H) P) (rid th : Y) {rk : List (Place × Nat)} {rk' : List (Place × Bytes)}
    (h2 : ∀ x ∈ rk, x.2 < b.1.vals.length) (h3 : rk.map (fun x => (x.1, b.1.val x.2)) = rk') :
    let o := opsOf Ω E
    let seeds := (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map fun c => derive o P.sv (.seed th P.i c)
    Yields L Ω (binds U (lift P H) rid th rk) b fun r b' => (∀ x ∈ r.1, x < b'.1.vals.length) ∧ r.1.map b'.1.val = seeds ∧
      r.2 = seeds.zipIdx.map (fun c => (o.ro (.key c.1 (.seedHash P.nonce P.i c.2))).take 192) ++
        (if P.hd.kind = .batch then rk' else []).map fun x => (o.ro (.key x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).take 192 := by
  intro o seeds
  refine (Yields.eachh _ fun c _ _ g => (y_derive (E := E) (hB.sv.ext g.ext) _).mono fun _ _ _ a => a.1).bind ?_
  rintro sd b1 g1 ⟨s1, s2⟩
  refine (Yields.eachv (g := fun c : Nat × Nat => (o.ro (.key (b1.1.val c.1) (.seedHash P.nonce P.i c.2))).take 192) _ fun c hc _ g =>
    (v_eval (E := E) ((At.of_lt (s1 _ (List.fst_mem_of_mem_zipIdx hc))).ext g.ext) _).mapv).bindv fun b2 g2 => ?_
  refine (Yields.eachv (g := fun x : Place × Nat => (o.ro (.key (b.1.val x.2) (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).take 192) _
    fun x hx _ g => (v_eval (E := E) ((At.of_lt (h2 x ?_)).ext ((g1.trans g2).trans g).ext) _).mapv).map ?_
  · split at hx
    · exact hx
    · cases hx
  rintro _ b3 g3 rfl
  refine ⟨fun x hx => (g2.trans g3).ext.lt (s1 x hx), (List.map_congr_left fun x hx => (g2.trans g3).ext.val (s1 x hx)).trans s2, ?_⟩
  show _ ++ _ = _
  rw [zipIdx_val sd b1.1.val fun k c => (o.ro (.key k (.seedHash P.nonce P.i c))).take 192, s2, ← h3]
  congr 1
  show List.map _ (if P.hd.kind = .batch then rk else []) = _
  split
  · rw [List.map_map]; rfl
  · rfl
theorem first_msg {o : Ops} {ns : Place → Y} {cts : Place → Bytes} {rc : List Y} {m : Msg}
    (c : ¬ ¬ (rc.length = (U.par P.hd).places.length ∧ rc[(U.par P.hd).places.idxOf P.i]? =
      some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧ ns P.i = P.nonce)) :
    let R := U.par P.hd; let rid := pubH o (.rid P.hd P.name (R.places.map ns)); let th := pubH o (.first rid (R.places.map ns) rc)
    let y := (alone R P.i).step P.ω P.t (.join P.i ⟨fun _ => true, Spec.fetch o R P.i rid (pkUp o P cts) (rkUp o U P cts rid), P.share⟩)
    let seeds := (if P.hd.kind = .batch ∧ P.i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed th P.i c)
    y.1 = .msg m → Spec.first o U P ns cts rc =
      (.msg m [] (seeds.zipIdx.map (fun c => (o.ro (.key c.1 (.seedHash P.nonce P.i c.2))).take 192) ++
        (if P.hd.kind = .batch then rkUp o U P cts rid else []).map fun x => (o.ro (.key x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).take 192),
      { P with pk := pkUp o P cts, rk := rkUp o U P cts rid, seeds := seeds, rid := some rid, rc := rc, th := th, round := 2, t := y.2 }, none) := by
  intro R rid th y seeds hm
  unfold Spec.first
  dsimp only
  rw [if_neg c]
  split
  · next m' e => cases e.symm.trans hm; rfl
  · next e => exact absurd hm (e m)
theorem does_first (hI : SInv U P) (hB : Box U b (lift P H) P) (h0 : P.rid = none) (hA : Approved s P) (c1 : s.rids.length < L.n)
    (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) (hn : (U.par P.hd).places.map ns = noncesIn U P.hd inp)
    (hl : 64 * (U.par P.hd).places.length ≤ inp.length) :
    Does L Ω (rfirst U L.cap s h (lift P H) ns cts rc) b (Mv (opsOf Ω E) U s h P .first inp msg) (Spec.first (opsOf Ω E) U P ns cts rc) := by
  refine (y_keysUp (E := E) hI hB c1 ns cts rc).bind fun u b1 g1 hu => ?_
  split at hu
  · next c => rw [show Spec.first (opsOf Ω E) U P ns cts rc = refuse P from if_pos c]; subst hu; exact does_refuse (hB.grow g1.ext) hA none
  next c =>
  obtain ⟨pk, rk, rfl, k1, k2, k3, x, x1, x2⟩ := hu
  have B := hB.grow g1.ext
  refine (y_binds (E := E) B _ _ k2 k3).bind ?_
  rintro ⟨sd, hs⟩ b2 g2 ⟨s1, s2, s3⟩
  dsimp only at s1 s2 s3
  refine (v_fetch (E := E) _ _ _ (fun j j1 j2 => (k1 j (S_sub' _ j1) j2).ext g2.ext) (fun y hy => g2.ext.lt (k2 y hy))
    ((List.map_congr_left fun y hy => by rw [g2.ext.val (k2 y hy)]).trans k3)).bindv fun b3 g3 => ?_
  have g := g2.trans g3
  obtain ⟨m, hm⟩ := join_msg (U.par P.hd) P.ω hI.me.1 ⟨fun _ => true, Spec.fetch (opsOf Ω E) (U.par P.hd) P.i
    (pubH (opsOf Ω E) (.rid P.hd P.name ((U.par P.hd).places.map ns))) (pkUp (opsOf Ω E) P cts)
    (rkUp (opsOf Ω E) U P cts (pubH (opsOf Ω E) (.rid P.hd P.name ((U.par P.hd).places.map ns)))), P.share⟩
  rw [← (hI.fresh h0).1] at hm
  subst s3
  rw [first_msg c hm]
  dsimp only [lift] at hm ⊢
  simp only [hm]
  refine .ret ⟨rfl, ?_⟩
  have B' := B.grow g.ext
  refine ⟨⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, B'.cts, B'.sv, fun d => absurd (show 3 ≤ 2 from d) (by decide),
      ⟨(List.map_congr_left fun y hy => by rw [g.ext.val (k2 y hy)]).trans k3, fun y hy => g.ext.lt (k2 y hy)⟩,
      ⟨(List.map_congr_left fun y hy => g3.ext.val (s1 y hy)).trans s2, fun y hy => g3.ext.lt (s1 y hy)⟩,
      fun j j1 j2 _ => (k1 j j1 j2).ext g.ext, B'.dk, B'.psk⟩, ⟨rfl, List.Subset.refl _, hA⟩, rfl, fun v _ => by simp [logOf, RWorld.put],
    ⟨?_, Nat.le_add_right .., Nat.le_add_right ..⟩, fun rid _ d => ⟨hl, ?_, x, hn ▸ g.ext.ro _ _ x1, x2.trans (Option.some.inj d)⟩⟩
  · show (if _ then _ else _ : List Y).length ≤ _
    split <;> simp
  · rw [← hn, List.getElem?_map, Basics.at_idxOf hI.me.1, ← (Classical.not_not.1 c).2.2]; rfl
end Threshold.Moulin
