import Moulin.JCallC
/-! The steps after the outputs: stored shares, key generation, key input. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP} {H : Hs} {s : RWorld K} {h : Nat} {e : Entry} {inp msg : Bytes}
  {rid : Y}

/-- Q is P with other public parts and outputs. -/
structure Kin (P Q : SP) : Prop where
  keys : SameKeys P Q
  rest : Q.round = P.round ∧ Q.sk = P.sk ∧ Q.phases = P.phases ∧ Q.psk = P.psk
theorem Kin.box (k : Kin P Q) (hB : Box U b (lift P H) P) : Box U b (lift Q H) Q := hB.alike k.keys k.rest.1 k.rest.2.1 k.rest.2.2.2
theorem Kin.appr (k : Kin P Q) (hA : Approved s P) : Approved s Q := by
  obtain ⟨e1, e2, -, -, -, -, -, -, -, -, e3⟩ := k.keys
  unfold Approved; rw [k.rest.2.2.1, e1, e2, e3]; exact hA
theorem Kin.who (k : Kin P Q) : Q.p = P.p ∧ Q.hd = P.hd ∧ Q.i = P.i ∧ Q.rid = P.rid :=
  have ⟨e1, e2, e3, _, _, _, _, _, _, e4, _⟩ := k.keys; ⟨e1, e2, e3, e4⟩
theorem Kin.sent (k : Kin P Q) (v : Vec) (x : Option Key) : Kin P { Q with sent := v, key := x } := ⟨k.keys, k.rest⟩
theorem does_go (k : Kin P Q) (hB : Box U b (lift P H) P) (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin) (hA : Approved s P) (th : Y) (nm : Tn)
    (y : Place → Vec) (m : Msg) :
    Does L Ω ((RO.tagsFor U (lift Q H) th nm y).bind fun tg => RO.emit U s h (lift Q H) rid (m, tg)) b (Mv (opsOf Ω E) U s h P e inp msg)
      (Spec.emit (opsOf Ω E) U Q (m, Spec.tagsFor (opsOf Ω E) U Q th nm y)) :=
  does_bind (v_tagsFor (E := E) ((k.box hB).keyed (by rw [k.who.2.2.2, hr]; rfl)) th nm y) fun _ g =>
    does_emit₀ ((k.box hB).grow g.ext) k.who hr he (k.appr hA) _

theorem mem_parties {c : Cmt} {j : Fin 128} : j ∈ c.parties ↔ j.val < c.N := by simp [Cmt.parties]
/-- The keys in a stored share are keys toward other places of the run. -/
theorem file_places (hI : SInv U P) (hk : (U.par P.hd).keeps P.i) (hb : P.hd.kind ≠ .batch) (j : Fin 128) (h1 : j.val < (U.com P.p.1).N)
    (h2 : j ≠ P.p.2) : let x := if P.hd.kind = .reshare then oldId j + 128 else oldId j
    x ∈ (U.par P.hd).places ∧ x ≠ P.i := by
  obtain ⟨m1, m2, -⟩ := hI.me
  have w : P.hd.W = P.hd.S := if_neg fun c => hb c.1
  by_cases c : P.hd.kind = .reshare
  · have n : (U.par P.hd).N = (U.com P.hd.newDesc).parties.map newId := if_pos c
    have a : P.i ∈ (U.par P.hd).N := (List.mem_append.1 m1).resolve_left (hk.1.resolve_left fun d => d c)
    rw [n] at a
    obtain ⟨j0, -, a⟩ := List.mem_map.1 a
    have p : partyAt P.hd P.i = (P.hd.newDesc, j0) := by
      rw [← a]; unfold partyAt; rw [dif_neg (by simp [newId])]; simp [newId]
    have x : oldId j + 128 = newId j := Fin.ext (by have := j.isLt; simp only [Fin.val_add, oldId, newId]; show (j.val + 128) % 256 = _; omega)
    rw [← m2, p] at h1 h2
    rw [if_pos c, x]
    refine ⟨N_sub' _ (n ▸ List.mem_map_of_mem (mem_parties.2 h1)), fun d => h2 ?_⟩
    rw [← a] at d
    exact Fin.ext (by have := congrArg Fin.val d; simp only [newId] at this; show j.val = j0.val; omega)
  · have g : P.hd.kind = .keygen := by cases d : P.hd.kind <;> simp_all
    have n : (U.par P.hd).N = [] := by show (if _ then _ else _) = _; rw [if_neg c, w]; simp
    have z : (U.par P.hd).S = (U.com P.hd.desc).parties.map oldId := by show P.hd.W.map oldId = _; rw [w, hI.task.2.2.2 g]
    have a : P.i ∈ (U.par P.hd).S := by simpa [Par.places, n] using m1
    rw [z] at a
    obtain ⟨j0, -, a⟩ := List.mem_map.1 a
    have p : partyAt P.hd P.i = (P.hd.desc, j0) := by
      rw [← a]; unfold partyAt; rw [dif_pos (show (oldId j0).val < 128 from j0.isLt)]; rfl
    rw [← m2, p] at h1 h2
    rw [if_neg c]
    refine ⟨S_sub' _ (z ▸ List.mem_map_of_mem (mem_parties.2 h1)), fun d => h2 ?_⟩
    rw [← a] at d
    exact Fin.ext (congrArg (·.val) d :)

theorem does_write (hI : SInv U P) (hk : (U.par P.hd).keeps P.i) (hb : P.hd.kind ≠ .batch) (k : Kin P Q) (hB : Box U b (lift P H) P)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin) (hA : Approved s P) (key : Key) (d : Vec) :
    Does L Ω (rwrite U s h (lift Q H) rid key d) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.write (opsOf Ω E) U Q key d) := by
  obtain ⟨q1, q2, q3, q4⟩ := k.who
  have kq := (k.box hB).keyed (by rw [q4, hr]; rfl)
  refine does_bind (v_tagsFor (E := E) kq _ _ _) fun b1 g => ?_
  have k' := k.sent .nil (some key)
  refine does_emit (hs := []) ((k'.box hB).grow g.ext) k'.who hr he (k'.appr hA) _ nofun rfl _ ⟨rfl, rfl, rfl, rfl⟩
    ⟨by rw [← q1, ← q2]; rfl, _, by rw [← q1]; rfl, ⟨rfl, rfl, rfl⟩, fun j h1 h2 => ?_⟩ ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  have f := file_places hI hk hb j h1 h2
  rw [← q2, ← q3] at f
  have a := (kq.grow g) _ f.1 f.2
  show At b1 (if Q.hd.kind = .reshare then _ else _) (if Q.hd.kind = .reshare then _ else _)
  by_cases c : Q.hd.kind = .reshare
  · rw [if_pos c, if_pos c]; rwa [if_pos c] at a
  · rw [if_neg c, if_neg c]; rwa [if_neg c] at a
theorem does_passed (hI : SInv U P) (hk : (U.par P.hd).keeps P.i) (k : Kin P Q) (hB : Box U b (lift P H) P)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin) (hA : Approved s P) (h0 : P.cs = none) (h1 : Q.cs.isSome)
    (c2 : s.blocks + 8 ≤ 8 * L.n) (c3 : P.hd.kind = .keygen → s.kgs.length < L.g) (cs : List Common) (first : Vec) :
    Does L Ω (rpassed U L.cap E s h (lift Q H) rid cs first) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.passed (opsOf Ω E) U Q cs first) := by
  have q2 := k.who.2.1
  unfold rpassed Spec.passed
  cases c : P.hd.kind with
  | keygen =>
    have c' : Q.hd.kind = .keygen := q2 ▸ c
    have c'' : (lift Q H).hd.kind = .keygen := c'
    have k' := k.sent first Q.key
    simp only [c', c'']
    rw [if_neg fun d => Nat.not_le.2 (c3 c) d.2]
    refine does_emit (hs := []) (k'.box hB) k'.who hr he (k'.appr hA) _ nofun rfl none ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨Nat.le_add_right .., ?_⟩
    refine Nat.le_trans (m := s.kgs.length + 1) ?_ (Nat.le_of_eq (congrArg _ (if_pos ⟨c, h0, h1⟩).symm))
    show (if _ then _ else _ : List Y).length ≤ _
    split <;> simp
  | batch =>
    have c' : Q.hd.kind = .batch := q2 ▸ c
    have c'' : (lift Q H).hd.kind = .batch := c'
    have K8 : Q.hd.K / 4 ≤ 8 := by
      have : P.hd.K = 32 := (hI.ok.K_ok c).1
      rw [q2, this]
    have k' := k.sent (form E Q.out Q.share.sec (.load (rhoAt Q.hd.kh) Q.hd.K)) Q.key
    simp only [c', c'']
    rw [if_neg fun d => Nat.not_lt.2 (Nat.le_trans (Nat.add_le_add_left K8 _) c2) d.2]
    refine does_bind (v_tagsFor (E := E) ((k.box hB).keyed (by rw [k.who.2.2.2, hr]; rfl)) _ _ _) fun b1 g => ?_
    refine does_emit (hs := []) ((k'.box hB).grow g.ext) k'.who hr he (k'.appr hA) _ nofun rfl none ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨?_, Nat.le_add_right ..⟩
    show (if _ then _ else s.blocks + Q.hd.K / 4) ≤ _
    split
    · exact Nat.le_add_right ..
    · exact Nat.add_le_add_left K8 _
  | reshare =>
    have c' : Q.hd.kind = .reshare := q2 ▸ c
    have c'' : (lift Q H).hd.kind = .reshare := c'
    obtain ⟨key, e1⟩ := Option.isSome_iff_exists.1 (hI.task.1 (by rw [c]; nofun)).1
    have e2 : Q.hd.kh = some key := q2 ▸ e1
    have e3 : (lift Q H).hd.kh = some key := e2
    simp only [c', c'', e2, e3]
    exact does_write hI hk (by rw [c]; nofun) k hB hr he hA _ _
theorem does_last (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (h2 : 2 ≤ P.round) (hA : Approved s P) (hk : P.key.isSome) (x : RReply)
    (sum : Bytes) (rc : List Y) :
    Does L Ω (rlast U s h (lift P H) x sum rc) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.last (opsOf Ω E) U P x sum rc) := by
  refine does_receive hB h2 hA x sum rc fun _ _ b1 g1 => does_echoIn (hB.grow g1.ext) hr hA _ _ _ _ x fun _ b2 g2 => ?_
  obtain ⟨k, e1⟩ := Option.isSome_iff_exists.1 hk
  have e2 : (lift P H).key = some k := e1
  simp only [e1, e2]
  have k' : Kin P { P with dead := true } := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have m := mv_put (Ω := Ω) (E := E) (U := U) (s := s) (h := h) (P := P) (e := e) (inp := inp) (msg := msg)
    (r := (.report P.p.1 P.th k P.name, { P with dead := true }, none)) rfl rfl (k'.box (hB.grow (g1.trans g2).ext)) hA rfl
  refine .ret ⟨rfl, ?_⟩
  simp only [← e1]
  exact ⟨m.procs, m.rest, m.disk, m.log, m.counts, m.rid⟩
theorem kin_post (P : SP) (cs : Option (List Common)) (th : Y) (v : Vec) : Kin P { P with cs := cs, th := th, sent := v } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
attribute [local irreducible] form valV rhoOf syms tab readLong KeyTie in
theorem does_keygen (hI : SInv U P) (hg : P.hd.kind = .keygen) {cs : List Common} (hc : P.cs = some cs) (hB : Box U b (lift P H) P)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin) (hA : Approved s P) (x : RReply) (sum : Bytes) (rc : List Y) :
    Does L Ω (rkeygen U E s h (lift P H) rid cs x sum rc) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.keygen (opsOf Ω E) U P rid cs x sum rc) := by
  obtain ⟨p1, -, p2, -, p3, p4⟩ := hI.post cs hc
  have r2 : 2 ≤ P.round := by rcases p2 with p | ⟨p, -⟩; omega; rw [hg] at p; cases p
  have hs : P.rid.isSome := by rw [hr]; rfl
  refine does_ite Iff.rfl (fun c => does_last hB hs r2 hA (p4 (.inr ⟨hg, by have := p3 hg; omega⟩)) x sum rc) fun _ =>
    does_receive hB r2 hA x sum rc fun c th b1 g1 => ?_
  have B1 := hB.grow g1.ext
  refine does_ite Iff.rfl (fun _ => does_ite Iff.rfl (fun _ => does_refuse B1 hA none) fun _ => does_go (kin_post ..) B1 hr he hA _ _ _ _)
    fun _ => does_ite Iff.rfl (fun _ => does_echoIn B1 hs hA _ _ _ _ x fun y b2 g2 => ?_)
    fun _ => does_ite Iff.rfl (fun _ => does_spreadIn B1 hs hA _ _ _ x fun y b2 g2 => does_go (kin_post ..) (B1.grow g2.ext) hr he hA _ _ _ _)
    fun _ => does_echoIn B1 hs hA _ _ _ _ x fun y b2 g2 => does_ite Iff.rfl (fun _ => does_refuse (B1.grow g2.ext) hA none) fun _ =>
      does_write hI p1 (by rw [hg]; nofun) (Q := { P with cs := some (cs ++ [bare c]), th := th })
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ (B1.grow g2.ext) hr he hA _ _
  refine does_bind (Yields.eachv _ fun l _ _ _ => v_ro (E := E) _) fun b3 g3 => ?_
  rw [List.map_map]
  exact does_go (kin_post ..) (B1.grow (g2.trans g3).ext) hr he hA _ _ _ _
attribute [local irreducible] valV readLong Par.cand Par.codes in
theorem does_batch (hI : SInv U P) {cs : List Common} (hc : P.cs = some cs) (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin) (hA : Approved s P) (x : RReply) (sum : Bytes) (rc : List Y) :
    Does L Ω (rbatch U s h (lift P H) rid cs x sum rc) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.batch (opsOf Ω E) U P cs x sum rc) := by
  obtain ⟨-, -, p2, -⟩ := hI.post cs hc
  have hs : P.rid.isSome := by rw [hr]; rfl
  refine does_ite Iff.rfl (fun _ => does_still hp hB hA) fun c0 => does_receive hB (by rcases p2 with p | ⟨-, p, p'⟩ <;> omega) hA x sum rc fun c th b1 g1 => ?_
  have B1 := hB.grow g1.ext
  refine does_ite Iff.rfl (fun _ => does_spreadIn B1 hs hA _ _ _ x fun y b2 g2 => does_go (kin_post ..) (B1.grow g2.ext) hr he hA _ _ _ _)
    fun _ => does_echoIn B1 hs hA _ _ _ _ x fun y b2 g2 => ?_
  have B2 := B1.grow g2.ext
  rw [show ([] : List RPhase) = P.phases from (hI.idle fun ⟨_, a, _, z⟩ => by rw [hc] at a; cases a; exact c0 (Nat.le_of_eq z.symm)).2.symm]
  have fin : ∀ cs th st wh un, Does L Ω (RO.still (s.put h (lift { P with cs := cs, th := th, st := st, wh := wh, unused := un, psk := [] }
      { H with psk := [] }))) b2 (Mv (opsOf Ω E) U s h P e inp msg) (Spec.still { P with cs := cs, th := th, st := st, wh := wh, unused := un, psk := [] }) :=
    fun cs th st wh un => does_quiet (B2.keep' (Q := { P with cs := cs, th := th, st := st, wh := wh, unused := un, psk := [] })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H.sk B2.sk [] ⟨rfl, nofun⟩) hA rfl
  exact fin _ _ _ _ _
end Threshold.Moulin
