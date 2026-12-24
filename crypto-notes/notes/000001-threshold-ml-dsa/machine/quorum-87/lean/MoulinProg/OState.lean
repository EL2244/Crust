import MoulinProg.OTests0
import MoulinProg.OFormD
import MoulinProg.OHold
import MoulinProg.OAid
import MoulinProg.SActs
import MoulinProg.SEng
/-! The store in state 4. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {size plan first next : Lang.Proc} {E : Engine (fun _ => True) size plan first next} {W : Num → Com} {U : Setup} {o : Ops}
  {P : SP} {pub sec pub' sec' : Vec}

theorem length_task {hd : E2E.Head} {name : Option Y} (h : TaskOk hd) (hb : hd.kind = .batch) (hs : hd.S.length ≤ 128) : (encTask hd name).length ≤ 6391 := by
  have a : ((name.map (1 :: bytesOf ·)).getD [0]).length ≤ 65 := by cases name <;> simp [bytesOf]
  have b : ((hd.kh.map (1 :: encKey ·)).getD [0]).length ≤ 6177 := by
    cases e : hd.kh with
    | none => simp
    | some k => simp [encKey, length_encQ, h.2.2.2.2.2.2 k e, rhoBytes, tab]
  simp only [encTask, if_pos hb, List.length_append, List.length_cons, List.length_nil, length_le, List.length_map]
  omega
theorem no_phase (e : P.phases = []) (inp msg : Bytes) : call o U P .phase inp msg = Spec.still P ∧ call o U P .free inp msg = Spec.still P := by
  have n : ∀ p, phaseAt P p = none := fun p => by rw [phaseAt, e]; rfl
  constructor <;> unfold call <;> dsimp only <;> split
  · rfl
  · rw [n]; split
    · next h => cases h
    · rfl
  · rfl
  · rw [n]
theorem no_begin (h : ∀ cs, P.cs = some cs → P.hd.kind = .batch → cs.length ≠ (U.par P.hd).k + 9) (inp msg : Bytes) :
    call o U P .begin inp msg = Spec.still P ∧ call o U P .assist inp msg = Spec.still P := by
  constructor <;> unfold call <;> dsimp only <;> split
  any_goals rfl
  all_goals
    split
    · next cs _ _ e _ =>
      split
      · unfold Spec.begin
        exact if_pos fun c => h cs e c.2.2.1 c.2.2.2.1
      · rfl
    · rfl
/-- Outside state 4 a request or a step of a phase changes nothing. -/
theorem State.idle (h : State E W U o P pub sec) (h4 : rd pub 0 ≠ 4) (inp msg : Bytes) :
    (call o U P .begin inp msg = Spec.still P ∧ call o U P .assist inp msg = Spec.still P) ∧
      call o U P .phase inp msg = Spec.still P ∧ call o U P .free inp msg = Spec.still P := by
  rcases h.1 with ⟨_, _, h⟩ | ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, rid, J, _, h⟩ | ⟨_, _, _, rid, cs, _, h⟩ | ⟨h, _⟩⟩
  · exact ⟨⟨h .., h ..⟩, h .., h ..⟩
  · exact ⟨no_begin (fun _ e => by rw [h.fresh.2.1] at e; cases e) .., no_phase h.fresh.2.2.2.2.2.1 ..⟩
  · exact ⟨no_begin (fun _ e => by rw [h.state.1] at e; cases e) .., no_phase h.state.2.2.2.2.2.1 ..⟩
  · refine ⟨no_begin (fun _ e b => ?_) .., no_phase h.round.2.2 ..⟩
    rw [h.post.cs_eq] at e; cases e
    have l := h.post.len
    rw [b] at l
    dsimp only at l
    omega
  · exact absurd h h4
theorem State.still4 (h : State E W U o P pub sec) (h4 : rd pub 0 ≠ 4) (inp msg : Bytes) :
    call o U P .begin inp msg = Spec.still P ∧ call o U P .phase inp msg = Spec.still P ∧ call o U P .free inp msg = Spec.still P :=
  ⟨(h.idle h4 inp msg).1.1, (h.idle h4 inp msg).2⟩
theorem over_of_dead (h : P.dead = true) : Over U P := fun o e inp msg => by unfold call; exact if_pos h
theorem killed (hd : P.dead = true) (hs : 0 < pub.size) (z : ∀ n, rd sec n = 0) : Rep E W U o (some P) ((wr pub 0 6).toList, sec.toList) :=
  ⟨.inl ⟨by simpa using hs, .inr (by simp [rd_wr, hs]), over_of_dead hd⟩, .ended (.inr (by simp [rd_wr, hs])) z⟩
/-- A place in sx that a call has left alone. -/
theorem spared {s s' : Vec} {z : Nat} (a : s.size = sec.size) (b : s'.size = sec.size - 85672) (h : 85672 ≤ sec.size) (hz : 85672 ≤ z)
    (e : rd s' (z - 85672) = rd (sxOf sec) (z - 85672)) : rd (splice s 85672 s') z = rd sec z := by
  rw [rd_sxOf, show 85672 + (z - 85672) = z by omega] at e
  by_cases c : z < sec.size
  · rw [rd_splice_in hz (by omega) (by omega), e]
  · rw [rd_of_le (by rw [size_splice]; omega), rd_of_le (by omega)]
/-- What state 4 holds in both cases. -/
structure St4 (E : Engine (fun _ => True) size plan first next) (W : Num → Com) (U : Setup) (P : SP) (pub sec : Vec) : Prop where
  base : Pub E W U P pub sec
  four : rd pub 0 = 4
  clean : Clean pub sec
  batch : P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).S
  round : P.round = (U.par P.hd).k + 10
theorem State.four (h : State E W U o P pub sec) (h4 : rd pub 0 = 4) : St4 E W U P pub sec ∧
    ((Live U P pub sec ∧ ∃ rid, Keyed U P rid pub sec ∧ Ready o U P rid pub sec 85672) ∨ (P.dead = true ∧ rd sec 1568 = 0 ∧ ReadyPub U P pub)) := by
  rcases id h.1 with ⟨_, g, _⟩ | ⟨b, ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨_, c, d, g⟩⟩
  any_goals omega
  exact ⟨⟨b, h4, h.2, ⟨c, d.1⟩, d.2⟩, g⟩
/-- The sizes that the entries of state 4 use. -/
def Sizes (U : Setup) (P : SP) (pub sec : Vec) : Prop := P.hd.K ≤ 32 ∧ 292896 ≤ word pub 9008 ∧ 108800 + word pub 9008 + 420000 ≤ pub.size ∧
    pub.size < 2 ^ 41 ∧ outEnd (U.par P.hd) ≤ word pub 9024 ∧ 85672 + word pub 9024 + 420000 ≤ sec.size ∧ sec.size < 2 ^ 41 ∧
    (sxOf sec).size < 2 ^ 40 ∧ word pub 9016 = outEnd (U.par P.hd) ∧ holdAt (hdOf pub) = outEnd (U.par P.hd) - 110592
theorem hold_run (c : HCtx U P (hdOf pub) (sxOf sec)) (sz : Sizes U P pub sec) :
    j_hold.Does O [] [hdOf pub] fun r _ => r = outEnd (U.par P.hd) - 110592 := by
  have n := c.nums
  have s := c.par.size
  have b := c.par.bnd
  have w : word (hdOf pub) 280 = outEnd (U.par P.hd) := (word_hdOf (by omega)).trans sz.2.2.2.2.2.2.2.2.1
  have q : 110592 ≤ outEnd (U.par P.hd) := by unfold outEnd; rw [if_pos (show (U.par P.hd).kind = .batch from c.batch.1)]; omega
  have q' := (batch_places c.ok c.batch.1).2.2.2.2.2.2
  have e1 := n.2.2.2.2.2.2.2.2.2.2.1
  have ws : Num.le (slice (hdOf pub) 280 8).toList 0 8 = outEnd (U.par P.hd) := word_slice.trans w
  clear n c sz w
  generalize outEnd (U.par P.hd) = z at *
  generalize hdOf pub = hd at *
  vc_start
  vc
  · rw [hr, h_load64.1, ws]
  · exact absurd e1 hc
theorem St4.sizes (h : St4 E W U P pub sec) : Sizes U P pub sec := by
  have a := h.base.hdr.out
  have b := h.base.hdr.eng
  have s := h.base.size
  have k := K_le h.base.adm.ok h.batch.1
  have g := hold_facts h.base.hdr
  have g1 := (g.2.2 h.batch.1).2.1
  have z := size_sxOf s.2
  rw [b.1] at g1
  rw [word_hdOf (by omega), size_pxOf s.1] at a
  rw [word_hdOf (by omega), word_hdOf (by omega)] at b
  simp only [Nat.reduceAdd] at a b
  exact ⟨k, by omega, by omega, by omega, by omega, by omega, by omega, b.2.2.2, b.1, by omega⟩
theorem St4.hctx (h : St4 E W U P pub sec) (ph : List RPhase) (un : List Nat) (pk : Place → Bytes) :
    HCtx U { P with phases := ph, unused := un, pk := pk } (hdOf pub) (sxOf sec) := by
  have s := h.sizes
  have z := size_sxOf h.base.size.2
  exact ⟨h.base.hdr.toParams, h.base.adm.ok, h.base.adm.sorted, h.batch,
    (show outEnd (U.par P.hd) ≤ (sxOf sec).size by have := s.2.2.2.2.1; have := s.2.2.2.2.2.1; omega), s.2.2.2.2.2.2.2.1, h.base.bnd.2.slice⟩
theorem St4.fctx {rid : Y} (h : St4 E W U P pub sec) (l : Live U P pub sec) (g : Keyed U P rid pub sec) (r : Ready o U P rid pub sec 85672) :
    FCtx o U P rid (hdOf pub) (sxOf sec) (ksOf sec) (word pub 9024) := by
  have s := h.sizes
  have z := size_sxOf h.base.size.2
  have zk := size_ksOf h.base.size.2
  have sh := h.base.adm.share (by rw [h.batch.1]; nofun) h.batch.2
  have sv := l.share (by rw [h.batch.1]; nofun) h.batch.2
  exact ⟨h.hctx P.phases P.unused P.pk, ⟨zk, h.base.bnd.2.slice⟩, ⟨s.2.2.2.2.1, by have := s.2.2.2.2.2.1; omega⟩,
    ⟨sh, sv.1.move (by omega) fun z _ => rd_ksOf (by omega), sv.2.move (by omega) fun z _ => rd_ksOf (by omega)⟩,
    fun j hj => g.pk j (List.mem_append_left _ hj), (has_hdOf h.base.size.1 (by simp [bytesOf])).2 g.rid_eq.2, r.priv⟩
/-- The key of the batch. -/
theorem St4.key (h : St4 E W U P pub sec) : ∃ k nm, P.hd.kh = some k ∧ P.name = some nm ∧ Has pub 1 (rhoBytes k.ρ) ∧
    (slice pub 1 2592).toList = k.pk := by
  obtain ⟨a, b⟩ := h.base.adm.named (by rw [h.batch.1]; nofun)
  obtain ⟨nm, e1⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨k, e2⟩ := Option.isSome_iff_exists.1 b
  have kt := h.base.key k e2
  have s := h.base.size.1
  have l : k.pk.length = 2592 := by
    have := congrArg List.length kt
    rw [length_toList', size_ktOf s, keyBytes, List.length_append, length_encQ, h.base.adm.task.2.2.2.2.2.2 k e2] at this
    omega
  have p : (slice pub 1 2592).toList = k.pk := by
    rw [← slice_slice (o := 1) (n := 8736) (p := 0) (by omega), toList_slice_zero]
    exact (congrArg (·.take 2592) kt).trans (List.take_left' l)
  refine ⟨k, nm, e2, e1, ?_, p⟩
  have r : (rhoBytes k.ρ).length = 32 := by simp [rhoBytes, tab]
  refine Has.of_slice' (n := 32) (by omega) ?_
  rw [← slice_slice (o := 1) (n := 2592) (p := 0) (by omega), toList_slice_zero, p, Key.pk_eq, List.take_left' r]
theorem St4.pctx (h : St4 E W U P pub sec) {k : Key} {w : Nat → Fq} (hr : Has pub 1 (rhoBytes k.ρ))
    (hw : W4 pub (108800 + 30752) (2048 * P.hd.K) w) (ph : List RPhase) (un : List Nat) :
    PCtx U { P with phases := ph, unused := un } k w pub (hdOf pub) :=
  have s := h.sizes
  ⟨h.base.hdr.toParams, h.base.adm.ok, h.base.adm.sorted, h.batch, fun n hn => (rd_hdOf (by omega)).symm, ⟨by have := s.2.1; have := s.2.2.1; omega, s.2.2.2.1⟩,
    h.base.bnd.1, hr, hw⟩
/-- Writes that leave the head of pub alone. -/
theorem St4.keep (h : St4 E W U P pub sec) (ph : List RPhase) (un : List Nat) (ks : List Bytes) (d : Bool) (hp : pub'.size = pub.size ∧ Bnd pub' 256)
    (hs : sec'.size = sec.size ∧ Bnd sec' 256) (e : ∀ z, z < 17408 → z ≠ 8747 → rd pub' z = rd pub z)
    (f : ∀ z, z < 85672 → rd sec' z = rd sec z)
    (m : ∀ z, 85672 + outEnd (U.par P.hd) ≤ z → z < 85672 + word pub 9024 ∨ 375672 + word pub 9024 ≤ z → rd sec' z = rd sec z) :
    St4 E W U { P with phases := ph, unused := un, psk := ks, dead := d } pub' sec' := by
  have b := h.base
  have s := b.size
  have S : P.hd.S.length ≤ 128 := by
    have w : P.hd.W.length ≤ P.hd.S.length := by
      unfold Head.W; split
      · rw [List.length_take]; omega
      · omega
    have pl : (U.par P.hd).places.length = P.hd.S.length := by
      simp only [Par.places, Setup.par, h.batch.1, reduceCtorEq, if_false, List.length_append, List.length_map, List.length_drop]; omega
    have lo : ∀ j ∈ (U.par P.hd).places, j.val < 128 := fun j hj => (List.mem_append.1 hj).elim (b.adm.ok.S_old j) fun hj => by
      by_cases p : (U.par P.hd).pk
      · exact (b.adm.ok.P_ok p).2.2.2 j hj
      · rw [b.adm.ok.N_nil (by rw [show (U.par P.hd).kind = .batch from h.batch.1]; nofun) p] at hj; cases hj
    have := List.Nodup.length_le_of_subset (show (U.par P.hd).places.Nodup from b.adm.sorted.imp fun x => Fin.ne_of_lt x)
      (l₂ := (List.finRange 256).filter (·.val < 128)) fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, by simpa using lo x hx⟩
    rw [pl, show ((List.finRange 256).filter (·.val < 128)).length = 128 by decide +kernel] at this
    exact this
  have e4 := (e 0 (by omega) (by omega)).trans h.four
  have w0 : word pub 9016 = outEnd (U.par P.hd) := h.sizes.2.2.2.2.2.2.2.2.1
  have w1 : outEnd (U.par P.hd) ≤ word pub 9024 := h.sizes.2.2.2.2.1
  have cl : Clean pub' sec' := h.clean.keep (.inr h.four) (.inr e4)
    ⟨word_keep fun z _ _ => e z (by omega) (by omega), word_keep fun z _ _ => e z (by omega) (by omega)⟩ fun n hn => by
      by_cases c : n < 85672
      · exact f n c
      · exact m n (by omega) (by omega)
  have lt := length_task (name := P.name) b.adm.task h.batch.1 S
  refine ⟨⟨⟨b.adm.com, b.adm.ok, b.adm.me, b.adm.task, b.adm.who, b.adm.sorted, b.adm.named, b.adm.unnamed, b.adm.writes, b.adm.share, b.adm.desc⟩,
    by omega, ⟨hp.2, hs.2⟩, ?_, ⟨b.task.1.keep hp.1 fun z _ _ => e z (by omega) (by omega), ?_⟩,
    b.head.keep hp.1 fun z _ h2 => e z (by simp [Moulin.head] at h2; omega) (by omega),
    b.nonce.keep hp.1 fun z _ h2 => e z (by simp [bytesOf] at h2; omega) (by omega), fun k hk => ?_⟩,
    e4, cl, h.batch, h.round⟩
  · refine b.hdr.keep ⟨size_hdOf (by omega), hp.2.slice⟩ (fun z _ _ _ _ _ => ?_)
      ⟨by rw [size_pxOf (by omega), size_pxOf s.1, hp.1], hp.2.slice⟩ ⟨by rw [size_sxOf (by omega), size_sxOf s.2, hs.1], hs.2.slice⟩
    rw [rd_hdOf (by omega), rd_hdOf (by omega)]; exact e _ (by omega) (by omega)
  · exact (word_keep fun z _ _ => e z (by omega) (by omega)).trans b.task.2
  · rw [ktOf_keep hp.1 fun z _ _ => e z (by omega) (by omega)]; exact b.key k hk
theorem St4.hidden (h : St4 E W U P pub sec) (hd : P.dead = true) (ha : rd sec 1568 = 0) (hr : ReadyPub U P pub) :
    Rep E W U o (some P) (pub.toList, sec.toList) :=
  ⟨.inr ⟨h.base, .inr (.inr (.inr ⟨h.four, h.batch.1, ⟨h.batch.2, h.round⟩, .inr ⟨hd, ha, hr⟩⟩))⟩, h.clean⟩
/-- A live process after writes that leave the head of pub and ks alone. -/
theorem St4.live {rid : Y} (h : St4 E W U P pub sec) (l : Live U P pub sec) (g : Keyed U P rid pub sec) (ph : List RPhase) (un : List Nat) (ks : List Bytes)
    (hp : pub'.size = pub.size ∧ Bnd pub' 256) (hs : sec'.size = sec.size ∧ Bnd sec' 256)
    (e : ∀ z, z < 17408 → z ≠ 8747 → rd pub' z = rd pub z) (f : ∀ z, z < 85672 → rd sec' z = rd sec z)
    (m : ∀ z, 85672 + outEnd (U.par P.hd) ≤ z → z < 85672 + word pub 9024 ∨ 375672 + word pub 9024 ≤ z → rd sec' z = rd sec z)
    (r : Ready o U { P with phases := ph, unused := un, psk := ks } rid pub' sec' 85672) :
    Rep E W U o (some { P with phases := ph, unused := un, psk := ks }) (pub'.toList, sec'.toList) := by
  have a := h.keep ph un ks P.dead hp hs e f m
  refine ⟨.inr ⟨a.base, .inr (.inr (.inr ⟨a.four, a.batch.1, ⟨a.batch.2, a.round⟩, .inl ⟨⟨⟨l.alive.1, (f _ (by omega)).trans l.alive.2⟩,
    (e _ (by omega) (by omega)).trans l.round, fun x y => ⟨(l.share x y).1.keep hs.1 fun z _ _ => f z (by omega),
      (l.share x y).2.keep hs.1 fun z _ _ => f z (by omega)⟩⟩, rid, ⟨⟨g.rid_eq.1, g.rid_eq.2.keep hp.1 fun z _ h2 =>
        e z (by simp [bytesOf] at h2; omega) (by omega)⟩,
      g.th.keep hp.1 fun z _ h2 => e z (by simp [bytesOf] at h2; omega) (by omega), ?_,
      fun x => ⟨(g.sk x).1.keep hs.1 fun z _ h2 => f z (by rw [(g.sk x).2] at h2; omega), (g.sk x).2⟩⟩, r⟩⟩))⟩, a.clean⟩
  rw [ksOf_keep hs.1 f]; exact g.pk
theorem w8_sx {x y n : Nat} {f : Nat → FP} (hs : 85672 ≤ sec.size) (e : y = 85672 + x) : W8 sec y n f ↔ W8 (sxOf sec) x n f :=
  have z := size_sxOf hs
  ⟨fun h => h.move (by have := h.1; omega) fun k _ => by rw [rd_sxOf, e, Nat.add_assoc],
   fun h => h.move (by have := h.1; omega) fun k _ => by rw [rd_sxOf, e, Nat.add_assoc]⟩
theorem w4_sx {x y n : Nat} {f : Nat → Fq} (hs : 85672 ≤ sec.size) (e : y = 85672 + x) : W4 sec y n f ↔ W4 (sxOf sec) x n f :=
  have z := size_sxOf hs
  ⟨fun h => h.move (by have := h.1; omega) fun k _ => by rw [rd_sxOf, e, Nat.add_assoc],
   fun h => h.move (by have := h.1; omega) fun k _ => by rw [rd_sxOf, e, Nat.add_assoc]⟩
/-- Nonces, kits and uniform values in sec and in sx. -/
theorem att_sx {a : Nat} (hs : 85672 ≤ sec.size) : (Att P a sec 85672 ↔ Att P a (sxOf sec) 0) ∧ (NonceKit U P a sec 85672 ↔ NonceKit U P a (sxOf sec) 0) ∧
    (Ext U P a sec 85672 ↔ Ext U P a (sxOf sec) 0) :=
  ⟨and_congr (w8_sx hs (by omega)) (w4_sx hs (by omega)), w8_sx hs (by omega), w8_sx hs (by omega)⟩
theorem batch_places_of {rid : Y} {y : Nat} (r : Ready o U P rid pub sec y) : 110592 ≤ outEnd (U.par P.hd) := by
  unfold outEnd; rw [if_pos (show (U.par P.hd).kind = .batch from r.batch.1)]; omega
/-- What a live phase holds. -/
theorem Ready.held {rid : Y} {t : Nat} {φ : RPhase} {cs : List Common} (r : Ready o U P rid pub sec 85672) (hs : 85672 ≤ sec.size) (hc : P.cs = some cs)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false) : (∀ a ∈ nonces φ.I, Att P a (sxOf sec) 0) ∧
      (φ.r < 3 → (∀ u ∈ kitsOf ((U.par P.hd).valid cs) φ.I, NonceKit U P u (sxOf sec) 0) ∧ Ext U P (phNo φ.I) (sxOf sec) 0) ∧
      (φ.r = 1 → (P.psk.getD t []).length = 64 ∧ Has (sxOf sec) (outEnd (U.par P.hd) - 110592 + 64 * t) (P.psk.getD t [])) := by
  obtain ⟨_, cs', k, e1, _, _, sh, _, hx⟩ := r.batch
  cases hc.symm.trans e1
  have m := List.mem_of_getElem? hφ.1
  refine ⟨fun a ha => (att_sx (U := U) hs).1.1 (r.atts a (.inr ⟨φ, m, hφ.2, ha⟩)), fun r3 => ?_, fun r1 => ?_⟩
  · obtain ⟨x1, x2⟩ := hx _ (.inr ⟨φ, m, hφ.2, r3, rfl⟩)
    refine ⟨fun u hu => ?_, (att_sx hs).2.2.1 x1⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hu
    have sp := (sh.apart.shape φ m).1
    have l : (nonces φ.I).length ≤ 3 := by have := sp.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
    have lj := (List.getElem?_eq_some_iff.1 hj).1
    unfold kitsOf at hj lj
    rw [List.length_take] at lj
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hj
    exact (att_sx hs).2.1.1 (x2 j u (by omega) hj)
  · obtain ⟨a, b, -⟩ := r.sums.2 t φ hφ.1 hφ.2 r1
    have := batch_places_of r
    exact ⟨a, (has_sxOf hs).2 (by rw [show 85672 + (outEnd (U.par P.hd) - 110592 + 64 * t) = 85672 + outEnd (U.par P.hd) - 110592 + 64 * t by omega]; exact b)⟩
end Threshold.JPf
