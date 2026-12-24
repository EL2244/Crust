import Refine.SeedEngineFirm.Proof.Honest.Rows.Sent
/-! # Honest runs: all messages are functions of the last memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {aes : Cipher} {k : keys.Keys} {x y : Member} {m : Mem}

/-- Messages, claims in work and the open entry, read on the memory m. -/
structure Past (aes : Cipher) (k : keys.Keys) (x : Member) : Prop where
  sent : ∀ r, 1 ≤ r → r < x.sent.length → Msg aes k x.plan x.mem x.views x.me r x.sent[r]!
  works : ∀ u ∈ x.works, Trk x.plan x.mem x.views u.check u.ring u.level u.claims
  tally : ∀ q ∈ x.tally, ∀ c ∈ commitIn x.plan (x.sent.length - 1),
    Entry x.plan x.mem x.views x.me c ((wordsAt aes k x.plan x.views x.me (x.sent.length - 1)).drop (worded x.plan (x.sent.length - 1)).length) q.entry
/-- A step that keeps the messages, on a later plan, memory and list of digests. -/
theorem Past.more (L : Live k x) (h : Past aes k x) {d} (D : Older x.plan y.plan d) (hd : x.sent.length - 1 ≤ d) (up : rounds x.plan ≤ rounds y.plan)
    (le : Le x.plan x.mem y.mem) (v : x.views <+: y.views) (e : y.me = x.me ∧ y.sent = x.sent)
    (w : ∀ u ∈ y.works, u ∈ x.works ∨ Trk y.plan y.mem y.views u.check u.ring u.level u.claims) (t : ∀ q ∈ y.tally, ∃ q' ∈ x.tally, q.entry = q'.entry) :
    Past aes k y := by
  have len : x.sent.length - 1 ≤ rounds x.plan ∧ x.sent.length - 1 - 1 < x.views.length := by have := L.views; rcases L.stage with c | c <;> omega
  refine ⟨fun r h1 h2 => ?_, fun u hu => (w u hu).elim (fun c => (h.works u c).mono L.firm L.run D le v) id, fun q hq c hc => ?_⟩ <;> rw [e.1, e.2] at *
  · exact (h.sent r h1 h2).mono L.firm L.run D le v h1 (by omega) up
  · obtain ⟨q', hq', eq⟩ := t q hq
    rw [(D.rounds _ hd).2] at hc
    rw [eq, words_seen L.firm.toFramed D hd len.1 v len.2, D.worded L.firm.toFramed hd len.1]
    exact (h.tally q' hq' c hc).mono L.firm L.run D le v (Safe.commit_some hc).1
theorem Past.same (L : Live k x) (h : Past aes k x) (e : y.plan = x.plan) (le : Le x.plan x.mem y.mem) (v : x.views <+: y.views) (e' : y.me = x.me ∧ y.sent = x.sent)
    (w : ∀ u ∈ y.works, u ∈ x.works ∨ Trk y.plan y.mem y.views u.check u.ring u.level u.claims) (t : ∀ q ∈ y.tally, ∃ q' ∈ x.tally, q.entry = q'.entry) :
    Past aes k y := h.more L (d := x.sent.length) (e ▸ .refl) (by omega) (e ▸ le_rfl) le v e' w t
theorem Past.close (h : Past aes k x) : Past aes k x.close := by
  rcases close_eq x with e | e <;> rw [e]
  exacts [h, ⟨h.sent, nofun, nofun⟩]
theorem self_sees (B : Base k x) {z} (R : IsRing x.plan z) (h : Lined x.plan (testAt x.plan z.1 z.2) m) : Sees x.plan x.plan (testAt x.plan z.1 z.2) m m :=
  (sees_of B.firm B.run (d := 0) .refl .refl R h).1
theorem weighs_trk (B : Base k x) (v : x.views.length = x.done + 1) {u} (h : Weighs x u) : Trk x.plan x.mem x.views u.check u.ring u.level u.claims := by
  obtain ⟨R, a, b, c, e⟩ := h
  rw [b]
  exact ⟨R, lined_of c, nofun, Nat.zero_le _, by omega, (aft_zero (self_sees B R (lined_of c)) _).trans (by rw [coinsIn, Nat.add_zero, a, e])⟩
theorem fold_trk (w : ∀ u ∈ x.works, Trk x.plan x.mem x.views u.check u.ring u.level u.claims) {r l} (v : r < x.views.length) (e : x.fold r = .ok (true, l)) :
    ∀ u ∈ l, Trk x.plan x.mem x.views u.check u.ring u.level u.claims := by
  refine halts_loop _ _ (fun b : Bool × List Work => b.1 = true → ∀ u ∈ b.2, Trk x.plan x.mem x.views u.check u.ring u.level u.claims) (by simp)
    (fun a c hc a' I e => ?_) e rfl
  dsimp only at e
  split at e
  swap
  · obtain rfl := halts_pure.1 e; nofun
  have snoc {b} {c' : Work} (q : b = true → Trk x.plan x.mem x.views c'.check c'.ring c'.level c'.claims) (e : (pure (b, a.2 ++ [c']) : Halts _) = .ok a') :
      a'.1 = true → ∀ u ∈ a'.2, Trk x.plan x.mem x.views u.check u.ring u.level u.claims := halts_pure.1 e ▸ fun t u hu =>
    (List.mem_append.1 hu).elim (I ‹_› u) fun z => List.mem_singleton.1 z ▸ q t
  obtain ⟨n, e⟩ := need_bind.1 e
  split at e
  swap
  · exact snoc (fun _ => w c hc) e
  obtain ⟨n', e⟩ := need_bind.1 e
  obtain ⟨_ | σ, q, e⟩ := draws_bind.1 e
  · exact snoc (b := false) (c' := c) (by simp) e
  obtain ⟨R, a1, a2, a3, a4, a5⟩ := w c hc
  refine snoc (c' := { c with level := c.level + 1, claims := σ }) (fun _ => ⟨R, a1, fun a ha => ?_, by dsimp only; omega, by dsimp only; omega,
    aft_succ a5 ?_⟩) e
  · exact (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (a2 a) fun z => z ▸ n'.2.2
  · rwa [coinsIn, show (testAt x.plan c.check c.ring).weighed.val + (c.level + 1) = r by omega]
theorem hands_handing {u p v} (T : Trk x.plan x.mem x.views u.check u.ring u.level u.claims) (h : Hands x u p v) : Handing x.plan x.mem x.views x.me p v :=
  ⟨_, _, _, _, T, h.imp (·.2) fun ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩⟩
theorem no_both (F : FirmOk x.plan) {r c} (h : commitIn x.plan r = some c) : revealIn x.plan r = none := by
  by_contra n
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 n
  unfold revealIn at e
  split at e
  · cases e
  obtain ⟨a, b⟩ := Safe.commit_some h
  obtain ⟨a', b'⟩ := Safe.commit_some e
  have p := List.pairwise_iff_getElem.1 F.tallies.1
  rw [bang a] at b
  rw [bang a'] at b'
  rcases lt_trichotomy c c' with q | q | q
  · have := p c c' a a' q; omega
  · subst q; omega
  · have := p c' c a' a q; omega
theorem send_past (L : Live k x) (f : Pure aes k x x.mem) (h : Past aes k x) {out} (e : x.send aes k = .ok (.ok out, y)) : Past aes k y := by
  obtain ⟨ph, hd, a, b, c, u, vec, rest, e1, e2, e3, q⟩ := send_run L.phase L.prepared e
  obtain ⟨s, l, hand, rfl, W, H⟩ := prepare_run L.toBase e1
  have B : Base k (ready x l hand) := ⟨L.firm, L.run, L.empty, L.me⟩
  obtain ⟨N, ev, li, st, rfl⟩ := vectors_run e2
  obtain ⟨m, l', t, rfl, em, sub, C, V⟩ := tail_run (by exact ⟨L.firm, L.run, L.empty, L.me⟩) e3
  obtain ⟨le1, le2, -⟩ := send_func L f rfl em
  have len := (L.stage.resolve_right fun c => by simp [s] at c).2
  have T (u) (hu : u ∈ l) : Trk x.plan (ready x l hand).mem x.views u.check u.ring u.level u.claims :=
    (W u hu).elim (fun c => (h.works u c).mono L.firm L.run (d := 0) .refl le1 List.prefix_rfl) (weighs_trk B L.views.1)
  have T' (u) (hu : u ∈ l) := (T u hu).mono L.firm L.run (d := 0) .refl le2 List.prefix_rfl
  suffices Past aes k { (ready x l hand) with mem := m, lists := li, works := l', tally := t, stage := .Sent, sent := x.sent ++ [vec ++ rest] } by
    rcases q with rfl | rfl
    exacts [this, this.close]
  refine ⟨fun r h1 h2 => ?_, fun u hu => T' u (sub hu), fun q hq c hc => ?_⟩
  · show Msg aes k x.plan m x.views x.me r (x.sent ++ [vec ++ rest])[r]!
    replace h2 : r < (x.sent ++ [vec ++ rest]).length := h2
    by_cases o : r < x.sent.length
    · rw [bang h2, List.getElem_append_left o, ← bang o]
      exact (h.sent r h1 o).mono L.firm L.run .refl (le1.trans le2) List.prefix_rfl h1 le_rfl le_rfl
    obtain rfl : r = x.done + 1 := by simp at h2; omega
    rw [bang h2, List.getElem_append_right (by omega)]
    simp only [len, Nat.sub_self, List.getElem_cons_zero]
    have lt {p} (hp : p ∈ places x.plan (x.done + 1)) := ((L.firm.mem_places h1 hd).1 hp).1
    have th {p} (hp : p ∈ places x.plan (x.done + 1)) (se : Sends (step x.plan p) x.me) :
        ∀ a ∈ wiresOf (step x.plan p), ((ready x l hand).mem.points a).There := by
      obtain ⟨o1, o2⟩ := N p hp
      have ⟨_, _, _, _, _, _, _, _, d, _, pa, _, _, _, _, _, _, _, S⟩ := L.firm.steps p (lt hp)
      intro a ha
      simp only [wiresOf, List.mem_append, List.mem_flatMap, Option.mem_toList] at ha
      rcases ha with ((ha | ⟨f, hf, ha⟩) | ha) | ha
      · obtain ⟨z, hz, -⟩ := List.mem_flatMap.1 ha
        obtain ⟨f, hf, -⟩ := (d z (by simpa using hz)).2.2.1
        exact o2 se f hf a (List.mem_append_left _ (List.mem_append_right _ ha))
      · exact o2 se f hf a (List.mem_append_left _ (List.mem_append_left _ ha))
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
        rcases ((online_of L.firm L.run).places p (lt hp)).1.1 with q | q
        · exact o1.1 q z (Option.mem_toList.1 hz)
        · rw [q] at S; simp [S.1.1] at hz
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (pa.2 z hz).2.2.1
        exact o2 se f hf _ (List.mem_append_right _ ha)
    refine ⟨hd, L.views.1.ge, hand, rest, ?_, fun p hp se => ⟨fun a ha => le2.point (wires_lt L.firm.toFramed (lt hp) ha) (th hp se a ha), fun n => ?_⟩,
      fun c hc => ?_⟩
    · rw [ev, vector_eq B hd]
      refine congrArg (· ++ rest) (List.flatMap_congr fun z hz => ?_)
      by_cases se : z.senders.testBit x.me
      · refine (vec_seen (d := 0) .refl (fun u hu => ?_) _).symm
        obtain ⟨b1, b2, b3, -⟩ := load_places L.firm L.run h1 hd hz hu
        exact ⟨b2, fun w hw => have := wires_lt L.firm.toFramed b2 hw; ⟨this, le2.1 w this (th b1 (by rwa [Sends, b3]) w hw)⟩⟩
      · exact (if_neg se).trans (if_neg se).symm
    · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pk, _, S⟩ := L.firm.steps p (lt hp)
      have O := online_of L.firm L.run
      have kind := (O.places p (lt hp)).1.1
      have pa : p ∈ (ready x l hand).parted := List.mem_filter.2 ⟨hp, decide_eq_true ⟨se,
        Option.eq_none_iff_forall_not_mem.2 fun u hu => by simpa [n] using (pk u hu).2.2.2.1, by
          rw [if_neg fun ⟨j, h⟩ => by rcases kind with q | q <;> simp [ready, Party.form, q] at h]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨-, -, -, -, -, -, -, w, q⟩ := O.bare p h
            simp [n] at q
          · rcases kind with q | q <;> rw [q] at S <;> exact S.2 n h.2⟩⟩
      have t : (hand p).There := by
        have := (N p hp).1.2 pa
        rcases kind with q | q <;> simp only [ready, Party.form, q] at this <;> exact this n
      obtain ⟨u, hu, g⟩ := (H p).resolve_left fun c => t (c.trans (L.handed p))
      exact (hands_handing (x := ready x l hand) (T u hu) g).mono L.firm L.run (d := 0) .refl le2 List.prefix_rfl
    · have nc : commitIn x.plan (x.done + 1) = none := by
        by_contra n
        obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 n
        simp [no_both L.firm e] at hc
      obtain ⟨z, hz, rfl⟩ := V nc (Option.isSome_iff_exists.2 ⟨c, hc⟩)
      have := h.tally z hz c (by simpa [len, revealIn] using hc)
      rw [len] at this
      exact this.mono L.firm L.run (d := 0) .refl (le1.trans le2) List.prefix_rfl (Plans.revealIn_lt hc)
  · have e : (x.sent ++ [vec ++ rest]).length - 1 = x.done + 1 := by simp [len]
    simp only [e] at hc ⊢
    obtain ⟨v, salt, a1, a2, a3, a4⟩ := C c hc q hq
    refine ⟨v, salt, a1, a2, a3, fun i hi => ?_⟩
    obtain ⟨b1, u, hu, rfl, rfl, b2, b3⟩ := a4 i hi
    exact ⟨b1, _, b2 ▸ T' u hu, b3⟩
theorem ran_past (h : Ran aes k x) (O : Single x.plan) : Past aes k x := by
  induction h with
  | «open» id coins names P x F e =>
    obtain ⟨r, t, p, z, e1, -, -, -, -, -, -, -, -, -, rfl⟩ := open_run e
    exact ⟨fun r h1 h2 => by simp [Member.fresh] at h2; omega, nofun, nofun⟩
  | grow x P y h F e ih =>
    have L := ran_live h
    obtain ⟨ph, s, E, rfl⟩ := grow_run e
    have O' := O.old L.firm E L.views.2 F
    exact (ih O').more L (older_grow L.firm F E L.views.2) (by have := (L.stage.resolve_right fun c => by simp [s] at c).2; omega) E.runs.2.2.2.2
      (grow_func L F E O (ran_func h O')).2 List.prefix_rfl ⟨rfl, rfl⟩ (fun _ => .inl) fun q hq => ⟨q, hq, rfl⟩
  | send x out y h e ih =>
    have L := ran_live h
    have : y.plan = x.plan := by
      obtain ⟨-, -, a, b, c, u, vec, rest, e1, e2, e3, q⟩ := send_run L.phase L.prepared e
      obtain ⟨-, l, hand, rfl, -⟩ := prepare_run L.toBase e1
      obtain ⟨-, -, li, st, rfl⟩ := vectors_run e2
      obtain ⟨m, l', t, rfl, -⟩ := tail_run (by exact ⟨L.firm, L.run, L.empty, L.me⟩) e3
      rcases q with rfl | rfl
      exacts [rfl, plan_close]
    exact send_past L (ran_func h (this ▸ O)) (ih (this ▸ O)) e
  | take x reply a h e n ih =>
    have L := ran_live h
    rcases take_run L.toBase L.phase e n with q | ⟨ph, s, -, ok, g, more, t, p, f, l, q, ht, hf⟩ <;> rw [q] at O ⊢
    · exact ih O
    have le := (after_func L O (L.stage.resolve_left fun c => by simp [s] at c).2.2 (ran_func h O) ok).2.1
    refine (ih O).same L rfl le (List.prefix_append ..) ⟨rfl, rfl⟩ (fun u hu => ?_) ht
    rcases hf with ⟨-, rfl⟩ | ⟨-, e⟩
    · exact .inl hu
    · exact .inr (fold_trk (x := replied x reply g more) (fun u hu => ((ih O).works u hu).mono L.firm L.run (d := 0) .refl le (List.prefix_append ..))
        (by simp [replied, L.views.1]) e u hu)
  | settle x y h e ih =>
    unfold Member.settle at e
    split at e <;> cases e
    exact (ih O).same (ran_live h) rfl (form_func (ran_live h) (ran_func h O)).2 List.prefix_rfl ⟨rfl, rfl⟩ (fun _ => .inl) fun q hq => ⟨q, hq, rfl⟩
  | close x _ ih => exact (ih (plan_close ▸ O :)).close
  | gift x y h g w ih =>
    have L := ran_live h
    obtain ⟨m, e, -⟩ := gift_run L.toBase g
    obtain rfl : y.mem = m := congrArg (·.mem) e
    rw [e] at O ⊢
    exact (ih O).same L rfl (Within.le w) List.prefix_rfl ⟨rfl, rfl⟩ (fun _ => .inl) fun q hq => ⟨q, hq, rfl⟩
  | pour x t Q s u y h _ _ e w a b ih =>
    obtain rfl := pour_run e
    exact (ih O).same (ran_live h) rfl (Within.le w) List.prefix_rfl ⟨rfl, rfl⟩ (fun _ => .inl) fun q hq => ⟨q, hq, rfl⟩

end Refine.SeedEngineFirm.Honest.Rows
