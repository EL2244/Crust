import Refine.Frazil.Proof.Chained.Counts
import Refine.Frazil.Proof.Joined.Reads
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Profile.Facts
/-! # The invariant of a batch -/
noncomputable section
namespace Refine.Frazil.Joined
open Rust hiding words
open Aeneas Aeneas.Std Aeneas.Std.WP frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open Refine.Frazil.Batch hiding node
open Refine.Frazil.Proof
variable {x x' : Party} {r : Run} {aes : Cipher} {p : Profile} {o : Order} {L : Layout} {G : Plan} {sh : Share} {k : Keys} {B : batch.Batch}

/-- The nonces are formed after t rounds of work. -/
def Grown (p : Profile) (G : Plan) (B : batch.Batch) (t : ℕ) : Prop :=
  if ∃ l ∈ B.layout.nonces.val, (node G l.x.val).ready.val < t then Batch.Formed p B else B.x.val.val = []
structure Inv (aes : Cipher) (sh : Share) (k : Keys) (B : batch.Batch) (x : Party) : Prop where
  reached : Reached aes x
  runs : Runs B.run x
  lays : Lays sh.group.profile B.order B.layout x.plan
  me : x.me = k.me.val
  phase : x.stage = .Joined ∧ x.done = 0 ∧ B.x.val.val = [] ∨ (x.stage = .Sent ∨ x.stage = .Verdict ∧ x.done = rounds x.plan) ∧
    Drawn sh.group.profile k.me.val B ∧ Grown sh.group.profile x.plan B (x.done + 1)
theorem Inv.same_me [Ext] (h : Inv aes sh k B x) (on : MadeOn sh k) {b a} (e : Run.take B.run k b = .ok (a, r)) : r.me = sh.me :=
  (((Chained.counts_holds k b).2 B.run h.runs.seals.1).1 a r e).1.2.2.1.trans ((UScalar.eq_of_val_eq (h.runs.fixed.2.1.trans h.me)).trans on.2.2.2.1)

theorem ok_inj {α : Type} {a b : α} (h : Result.ok a = .ok b) : a = b := by simpa using h
theorem map_ok {α β : Type} (f : α → β) (a : α) : f <$> Result.ok a = .ok (f a) := bind_tc_ok a fun x => .ok (f x)
theorem prepares (h : Lays p o L x.plan) (row : Eleven p) (me : x.me < p.n.val) : x.Prepares := by
  have := row.sizes
  unfold Party.Prepares
  rw [h.fits.2.2.1, everyone, Nat.testBit_two_pow_sub_one]; simpa using me
theorem Lays.deg (h : Lays p o L G) : Batch.deg G = deg p := h.fits.1.deg
theorem tries_le (row : Eleven p) (ho : Admits p o) (s : ℕ) : tries p o s ≤ 128 ∧ kitsIn p o s ≤ 512 := by
  have := inSlot_le (p := p) row o.attempts.val s; have := inSlot_le (p := p) row (madeKits p o) s
  have := ho.1; have := ho.2.1
  have : madeKits p o ≤ 512 := by unfold madeKits; split <;> omega
  unfold tries kitsIn; omega
theorem mem_zipIdx {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, (a, i) ∈ l.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi])⟩
theorem grown_le {t} (h : Grown p G B t) (s : Batch.Shaped p B.order B.layout) (row : Eleven p) : B.x.val.val.length < 2 ^ 30 := by
  have := row.sizes
  unfold Grown at h; split at h
  · rw [h.1, s.slots.1]; omega
  · simp [h]

section
variable (E : Engine) (W : Words64) (row : Eleven p) (h : Reached aes x) (R : Runs r x) (l : Lays p o L x.plan) (me : x.me < p.n.val)
include E W row h R l me
theorem took (s : x.stage = .Ready) : Took p o L r := by
  have s1 : x.stage ≠ .Joined := by simp [s]
  have s2 : x.stage ≠ .Stopped := by simp [s]
  have pl := R.fixed.1
  have small := R.fixed.2.2.2.2
  refine ⟨⟨R.view.2.1.trans s, small.2.1.trans l.deg⟩, R.seals.1, ⟨pl ▸ R.store.points.1, pl ▸ R.store.publics.1⟩, fun y hy a ha z hz => ?_, fun y hy z hz => ?_,
    fun y hy a ha => ?_⟩
  rotate_right
  · obtain ⟨m, d⟩ := List.mem_filter.1 hy
    have d : (Frazil.Batch.node r.plan y.1.x.val).ready = r.done := by simpa using d
    rw [pl, node_eq (given_wire (l.laid.nonces y m).1).1.1] at d
    exact ⟨fun e he => told_bits E W h R s1 s2 ((l.added y m a ha).1 e he) (by rw [d, R.view.2.2.1]),
      fun u hu ne => known_bits E W h R s1 s2 ((l.added y m a ha).2 u hu) ⟨l.fits.1.1 ▸ me, R.fixed.2.1 ▸ ne.symm⟩⟩
  · obtain ⟨m, d⟩ := List.mem_filter.1 hy
    have d : (Frazil.Batch.node r.plan y.1.x.val).ready = r.done := by simpa using d
    rw [pl, node_eq (given_wire (l.laid.nonces y m).1).1.1] at d
    exact l.deg ▸ lifted_holds E W h R s1 s2 (prepares l row me) ((l.nonces y m).2.1 a ha z hz) (by rw [d, R.view.2.2.1])
  · obtain ⟨m, d⟩ := List.mem_filter.1 hy
    have d : (Frazil.Batch.node r.plan y.1.covered.val).ready = r.done := by simpa using d
    rw [pl, node_eq (given_wire (l.laid.kits y m)).1.1] at d
    exact l.deg ▸ lifted_holds E W h R s1 s2 (prepares l row me) ((l.kits y m).1 z hz) (by rw [d, R.view.2.2.1])
theorem passed (s : x.stage = .Passed) (d : x.done = rounds x.plan) : Passed p o L r := by
  have s1 : x.stage ≠ .Joined := by simp [s]
  have s2 : x.stage ≠ .Stopped := by simp [s]
  have := ringBits_le p
  refine ⟨fun y m => ?_, fun g m => ?_, fun y m => ⟨told_wide E W h R s1 s2 (l.kits y m).2.1 d.ge, fun w hw => ?_⟩⟩
  · simpa [word_val (n := ringBits p 0) (by omega)] using told_wide E W h R s1 s2 (l.nonces y m).2.2 d.ge
  · exact told_large E W h R s1 s2 larger (l.gammas g m) d.ge
  · exact l.deg ▸ output_bits E W h R s1 s2 (prepares l row me) ((l.kits y m).2.2 w hw) d
end

theorem heldAt_le (n : ℕ) (hn : n ≤ 22) : n ≤ heldAt p o n ∧ heldAt p o n ≤ 41 := by
  have := ringBits_le p
  unfold heldAt; split
  · split <;> omega
  · omega
theorem welcome (row : Eleven p) (R : Runs r x) (l : Lays p o L x.plan) (d : draw.Drawn) :
    ∀ g ∈ gifts p o sh L d r, Welcome x.plan x.done g := by
  have b := ringBits_le p
  have v : (Script.word (ringBits p 0)).val = ringBits p 0 := word_val (by omega)
  have pl := R.fixed.1
  have dn := R.view.2.2.1
  have wide {w c t} (g : Given x.plan w (.Z (Script.word (ringBits p 0))) c) (hc : c ≤ 2 ^ 20) (ht : t ≤ (node x.plan w.val).ready.val) (y) :
      Welcome x.plan t (w, planes (m := deg p) (n := heldAt p o (ringBits p 0)) c y) :=
    welcome_wide g row.degree.1 l.deg (by omega) (by rw [v, l.held]) (by rw [v]; exact heldAt_le _ (by omega)) hc ht y
  intro g hg
  simp only [gifts, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · split at hg
    swap
    · cases hg
    rename_i z
    rw [← dn, z]
    simp only [afterJoin, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨y, hy, rfl | rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hg
      exact welcome_large larger (l.laid.gammas _ (List.getElem_mem hi)) (by norm_num) (Nat.zero_le _) _
    · have := (tries_le row l.fits.2.1 y.2).1
      exact wide (l.laid.nonces y hy).2.2 (by omega) (Nat.zero_le _) _
    · exact wide (l.laid.nonces y hy).2.1 (by norm_num) (Nat.zero_le _) _
  · obtain ⟨m, e⟩ := List.mem_filter.1 hy
    have e : (Frazil.Batch.node r.plan y.1.x.val).ready = r.done := by simpa using e
    rw [pl, node_eq (given_wire (l.laid.nonces y m).1).1.1] at e
    have := (tries_le row l.fits.2.1 y.2).1
    exact wide (l.laid.nonces y m).1 (by omega) (by rw [e, dn]) _
  · obtain ⟨m, e⟩ := List.mem_filter.1 hy
    have e : (Frazil.Batch.node r.plan y.1.covered.val).ready = r.done := by simpa using e
    rw [pl, node_eq (given_wire (l.laid.kits y m)).1.1] at e
    have := (tries_le row l.fits.2.1 y.2).2
    have pos : 0 < madeKits p o := by
      have := l.laid.shaped.slots.2.1
      have := List.length_pos_of_mem m
      simp only [List.length_zipIdx] at this; omega
    refine welcome_wide (l.laid.kits y m) row.degree.1 l.deg (by decide) ?_ ⟨le_rfl, by norm_num⟩ (by omega) (by rw [e, dn]) _
    rw [l.held, heldAt, if_pos pos]; split <;> rfl

/-- A wire that the layout names and that is due is among the gifts. -/
theorem gifted (R : Runs r x) {w : ℕ} (lt : w < x.plan.nodes.val.length) (due : (node x.plan w).ready.val = x.done)
    (m : (∃ l ∈ L.nonces.val, w = l.x.val ∨ (w = l.key.val ∨ w = l.minus.val) ∧ (node x.plan w).ready.val = 0) ∨
      (∃ l ∈ L.kits.val, w = l.covered.val) ∨ ∃ g ∈ L.gammas.val, w = g.1.val ∧ (node x.plan w).ready.val = 0) (d : draw.Drawn) :
    w ∈ (gifts p o sh L d r).map (·.1.val) := by
  have pl := R.fixed.1
  have dn := R.view.2.2.1
  have now : (Frazil.Batch.node r.plan w).ready = r.done := UScalar.eq_of_val_eq (by rw [pl, node_eq lt, due, dn])
  simp only [gifts, List.map_append, List.mem_append, List.map_map, List.mem_map]
  rcases m with ⟨y, hy, rfl | ⟨e, z⟩⟩ | ⟨y, hy, rfl⟩ | ⟨g, hg, rfl, z⟩
  · obtain ⟨i, hi⟩ := mem_zipIdx hy
    exact .inl (.inr ⟨(y, i), List.mem_filter.2 ⟨hi, by simpa using now⟩, rfl⟩)
  · obtain ⟨i, hi⟩ := mem_zipIdx hy
    rw [if_pos (by rw [dn, ← due, z])]
    rcases e with rfl | rfl
    · exact .inl (.inl ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨(y, i), hi, .tail _ (.head _)⟩), rfl⟩)
    · exact .inl (.inl ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨(y, i), hi, .head _⟩), rfl⟩)
  · obtain ⟨i, hi⟩ := mem_zipIdx hy
    exact .inr ⟨(y, i), List.mem_filter.2 ⟨hi, by simpa using now⟩, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [if_pos (by rw [dn, ← due, z])]
    exact .inl (.inl ⟨_, List.mem_append_left _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩), rfl⟩)
/-- The work of round t keeps Grown. -/
theorem grown_next (row : Eleven p) (e : p = sh.group.profile) (R : Runs r x) (l : Lays p B.order B.layout x.plan) (g : Grown p x.plan B x.done)
    (no : ¬ Refuses B.layout r) (d) (r') : Grown p x.plan { worked sh B d r with run := r' } (x.done + 1) := by
  subst e
  have pl := R.fixed.1
  have F := Batch.Proof.forms_holds sh B d r row l.fits.2.1 (pl ▸ l.laid)
  have given {y} (hy : y ∈ B.layout.nonces.val) : y.x.val < x.plan.nodes.val.length :=
    let ⟨i, m⟩ := mem_zipIdx hy; (given_wire (l.laid.nonces _ m).1).1.1
  have due {y} : y ∈ dueNonces B.layout r ↔ y ∈ B.layout.nonces.val.zipIdx ∧ (node x.plan y.1.x.val).ready.val = x.done := by
    simp only [dueNonces, List.mem_filter, decide_eq_true_eq, and_congr_right_iff]
    intro m
    rw [pl, node_eq (given (List.fst_mem_of_mem_zipIdx m)), ← R.view.2.2.1]
    exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold Grown at g ⊢
  split at F
  · rename_i none
    have same : (∃ l ∈ B.layout.nonces.val, (node x.plan l.x.val).ready.val < x.done + 1) ↔
        ∃ l ∈ B.layout.nonces.val, (node x.plan l.x.val).ready.val < x.done := by
      refine exists_congr fun y => and_congr_right fun hy => ⟨fun t => ?_, fun t => by omega⟩
      obtain ⟨i, m⟩ := mem_zipIdx hy
      have : (node x.plan y.x.val).ready.val ≠ x.done := fun c => by simpa [none] using (due (y := (y, i))).2 ⟨m, c⟩
      omega
    show if ∃ l ∈ B.layout.nonces.val, _ then _ else _
    simp only [same]
    split
    · rename_i c; rw [if_pos c] at g
      exact ⟨F ▸ g.1, fun y hy => g.2 y (F ▸ hy)⟩
    · rename_i c; rw [if_neg c] at g
      exact F ▸ g
  · rename_i some
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨m, t⟩ := due.1 hy
    have my := List.fst_mem_of_mem_zipIdx m
    rw [if_neg fun ⟨z, hz, c⟩ => by
      have := l.laid.level z hz _ my
      rw [node_eq (given hz), node_eq (given my)] at this
      rw [this] at c; omega] at g
    exact (if_pos ⟨y.1, my, by omega⟩).mpr (F g no)

variable [X : Ext] (E : Engine) (A : Real X aes) (Al : Aligns X.toSeedEngine) (hs : ShareOn Eleven sh) (hk : Either k) (on : MadeOn sh k)
include E A Al hs hk on
/-- A reply, and the state after it. -/
theorem Inv.take (h : Inv aes sh k B x) (b : Slice U8) (wet : WetReply aes k B b) : ∃ a r, Run.take B.run k b = .ok (a, r) ∧
    (a = .Ok () → ∃ x', Reached aes x' ∧ Runs r x' ∧ x'.plan = x.plan ∧ x'.me = x.me ∧ x'.stage = .Ready ∧
      Took sh.group.profile B.order B.layout r ∧ (r.done.val ≠ 0 → Drawn sh.group.profile k.me.val B) ∧ Grown sh.group.profile x.plan B x'.done) := by
  obtain ⟨a, r, e, x', c1, c2, h', R', m⟩ := run_take E A.words A.cipher Al h.reached h.runs hk b (wet x h.reached h.runs)
  refine ⟨a, r, c1, ?_⟩
  rintro rfl
  obtain _ | ⟨⟨⟩⟩ := e
  · exact m.elim
  obtain ⟨e1, e2, e3, e4⟩ := take_ok c2
  have me : x'.me < sh.group.profile.n.val := by rw [e2, h.me, on.2.2.2.1]; exact hs.me
  refine ⟨x', h', R', e1, e2, e3, took E A.words hs.group.row h' R' (e1 ▸ h.lays) me e3, ?_⟩
  rcases e4 with ⟨s, d⟩ | ⟨s, d⟩ <;> rcases h.phase with ⟨s', d', z⟩ | ⟨s', D, g⟩
  · exact ⟨fun t => absurd (R'.view.2.2.1.trans (d.trans d')) t, by rw [d, d']; simpa [Grown] using z⟩
  · rcases s' with s' | ⟨s', -⟩ <;> cases s.symm.trans s'
  · cases s.symm.trans s'
  · exact ⟨fun _ => D, d ▸ g⟩
theorem Inv.step (h : Inv aes sh k B x) (b : Slice U8) (wet : Wet aes sh k B b) :
    ∃ a B', batch.Batch.step B sh (k, k) b = .ok (a, B') ∧ ∀ out, a = .Ok out → ∃ y, Inv aes sh k B' y := by
  obtain ⟨a, r, e, t⟩ := h.take E A Al hs hk on b wet.1
  have S := Batch.Proof.steps_holds aes A sh k B b a r (loosened hs) hk.seeded' on.1 h.lays.fits.2.1 e fun _ => h.same_me on e
  obtain ⟨⟨⟩⟩ | _ := a
  swap
  · exact ⟨_, _, S, nofun⟩
  obtain ⟨x', h', R', e1, e2, e3, T, D, g⟩ := t rfl
  have l : Lays _ B.order B.layout x'.plan := e1 ▸ h.lays
  obtain ⟨d, hd, D', S⟩ := S (R'.fixed.1 ▸ l.laid) T D (grown_le g l.laid.shaped hs.group.row)
  split at S
  · exact ⟨_, _, S, nofun⟩
  rename_i no
  obtain ⟨y, hy, Ry, same, sy⟩ := gives _ h' R' e3 (welcome (sh := sh) hs.group.row R' l d)
  have Ry' : Runs (worked sh B d r).run y := by simpa only [worked, if_neg no] using Ry
  obtain ⟨a, r', e', y', c1, c2, h2, R2, m⟩ := run_send E A.words A.cipher Al hy Ry' hk (wet.2 r d y e hd hy Ry')
  refine ⟨a, { worked sh B d r with run := r' }, by rw [S, c1, map_ok], ?_⟩
  rintro out rfl
  obtain _ | u := e'
  · exact m.elim
  obtain ⟨s2, st⟩ := send_ok c2
  have pl : y'.plan = x'.plan := s2.1.trans same.1
  refine ⟨y', h2, R2, pl ▸ l, s2.2.1.trans (same.2.1.trans (e2.trans h.me)), .inr ⟨st.imp_right fun t => ⟨t.1, ?_⟩, D', ?_⟩⟩
  · rw [s2.2.2, s2.1]; exact t.2
  · rw [pl, s2.2.2, same.2.2]
    exact grown_next hs.group.row rfl R' l (e1 ▸ g) no d r'
omit Al in
theorem Inv.finish (h : Inv aes sh k B x) (b : Slice U8) : ∃ a r, Run.finish B.run b = .ok (a, r) ∧ ∀ g, a = .Ok g →
    Batch.Shaped sh.group.profile B.order B.layout ∧ Passed sh.group.profile B.order B.layout r ∧ Drawn sh.group.profile k.me.val B ∧
      Batch.Formed sh.group.profile B := by
  obtain ⟨a, r, e, h', R', m⟩ := run_finish E A.words h.reached h.runs b
  refine ⟨a, r, e, ?_⟩
  rintro g rfl
  generalize ef : x.finish (bytes b.val) = z at *
  obtain ⟨_ | u, x'⟩ := z
  · exact m.elim
  obtain ⟨s, s', same⟩ := finish_ok ef
  have me : x'.me < sh.group.profile.n.val := by rw [same.2.1, h.me, on.2.2.2.1]; exact hs.me
  obtain ⟨⟨t, -⟩ | ⟨t | ⟨-, d⟩, D, g⟩⟩ := id (Nonempty.intro h.phase)
  · cases s.symm.trans t
  · cases s.symm.trans t
  refine ⟨h.lays.laid.shaped, passed E A.words hs.group.row h' R' (same.1 ▸ h.lays) me s' (by rw [same.2.2, same.1]; exact d), D, ?_⟩
  unfold Grown at g
  split at g
  · exact g
  · rename_i no
    have : B.layout.nonces.val = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => no ⟨y, hy, by
      obtain ⟨i, m⟩ := mem_zipIdx hy
      have := (h.lays.nonces _ m).1
      dsimp only at this; omega⟩
    exact ⟨by simp [g, this], by simp [g]⟩
omit Al in
theorem start_inv (O : LaysOut) (s q held o without) : ∃ a, batch.Batch.start sh k s (q, held) o without = .ok a ∧
    ∀ B out, a = .Ok (B, out) → ∃ x, Inv aes sh k B x := by
  rw [Batch.Proof.starts_holds A.words _ _ _ _ _ _ _ hs.group.row]
  rcases ea : asked sh.group.profile (bytes q.body.val) with _ | ⟨p', body⟩
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  obtain ⟨row, -, long, same⟩ := asked_ok hs.group.row ea
  dsimp only at row long same ⊢
  obtain ⟨a, e, t⟩ := spec_imp_exists (O A.words _ k.terms o without.1 row)
  rw [e, bind_tc_ok]
  obtain ⟨L, G⟩ | _ := a
  swap
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  obtain ⟨-, ok, fl, l⟩ := t L G rfl
  replace l : Lays sh.group.profile o L G := by
    rcases same with rfl | ⟨c, S, rfl⟩
    exacts [l, l.unnamed c]
  dsimp only
  split
  swap
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  rename_i u
  have len : q.body.val.length < 2 ^ 32 := by
    have := congrArg List.length u.2.2
    simp [orderBytes, bytes] at this long; omega
  obtain ⟨a, e, m⟩ := spec_imp_exists (E.joins A.words k s q held G hk ok len)
  rw [e, bind_tc_ok]
  obtain ⟨r, out⟩ | _ := a
  swap
  · exact ⟨.Err _, rfl, fun _ _ e => by cases e⟩
  refine ⟨_, rfl, ?_⟩
  rintro _ _ ⟨⟩
  generalize es : SeedEngine.Batch.start k s q _ G = z at m
  obtain _ | ⟨x, o'⟩ := z
  · exact m.elim
  obtain ⟨e1, e2, e3, e4⟩ := start_ok es
  exact ⟨x, .start k s q _ G x o' hk ok fl len es, m.1, e1 ▸ l, e2, .inl ⟨e3, e4, svec_val (by simp)⟩⟩
theorem reaches_inv (O : LaysOut) (h : Reaches aes sh k B) : ∃ x, Inv aes sh k B x := by
  induction h with
  | start s q held o w B out e =>
    obtain ⟨a, e', t⟩ := start_inv E A hs hk on O s q held o w
    exact t B out (ok_inj (e'.symm.trans e))
  | step B b out B' _ wet e ih =>
    obtain ⟨x, h⟩ := ih
    obtain ⟨a, B'', e', t⟩ := h.step E A Al hs hk on b wet
    cases ok_inj (e'.symm.trans e)
    exact t out rfl
theorem reaches_chained (O : LaysOut) (h : Reaches aes sh k B) : ∃ past, Chained.Reaches sh k B past ∧ ∀ x ∈ past, Engaged aes x := by
  induction h with
  | start s q held o w B out e =>
    obtain ⟨x, h⟩ := reaches_inv E A Al hs hk on O (.start s q held o w B out e)
    have l : Lays _ B.order B.layout B.run.plan := h.runs.fixed.1 ▸ h.lays
    have eo : B.order = o := by
      rw [Batch.Proof.starts_holds A.words _ _ _ _ _ _ _ hs.group.row] at e
      split at e
      · cases ok_inj e
      obtain ⟨_ | _, -, e⟩ := Tables.Proof.bind_inv e
      · dsimp only at e
        split at e
        · obtain ⟨_ | _, -, e⟩ := Tables.Proof.bind_inv e <;> cases ok_inj e
          rfl
        · cases ok_inj e
      · cases ok_inj e
    exact ⟨[], .start s q held o w B out e (eo ▸ l.laid) l.due, by simp⟩
  | step B b out B' h wet e ih =>
    obtain ⟨past, c, en⟩ := ih
    obtain ⟨x, h⟩ := reaches_inv E A Al hs hk on O h
    obtain ⟨a, r, e', t⟩ := h.take E A Al hs hk on b wet.1
    obtain ⟨⟨⟩⟩ | _ := a
    · obtain ⟨y, hy, Ry, -, -, -, T, -⟩ := t rfl
      exact ⟨_, .step B past b r out B' c e' T e, List.forall_mem_cons.2 ⟨⟨y, hy, Ry⟩, en⟩⟩
    · cases ok_inj (e.symm.trans (Batch.Proof.steps_holds aes A sh k B b _ r (loosened hs) hk.seeded' on.1 h.lays.fits.2.1 e'
        fun _ => h.same_me on e'))
theorem reaches_follows (O : LaysOut) (h : Reaches aes sh k B) : Engaged aes B.run ∧ (∃ past, Chained.Reaches sh k B past ∧ ∀ x ∈ past, Engaged aes x) ∧
    ∀ b r, WetReply aes k B b → Run.take B.run k b = .ok (.Ok (), r) →
      Engaged aes r ∧ ∀ d, ¬ Refuses B.layout r → ∃ y, Reached aes y ∧ Runs (worked sh B d r).run y ∧ y.Complete := by
  obtain ⟨x, i⟩ := reaches_inv E A Al hs hk on O h
  refine ⟨⟨x, i.reached, i.runs⟩, reaches_chained E A Al hs hk on O h, fun b r wet e => ?_⟩
  obtain ⟨a, r', e', t⟩ := i.take E A Al hs hk on b wet
  cases ok_inj (e'.symm.trans e)
  obtain ⟨x', h', R', e1, -, e3, -⟩ := t rfl
  refine ⟨⟨x', h', R'⟩, fun d no => ?_⟩
  have l : Lays _ B.order B.layout x'.plan := e1 ▸ i.lays
  obtain ⟨y, hy, Ry, same, all⟩ := gives_all _ h' R' e3 (welcome (sh := sh) hs.group.row R' l d)
  refine ⟨y, hy, by simpa only [worked, if_neg no] using Ry, fun w hw due => ?_⟩
  rw [same.1] at hw due ⊢
  rw [same.2.2] at due
  obtain ⟨lt, op⟩ := List.mem_filter.1 hw
  obtain ⟨kn, m⟩ := l.named w (List.mem_range.1 lt) (by simpa using op)
  exact ⟨fun _ => all w (.inr (gifted R' (List.mem_range.1 lt) due m d)), fun c => by simp [Knows, kn] at c⟩
omit A Al hs hk on in
theorem flows (O : LaysOut) : Flows := by
  intro aes A Al sh k hs hk on _
  have inv {B} (h : Reaches aes sh k B) := reaches_inv E A Al hs hk on O h
  refine ⟨fun s q held o w => (start_inv E A hs hk on O s q held o w).imp fun _ h => h.1, fun B b h => ?_⟩
  obtain ⟨x, h⟩ := inv h
  obtain ⟨a, r, e, t⟩ := h.finish E A hs hk on b
  refine ⟨h.lays.fits.2.1, fun r wet e => ?_, fun g r' e' => ?_, fun wet => ?_, ?_⟩
  · obtain ⟨a, r', e', t⟩ := h.take E A Al hs hk on b wet
    cases ok_inj (e'.symm.trans e)
    obtain ⟨x', -, R', e1, -, -, T, D, g⟩ := t rfl
    exact ⟨R'.fixed.1 ▸ e1 ▸ h.lays.laid, T, D, grown_le g h.lays.laid.shaped hs.group.row⟩
  · cases ok_inj (e.symm.trans e')
    exact t g rfl
  · obtain ⟨a, B', e, -⟩ := h.step E A Al hs hk on b wet
    exact ⟨_, e⟩
  · have F := (Batch.Proof.finishes_holds A.words sh B b a r).2 hs.group.row h.lays.fits.2.1 e
    obtain g | _ := a
    · obtain ⟨s1, s2, s3, s4⟩ := t g rfl
      refine spec_mono (F _ s1 s2 s3 s4) ?_
      rintro _ ⟨m, rfl, -, f⟩ _ ⟨⟩
      exact on.2.2.2.1 ▸ f
    · rw [F]; exact .ret nofun

end Refine.Frazil.Joined
