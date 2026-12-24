import Refine.MoulinMajorityFull.Proof.Audit
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateRun
import Refine.MoulinMajorityFull.Proof.OpenLand
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.Prep
import Moulin.Proof.Chain.GateInst
open Common MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : coordinator.Relay} {D : RunState G} {b : Board G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open MoulinMajority.ByteBlame.Road (Batch WordFits)
open Finset

structure Before (D : RunState G) : Prop where
  (attempts : D.l.attempts = 0) (start : D.l.start = 0) (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) (nu : D.nu.length = 64) (dr : D.dr.length = 64)
namespace AtRunState'
variable {X : Tables}
theorem awaited (ok : G.Ok) (hb : Batch t) {n} (lt : n < 17) : ∃ j ∈ t.parties, ∃ f ∈ t.rounds.getD n [], j ∈ f.senders t := by
  obtain ⟨j, hd⟩ := List.exists_mem_of_length_pos (show 0 < t.dealers.length by have := dealers_ge ok hb.1; omega)
  have hi := dealers_subset t (List.mem_toFinset.2 hd)
  have ho := olds_mem.2 hi
  refine ⟨j, hi, ?_⟩
  obtain ⟨S', key, ⟨K, _ | k, w⟩, rfl⟩ := hb.form <;> interval_cases n <;> simp [Task.rounds, checkRounds, Field.senders, hd, ho]
theorem word_facts (hb : Batch D.l.task) (h : Before D) (lt : D.l.n < 18) {w} (hw : Computes X D.word w) : WordFits D.l w ∧ ((∀ f ∈ D.l.fields, ¬ Added f) →
    w = if Field.packed 11 ∈ D.l.fields then MoulinMajority.pack [(false, D.l.task.slots * openedIn D.l.task 11)] 0 else []) := by
  have nu := h.nu; have dr := h.dr
  have : (D.l.n = 1 ∨ D.l.n = 2) ∧ w.length = 64 ∨ D.l.n = (if D.l.task.slots = 0 then 3 else 6) ∧ (∃ v, w = MoulinMajority.pack [(true, 1536 * D.l.task.attempts)] v) ∨
      D.l.n ≠ 1 ∧ D.l.n ≠ 2 ∧ D.l.n ≠ (if D.l.task.slots = 0 then 3 else 6) ∧
        w = if D.l.task.slots ≠ 0 ∧ D.l.n = 10 then MoulinMajority.pack [(false, D.l.task.slots * openedIn D.l.task 11)] 0 else [] := by
    unfold RunState.word at hw
    simp only [h.attempts, ne_eq, not_true, if_false] at hw
    split_ifs at hw with a1 a2 a3 a4 a5 a6
    · rw [computes_eq hw (computes_pure _)]; exact .inl ⟨.inl a1, nu⟩
    · rw [computes_eq hw (computes_pure _)]; exact .inl ⟨.inr a2, dr⟩
    all_goals first
      | (rw [computes_eq hw ((computes_ora _).map _)]; exact .inr (.inl ⟨by simp [*], _, rfl⟩))
      | (rw [computes_eq hw (computes_pure _)]; exact .inr (.inr ⟨a1, a2, by simp [*], by simp [*]⟩))
  rw [WordFits, Link.fields, if_pos h.attempts]
  clear hw
  obtain ⟨S', key, ⟨K, _ | k, v⟩, e⟩ := hb.form <;> rw [e] at this ⊢ <;> generalize D.l.n = n at this lt <;> interval_cases n <;>
    simp [Task.slots, Task.attempts] at this <;> simp [Task.rounds, checkRounds, Added, Task.slots, this] <;> exact ⟨_, rfl⟩
theorem word_fits (hb : Batch D.l.task) (h : Before D) (lt : D.l.n < 18) {w} (hw : Computes X D.word w) : WordFits D.l w := (word_facts hb h lt hw).1
theorem give_facts (hb : Batch t) (n) (lt : n < 18) : let F := t.rounds.getD n []
    (F = if t.slots ≠ 0 ∧ n < 18 then F else codeFields F) ∧ (¬ (t.slots = 0 ∨ n < 2 ∨ 10 < n) → Field.packed (n + 1) ∈ F) := by
  obtain ⟨S', key, ⟨K, _ | k, v⟩, rfl⟩ := hb.form <;> interval_cases n <;> simp [Task.rounds, checkRounds, codeFields, Task.slots]
def earlyBoard (D : RunState G) (w : Bytes) : Board G := let flat := D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n
  { fields := D.l.task.rounds.getD D.l.n [], n := D.l.n, word := w, last := false, logged := true
    sums := if flat then [] else ((D.past.getD 1 {}).held.getD 0 []).getD 0 []
    covers := if flat then [] else (List.range (openedIn D.l.task (D.l.n + 1))).map (coverOf D.l.task D.drawn (D.l.n + 1)) }
theorem _root_.Refine.MoulinMajorityFull.Coordinator.RunStateIn.fresh (e : RunStateIn tt d D) (lt : D.l.n < 17) : D.kept = false ∧ D.l.task = tt := by
  have : D.kept = false := by cases q : D.kept; exacts [rfl, absurd (e.late q).2.1 (by omega)]
  exact ⟨this, by simpa [this] using e.under⟩
theorem early_boards (e : RunStateIn tt d D) (h : Before D) (lt : D.l.n < if D.l.task.slots = 0 then 16 else 17) {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (fi : List.Forall₂ (FieldIs D.l.task D.l.n (D.l.n = 2)) fs.val (codeFields (D.l.task.rounds.getD D.l.n [])))
    (ot : ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4) (en : ∀ c ∈ fs.val, c.entry.val.length ≤ 5) {w} (hw : Computes X D.word w)
    (wd : ∀ k f, (codeFields (D.l.task.rounds.getD D.l.n []))[k]? = some f → Added f → (owned dt.val).getD k [] = w)
    (tb : List.Forall₂ (Tabled D.l.task (earlyBoard D w).covers) fs.val (codeFields (D.l.task.rounds.getD D.l.n [])))
    (sm : ∀ k m, (codeFields (D.l.task.rounds.getD D.l.n []))[k]? = some (.packed m) → m ≠ 2 → (owned dt.val).getD k [] = (earlyBoard D w).sums)
    (sf : ∀ m ≠ 2, Field.packed m ∈ D.l.task.rounds.getD D.l.n [] → ∃ v, (earlyBoard D w).sums = MoulinMajority.pack [(false, D.l.task.slots * coverCount D.l.task)] v)
    (rd : Read D.l.task fs.val (D.l.task.rounds.getD D.l.n [])) :
    Boards X tt d fs dt false true D .other (earlyBoard D w) := by
  have l17 : D.l.n < 17 := by split_ifs at lt <;> omega
  obtain ⟨kp, rfl⟩ := e.fresh l17
  have hb := e.group.batch
  have F : D.l.fields = D.l.task.rounds.getD D.l.n [] := if_pos h.attempts
  have st := h.start
  obtain ⟨wf, idle⟩ := word_facts hb h (by omega) hw
  obtain ⟨g1, g2⟩ := give_facts hb D.l.n (by omega)
  refine ⟨?_, ⟨by show D.l.n < 32; omega, awaited e.group.ok hb l17, D.l, rfl, ⟨F.symm, fun _ _ _ => rfl⟩, wf, by rw [h.attempts]; omega, h.small.1, h.small.2, sf⟩,
    ⟨by rw [e.staged, kp, st]; simp [earlyBoard], rfl, rfl, e.kept.trans kp, by simpa [earlyBoard, Board.summed] using fi, wd, by rw [F] at idle; exact idle, g1, rd, ⟨by simp [earlyBoard]; omega, nofun⟩, tb, sm, fun u => ?_⟩,
    by omega, ot, en⟩
  · have cb : Computes X (D.lively .other).boarding _ := hw.map _
    convert cb using 1
    simp [earlyBoard, RunState.lively, st, h.attempts, lt, kp, Link.fields]
  · have : D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n := by_contra fun c => u _ (by omega) (g2 c)
    exact ⟨if_pos this, if_pos this⟩
theorem tabled_plain {cv} : ∀ {cs : List wire.Field} {F : List (MoulinMajority.Field G)}, cs.length = F.length → (∀ m, Field.packed m ∉ F) → List.Forall₂ (Tabled t cv) cs F
  | [], [], _, _ => .nil
  | _ :: _, f :: _, e, h => .cons (by cases f <;> first | trivial | exact (h _ List.mem_cons_self).elim)
      (tabled_plain (Nat.succ.inj e) fun m u => h m (List.mem_cons_of_mem _ u))
theorem runState_round (e : RunStateIn tt d D) (h : Before D) (lt : D.l.n < if D.l.task.slots = 0 then 16 else 17) (flat : D.l.task.slots = 0 ∨ D.l.n = 0 ∨ 10 < D.l.n)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    (fi : List.Forall₂ (FieldIs D.l.task D.l.n (D.l.n = 2)) fs.val (D.l.task.rounds.getD D.l.n [])) (ot : ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4)
    {w} (hw : Computes X D.word w) (wd : ∀ k f, (D.l.task.rounds.getD D.l.n [])[k]? = some f → Added f → (owned dt.val).getD k [] = w)
    (rd : Read D.l.task fs.val (D.l.task.rounds.getD D.l.n [])) :
    Boards X tt d fs dt false true D .other (earlyBoard D w) ∧ ∀ bd ec li sp, RunStateRound X tt fs dt D bd ec li sp .other := by
  have np : ∀ f ∈ D.l.task.rounds.getD D.l.n [], Packs f = false := by
    obtain ⟨S', key, ⟨K, _ | k, v⟩, q⟩ := e.group.batch.form <;> rw [q] at flat lt ⊢ <;> generalize D.l.n = n at flat lt <;>
      simp only [Task.slots, if_true, Nat.succ_ne_zero, if_false, false_or] at flat lt <;> interval_cases n <;> first | omega | simp [Task.rounds, checkRounds, Packs]
  have n1 (m) : Field.packed m ∉ D.l.task.rounds.getD D.l.n [] := fun u => nomatch np _ u
  have cf := code_plain (F := D.l.task.rounds.getD D.l.n []) fun _ u => nomatch np _ u
  have sl := (slim_fields e.group (l := D.l) rfl (by rw [h.attempts]; omega) h.small.1 h.small.2).2
  rw [show D.l.fields = _ from if_pos h.attempts] at sl
  have en : ∀ c ∈ fs.val, c.entry.val.length ≤ 5 := fun c m => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    have := (List.forall₂_iff_get.1 fi).2 k hk (fi.length_eq ▸ hk)
    exact entry_le this (sl _ (List.get_mem ..)) fun m u => n1 m (u ▸ List.get_mem ..)
  have hb := early_boards e h lt (cf.symm ▸ fi) ot en hw (cf.symm ▸ wd) (cf.symm ▸ tabled_plain fi.length_eq n1)
    (by rw [cf]; exact fun k m u => (n1 m (List.mem_of_getElem? u)).elim) (fun m _ u => (n1 m u).elim) rd
  refine ⟨hb, fun _ _ _ _ => ⟨_, hb.1, hb.2.1, ?_, ot, en, by have := h.start; omega⟩⟩
  have := hb.2.2.1
  rwa [← this.n, e.kept, show true = decide (D.l.attempts = 0 ∧ D.l.n ≤ if D.l.task.slots = 0 then 16 else 17) by simp [h.attempts, lt.le]] at this
theorem cut_cargo {l : Link G} (hb : Batch l.task) (sd : b.Sound l.task) (bf : b.fields = l.fields) {c} (br : b.Brings l.task c) :
    ∃ l' m, l'.task = l.task ∧ l'.fields = l.fields ∧ Road.Fitted l' m ∧ c = b.cargo l.task m ∧
      cutCommon l c.common = ⟨Road.csOf' l' m (said b l.task m), []⟩ := by
  obtain ⟨-, -, l', lt, on, wf, -⟩ := sd
  obtain ⟨m, hm, rfl⟩ := br
  have ef : l'.fields = l.fields := on.fields.symm.trans bf
  rw [← lt] at hm hb
  refine ⟨l', m, lt, ef, fitted_of on hm, rfl, ?_⟩
  have := cutCommon_formed (given := 0) hb (fitted_of on hm) (said_fits on wf m)
  rw [← common_said on, lt] at this
  rw [← this, cutCommon, cutCommon, ef, lt]; rfl
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem runState_sums (hb : Batch t) {fs fs' ld D' y k} (bs : BesideFields k fs fs') (o : RunStateOut X.toTables t fs' ld D' y) : SumsAt ld k y.r := by
  obtain ⟨D, b, c, sp, rfl, cb, sd, la, -, -, e⟩ := o
  obtain ⟨w, -, eb⟩ := boarding_eq cb
  have bf : b.fields = D.l.fields := by rw [eb]
  obtain ⟨s, rest, F⟩ : ∃ s rest, D.l.fields = .sum s [(false, k)] :: rest := by
    obtain ⟨n, rfl, f, ef, e⟩ := bs
    have a := la.is.fields
    rw [la.fields, e, bf] at a
    obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
    obtain rfl : f' = f := by simpa [e'] using ef
    generalize D.l.fields = u at a
    cases a with | cons a _ => exact ⟨_, _, by rw [a.unique (shown_fieldIs sp _ _)]⟩
  obtain ⟨l', m, -, ef, -, ec, cut⟩ := cut_cargo hb sd bf la.brings
  let v := (s.map fun j => MoulinMajority.unpack [(false, k)] ((pieceAt m j 0).headD [])).sum
  have er : y.r.sum = MoulinMajority.unpack [(false, k)] (MoulinMajority.pack [(false, k)] v) := by
    rw [show y.r = _ from congrArg (fun z => match z.1 with | .done z => z.1 | _ => {}) e]
    simp only [landed, Link.common, cut, Cut.find, Road.csOf', ef, F, List.zipIdx_cons, List.flatMap_cons, Road.csAt]
    rfl
  have cm : bytesOf (·.common D.l.task) b.fields 0 c.common = MoulinMajority.pack [(false, k)] v := by
    rw [ec, bytesOf, Board.cargo, Board.common, bf, F]
    simp only [List.zipIdx_cons, List.flatMap_cons, List.take_zero, formsOf, List.flatMap_nil, fieldForms, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Field.common, formsSize, List.map_nil, List.sum_nil, List.drop_zero, List.map_cons, List.sum_cons, add_zero]
    exact List.take_left' (Byte.pack_length _ _)
  refine spec_mono (landed_values_p_spec la.is la.fits 0#usize (by simp [bf, F]) (m := k) (by simp [fieldForms, bf, F, Field.common])) fun r h => ?_
  obtain ⟨a, e'⟩ := Bits.holdsP_iff.1 h
  refine ⟨a, e'.trans ?_⟩
  rw [show (0#usize).val = 0 from rfl, cm, landedSums, er]
  simp [Bits.wordsOf, Function.comp_def]
theorem runState_show_beside (e : RunStateAt tt t d D) (k0 : t.slots = 0) (h : Before D) (lt : D.l.n < 16) {c : program.Program} {m : Prog} (hc : Prog.Is c m) {rest}
    (F : t.rounds.getD D.l.n [] = .sum t.dealers [(false, m.waiting)] :: rest) (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8))
    (fi : List.Forall₂ (FieldIs t D.l.n (D.l.n = 2)) fs.val rest) (ot : ∀ c ∈ fs.val, c.other_entry.val.length ≤ 4) (few : fs.val.length ≤ 4 ∧ dt.val.length ≤ 4)
    {w} (hw : Computes X.toTables D.word w) (wd : ∀ k f, rest[k]? = some f → Added f → (owned dt.val).getD k [] = w)
    (bd ec li) :
    Meets X.toTables (fun z : coordinator.Relay × program.Program => runStateLine tt z.1) endKind (prep.reveal_beside Relay.Insts.Moulin_majority_fullPrepRunning d c fs dt)
      (((role (G := G)).head bd ec li false .other).run D) (runStateLine tt d) fun r z v => RunStateAt tt t z.1 v.2 ∧ ∃ fs' ld y, BesideFields m.waiting fs fs' ∧
        r = .Ok ld ∧ v.1 = .done y ∧ RunStateFrom X.toTables D fs' ld v.2 y ∧ Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧ Ext c z.2 := by
  obtain ⟨e0, rfl, e1⟩ := e
  have big := usize_32
  refine show_beside_meets (runState_running_from tt D) ⟨e0, rfl, e1⟩ hc ⟨_, rfl⟩ fs dt (by omega) (by omega) (fun x fs' dt' _ ⟨n, en, f, ef, e⟩ ed => ⟨?_, rfl, rfl, rfl⟩)
    fun _ _ _ _ _ bs _ o => runState_sums e0.group.batch bs o.out
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  refine (runState_round e0 h (by rwa [if_pos k0]) (.inl k0) (by rw [F, e, ← en]; exact .cons (shown_fieldIs sp _ _) fi) (fun x u => ?_) hw (fun k g a u => ?_) (absurd k0)).2 _ _ _ _
  · rw [e] at u
    rcases List.mem_cons.1 u with rfl | u
    · rw [sp.2.2.2.2.1, show x.entry.val.length = 1 from sp.2.2.2.1.length_eq]; omega
    · exact ot x u
  · rw [F] at a
    rcases k with _ | k
    · cases a; exact u.elim
    · rw [ed]; exact wd k g a u
theorem runState_audit (e : RunStateIn tt d D) (z : D.l.attempts = 0) (n : D.l.n = 4) (hK : D.l.task.attempts ≠ 0) (hA : D.l.audited = D.drawn.audited) {dr : audit.Drawn}
    (hd : Audit.DrawnIs dr D.l.task D.drawn.audited D.drawn.rows) (on : audit.Rounding) (first told : link.received.Received)
    (h : Audit.Audits D d.quorum.val first told) (ho : Audit.RoundingIs on D.l.task D.l.sid D.l.ditherSalt) (dy : Slice field.Fq) (hy : Audit.Tab Audit.IsQ dy.val (2816 * D.l.task.candidates) D.dy) (li sp) :
    Meets X.toTables (runStateLine tt) endKind (dr.test d on first dy told) ((RunState.after li sp).run D) (runStateLine tt d)
      fun r d' v => r = .Ok () ∧ v.2 = D ∧ RunStateIn tt d' D := by
  have hc := e.group
  have R : #D.l.task.rounders ≤ D.l.task.partyList.length := by
    rw [Task.partyList, length_sort]; exact card_le_card fun _ u => Linking.Keep.mem_olds.1 (List.mem_of_mem_take (List.mem_toFinset.1 u))
  have z0 : d.found.cheaters.val.length = 0 := by simpa [toldOf, nats] using congrArg (·.blamed.length) e.clear.2.1
  obtain ⟨⟨r, d'⟩, ec, ⟨k1, k2⟩, er⟩ := spec_imp_exists (Audit.test_spec hc.ok hc.batch.1 hK hA hd d on first told h ho dy hy
    (Named := fun l e' => e' = { d with found := e'.found } ∧
      toldOf e'.found = { blamed := l.map fun p => (D.l.task.partyList[p]?.map G.point).getD 0 }) fun s lt few => by
      have ea : nats s.val = (s.val.filterMap fun p => D.l.task.partyList[p.val]?).map D.l.task.partyList.idxOf ∧
          (s.val.filterMap fun p => D.l.task.partyList[p.val]?).map G.point = (nats s.val).map fun p => (D.l.task.partyList[p]?.map G.point).getD 0 := by
        generalize s.val = u at lt
        induction u with
        | nil => exact ⟨rfl, rfl⟩
        | cons p u ih =>
          have hp : p.val < D.l.task.partyList.length := (lt p List.mem_cons_self).trans_le R
          obtain ⟨a, b⟩ := ih fun x m => lt x (List.mem_cons_of_mem _ m)
          simp only [nats] at a b
          simp [nats, hp, (olds_nodup _).idxOf_getElem, ← a, b]
      refine spec_mono (name_spec hc s (fun j m => ?_) ea.1 (by have := List.length_filterMap_le (fun p : Usize => D.l.task.partyList[p.val]?) s.val; omega))
        fun d' ⟨a, b⟩ => ⟨by rw [a], a, by rw [b, e.clear.2.1, ea.2]; rfl⟩
      obtain ⟨p, -, q⟩ := List.mem_filterMap.1 m; exact List.mem_of_getElem? q)
  dsimp only at k1 k2 er
  set names := (D.l.task.rounders.sort (· ≤ ·)).filter (Audit.failsAt X.toTables D) with en
  have sub : names ⊆ D.l.task.partyList := fun j m => by
    have := (List.mem_filter.1 m).1; rw [Audit.rounders_take hc.ok hc.batch.1] at this; exact List.mem_of_mem_take this
  rw [List.map_map, List.map_congr_left (g := G.point) fun j m => by simp [List.getElem?_idxOf (sub m)]] at k2
  have run : (RunState.after li sp).run D = D.audit >>= fun u => pure (u, D) := by
    simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind]
    rw [if_pos ⟨z, by split_ifs <;> omega⟩, if_pos n]; rfl
  intro _
  rw [run, exec_prg_bind, Audit.audit_exec, ec]
  dsimp only
  by_cases c : names = []
  · rw [c] at k2
    have cl : d'.channel.left = [] ∧ toldOf d'.found = {} ∧ d'.channel.out = none ∧ d'.channel.stopped = false := by
      rw [k1]; exact ⟨e.clear.1, k2, e.clear.2.2⟩
    have ln : runStateLine tt d' = runStateLine tt d := by rw [line_clear cl, line_clear e.clear, k1]
    rw [if_neg (not_not.2 c)]
    by_cases p : Audit.PassesAt X.toTables D
    · rw [if_pos p]; rw [if_pos ⟨c, p⟩] at er
      exact ⟨r, d', rfl, ln, er, rfl, ⟨k1 ▸ e.group, k1 ▸ e.sid, k1 ▸ e.digest, k1 ▸ e.logged, k1 ▸ e.kept, k1 ▸ e.staged, cl⟩, e.under, e.late⟩
    · rw [if_neg p]; rw [if_neg fun u => p u.2] at er
      exact ⟨r, d', rfl, ln, er ▸ rfl⟩
  · rw [if_pos c]; rw [if_neg fun u => c u.1] at er
    refine ⟨r, d', rfl, ?_, er ▸ rfl⟩
    rw [k1, runStateLine_found ⟨e.clear.1, e.clear.2.1, e.clear.2.2.2⟩ _ (by rw [k2]; simpa using c) (by rw [k2]; exact ⟨rfl, rfl⟩), k2]
end Refine.MoulinMajorityFull.Coordinator
