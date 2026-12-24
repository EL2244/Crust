import Refine.SeedEngineFirm.Proof.Sheet.Run.Rows
import Refine.SeedEngine.Proof.Run.Base
/-! # check, closed and closed_at -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open seed_engine.firm.account.record (Sent Record)
open seed_engine.firm.mirror (Mirror)
variable {S : Type} {inst : Sent S} {sent : S} {s : Sheet} {p : Page} {M : Mirror} {u : Reading} {names : Slice (Array U8 64#usize)}

theorem form_congr (aes) (g : Glass) (keys names) {a b : List ℕ} (h : ∀ w, w ∈ a ↔ w ∈ b) : g.form aes keys names a = g.form aes keys names b := by
  have : ∀ {a b : List ℕ}, (∀ w, w ∈ a → w ∈ b) → ∀ w, Needs g a w → Needs g b w := fun h w k => by
    induction k with
    | wanted m t => exact .wanted (h _ m) t
    | read _ m t ih => exact .read ih m t
  have e : Needs g a = Needs g b := funext fun w => propext ⟨this (fun w => (h w).1) w, this (fun w => (h w).2) w⟩
  unfold Glass.form
  rw [e]
theorem serves_spec (h : IsSheet s p) {P : Plan} (b : Bool) (f : P.firm.isSome) : firm.account.sheet.Sheet.serves s (bent P b) ⦃ x =>
    (x = true ↔ P.run = true ∧ P.terms = p.terms ∧ p.j ∈ members (preparers P)) ⦄ := by
  obtain ⟨-, e2, e3, e4, -, e6, -⟩ := bent_same P b
  unfold firm.account.sheet.Sheet.serves
  rw [e2, e3, e6, ← h.fixed.1, ← h.fixed.2.1, mem_members]
  split
  swap; · simp [*]
  step with (reads_holds (bent P b)).1 as ⟨x, hx⟩
  rw [if_pos (by rw [hx, e4, f]), termsEq_eq, bind_tc_ok]
  split
  swap; · simp_all
  split
  swap; · simp; scalar_tac
  have : s.j.val < 32 := by scalar_tac
  step as ⟨a, ha, _⟩
  step as ⟨c, hc, _⟩
  simp_all [has_bit ha hc, preparers]
variable (W : Words64) [X : Ext] {aes} (hA : Aes X aes) (hX : Aligns X)
include W hA hX
theorem rows_spec (hs : IsSheet s p) (hM : IsMirror M u.g) (F : FirmOk u.g.plan) (R : Rowed u.g.plan) (hk : Serves u.g.plan u.keys) (T : Tells inst sent u.closed u.msg)
    (hn : names.val.map (bytes ·.val) = u.names) (hv : u.record.views.val ≠ []) (few : M.words.val.length < 2 ^ 40) (own : p.owner = ownerOf u.keys)
    (x : Slice Usize) (hx : ∀ i ∈ nats x.val, i < u.g.plan.lines.val.length) (hl : x.val.length < cap) (k : Option Usize)
    (lt : ∀ n ∈ k, n.val < (tallies u.g.plan).length) (wait : Waiting aes u.keys u.g.bent M) {y} (e : u.rows aes p (nats x.val) (k.map fun n : Usize => n.val) = some y)
    (b : entries y.2.1.book < 2 ^ 30) : firm.account.sheet.Sheet.rows inst s u.keys M (names, u.record) sent x k ⦃ r s' M' => Matches (fun _ _ => True) r y.1 ∧
      IsSheet s' y.2.1 ∧ IsMirror M' y.2.2 ∧ Waiting aes u.keys u.g.bent M' ∧ M'.provers = M.provers ∧ M'.words.val.length ≤ M.words.val.length + 2 ^ 13 ⦄ := by
  unfold firm.account.sheet.Sheet.rows
  unfold Reading.rows at e
  have stop : ∀ {M' g}, IsMirror M' g → M'.provers = M.provers → M'.words = M.words → y = (.error .Order, p, g) →
      Matches (fun _ _ => True) (core.result.Result.Err Abort.Order : core.result.Result Unit Abort) y.1 ∧ IsSheet s y.2.1 ∧ IsMirror M' y.2.2 ∧
        Waiting aes u.keys u.g.bent M' ∧ M'.provers = M.provers ∧ M'.words.val.length ≤ M.words.val.length + 2 ^ 13 := fun h a1 a2 e => by
    subst e; exact ⟨rfl, hs, h, by unfold Waiting at *; rwa [a1, a2], a1, by rw [a2]; omega⟩
  have pm : M.plan = bent u.g.plan u.g.shadow := hM.plan.1
  obtain ⟨s1, s2, s3, -, s5, s6, s7, -⟩ := bent_same u.g.plan u.g.shadow
  have et : tallies u.g.bent = tallies u.g.plan := by unfold Glass.bent; cases u.g.shadow <;> rfl
  have er : rounds u.g.bent = rounds u.g.plan := by unfold Glass.bent; cases u.g.shadow <;> rfl
  have ep : preparers u.g.bent = preparers u.g.plan := congrArg (·.preparers.val) s3
  simp only [uncurry_apply_pair, T.1, bind_tc_ok, pm, Clone.plan]
  split
  swap; · rw [if_neg (by simp_all)] at e; exact (spec_ok _).2 (stop hM rfl rfl (Option.some.inj e).symm)
  step with serves_spec hs u.g.shadow F.kind.1 as ⟨z, hz⟩
  split
  swap; · rw [if_neg (by simp_all)] at e; exact (spec_ok _).2 (stop hM rfl rfl (Option.some.inj e).symm)
  obtain ⟨run, terms, mem⟩ := hz.1 ‹_›
  have O : Online u.g.bent := ⟨_, _, F, R, run, rfl⟩
  step with (records_holds W).2.1 u.record hv as ⟨d, hd⟩
  have lt' : ∀ n ∈ (k.map fun n : Usize => n.val), n < (tallies u.g.bent).length := by rw [et]; rintro n h; obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h; exact lt a ha
  refine spec_bind (course_spec (c := u.scene aes p u.g.mem (k.map fun n : Usize => n.val)) W O s hs.fixed.2.1 (mem_members.1 mem).1 x
    (by rw [← s5] at hx; exact hx) hl k rfl lt' d) fun o ho => ?_
  dsimp only at ho
  have el : min d.val (rounds u.g.bent) = u.last := by rw [hd, er]; rfl
  erw [el] at ho
  split at ho
  swap
  · subst ho
    rw [if_neg (by simp_all)] at e
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 (stop hM rfl rfl (Option.some.inj e).symm)
  rename_i cm
  obtain ⟨C, v, rfl, hC, hw⟩ := ho
  rw [if_pos ⟨‹_›, run, terms, mem, cm⟩, ← form_congr aes u.g u.keys u.names hw, ← hn] at e
  have last : u.last ≤ rounds u.g.bent := er ▸ min_le_right ..
  have inside : ∀ w ∈ v.deref.val, w.val < u.g.plan.nodes.val.length := fun w m =>
    (wanted_lt (c := u.scene aes p u.g.mem (k.map fun n : Usize => n.val)) O (by rw [← s5] at hx; exact hx) lt' last _ ((hw _).1 (List.mem_map_of_mem (by simpa using m)))).trans_eq Mirror.bent_len
  have MP := firmMirrored_holds _ F
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  have there := Mirror.form_there W hA hX MP hM u.keys names v.deref hk inside
  refine spec_bind (formsWires_holds W X aes hA hX M u.g u.keys names v.deref MP hM hk inside) fun ⟨good, M1⟩ ⟨f1, f2, f3, f4⟩ => ?_
  simp only [uncurry_apply_pair, deref_val] at f1 f2 f3 f4 there ⊢
  obtain ⟨g1, g2⟩ := form_same aes u.g u.keys (names.val.map (bytes ·.val)) (nats v.val)
  generalize u.g.form aes u.keys _ _ = g at *
  subst f1
  dsimp only at e
  split
  swap; · rw [if_pos ‹_›] at e; exact (spec_ok _).2 (stop f2 f3 f4 (Option.some.inj e).symm)
  rw [if_neg (by simpa)] at e
  split at e
  swap; · cases e
  rename_i passed ready
  obtain ⟨⟨z1, z2⟩, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  set c := u.scene aes p g.2.mem (k.map fun n : Usize => n.val) with hc
  have e : c.all (nats x.val) u.last (logIn u.record) ⟨p.book, noVecs, [], []⟩ = some (z1, z2) := e0
  have gb : g.2.bent = u.g.bent := by rw [Glass.bent, g1, g2]; rfl
  have views : u.last < c.views.val.length := by
    have := List.length_pos_iff.2 hv
    have : u.last ≤ u.record.views.val.length - 1 := (min_le_left ..).trans (by simp [logIn, Log.done])
    simp only [hc, Reading.scene, deref_val]; omega
  have St : Staged c p M1.store (nats x.val) u.last := ⟨O, ⟨s2.trans terms, rfl, ep ▸ mem, by simp [own, hc, Reading.scene, ownerOf]⟩,
    (gb ▸ f2.store : Stands u.g.bent M1.store g.2.mem), fun w m => there passed w (.inl ((hw w).2 m)), ⟨lt', cm, last, views⟩, by rw [← s5] at hx; exact hx⟩
  have C' : IsCourse c (nats x.val) u.last C := ⟨hC.plan, hC.check, hC.rounds⟩
  have cP : c.P = u.g.bent := rfl
  have cv : u.record.views.deref = c.views := rfl
  have ck : c.check = k.map fun n : Usize => n.val := rfl
  have cm' : ∀ r, c.msg r = u.msg r c.j := fun _ => rfl
  have cw : c.word = u.keys.map fun k r n => wordOf aes k (wordLabel (c.views.val.map (bytes ·.val))[0]! r (c.views.val.map (bytes ·.val))[r - 1]!) (preparers c.P)
      (asks c.P r) n c.j := by simp only [hc, Reading.scene, ep, deref_val]; rfl
  replace cm : c.commit ≤ u.last := cm
  replace b : entries z2.book < 2 ^ 30 := b
  clear_value c
  clear hC hw e0 el stop
  rw [← cP] at O lt' wait ⊢
  rw [← ck] at lt'
  rw [C'.plan.1, cv]
  step with (blanks_holds W).2.2 c.P.steps.len as ⟨n, hn'⟩
  have H : Holding c p s ⟨n, .new _, .new _⟩ ⟨p.book, noVecs, [], []⟩ := ⟨hs, ⟨by rw [hn']; simp, fun q h => by simp [hn', noVecs, IsVec]⟩, ⟨rfl, nofun, by simp⟩, by simp, by simp⟩
  have A : After c 0 ⟨p.book, noVecs, [], []⟩ := by
    refine ⟨fun q hq le => ?_, fun _ => rfl, fun ch le => ?_⟩
    · have := (O.place (whole_place St hq).1).rules.2.2.2.1; change 1 ≤ (step c.P q).round.val at this; omega
    · obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 ch
      have := (O.facts.2.2.2.2.2.2 (tallies c.P)[n]! (by rw [getElem!_pos (tallies c.P) n (lt' n en)]; exact List.getElem_mem _)).1
      simp only [Scene.commit, en, Option.elim_some] at le; omega
  have w1 : Waiting aes u.keys c.P M1 := by unfold Waiting at *; rwa [f3, f4]
  unfold Scene.all at e
  obtain ⟨y1, e1'⟩ : ∃ y1, (List.range' 1 u.last).forM (roundRows c (nats x.val)) ⟨p.book, noVecs, [], []⟩ = some y1 := by
    obtain ⟨_, _, e1, -⟩ | ⟨_, _, e1, -⟩ := then_some e <;> exact ⟨_, e1⟩
  have later : Grows (c.check.toList.forM fun n => do
      let opened ← (orElse .Malformed ((logIn u.record).replies c.P n) : Except Abort (List Vec))
      (List.range c.tests.length).forM (c.told n opened)) := grows_each (fun n => grows_then (fun w y e => by
        cases e' : (logIn u.record).replies c.P n <;> rw [e'] at e <;> cases e <;> rfl) fun o => tolds_grow c n o _) _
  have room : entries y1.2.book < 2 ^ 30 := by
    obtain ⟨_, _, e1, e2⟩ | ⟨_, _, e1, e2⟩ := then_some e <;> erw [e1'] at e1 <;> cases e1
    exacts [by cases e2; exact b, (later _ _ e2).trans_lt b]
  refine spec_bind (rounds_spec W hA St T cm' C' (fun key h => ⟨(hk key h).1, cP ▸ (hk key h).2.trans s2.symm⟩) cw
    H M1 ⟨f2.plan.1.trans (gb.trans cP.symm), rfl⟩ w1 (f4 ▸ few) A e1' room) fun ⟨r1, s1, M2, l1⟩ ⟨b1, b2, ⟨z, b3, b4⟩, b5, b6⟩ => ?_
  simp only [uncurry_apply_pair]
  subst b3
  have fin : ∀ {s' : Sheet} {q : Page}, IsSheet s' q → IsSheet s' q ∧ IsMirror { M1 with words := z } g.2 ∧ Waiting aes u.keys c.P { M1 with words := z } ∧
      M1.provers = M.provers ∧ z.val.length ≤ M.words.val.length + 2 ^ 13 := fun h => ⟨h, ⟨f2.plan, f2.kept, f2.store⟩, b5, f3, f4 ▸ b4⟩
  obtain ⟨a, w2, e1, e2⟩ | ⟨_, w2, e1, e2⟩ := then_some e <;> erw [e1'] at e1 <;> cases e1 <;> cases r1 <;> simp only [Matches] at b1
  · subst b1; cases e2
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, fin b2.sheet⟩
  simp only [branch_ok, bind_tc_ok]
  rcases k with _ | n <;> rw [ck] at e2
  · cases e2; exact (spec_ok _).2 ⟨trivial, fin b2.sheet⟩
  dsimp only
  step with replies_spec W O u.record hv n as ⟨o, ho⟩
  change ((do
    let opened ← (orElse .Malformed ((logIn u.record).replies c.P n.val) : Except Abort (List Vec))
    (List.range c.tests.length).forM (c.told n.val opened) : Rowing Unit) >>= fun _ => pure ()) w2 = _ at e2
  rw [bind_pure] at e2
  rcases Take.cases ho with ⟨rfl, e3⟩ | ⟨d', v', rfl, e3, hr⟩ <;> erw [e3] at e2 <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
  · cases e2; exact (spec_ok _).2 ⟨rfl, fin b2.sheet⟩
  obtain ⟨a1, -, a3⟩ := b6 rfl
  exact spec_bind (tests_spec W St ready n ck b2 ⟨fun q hq => a1 q hq ((whole_place St hq).2.2.le.trans cm), a3 (by rw [ck]; rfl) cm⟩ (min_le_left ..) d'.deref
    (by rwa [deref_val]) e2 b) fun ⟨_, _, _⟩ ⟨t1, t2⟩ => (spec_ok _).2 ⟨t1, fin t2⟩
omit hA hX X in
theorem name_spec (hs : IsSheet s p) (kind : U8) (n : Usize) (hn : names.val.map (bytes ·.val) = u.names) (few : names.val.length ≤ 255)
    (hv : u.record.views.val.length ≤ 2 ^ 16) (b : (p.note (u.title kind.val n.val)).named.length < 2 ^ 40) :
    firm.account.sheet.Sheet.name s kind n names u.record ⦃ s' => IsSheet s' (p.note (u.title kind.val n.val)) ⦄ := by
  unfold firm.account.sheet.Sheet.name
  have U := umax W
  have l0 : s.named.val.length = p.named.length := by rw [← hs.fixed.2.2.2, bytes_length]
  simp only [Page.note, Reading.title, Log.bytes, logIn, List.length_append, bytes_length] at b
  have fl : (names.val.flatMap (·.val)).length = 64 * names.val.length := by simp [List.length_flatMap, Nat.mul_comm]
  simp only [Std.lift, bind_tc_ok, core.slice.SliceArray.as_flattened]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v h => spec_bind (extend_spec _ _ (by simp [h]; omega)) fun v1 h1 => ?_
  rw [dif_pos (by omega), bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp only [h1, h, List.length_append, Slice.from_val, fl]; simp; omega)) fun v2 h2 => ?_
  step with (records_holds W).2.2.1 u.record (by simp [cap]; omega) (by omega) as ⟨r, hr⟩
  have lr := congrArg List.length hr
  have lv : ((u.record.views.val.map (bytes ·.val)).flatten).length = 64 * u.record.views.val.length := by
    simp [List.length_flatten, Function.comp_def, Nat.mul_comm]
  simp only [Log.bytes, logIn, List.length_append, bytes_length, le_length, lv] at lr
  refine spec_bind (extend_spec _ _ (by simp only [h2, h1, h, List.length_append, Slice.from_val, fl, deref_val]; simp; omega)) fun v4 h4 => (spec_ok _).2 (noted hs ?_)
  simp only [h4, h2, h1, h, bytes_append, deref_val, hr, to_slice_val, u32_to_le, low_four, Slice.from_val, show bytes (names.val.flatMap (·.val)) = (names.val.map (bytes ·.val)).flatten by
    rw [bytes, List.map_flatMap, List.flatMap_def]; rfl, Reading.title, ← hn, le_one,
    List.length_map, List.append_assoc, ← show names.len.val = names.val.length from rfl, ← low_byte]
  rfl
omit hA hX X W in
theorem rows_named {l c y} (e : u.rows aes p l c = some y) : y.2.1.named = p.named := by
  unfold Reading.rows at e
  dsimp only at e
  split at e
  swap; · cases e; rfl
  split at e
  · cases e; rfl
  split at e
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  · cases e
end Refine.SeedEngineFirm.Proof.Sheet.Run

namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Classical
open Refine.SeedEngine.Proof hiding cell
theorem runRows : RunRows := by
  intro W X aes hA hX S inst sent s p M u names hs hM F R hk T hn hv h16 few
  have pm : M.plan = bent u.g.plan u.g.shadow := hM.plan.1
  have MP := firmMirrored_holds _ F
  have et : tallies M.plan = tallies u.g.plan := by rw [pm]; cases u.g.shadow <;> rfl
  have L : LinesOk M.plan := by
    refine ⟨by rw [pm]; cases u.g.shadow <;> exact F.size.2.2.2.checks, fun L k => ?_⟩
    obtain ⟨a1, a2, a3⟩ := F.size.2.2.2.lines L (by rw [pm] at k; revert k; cases u.g.shadow <;> exact id)
    exact ⟨a1, fun w hw => pm ▸ (a2 w hw).trans_eq Mirror.bent_len.symm, fun v hu => pm ▸ (Mirror.bent_shownLow MP (a3 v hu)).1⟩
  have ln : names.val.length = u.names.length := by rw [← hn, List.length_map]
  have stop : ∀ {y}, Waiting aes u.keys u.g.bent M → some (Except.error Abort.Order, p, u.g) = some y →
      (ok (core.result.Result.Err Abort.Order, s, M) : Result (core.result.Result Unit Abort × _)) ⦃ r s M' => Matches (fun _ _ => True) r (y.1 : Except Abort Unit) ∧
        IsSheet s y.2.1 ∧ IsMirror M' y.2.2 ∧ Waiting aes u.keys u.g.bent M' ∧ M'.provers = M.provers ∧ M'.words.val.length ≤ M.words.val.length + 2 ^ 13 ⦄ :=
    fun w e => by cases e; exact (spec_ok _).2 ⟨rfl, hs, hM, w, rfl, by omega⟩
  have closed : ∀ a d : Usize, RowsOn aes u p M (u.closedAt p a.val d.val) (firm.account.sheet.Sheet.closed_at inst s u.keys M (names, u.record) sent (a, d)) := by
    intro a d y wait e room
    unfold firm.account.sheet.Sheet.closed_at
    simp only [Reading.closedAt] at e
    simp only [uncurry_apply_pair]
    step with fits_spec hs u.keys as ⟨b, hb⟩
    split
    swap; · rw [if_neg (by simp_all)] at e; exact stop wait e
    step with (records_holds W).2.1 u.record hv as ⟨n, hn'⟩
    split
    · rw [if_neg (by scalar_tac)] at e; exact stop wait e
    have w : System.Platform.numBits = 64 := W
    refine spec_bind (Usize.ShiftRight_IScalar_spec a 16#i32 (by simp) (by simp [w])) fun i ⟨hi, _⟩ => ?_
    replace hi : i.val = a.val >>> 16 := hi
    split
    · rw [if_neg fun k => by have := shr_zero.2 k.2.2.1; scalar_tac] at e; exact stop wait e
    split
    · rw [if_neg (by scalar_tac)] at e; exact stop wait e
    have a16 : a.val < 2 ^ 16 := shr_zero.1 (by scalar_tac)
    have dn : d.val ≤ (logIn u.record).done := by scalar_tac
    have d16 : d.val < 2 ^ 16 := by have := List.length_pos_iff.2 hv; simp [logIn, Log.done] at dn; omega
    rw [if_pos ⟨hb.1 ‹_›, dn, a16, by scalar_tac⟩, Option.elim_some] at e
    step with (listed_holds W _ L).2.2 d a (by simp [cap]; omega) as ⟨l, hl⟩
    have el : audited M.plan d.val a.val = audited u.g.plan d.val a.val := by
      rw [pm]
      refine (by cases u.g.shadow <;> rfl : audited (bent u.g.plan u.g.shadow) d.val a.val = (List.range u.g.plan.lines.val.length).filter fun i =>
        let L := line u.g.plan i; (∀ c < (tallies u.g.plan).length, (tallies u.g.plan)[c]!.commit.val < d.val → i ∉ under u.g.plan c) ∧ L.«name».val = a.val ∧
        (∀ w ∈ readBy L, (node (bent u.g.plan u.g.shadow) w).ready.val ≤ d.val) ∧
        (L.wire.isSome ∨ ∃ v ∈ L.public, (shown (bent u.g.plan u.g.shadow) v.val).ready.val ≤ d.val)).trans (List.filter_congr fun i hi => decide_eq_decide.2 ?_)
      have m : line u.g.plan i ∈ u.g.plan.lines.val := by rw [line, getElem!_pos u.g.plan.lines.val i (List.mem_range.1 hi)]; exact List.getElem_mem _
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr (forall₂_congr fun w _ => by rw [(Mirror.bent_shape w).2.2.1]) (or_congr_right
        (exists_congr fun v => and_congr_right fun hv => by rw [(Mirror.bent_shownLow MP ((F.size.2.2.2.lines _ m).2.2 v hv)).2]))
    refine spec_bind (Usize.ShiftLeft_IScalar_spec d 16#i32 (by simp) (by simp [w])) fun j ⟨hj, _⟩ => ?_
    have ej : j.val = d.val * 2 ^ 16 := by rw [hj]; simp [IScalar.toNat, Nat.shiftLeft_eq, Usize.size, Usize.numBits, w]; omega
    simp only [Std.lift, bind_tc_ok]
    have eo : (a ||| j).val = a.val + 2 ^ 16 * d.val := by rw [Scalar.or_high a16 ej, Nat.mul_comm]
    rw [← eo] at e
    step with name_spec W hs 2#u8 (a ||| j) hn (by scalar_tac) h16 (rows_named e ▸ room.2.2 :) as ⟨s1, h1⟩
    rw [← el, ← hl, ← deref_val] at e
    exact rows_spec W hA hX h1 hM F R hk T hn hv few (hb.1 ‹_›) l.deref (by rw [deref_val, hl, el]; exact fun i hi => List.mem_range.1 (List.mem_of_mem_filter hi))
      (by rw [deref_val, ← nats_length, hl, el]; exact (List.length_filter_le ..).trans_lt (by simpa using F.lengths.2.2.2.1)) none nofun wait
      (by rw [Option.map_none]; exact e) (by have := room.2.1; omega)
  refine ⟨fun c y wait e room => ?_, fun _ a => ⟨?_, closed a⟩⟩
  · unfold firm.account.sheet.Sheet.check
    simp only [Reading.check] at e
    simp only [uncurry_apply_pair]
    step with fits_spec hs u.keys as ⟨b, hb⟩
    split
    swap; · rw [if_neg (by simp_all)] at e; exact stop wait e
    step with (reads_holds M.plan).2.2.1 as ⟨t, ht⟩
    have lt : t.len.val = (tallies u.g.plan).length := by rw [← et, ← ht]; rfl
    split
    · rw [if_neg (by scalar_tac)] at e; exact stop wait e
    split
    · rw [if_neg (by scalar_tac)] at e; exact stop wait e
    have lc : c.val < (tallies u.g.plan).length := by scalar_tac
    rw [if_pos ⟨hb.1 ‹_›, lc, by scalar_tac⟩, Option.elim_some] at e
    step with (listed_holds W _ L).1 c (et ▸ lc) as ⟨l, hl⟩
    have el : under M.plan c.val = under u.g.plan c.val := by rw [under, et]; rfl
    step with name_spec W hs 1#u8 c hn (by scalar_tac) h16 (rows_named e ▸ room.2.2 :) as ⟨s1, h1⟩
    rw [← el, ← hl, ← deref_val] at e
    obtain ⟨k1, k2⟩ := F.size.2.2.2.checks _ lc
    exact rows_spec W hA hX h1 hM F R hk T hn hv few (hb.1 ‹_›) l.deref (by rwa [deref_val, hl, el]) (by rwa [deref_val, ← nats_length, hl, el]) (some c)
      (by rintro _ ⟨⟩; exact lc) wait (by rw [Option.map_some]; exact e) (by have := room.2.1; omega)
  · obtain ⟨d, e, hd⟩ := spec_imp_exists ((records_holds W).2.1 u.record hv)
    unfold firm.account.sheet.Sheet.closed
    simp only [uncurry_apply_pair, e, bind_tc_ok, ← hd]
    exact closed a d

end Refine.SeedEngineFirm.Proof.Sheet.Run
