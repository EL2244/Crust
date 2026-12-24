import Refine.FrazilRobust.Proof.Coordinator.Trial
import Refine.FrazilRobust.Proof.Coordinator.Store
import Refine.FrazilRobust.Proof.Watch
/-! # The request and the rounds of a batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

/-! ## The request -/
omit X in
theorem salt_spec (s : Slice U8) : coordinator.salt s ⦃ o => if s.val.length = 64 then ∃ x, o = some x ∧ x.val = s.val else o = none ⦄ := by
  unfold coordinator.salt
  dsimp only
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have c : s.val.length = 64 := by scalar_tac
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨z, hz⟩
  rw [if_pos c]
  exact ⟨_, rfl, by simp [hz, Array.from_slice, c]⟩
omit X in
theorem salts_spec (got : Slice (Option (alloc.vec.Vec U8))) (all : Slice Usize) {U} (e : nats all.val = rising U) (hU : U < 2 ^ got.val.length) :
    coordinator.salts got all ⦃ v b => v.val.map (bytes ·.val) = ((rising U).map (gotIn got.val).at).filter (·.length = 64) ∧
      blamed b = (gotIn got.val).blame (rising U) fun j => ((gotIn got.val).at j).length ≠ 64 ⦄ := by
  unfold coordinator.salts coordinator.salts_loop
  have n : all.val.length = (rising U).length := by simpa using congrArg List.length e
  have := rising_le U; have := usize_big
  step with default_spec as ⟨b, hb⟩
  refine over_loop (rising U) _ (fun k (y : alloc.vec.Vec Digest × Blame) => y.1.val.map (bytes ·.val) = (k.map (gotIn got.val).at).filter (·.length = 64) ∧
    blamed y.2 = (gotIn got.val).blame k fun j => ((gotIn got.val).at j).length ≠ 64) _ _ _ (by simpa using n) ⟨rfl, hb⟩ ?_ ?_
  · rintro i it it' ⟨v, b⟩ hi e' ⟨k1, k2⟩
    simp only [coordinator.salts_loop.body, e', bind_tc_ok]
    dsimp only at k1 k2
    obtain ⟨_, m1, m2, m3, -⟩ := member_at e hU i.val (by omega)
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (Slice.index_usize_spec all i (by simp; omega))
    rw [← hj] at m1 m2 m3
    simp only [uncurry_apply_pair, ej, bind_tc_ok]
    step with bytes_spec got j m2 as ⟨s, hs⟩
    have ls : ((gotIn got.val).at j.val).length = s.val.length := by rw [← hs, bytes_length]
    rw [← m1, blame_concat', ← k2, List.map_append, List.filter_append, ← k1, List.map_singleton]
    refine spec_bind (salt_spec s) fun o ho => ?_
    by_cases c : s.val.length = 64
    swap
    · rw [if_neg c] at ho
      rw [← ls] at c
      simp only [ho]
      step as ⟨o, ho⟩
      step with fault_spec b j _ m3 as ⟨b2, hb⟩
      exact ⟨_, rfl, by simp [c], by rw [if_pos c, hb, ho, ← is_some_got m2]; rfl⟩
    · rw [if_pos c] at ho
      obtain ⟨z, rfl, hz⟩ := ho
      rw [← ls] at c
      have : v.val.length ≤ i.val := by
        have := congrArg List.length k1
        have := List.length_filter_le (fun x : Bytes => decide (x.length = 64)) (((rising U).take i.val).map (gotIn got.val).at)
        simp only [List.length_map, List.length_take] at *; omega
      step with alloc.vec.Vec.push_spec v _ (by omega) as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [List.filter_cons_of_pos (by simpa), hw, ← hs]; simp [hz], by rw [if_neg (by simpa)]⟩
  · rintro it it' ⟨v, b⟩ e' k
    simp only [coordinator.salts_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
omit X in
theorem salted_bytes (x : Array U8 32#usize) : salted (bytes x.val) = x :=
  Std.Array.ext _ _ (bytes_inj.1 (epsilon_spec (p := fun y : Array U8 32#usize => bytes y.val = bytes x.val) ⟨x, rfl⟩))
omit X in
/-- A request is short, and its watch takes the terms. -/
theorem requests_fit {U salts o size k y} (hs : salts.val.length ≤ 32) (h : (requests g t U salts o size k).run = .ok (.ok y)) :
    y.1.terms = t ∧ y.2.length < 2 ^ 20 := by
  unfold requests at h
  iterate 6 obtain ⟨_, -, ⟨⟩⟩ | ⟨_, -, h⟩ := bind_ok h
  cases ok_inj h
  refine ⟨rfl, ?_⟩
  have := usize_big
  have : ∀ l : List Digest, (l.map fun s => bytes s.val).flatten.length = 64 * l.length := fun l => by induction l <;> simp_all <;> omega
  simp only [requestBytes, List.length_append, bytes_length, le_length, this, toVec_le salts.property]
  rw [← bytes_length, ← bytes_length (bytesOf _).val, bytes_bytesOf (by simp [bodyOf]; omega)]
  simp [bodyOf]; omega
theorem St.breaks (h : St g t B R a β C O E) (b : Bool) : St g t B R a β { C with broken := C.broken || b } { O with broken := O.broken || b } E :=
  h.move { h.fields with broken := by rw [h.fields.broken] } { h.inv with stock := { h.inv.stock with
    count := fun x m => ⟨(h.inv.stock.count x m).1, fun c => (h.inv.stock.count x m).2 fun k => c (by simp [k])⟩ } }
theorem request_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (o : items.Order) (U : U32) (hU : U.val < 2 ^ g.profile.n.val)
    (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (Coordinator.request C o U got) (O.request g t o U.val (gotIn got.val)) := by
  unfold Coordinator.request Office.request
  have M := h.ground.max
  have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  refine .step (members_spec U) fun all e => .step (salts_spec got.deref all.deref (U := U.val) (by rwa [deref_val]) (by rwa [deref_val, lg])) fun ⟨v, b⟩ ⟨k1, k2⟩ => ?_
  simp only [deref_val, uncurry_apply_pair] at k1 k2 ⊢
  have lv : v.val.length ≤ 32 := by
    have := congrArg List.length k1
    have := List.length_filter_le (fun x : Bytes => decide (x.length = 64)) ((rising U.val).map (gotIn got.val).at)
    have := rising_le U.val
    simp only [List.length_map] at *; omega
  have hb : (blamed b).any < 2 ^ g.profile.n.val := k2 ▸ blame_lt _ _ fun j => rising_lt hU
  rw [← k1, ← k2]
  refine .step (SeedEngineFirm.Proof.flatten_spec v.deref (by simp; omega)) fun s hs => .step (draw_spec h (by omega) s) fun ⟨x, C1⟩ ⟨q1, q2⟩ => ?_
  rw [hs, deref_val] at q1 q2
  have ch : C1.choice.audited.val = O.choice.audited.val := congrArg (·.audited.val) q2.fields.choice
  rw [← q1, salted_bytes, ← ch, set_self, show sliceOf (vec ((v.val.map fun x => bytes x.val).map digestOf)) = v.deref by
    simp [Function.comp_def, toVec_self, sliceOf]]
  generalize (O.draw _).1 = N at q2 ⊢
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (any_spec b)
  have fail : (do let self2 ← Coordinator.settle { C1 with broken := C1.broken || decide (i = 0#u32) } b; Coordinator.next self2) ⦃
      Gave g t B R (({ N with broken := N.broken || decide ((blamed b).any = 0) }.settle g (blamed b)).next g) ⦄ := by
    rw [show decide ((blamed b).any = 0) = decide (i = 0#u32) by rw [← hi, decide_eq_decide]; scalar_tac]
    exact spec_bind (settle_spec (q2.breaks _) (by omega) b rfl hb) fun C2 k => next_spec k (by omega)
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ei, bind_tc_ok, Std.lift]
  split
  swap
  · rw [if_neg (by rw [← hi]; scalar_tac), pure_bind]
    exact Turns'.pure fail
  rw [if_pos (by rw [← hi]; scalar_tac)]
  refine .bind (fun found e => ?_) fun _ e => by obtain ⟨_, -, ⟨⟩⟩ := thenMap_ok e
  obtain ⟨y, ey, ⟨⟩⟩ := thenMap_ok e
  obtain ⟨aes, sound⟩ := h.sound
  have := (watches_holds aes sound g h.ground.group).1 t U v.deref o C1.choice.audited x h.ground.terms.1 h.ground.terms.2 y ey
  rw [← q2.group, ← q2.terms] at this
  refine Turns'.pure (spec_bind this fun z hz => ?_)
  rcases y with err | y
  · rw [matches_err' hz]; exact fail
  obtain ⟨⟨w, req⟩, rfl, rfl, fit⟩ := matches_ok' hz
  have sm := requests_fit (by simpa) ey
  have := send_spec (w := .batch w) q2 (by omega) (.Batch w) U letter.JOIN (Array.make 1#usize [req]).to_slice rfl ⟨q2.group ▸ fit, sm.1, by simp⟩ hU
    (by simp [letter.JOIN, Answered]) (fills_one _ _ (by have := sm.2; simp at this; omega)).2
  rw [owned_one, show letter.JOIN.val = 1 by simp [letter.JOIN]] at this
  exact this

/-! ## A round of a batch -/
omit X in
theorem Bodies.fills {U l} (h : Bodies U l) : Fills U (owned l.deref.val) := by
  rw [deref_val]
  exact ⟨by simpa [owned] using h.1, fun x m => by have := (List.sublist_flatten_of_mem m).length_le; have := h.2; omega⟩
theorem follow_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (few : O.batches.length + O.free.flatten.length < 2 ^ 40) (w y : Watch) (x : Next)
    (e : (w.source, w.digest) = (y.source, y.digest)) (k : match x with
      | .Send .. | .After .. => w = y ∧ FitWatch g y
      | .Done s _ => FitStored g s
      | _ => True) : Turns' g t B R (Coordinator.follow C w x) (O.follow g t y x) := by
  unfold Coordinator.follow Office.follow
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only [items.Source.preparers, bind_tc_ok, ← e1, ← e2]
  refine .step (repeats_spec h w.digest) fun b hb => ?_
  split
  · rw [if_pos (hb.1 ‹_›)]
    refine .step default_spec fun b0 h0 => Turns'.pure ?_
    have := lose_spec h (by omega) { w with digest := Array.repeat 64#usize 0#u8 } b0 h0 (by simp)
    rwa [show bytes (Array.repeat 64#usize 0#u8).val = zeros 64 by simp [zeros, bytes]; rfl] at this
  have new := mt hb.2 ‹_›
  rw [if_neg new]
  rcases x with ⟨kind, V, l⟩ | ⟨before, kind, V, l⟩ | ⟨s, m⟩ | ⟨before, I⟩ | ⟨named, late⟩ <;> refine .demand fun d => Turns'.pure ?_
  · obtain ⟨rfl, fit⟩ := k
    exact deref_val l ▸ send_spec (w := .batch w) h (by omega) (.Batch w) V kind l.deref rfl ⟨fit, d.2, by simp⟩ d.1.2.2.1 ⟨d.1.1, d.1.2.1⟩ (Bodies.fills d.1.2.2.2)
  · obtain ⟨rfl, fit⟩ := k
    obtain ⟨d1, d2, d3, d4⟩ := d
    refine spec_bind (before_spec h (by omega) _ fit.source.1.crew.1 before.deref (by rwa [deref_val])) fun C1 k1 => ?_
    rw [deref_val] at k1
    refine spec_bind (Pₘ := fun C2 => St g t B R (a + 32 + 2 ^ 36) none C2 (if kind.val = 21 ∧ O.choice.certify then
      (O.ahead (crew w.source) before.val).file g t (owned l.val)[0]! else O.ahead (crew w.source) before.val) []) ?_ fun C2 k2 =>
      deref_val l ▸ send_spec (w := .batch w) k2 (by omega) (.Batch w) V kind l.deref rfl ⟨fit, d2, by simp⟩ d1.2.2.1 ⟨d1.1, d1.2.1⟩ (Bodies.fills d1.2.2.2)
    have key : kind = letter.KEY ↔ kind.val = 21 := by rw [UScalar.eq_equiv]; simp [letter.KEY]
    rw [k1.fields.choice, ahead_choice]
    split
    swap; · rw [if_neg fun c => ‹¬ _› (key.2 c.1)]; exact (spec_ok _).2 (k1.mono (by omega))
    split
    swap; · rw [if_neg fun c => ‹¬ _› c.2]; exact (spec_ok _).2 (k1.mono (by omega))
    rw [if_pos ⟨key.1 ‹_›, ‹_›⟩]
    have d4 := d4 (key.1 ‹_›)
    have : 0 < l.val.length := List.length_pos_iff.2 fun c => by rw [c] at d4; exact absurd d4 (by decide)
    step as ⟨v, hv⟩
    rw [← owned_at _ _ this, ← hv] at d4 ⊢
    have := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s : alloc.vec.Vec U8 => bytes s.val) (hv ▸ List.getElem_mem this))).length_le
    have := d1.2.2.2.2
    exact deref_val v ▸ file_spec k1 (by omega) v.deref (by simp only [owned, bytes_length, deref_val] at *; omega)
  · obtain ⟨d1, d2, d3, d4⟩ := d
    obtain ⟨d2, d5⟩ := Prod.mk.inj d2
    refine spec_bind (store_spec h few s k (fun b m c => new ⟨d1, b, m, by rw [c, d2]; exact List.take_prefix ..⟩) (d5 ▸ d4) _ (by rw [d5]; rfl)) fun C1 k1 =>
      spec_bind (owe_spec k1 (by omega) _ letter.TAKE m.deref (by simp [letter.TAKE]) (by rw [deref_val]; omega)) fun C2 k2 => ?_
    rw [deref_val, show letter.TAKE.val = 5 by simp [letter.TAKE], stocked, namesIn, d2, d5] at k2
    exact next_spec k2 (by omega)
  · obtain ⟨d1, d2, d3, d4⟩ := d
    simp only [List.mem_cons, forall_eq_or_imp] at d4
    exact deref_val before ▸ summon_spec h (by omega) before.deref I (by rwa [deref_val, d3]) ⟨d3 ▸ d2.crew.1, d4.1, by omega⟩ (.Batch w)
      (e := .batch w.source (bytes w.digest.val)) ⟨rfl, rfl⟩ ⟨d2, by simp⟩
  · exact lose_spec h (by omega) w ⟨named, late⟩ rfl d
theorem watched_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (few : O.batches.length + O.free.flatten.length < 2 ^ 40) (w : Watch)
    (fit : FitWork g t O.asked False (.batch w)) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (Coordinator.watched C w got) (O.go g t B R (.batch w) (gotIn got.val)) := by
  unfold Coordinator.watched Office.go
  refine .step (h.group ▸ h.ground.all_spec) fun all ea => ?_
  simp only [Std.lift, bind_tc_ok]
  rw [← unnamed_val h (h.group ▸ ea), set_self, gotIn_back]
  refine .ask fun ⟨x, y⟩ e => .rich fun n en => ?_
  obtain rfl : x = .ok n := by cases x <;> simp_all [Except.toOption]
  obtain ⟨aes, sound⟩ := h.sound
  have := (watches_holds aes sound g h.ground.group).2.2 w R _ got.deref n y fit.1 (by rwa [deref_val])
  rw [← h.group, ← h.roster] at this
  refine .step this ?_
  rintro ⟨_, w'⟩ ⟨rfl, k1, k2⟩
  exact follow_spec h ha few w' y _ k1 (h.group ▸ k2)

end Refine.FrazilRobust.Proof.Bureau
