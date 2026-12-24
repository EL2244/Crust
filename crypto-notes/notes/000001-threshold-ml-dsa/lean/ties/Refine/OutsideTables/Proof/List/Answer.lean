import Refine.OutsideTables.Proof.List.Steps
/-! # Answer and Respond -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)

theorem zipIdx_at {α : Type} [Inhabited α] (l : List α) {k : ℕ} (h : k < l.zipIdx.length) : l.zipIdx[k] = (l[k]!, k) := by
  have : k < l.length := by simpa using h
  simp [this]
variable [X : Ext] {aes} (A : Standard X aes) {s : Lasting} (hs : FitLasting s) {l : list.List} {o : Opened} (hl : IsList s l o)
  (fit : FitList s.record.profile o) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) (i : Usize) {x : Place} (ex : o.places[i.val]? = some x)
include A hs hl fit ho ex
theorem answer_step (told : Slice U8) {y} (e : (o.answer s i.val x (bytes told.val)).run = some y) :
    list.List.answer l s i told out ⦃ r l' out' => Stepped s l out r l' out' y ⦄ := by
  have W := A.words
  have row := hs.record.row
  have z := sizes row
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  have fp := fit.places.2.2 x (List.mem_of_getElem? ex)
  obtain ⟨n₀, n₁, t₀, t₁, a0, -, b0, -, e0, -, et0, -⟩ := place_at hp
  have small := fp.small
  have ei : n₀.index.val = x.attempt.index := congrArg Item.index e0
  simp only [Opened.answer, run_must, run_need, run_drawn, run_pure] at e
  unfold list.List.answer
  refine spec_bind (take_spec W (l := (4, 1)) (by simp) (by simp) told _ (lens_make _ _)) fun r hr => ?_
  cases eD : readVals (4, 1) (bytes told.val) with
  | none =>
    rw [eD] at hr e; cases e
    cases r with
    | Ok _ => exact hr.elim
    | Err _ =>
      cases hr; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some D =>
  rw [eD] at hr; rw [eD, Option.elim_some] at e
  obtain ⟨v, rfl⟩ : ∃ v, r = .Ok v := by cases r; exacts [⟨_, rfl⟩, hr.elim]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨a, ha⟩
  subst ha
  refine spec_bind (answers_spec hl i ex) fun b hb => ?_
  split
  swap
  · rw [if_neg fun c => ‹¬ _› (hb.2 c)] at e; cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have due := hb.1 ‹_›
  rw [if_pos due] at e
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨w, ew, pr, epr, κ, eκ, m, em, rfl⟩ := e
  obtain ⟨k0, k1, ekit, hk0, hk1⟩ := hp.kit
  rw [if_pos (.inr due.1)] at hk0; rw [if_pos due.1] at hk1
  obtain ⟨w', ew', hk0⟩ := hk0
  obtain ⟨pr', epr', hk1⟩ := hk1
  obtain rfl : w = w' := Option.some.inj (ew.symm.trans ew')
  obtain rfl : pr = pr' := Option.some.inj (epr.symm.trans epr')
  simp only [a0, b0, bind_tc_ok]
  refine spec_bind (answer_spec W row hr (y := (w, pr)) ⟨_, _, ekit, hk0, hk1⟩) fun x0 h0 => ?_
  refine spec_bind (keepers_call W hs _ _ (by omega) (by omega)) fun K ⟨_, lK, hK⟩ => ?_
  rw [et0, ei] at hK
  obtain ⟨g, all, rfl⟩ := total_fun eκ
  have lz : (keepersAt s x).zipIdx.length = keepers s.record.profile := by simp [keepersAt, keepersOf]
  refine spec_bind (Pₘ := fun r => Has (6 * keepers s.record.profile, 2 * keepers s.record.profile) r
    (answerForm D w pr + ((keepersAt s x).zipIdx.map g).sum)) ?_ fun x1 h1 => ?_
  · unfold list.List.answer_loop
    refine index_loop _ (fun k (r : Both) => Has (6 * keepers s.record.profile, 2 * keepers s.record.profile) r
      (answerForm D w pr + (((keepersAt s x).zipIdx.take k).map g).sum)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro k it it' r hk e h
      have hk : k.val < K.val.length := by simpa using hk
      simp only [list.List.answer_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      obtain ⟨k1, k2⟩ := ha ▸ hK k.val hk
      have at' := zipIdx_at (keepersAt s x) (k := k.val) (by omega)
      obtain ⟨t, et, e'⟩ := Option.map_eq_some_iff.1 (all _ (List.getElem_mem (show k.val < _ by omega)))
      rw [sum_take_succ _ _ (by omega), ← add_assoc, ← e', at', show (keepersAt s x)[k.val]! = a.val from k1.symm, ← e0]
      rw [at', show (keepersAt s x)[k.val]! = a.val from k1.symm, ← e0] at et
      refine spec_bind (kept_spec W hs n₀ k a r (by omega) k2 h et) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      exact hr'
    · intro it it' r e h
      simp only [list.List.answer_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [lz, lK])] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (told_spec W ..) fun d hd => spec_bind (lift_spec _) fun ⟨e0, b0⟩ q => ?_
  obtain rfl : e0 = (Array.to_slice_mut (Std.Array.empty U32)).1 := congrArg Prod.fst q
  refine spec_bind (pad_alone W hs l hl.view.1 _ _ i _ h1 (y := m) ?_) fun ⟨x2, _⟩ ⟨w1, h2, ew1⟩ => ?_
  · rw [hd, hp.same.2.2.2, show view.ANSWER.val = 4 by simp [view.ANSWER]]; exact em
  step as ⟨at1, back1, hat, hback1⟩
  subst hat hback1
  refine spec_bind default_spec fun d1 hd1 => spec_bind default_spec fun d2 hd2 => ?_
  refine spec_bind (put_spec W (by dsimp only; omega) (by dsimp only; omega) out h2 (by omega)) fun out1 ho1 => (spec_ok _).2 ?_
  refine ⟨rfl, is_put hl i ?_, fit_put fit ⟨fp.small, fp.took, by simpa using fp.pick.2 (by rw [due.1]; nofun)⟩, ew1 ▸ ho1⟩
  refine ⟨hp.names, ⟨hp.same.1, rfl, hp.same.2.2⟩, hp.pick, d1, d2, rfl, ?_, ?_⟩
  · rwa [if_neg (by simp)]
  · rwa [if_neg nofun]

theorem respond_step {y} (e : (o.respond s i.val x).run = some y) :
    list.List.respond l s i out ⦃ r out' => Stepped s l out r l out' (y.map (o, ·)) ⦄ := by
  have W := A.words
  have row := hs.record.row
  have z := sizes row
  obtain ⟨hi, hp⟩ := forall₂_at hl.places ex
  have fp := fit.places.2.2 x (List.mem_of_getElem? ex)
  obtain ⟨n₀, n₁, t₀, t₁, a0, -, b0, -, e0, -, et0, -⟩ := place_at hp
  have small := fp.small
  have ei : n₀.index.val = x.attempt.index := congrArg Item.index e0
  simp only [Opened.respond, run_must, run_need, run_drawn, run_pure] at e
  unfold list.List.respond
  step as ⟨a, ha⟩
  subst ha
  have pick := hp.pick
  generalize x.pick = c' at pick e
  generalize (l.positions.val[i.val]).pick = r' at pick
  cases pick with
  | none => cases e; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | @some r c pk =>
  rw [Option.elim_some] at e
  simp only [Lasting.responds, step_eq, respond_after_eq, lasting_holds, bind_tc_ok, hp.same.2.1]
  by_cases due : x.step = .Answered
  swap
  · rw [if_neg due] at e; cases e
    simp only [due, decide_false, Bool.false_eq_true, if_false, not_true, ite_self, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  rw [if_pos due] at e
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨hid, eh, pads, ep, key, ek, rfl⟩ := e
  obtain ⟨key', ek', hk⟩ := hl.key
  obtain rfl : key = key' := Option.some.inj (ek.symm.trans ek')
  simp only [due, decide_true, if_true, bind_tc_ok, a0, b0, Frazil.Proof.View.first_part, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  refine spec_bind (keepers_call W hs _ _ (by omega) (by omega)) fun K ⟨_, lK, hK⟩ => ?_
  rw [et0, ei] at hK
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => spec_bind (lend _) fun ⟨s2, back⟩ ⟨e2, b2⟩ => ?_
  refine spec_bind (respond_spec W row pk _ s2 (v := 0) (by rw [deref_val]; exact hk.1) ?_) fun s3 h3 => ?_
  · show nats s2.val = _
    rw [e2, hv.1, nats, List.map_replicate, residues]
    exact (List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range]; rfl, fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact ZMod.val_zero⟩).symm
  obtain ⟨g, all, rfl⟩ := total_fun eh
  have lz : (keepersAt s x).length = keepers s.record.profile := by simp [keepersAt, keepersOf]
  refine spec_bind (Pₘ := fun r => Holds 1280 r.val.val (scaledBy c.pick.c key.s₁ + ((keepersAt s x).map g).sum)) ?_ fun z2 h4 => ?_
  · unfold list.List.respond_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => Holds 1280 r.val.val
      (scaledBy c.pick.c key.s₁ + (((keepersAt s x).take k).map g).sum)) _ _ _ _ (by simp) (by rw [b2]; simpa using h3) ?_ ?_
    · intro k it it' r hk e h
      have hk : k.val < K.val.length := by simpa using hk
      simp only [list.List.respond_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
      step as ⟨a, ha⟩
      obtain ⟨k1, k2⟩ := ha ▸ hK k.val hk
      refine spec_bind (key_at _ a (by rw [hs.layer]; omega)) fun key hkey => ?_
      step as ⟨b, hb⟩
      refine spec_bind (stream_spec W ..) fun t ht => spec_bind (lend _) fun ⟨u, back⟩ ⟨eu, bu⟩ => ?_
      have ea : (keepersAt s x)[k.val]'(by omega) = a.val := by rw [k1]; exact (getElem!_pos (keepersAt s x) _ _).symm
      obtain ⟨y, ey, e'⟩ := Option.map_eq_some_iff.1 (all _ (List.getElem_mem (show k.val < _ by omega)))
      have lu : u.val.length = 1280 := eu ▸ holds_length h
      rw [ea] at ey e'
      rw [hkey, show b = a by rw [ha, hb], show streams.LONG.val = 4 by simp [streams.LONG], home, e0] at ht
      refine spec_bind (mix_q_spec W ht u true (show Holds u.val.length u.val _ from lu ▸ eu ▸ h) (lu ▸ ey)) fun ⟨_, w⟩ ⟨hw, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [sum_take_succ _ _ (by omega), ea, ← add_assoc, ← e']
      show Holds 1280 (back w).val _
      rw [bu, ← lu]; exact hw
    · intro it it' r e h
      simp only [list.List.respond_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [lz, lK])] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind default_spec fun d1 hd1 => spec_bind (lend _) fun ⟨s4, back4⟩ ⟨e4, b4⟩ => ?_
  have l4 : s4.val.length = 1280 := e4 ▸ holds_length h4
  refine spec_bind (pad_spec W hs l hl.view.1 _ _ i d1 s4 hd1 (show Holds s4.val.length s4.val _ from l4 ▸ e4 ▸ h4) (r := pads) ?_) fun ⟨_, s5⟩ ⟨_, h5⟩ => ?_
  · rw [hp.same.2.2.2, l4, show view.RESPOND.val = 5 by simp [view.RESPOND]]; exact ep
  rw [l4] at h5
  have h6 := h5
  rw [← b4, ← deref_val] at h6
  step
  refine spec_bind (put_values_spec W out _ 23#usize (by omega) (by rw [holds_length h6]; norm_num) (by simp) fun a ha => ?_) fun out1 ho1 =>
    (spec_ok _).2 ⟨rfl, hl, fit, by rw [ho1, h6]; rfl⟩
  have : a.val ∈ nats (back4 s5).deref.val := List.mem_map_of_mem ha
  rw [h6] at this
  obtain ⟨j, -, e⟩ := List.mem_map.1 this
  rw [← e]; exact (ZMod.val_lt _).trans (by norm_num [q])

end Refine.OutsideTables.Proof.Sign
