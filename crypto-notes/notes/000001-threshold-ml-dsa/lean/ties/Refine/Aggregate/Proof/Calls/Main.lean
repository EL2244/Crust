import Common.Tools.Prog
import Refine.Aggregate.Proof.Calls.ModProof
import Refine.Aggregate.Proof.Calls.Msgs
import Refine.Aggregate.Proof.Calls.Proof
import Refine.Aggregate.Proof.Check.ModOpen
import Refine.Aggregate.Proof.Check.ModVerify
import Refine.Aggregate.Proof.Load.Main
import Refine.Aggregate.Proof.Oracle
open Aggregate.Iop.CompileOuter Aggregate.Reader.Mod Refine.Aggregate.Table aggregate_verify aggregate_verify.api.two_layer aggregate_verify.forms.two_layer aggregate_verify.header aggregate_verify.systems aggregate_verify.systems.Systems.Insts

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate
open Aggregate.Outer (keyCell)

noncomputable def keyOf (F : Fixed Nw) (G : In → Val) (id : Val) (o : Given Nw) : Fin 8 → Word :=
  cv (G (none, .round (clsOf o) 0 0 (cut (nameOf F id o))))

theorem leaves_prog {g'} {O : Type} (P : O → Prop) (g : In → Val) (h : Cell Srt → Common.Prog In (fun _ => Val) Val)
    (hh : ∀ c, (h c).via (fun x => (pure (g x) : _root_.Aggregate.Closed Val)) = pure (g' c)) :
    ∀ p : Calls O, Common.Leaves P (((_root_.Aggregate.Outer.prog p).via h).via fun x => (pure (g x) : _root_.Aggregate.Closed Val)) ↔ P (p.on g')
  | .ret o => Iff.rfl
  | .call c n => by
    show Common.Leaves P ((((h c) >>= fun v => (_root_.Aggregate.Outer.prog (n v)).via h)).via _) ↔ _
    rw [Common.via_bind, hh]
    exact leaves_prog P g h hh (n (g' c))

theorem leaves_map' {Q α β : Type} {R : Q → Type} (P : β → Prop) (f : α → β) :
    ∀ p : Common.Prog Q R α, Common.Leaves P (f <$> p) ↔ Common.Leaves (fun a => P (f a)) p
  | .ret _ => Iff.rfl
  | .draw _ k => forall_congr' fun b => leaves_map' P f (k b)
  | .ask _ k => forall_congr' fun v => leaves_map' P f (k v)

theorem accepts_iff (F : Fixed Nw) (G : In → Val) (com : Words Nw) (o : Given Nw) :
    Accepts F G ⟨com, o.com, o.call, o.bytes⟩ ↔ ((Mod.parse F (G (none, .keys com)) o).on fun c =>
      G (keyCell (keyOf F G (G (none, .keys com)) o) c)).isSome := by
  let u := G (none, .keys com)
  let κ := keyOf F G u o
  have e : Accepts F G ⟨com, o.com, o.call, o.bytes⟩ ↔ Common.Leaves id
      ((((· ≠ none) <$> _root_.Aggregate.Outer.prog (Mod.parse F u o)).via
        fun c => Common.call (keyCell κ c)).via fun c => (pure (G c) : _root_.Aggregate.Closed Val)) := Iff.rfl
  rw [e, Common.via_map, Common.via_map, leaves_map']
  refine (leaves_prog (fun a => a ≠ none) G _ (fun c => Common.via_call _ _) (Mod.parse F u o)).trans ?_
  exact Option.ne_none_iff_isSome

theorem opened : Opened := by
  intro X G h b trusted
  obtain ⟨I, -, -⟩ := implements h 0
  unfold «open»
  refine WP.spec_mono (Check.Mod.open_spec I b trusted) fun r hr => ⟨?_, hr.2⟩
  cases r <;> exact hr.1

open Refine.Aggregate.Check.Mod in
open Refine.Aggregate.Check (callOf NeedValid) in
theorem verified : Verified := by
  rintro X F ready G s c com ⟨hF, -, hs⟩ h h0 m b need hm
  let o : Given Nw := ⟨com, .one (msgOf m), bytes b.val⟩
  obtain ⟨I, -, hn⟩ := implements h (keyOf F G (G (none, .keys com)) o)
  have acc := accepts_iff F G com o
  have valid : (callOf (.One m need)).Ok (KeyLists.listSize com) ∧ NeedValid (.One m need) ↔
      ∀ x y, need = .MoreThan x y → x.val < y.val := by
    cases need <;> simp [callOf, Entries.Call.Ok, NeedValid]
  unfold verify
  refine WP.spec_bind (verify_as_spec I h0 hF hs (.One m need) hm b ((hn _ _).2 rfl)) fun r hr => ?_
  obtain ⟨hr, hk⟩ := hr.split
  cases r with
  | Ok v =>
    obtain ⟨hp, h1, h2⟩ := hr
    obtain ⟨y, hv, hy⟩ := List.map_eq_singleton_iff.1 h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, alloc.vec.Vec.pop, uncurry_apply_pair, hv,
      List.getLast?_singleton, core.option.Option.ok_or, WP.spec_ok]
    rw [hv] at h1 h2
    exact ⟨⟨⟨⟨hp.1, acc.2 hp.2.1⟩, hp.2.2⟩, h1, h2 y (List.mem_singleton.2 rfl)⟩, nofun⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, WP.spec_ok]
    refine ⟨fun y => hr ⟨y.1.1, acc.1 y.1.2, y.2⟩, fun e' he => ?_⟩
    cases he
    rw [← propext valid]
    exact hk e rfl

open Refine.Aggregate.Check.Mod in
theorem verifiedEach : VerifiedEach := by
  rintro X F ready G s c com ⟨hF, -, hs⟩ h h0 lists b hsh
  let o : Given Nw := ⟨com, .each (lists.val.map pairsOf), bytes b.val⟩
  obtain ⟨I, -, hn⟩ := implements h (keyOf F G (G (none, .keys com)) o)
  have acc := accepts_iff F G com o
  unfold verify_each
  refine WP.spec_mono (verify_as_spec I h0 hF hs (.PairLists lists) hsh b ((hn _ _).2 rfl)) fun r hr => ?_
  obtain ⟨hr, hk⟩ := hr.split
  refine ⟨?_, fun e he => (hk e he).trans (congrArg (refusal ready · True o) (propext (and_iff_left trivial)))⟩
  cases r with
  | Ok v => exact ⟨⟨hr.1.1, acc.2 hr.1.2.1⟩, hr.2⟩
  | Err _ => exact fun y => hr ⟨y.1, acc.1 y.2, trivial⟩

open Refine.Aggregate.Check.Mod in
theorem verify_as_foreign [aggregate_verify.Ext] {S : Type} (inst : systems.Source S) (s : S) (c : Header)
    (a : Asked) (b : Slice U8) (h : c.version ≠ .Module) :
    verify_as inst .Module s c a b = Result.ok (.Err .Unsupported) := by
  unfold verify_as verify_with
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem longest_zero (pins : Slice aggregate_verify.pins.SystemPin) (c : Header) (hc : c.version = .Module) (head : Usize)
    (carried : Option Usize) (hs : ∀ p ∈ pins.val, p.pin.version.val ≠ 0x7d) :
    systems.longest pins c head carried ⦃ r => r.val = 0 ⦄ := by
  unfold systems.longest systems.longest_loop
  refine Messages.range_loop _ _ (fun _ (m : Usize) => m.val = 0) _ ?_ ?_ _ _ rfl
  · rintro i it it' m hi hm e
    have hi' : i.val < pins.val.length := by simpa using hi
    simp only [systems.longest_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp1⟩
    have hsu : p.pin.version ≠ 125#u8 := fun h => hs p (by rw [hp1]; exact List.getElem_mem hi') (by rw [h]; rfl)
    rw [serves_spec c hc p.pin]
    simp only [hsu, false_and, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (WP.spec_ok _).2 (.inl ⟨_, rfl, hm⟩)
  · rintro it it' m k hk1 hm e
    simp only [systems.longest_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, hm⟩

open Refine.Aggregate.Check Refine.Aggregate.Check.Mod Aggregate.Iop.Mod.Indices Aggregate.Iop.KeyLists in
theorem max_len_zero [aggregate_verify.Ext] {g : Cell Srt → Val} {com} (s : Systems) (c : Header)
    (h0 : HeaderIs g c com) (hs : ∀ p ∈ s.pins.val, p.pin.version.val ≠ 0x7d) :
    systems.max_len_in Aggregate_verifySystemsSource s c ⦃ r => r.val = 0 ⦄ := by
  have h := HeaderOk.of h0
  have hc : Terms.columns c.ln.val = czOf (classOf (listSize com)) := by
    rw [h.ln]
    rcases class_cases (listSize com) with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> rfl
  have hcz : czOf (classOf (listSize com)) ≤ 21 := by unfold czOf; split <;> omega
  unfold systems.max_len_in
  simp only [get_n, get_version, get_ln, h.version, bind_tc_ok, bind_assoc_eq, uncurry_apply_pair]
  step as ⟨i1, hi1⟩
  step as ⟨bm, hbm⟩
  step with accumulator_columns_spec as ⟨cols, hcols⟩
  step with accumulator_words_spec as ⟨w, hw⟩
  simp only [Aggregate_verifySystemsSource.pins, bind_tc_ok]
  exact longest_zero _ c h.version _ _ (fun p hp => hs p (by simpa using hp))

open Refine.Aggregate.Check Refine.Aggregate.Check.Mod in
theorem verify_as_zero [aggregate_verify.Ext] {g : Cell Srt → Val} {com} (s : Systems) (c : Header)
    (a : Asked) (b : Slice U8) (h0 : HeaderIs g c com) (hs : ∀ p ∈ s.pins.val, p.pin.version.val ≠ 0x7d) :
    verify_as Aggregate_verifySystemsSource .Module s c a b
      ⦃ r => r = .Err .Unsupported ⦄ := by
  have h := HeaderOk.of h0
  unfold verify_as verify_with
  simp only [get_version, get_version_eq, h.version, decide_true, base.demand_eq, if_true,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with max_len_zero s c h0 hs as ⟨ml, hml⟩
  have e : ml = 0#usize := UScalar.eq_of_val_eq (by simpa using hml)
  subst e
  simp

theorem foreign : Foreign := by
  intro _ s c b h
  rcases h with h | ⟨⟨g, com, h0⟩, hs⟩
  · refine ⟨?_, fun lists => ?_⟩
    · intro m need
      unfold verify
      simp [verify_as_foreign _ _ _ _ _ h, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · unfold verify_each
      simp [verify_as_foreign _ _ _ _ _ h]
  · refine ⟨fun m need => ?_, fun lists => ?_⟩
    · unfold verify
      refine WP.spec_bind (verify_as_zero s c _ b h0 hs) fun r e => ?_
      subst e
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · unfold verify_each
      refine WP.spec_mono (verify_as_zero s c _ b h0 hs) fun r e => ?_
      subst e
      rfl

theorem accepts_congr (F : Fixed Nw) (G : In → Val) {com com' : Words Nw}
    (hcv : cv (G (none, .keys com)) = cv (G (none, .keys com'))) (o : Given Nw) :
    Accepts F G ⟨com, o.com, o.call, o.bytes⟩ ↔ Accepts F G ⟨com', o.com, o.call, o.bytes⟩ := by
  rw [accepts_iff, accepts_iff]
  have hk : keyOf F G (G (none, .keys com)) o = keyOf F G (G (none, .keys com')) o := by
    simp only [keyOf, nameOf, hcv]
  rw [hk, parse_on, parse_on, hcv]

open Refine.Aggregate in
theorem refined : Refined := by
  intro X F ready G s fit h com q
  have hm := made
  have hf := filled
  have hid : (fn (arr 8#usize (G (none, .keys com))) : Fin 8 → Word) = cv (G (none, .keys com)) :=
    fn_arr 8#usize 8 (by simp) (by norm_num) _
  rcases kept_cases (WP.spec_mono (opened G h q.com (arr 8#usize (G (none, .keys com)))) fun _ a => a.1) with ⟨⟨h8, _, hc⟩, c, e, is⟩ | ⟨n, e⟩
  swap
  · rw [run, step_none e, if_neg]
    rintro ⟨a, p⟩
    rw [accepts_iff] at p
    obtain ⟨p1, p2, -⟩ := parse_some p
    exact n ⟨a.1, p2, hid.trans p1.symm⟩
  have same : cv (G (none, .keys com)) = cv (G (none, .keys (headerOf q.com))) := hid.symm.trans hc
  have acc := accepts_congr F G same
  rw [run, step_some e]
  rcases q with ⟨qcom, object, ⟨m, need⟩ | lists⟩
  · rcases kept_cases (hm m) with ⟨_, x, e, ok, txt⟩ | ⟨n, e⟩
    swap
    · refine (step_none e _).trans (congrArg _ (if_neg fun ⟨_, p⟩ => n ?_).symm)
      rw [accepts_iff] at p
      exact (parse_some p).2.2.2
    refine (step_some e _).trans ?_
    have key := WP.spec_mono (verified F ready G s c _ fit h is x object need ok) fun _ a => a.1
    simp only [txt] at key
    rcases kept_cases key with
      ⟨⟨⟨r, p⟩, met⟩, y, e, hs, _⟩ | ⟨n, e⟩
    · rw [map_some e, if_pos ⟨⟨h8, r, fun _ _ h => by cases h; exact met⟩, (acc _).2 p⟩, hs]
      rfl
    · rw [map_none e, if_neg fun ⟨a, p⟩ => n ⟨⟨a.2.1, (acc _).1 p⟩, a.2.2 _ _ rfl⟩]
  · rcases pairLists_cases hm hf lists.val with ⟨ss, e, ok, txt⟩ | ⟨e, n⟩
    swap
    · refine (step_none e _).trans (congrArg _ (if_neg fun ⟨_, p⟩ => n fun l hl => ?_).symm)
      rw [accepts_iff] at p
      obtain ⟨-, op, call, short⟩ := parse_some p
      have hl' := List.mem_map_of_mem (f := textOf) hl
      obtain ⟨h1, h2, h3⟩ := call.2.2 _ hl'
      have hn := op.2.2.2.1
      exact ⟨short _ hl', h1, h2, fun x hx => by have := h3 x hx; omega⟩
    refine (step_some e _).trans ?_
    have key := WP.spec_mono (verifiedEach F ready G s c _ fit h is (.from ss.1 (ss.2.trans_le lists.property)) object
      (by simpa using ok)) fun _ a => a.1
    simp only [Slice.from_val, txt] at key
    rcases kept_cases key with ⟨⟨r, p⟩, v, e, hs, _⟩ | ⟨n, e⟩
    · rw [map_some e, if_pos ⟨⟨h8, r, fun _ _ h => by cases h⟩, (acc _).2 p⟩, hs]
      rfl
    · rw [map_none e, if_neg fun ⟨a, p⟩ => n ⟨a.2.1, (acc _).1 p⟩]

end Refine.Aggregate
