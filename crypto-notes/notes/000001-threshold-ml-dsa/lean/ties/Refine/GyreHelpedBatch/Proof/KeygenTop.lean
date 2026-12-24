import Refine.GyreHelpedBatch.Proof.KeygenEnd
import Refine.GyreHelpedBatch.Proof.Circuit.Lin
/-! # One round of a party, its making, and the claims -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem step_done (s : keygen.Step) : keygen.Step.Insts.CoreCmpPartialEqStep.eq s .Done = ok (decide (s = .Done)) := by
  cases s <;> simp [keygen.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, keygen.Step.read_discriminant]
theorem unboxed_eq {T : Type} (o : Option T) : keygen.unboxed o = ok o := by cases o <;> rfl
theorem takes_once : TakesOnce := fun x => by
  unfold keygen.Party.take_public keygen.Party.impl.holder_key keygen.Party.impl.helper_key
  by_cases c : x.step = .Done <;> simp [step_done, c, unboxed_eq, core.option.Option.take]
theorem lends_done : Lends := fun x => by
  unfold keygen.Party.impl.public
  by_cases c : x.step = .Done
  · cases e : x.public <;> simp [step_done, c, e, gyre_helped.core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
  · simp [step_done, c]
variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {y : Party w.c}
  {x : keygen.Party}
theorem Rel.ends (h : Rel O w y x) : Ends O w y x := by
  have key : ((x.step = .Done ↔ y.phase = .done) ∧ (x.step = .Failed ↔ y.phase = .failed)) ∧ (y.phase = .done → Keys O w y x) := by
    unfold Rel at h
    cases e : y.phase <;> rw [e] at h <;> simp only [reduceCtorEq, iff_false, iff_true, false_implies, true_implies, and_true] at h ⊢
    case middle =>
      obtain ⟨_, _, -, -, -, -, -, h⟩ := h
      cases e : x.step <;> rw [e] at h <;> first | exact h.elim | simp
    case failed => simp [h]
    case done => exact ⟨by simp [h.1], h.2⟩
    all_goals simp [h.1]
  obtain ⟨a, b, c⟩ := takes_once x
  refine ⟨(spec_ok _).2 key.1, ?_, ?_, ?_⟩ <;> (first | rw [a] | rw [b] | rw [c]) <;> by_cases d : y.phase = .done
  any_goals (rw [if_neg fun e => d (key.1.1.1 e)]; first | exact (spec_ok _).2 d | exact (spec_ok _).2 fun e => d e.1)
  all_goals rw [if_pos (key.1.1.2 d)]; refine (spec_ok _).2 ?_
  · show Out _ _ x.public
    have := (key.2 d).key; cases e : x.public <;> rw [e] at this <;> [exact absurd trivial this; exact ⟨d, this.2⟩]
  · show Out _ _ x.holder_key
    have := (key.2 d).holder; cases e : x.holder_key <;> rw [e] at this <;> [exact fun g => this g.2; exact ⟨⟨d, this.1⟩, this.2⟩]
  · show Out _ _ x.helper_key
    have := (key.2 d).helper; cases e : x.helper_key <;> rw [e] at this <;> [exact fun g => this g.2; exact ⟨⟨d, this.1⟩, this.2⟩]
omit [Wide] X in
theorem Keys.moved {x' : keygen.Party} (h : Keys O w y x) (a : x'.public = x.public) (b : x'.holder_key = x.holder_key)
    (c : x'.helper_key = x.helper_key) : Keys O w y x' := ⟨a ▸ h.1, b ▸ h.2, c ▸ h.3⟩
variable (hX : Outside X O K raw) (hA : Applies)
include hX
theorem last_step (b : Slice U8) (hb : Small b.val) (hp : y.phase = .final) (hs : Unmoved O w x)
    (h : if w.me < w.c.M then Lasts w y x ∧ bytes x.kid.val = ofFn y.kid ∧ Keys O w y x else Linked w y x ∧ Drawn O w x ∧ x.helper_key = none) :
    x.last b ⦃ r x' => Steps O w (if h : w.me < w.c.M then y.helps O w ⟨w.me, h⟩ (bytes b.val)
      else if h : w.me - w.c.M < w.c.N then y.receive O w ⟨_, h⟩ (bytes b.val) else .error .Step) r x' ⦄ := by
  unfold keygen.Party.last
  simp only [is_helper_eq hs.shape, hs.me, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  · rw [if_pos c] at h
    rw [Party.helps, hp]
    obtain ⟨p, ep, hp'⟩ : ∃ p, x.public = some p ∧ IsPublic p (y.setting w) := by
      have := h.2.2.key
      cases e : x.public <;> rw [e] at this <;> [exact absurd trivial this; exact ⟨_, rfl, this.2⟩]
    refine WP.spec_bind (echoed_spec hX.toDraws ⟨w.me, c⟩ b hs rfl h.1 h.2.1 ep hp' hb) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    simp only [Std.uncurry_apply_pair, bytes_length]
    split_ifs
    · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
    · simp only [branch_Ok, bind_tc_ok]
      refine WP.spec_bind (party_forget_spec _) fun x2 ⟨_, _, _, _, _, _, _, f8, f9, f10, _⟩ => (spec_ok _).2 ⟨rfl, rfl, ?_⟩
      exact Keys.moved (y := { y with phase := .done }) ⟨h.2.2.1, h.2.2.2, h.2.2.3⟩ f8 f9 f10
    · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  · rw [if_neg c] at h
    have bd := w.bounds
    have lt : w.me - w.c.M < w.c.N := by have := w.mem; unfold Committee.parties at this; split_ifs at this <;> omega
    rw [dif_pos lt]
    refine WP.spec_bind (party_handed_spec hX.toDraws levels ⟨_, lt⟩ b hs c rfl h.1 h.2.1 h.2.2 hb) ?_
    rintro ⟨r, x1⟩ g
    cases r <;> cases e : y.receive O w ⟨_, lt⟩ (bytes b.val) <;> rw [e] at g <;> try exact g.elim
    · simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok]
      refine WP.spec_bind (party_forget_spec _) fun x2 ⟨_, _, _, _, _, _, _, f8, f9, f10, _⟩ => (spec_ok _).2 ⟨g.1 ▸ rfl, ?_⟩
      unfold Rel
      rw [g.2.1]
      exact ⟨rfl, g.2.2.moved f8 f9 f10⟩
    · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 g
/-- What a round of a party that has not ended gives. -/
def wanted (O : Oracles) (K : Kem) (w : Member) (y : Party w.c) (b : Bytes) : Except Abort (Bytes × Party w.c) := match y.phase with
  | .start => if b = w.task then (y.link.first O K).map fun x => (16 :: x.1, { y with phase := .keys, link := x.2 }) else .error .Rule
  | .keys => (y.link.second O K b).map fun x => (17 :: x.1, { y with phase := .ciphers, link := x.2 })
  | .ciphers => (y.link.third O K b).map fun x =>
      let y' : Party w.c := { y with phase := if w.me < w.c.M then .deals else .final, lasting := x.1, runKey := x.2 }
      (y'.deal O w, y')
  | .done | .failed => .error .Step
  | _ => if h : w.me < w.c.M then y.helps O w ⟨w.me, h⟩ b
      else if h : w.me - w.c.M < w.c.N then y.receive O w ⟨_, h⟩ b else .error .Step
include hA
theorem dispatch_step (h : Rel O w y x) (b : Slice U8) (hb : Small b.val) :
    x.dispatch b ⦃ r x' => Steps O w (wanted O K w y (bytes b.val)) r x' ⦄ := by
  have me {j : Fin w.c.M} (e : j.val = w.me) : (if h : w.me < w.c.M then y.helps O w ⟨w.me, h⟩ (bytes b.val)
      else if h : w.me - w.c.M < w.c.N then y.receive O w ⟨_, h⟩ (bytes b.val) else .error .Step) = y.helps O w j (bytes b.val) := by
    rw [dif_pos (e ▸ j.2)]
    exact congrArg (y.helps O w · _) (Fin.ext e.symm)
  unfold Rel at h
  unfold keygen.Party.dispatch wanted
  cases e : y.phase <;> rw [e] at h <;> dsimp only at h ⊢
  · rw [h.1]; exact start_step hX b h.2
  · rw [h.1]; exact keys_step hX b h.2
  · rw [h.1]; exact ciphers_step hX b h.2
  · obtain ⟨a, c, d, f, g, i, j, k, l⟩ := h
    rw [a, me k]; exact deals_step hX b hb e j k c d f g i l
  · obtain ⟨a, c, j, g, d, f, i, k⟩ := h
    rw [a, me d.me]; exact circuit_step hX b hb e c d f i a k
  · obtain ⟨j, o, a, c, d, f, g, i⟩ := h
    rw [me a.me, show y.helps O w j (bytes b.val) = mid O w y j (bytes b.val) by unfold Party.helps; rw [e]; rfl]
    cases s : x.step <;> rw [s] at i <;> try exact i.elim
    · exact coin_step hX.toDraws e a c d f g b hb i
    · exact coin_echo_step hX.toDraws e a c d f g b hb i
    · exact form_step hX.toDraws e a c d f g b hb i
    · exact rho_step hX.toDraws e a c d f g b hb hA i
    · exact vector_step hX.toDraws a d f b hb c i
  · obtain ⟨a, j, o, p, g, c, d, f, i, k, l, m, n, q, s⟩ := h
    rw [a, me c.me]; exact products_step hX.toDraws c d f b hb e a i k l m n q s
  · rw [h.1]; exact last_step hX b hb e h.2.1 h.2.2
  · rw [h.1]; exact (spec_ok _).2 rfl
  · rw [h]; exact (spec_ok _).2 rfl
theorem round_step (h : Rel O w y x) (b : Slice U8) (hb : Small b.val) :
    x.round b ⦃ r x' => Gives Sent r (y.round O K w (bytes b.val)).1 ∧ Rel O w (y.round O K w (bytes b.val)).2 x' ⦄ := by
  have en := (spec_ok _).1 h.ends.step
  unfold keygen.Party.round
  simp only [step_done, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  · unfold Party.round
    rw [en.1.1 c]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have eq : y.round O K w (bytes b.val) = match wanted O K w y (bytes b.val) with
      | .ok p => (.ok p.1, p.2)
      | .error e => (.error e, { y with phase := .failed }) := by
    unfold Party.round wanted
    cases e : y.phase <;> first | rfl | exact absurd (en.1.2 e) c | (dsimp only; rw [← e])
  rw [eq]
  refine WP.spec_bind (dispatch_step hX hA h b hb) ?_
  rintro ⟨r, x1⟩ g
  cases r <;> cases e : wanted O K w y (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok]
    exact (spec_ok _).2 g
  · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true]
    exact WP.spec_bind (party_forget_spec _) fun x2 ⟨_, _, _, _, _, f6, _⟩ => (spec_ok _).2 ⟨g, f6⟩
omit hA in
theorem new_step (committee me task) (keys : alloc.vec.Vec _) (own seed) (hk : ∀ k ∈ keys.val, k.val.length < 2 ^ 21) :
    keygen.Party.new committee me task keys own seed ⦃ r => match r with
      | .Err e => e = .Rule ∧ ¬ ∃ w, Names K w committee me task keys own seed
      | .Ok x => ∃ w, Names K w committee me task keys own seed ∧ Rel O w (w.start O raw) x ⦄ := by
  have kl : (owned keys.val).length = keys.val.length := List.length_map _
  have nm {w} (h : Names K w committee me task keys own seed) : (Committee.of committee).Valid ∧ me.val < (Committee.of committee).parties ∧
      keys.val.length = (Committee.of committee).parties := by
    rw [h.shape.1, h.shape.2]
    exact ⟨w.valid, w.mem, by simpa [kl] using congrArg List.length h.listed.1⟩
  unfold keygen.Party.new
  refine WP.spec_bind (valid_spec committee) fun v hv => ?_
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun ⟨w, h⟩ => ‹¬ _› (hv.1 (nm h).1)⟩
  have ok2 : (Committee.of committee).Valid := hv.2 ‹_›
  have par : committee.parties ⦃ r => r.val = (Committee.of committee).parties ⦄ :=
    parties_spec (w := ⟨_, ok2, 0, by have a := ok2.1; unfold Committee.parties; split_ifs <;> omega, [], fun _ => [], [], []⟩) rfl
  refine WP.spec_bind par fun n hn => ?_
  split
  · exact (spec_ok _).2 ⟨rfl, fun ⟨w, h⟩ => by have := (nm h).2.1; scalar_tac⟩
  have mem : me.val < (Committee.of committee).parties := by scalar_tac
  refine WP.spec_bind par fun n' hn' => ?_
  split
  · exact (spec_ok _).2 ⟨rfl, fun ⟨w, h⟩ => by have := (nm h).2.2; scalar_tac⟩
  have len : keys.val.length = (Committee.of committee).parties := by scalar_tac
  refine WP.spec_bind (distinct_spec _) fun d hd => ?_
  rw [deref_val] at hd
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun ⟨w, h⟩ => ‹¬ _› (hd.2 h.listed.2)⟩
  let w : Member := ⟨_, ok2, me.val, mem, bytes task.val, fun p => (owned keys.val).getD p [], bytes own.val, bytes seed.val⟩
  have bd := w.bounds
  have pw : w.c.parties = keys.val.length := len.symm
  have lst : owned keys.val = (List.range keys.val.length).map w.keys :=
    List.ext_getElem (by simp [kl]) fun i h1 h2 => by rw [List.getElem_map, List.getElem_range]; exact (List.getD_eq_getElem _ _ h1).symm
  unfold keygen.Committee.geometry
  refine WP.spec_bind (makes committee.helpers committee.corrupt 1#usize) fun g hg => ?_
  cases g with
  | none =>
    refine absurd ⟨⟨le_rfl, by simp, ?_, ?_⟩, bd.2.2.2.1, bd.2.2.2.2.1⟩ hg
    · obtain ⟨_, a, _, _⟩ := ok2
      show 2 * (committee.corrupt.val + 1 - 1) < committee.helpers.val
      simp only [Committee.of] at a
      omega
    · exact bd.2.2.2.2.1.trans (by decide)
  | some g =>
  simp only [ok_or_some, branch_Ok, bind_tc_ok, Std.lift]
  refine WP.spec_bind (run_name_spec (w := w) hX.toDraws task committee _ rfl rfl (by rw [deref_val]; exact len ▸ lst) (by rwa [deref_val]))
    fun run hrun => ?_
  refine WP.spec_bind (short_parts hX.toPlays _ (named "private" rfl (by simp)).1 (named "private" rfl (by simp)).2
    (P := [w.seed, w.own, w.run O]) (by simp [parts, hrun]; exact ⟨rfl, rfl⟩) (by rw [← hrun]; simp [w])) fun pr hpr => ?_
  refine WP.spec_bind (link_new hX me run keys w.keys own seed pr lst) fun r hr => ?_
  split_ifs at hr with c <;> cases r <;> try exact hr.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    refine (spec_ok _).2 ⟨hr, fun ⟨w', h⟩ => c ⟨by omega, by omega, by omega, fun p hp => ?_, ?_⟩⟩
    all_goals
      have e (p : ℕ) (hp : p < keys.val.length) : w.keys p = w'.keys p := by
        have l' : w'.c.parties = keys.val.length := by rw [len, h.shape.1]
        show (owned keys.val).getD p [] = _
        rw [h.listed.1, List.getD_eq_getElem _ _ (by simpa [l'] using hp), List.getElem_map, List.getElem_range]
    · rw [e p hp]; exact h.mine.1 p (by rw [← h.shape.1]; omega)
    · rw [e _ (by omega), h.seeds.2.1, h.shape.2]; exact h.mine.2
  rename_i l
  simp only [branch_Ok, bind_tc_ok]
  refine WP.spec_bind (hX.stream _ _ ⟨(named "values" rfl (by simp)).1, by simp [GyreHelped.Small, Array.make]⟩) fun s hs => ?_
  rw [(named "values" rfl (by simp)).2] at hs
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, hrun] at hs
  refine WP.spec_bind (dealt_values_spec (w := w) rfl me) fun cnt hcnt => ?_
  refine WP.spec_bind (hs.draws cnt (by rw [hcnt, Committee.count]; split_ifs <;> omega)) ?_
  rintro ⟨v, _⟩ ⟨hv', -⟩
  rw [hcnt] at hv'
  rw [len, hrun, hpr] at hr
  exact (spec_ok _).2 ⟨w, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨len ▸ lst, hd.1 ‹_›⟩, len ▸ c.2.2.2.1, c.2.2.2.2⟩, rfl,
    ⟨⟨rfl, hg, rfl, rfl, hrun⟩, hv', hrun, rfl, rfl⟩, rfl, rfl, l, rfl, hr, rfl⟩
omit [Wide] X hX hA in
theorem generates' : Generates := fun _ X O K raw hX committee me task keys own seed hk =>
  spec_mono (new_step hX committee me task keys own seed hk) fun r h => by
    cases r with
    | Err e => exact h
    | Ok x =>
      obtain ⟨w, a, b⟩ := h
      exact ⟨w, a, fun x y => Rel O w y x, b, fun x y h => ⟨h.ends, fun b hb => round_step hX (fun _ M v y hM hv => Attempt.apply_spec ⟨M, hM, rfl⟩ v y hv) h b hb⟩⟩
omit [Wide] X hX hA in
theorem namesParties' : NamesParties := fun _ X O hX committee keys => by
  intro c
  have := c_key
  have len : keys.len.val = keys.val.length := by simp
  unfold keygen.parties
  refine WP.spec_bind (valid_spec committee) fun v hv => ?_
  split
  swap
  · exact (spec_ok _).2 (if_neg fun h => ‹¬ _› (hv.1 h.1)).symm
  have ok2 : c.Valid := hv.2 ‹_›
  let w : Member := ⟨c, ok2, 0, by have a := ok2.1; unfold Committee.parties; split_ifs <;> omega, [], fun _ => [], [], []⟩
  have bd : c.parties ≤ 1152 := w.bounds.2.2.2.2.2.2.2.2.2.1
  refine WP.spec_bind (parties_spec (w := w) rfl) fun n hn => ?_
  replace hn : n.val = c.parties := hn
  split
  · exact (spec_ok _).2 (if_neg fun h => by have := h.2.1; scalar_tac).symm
  have kl : keys.val.length = c.parties := by scalar_tac
  have loop : keygen.parties_loop ⟨0#usize, keys.len⟩ keys true ⦃ b => b = true ↔ ∀ k ∈ keys.val, k.val.length = 1568 ⦄ := by
    unfold keygen.parties_loop
    refine spec_mono (all_loop _ (fun p => keys.val[p]!.val.length = 1568) _ _ true (by simp) ?_ ?_) fun b h => h.trans ?_
    · intro p it it' z _ hp e
      simp only [keygen.parties_loop.body, e, bind_tc_ok]
      split
      · step with slice_get keys p (by omega) as ⟨u, hu⟩
        refine ⟨_, rfl, ?_⟩
        rw [← hu]
        simp only [decide_eq_true_eq, ‹z = true›, true_and]
        scalar_tac
      · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · intro it it' z e
      simp [keygen.parties_loop.body, e]
    · refine ⟨fun h k m => ?_, fun h => ⟨rfl, fun p _ hp => ?_⟩⟩
      · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem m
        have := h.2 p (by simp) (by omega)
        rwa [getElem!_pos _ p hp] at this
      · rw [getElem!_pos _ p (by omega)]
        exact h _ (List.getElem_mem _)
  refine WP.spec_bind loop fun b hb => ?_
  split
  · have all := hb.1 ‹_›
    refine WP.spec_bind (parties_digest hX keys (by omega) fun k m => by rw [all k m]; decide) fun d hd => (spec_ok _).2 ?_
    rw [if_pos ⟨ok2, kl, all⟩, Option.map_some, hd]
  · exact (spec_ok _).2 (if_neg fun h => ‹¬ _› (hb.2 h.2.2)).symm
end Refine.GyreHelpedBatch
