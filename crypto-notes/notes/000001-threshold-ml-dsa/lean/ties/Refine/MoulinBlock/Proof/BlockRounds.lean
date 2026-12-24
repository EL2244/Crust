import Refine.MoulinBlock.Proof.BlockLoad
/-! # src/block.rs: the rounds up to the final check -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided hiding check_eq lifting settingOf ParamsAre LoadedIs
open Refine.MoulinUnaided.Wire
open _root_.Block (Fetched BatchShare packed)
open MoulinTracked.Signer (Slot)
variable [X : moulin_unaided.Ext] [set : Grade] {E ε ω : Type} {J : engine.long.Serves E} {En : Engine ε ω} {σ : Seat} {t₀ : Tables}
  {B : Box J.EngineInst t₀.placement.layout En σ} {run : BlockRun ω} {s : block.Block E suite.Eighteen} {ch : Chan} {st : Blocking ε ω}
  {L : channel.Landed} {l : Landed} {fs : List Wire.Field} {r : crs.Crs}
omit set in
theorem plain_fields' {I : engine.Engine E} {Ly} (B : Box I Ly En σ) (e) : ∀ f ∈ En.fields e σ.signers.length, f.route ≠ .handed := fun f hf => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := ((B.shape e).2 i f hi).2.2
  split_ifs at this
  · rw [this.1]; nofun
  · rcases this with h | h <;> rw [h] <;> nofun
variable (w : Wide)
include w
theorem block_open (a : At σ t₀ s ch st) (B : Box J.EngineInst t₀.placement.layout En σ) {s' : block.Block E suite.Eighteen}
    (hs : s'.prep.layout = t₀.placement.layout ∧ s'.channel = s.channel) {i : Usize} {before e} {d : alloc.vec.Vec _} {x}
    (hi : i.val = 1 ∧ before = [commitments 3 .signers .signers] ∧ e = .upload ∨
      i.val = 2 ∧ before = [tossing' 1 .signers .signers] ∧ e = .jointKey ∨ i.val = 3 ∧ before = [] ∧ e = .multiply)
    (hd : owned d.val = x) (hx : if ch.party then Lengths x (before ++ En.fields e σ.signers.length) else x = []) :
    block.Block.opening J eighteen s' i d ⦃ R => RoundIs R ch (Batching.opening En ch e before x) ∧
      (Batching.opening En ch e before x).fields = before ++ En.fields e σ.signers.length ⦄ := by
  have old := a.seated.old
  unfold block.Block.opening prep.Prep.impl.layout Batching.opening
  simp only [bind_tc_ok, hs.1, hs.2, old.2.2.1]
  refine spec_bind (batch_opening_spec w a.chan.fine B a.len) fun v hv => spec_mono (first_round w ?_ hd ?_ fun p => ?_) fun R h => ⟨h, rfl⟩
  · rw [a.len.1] at hv; rcases hi with ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ <;> simp only [e1] at hv <;> exact hv
  · split_ifs at hx
    · simpa using (congrArg List.length hx).le
    · simp [hx]
  · rw [if_pos p] at hx
    refine sized_of old.1 hx fun f hf => (List.mem_append.1 hf).elim (fun h => ?_) (plain_fields' B e f)
    rcases hi with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp_all [commitments, tossing', plain]
variable (hrun : BlockRuns t₀ B run) (ready : ch.party → B.Ready r) (a : At σ t₀ s ch st)
  (early : (ch.party → Below P s.mod_p.val (authValues st.sh) ∧ Below q s.mod_q.val st.sq) ∧ s.lifted.val = [])
include a early hrun ready
/-- Round 1, from the state s₀ whose channel the call names anew. -/
theorem upload_went {s₀ : block.Block E suite.Eighteen} (named : task.name s₀.channel s₀.task L = ok s.channel) (e₀ : s = { s₀ with channel := s.channel })
    (hp : PrepIs B ch 0 s.prep st.prep) (hb : Began t₀.placement.layout s.prep.program none) (new : st.prep.listed = none)
    (hs : ch.party → st.coins.st ≠ none) (ph : st.phase = .nonces) :
    block.Block.upload J eighteen s₀ r L ⦃ x => Gone B s ch x (st.next calls En run ch l) ⦄ := by
  obtain ⟨_, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := s
  cases e₀
  unfold block.Block.upload Blocking.next
  simp only [ph, named, bind_tc_ok, show c.is_party = ch.party from a.chan.party]
  split
  · rename_i p
    refine spec_bind (derive_spec a.coins (hs p) _) fun c ⟨C, e, hC, _⟩ => ?_
    rw [a.chan.sid] at e
    refine spec_bind (prep_upload w B a.chan a.seated hC (ready p) p hrun.1 (by rw [hrun.2.1]; decide) hp new) fun ⟨y, p'⟩ hy => ?_
    simp only [e, ok_bind, hrun.2.1] at hy ⊢
    rcases y with y | y <;> rcases e' : st.prep.upload calls En ch C 3 with z | ⟨z, d⟩ <;> simp only [e', Ends] at hy <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (block_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inl ⟨by rfl, rfl, rfl⟩) hy.1
        (by rw [if_pos p]; exact hy.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, hy.2.1.1, a.params, a.key, a.file, hC, a.task, rfl, early, hy.2.1, hy.2.2.1, hR.2⟩, rfl⟩
    · exact (spec_ok _).2 hy
  · rename_i p
    refine spec_bind (block_open w a B (by exact ⟨a.layout, rfl⟩) (.inl ⟨by rfl, rfl, rfl⟩) rfl (by rw [if_neg p]; rfl)) fun R hR =>
      (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, a.layout, a.params, a.key, a.file, a.coins, a.task,
        rfl, early, ?_, by rwa [begun, if_neg p], hR.2⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    exact ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩
omit ready in
theorem key_went (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began t₀.placement.layout s.prep.program (begun ch st.prep)) (ph : st.phase = .upload)
    (hl : Heard ch (commitments 3 .signers .signers :: En.fields .upload σ.signers.length) L l) :
    block.Block.key J eighteen s L ⦃ x => Gone B s ch x (st.next calls En run ch l) ⦄ := by
  unfold block.Block.key Blocking.next
  simp only [ph, a.chan.party]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (tosses_keep w h2 hl (i := 0#usize) (by rw [hrun.2.1]; rfl) fun _ => .inl a.seated.old.1) fun t ht => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
  split
  · rename_i p
    refine spec_bind (prep_key w B a.chan a.seated a.coins hl (i := 1#usize) p hp' nofun (by rw [hrun.2.1]; decide) List.prefix_rfl)
      fun ⟨y, p'⟩ hy => ?_
    rw [show (1#usize).val = 1 from rfl] at hy
    rcases y with y | y <;> rcases e' : Wire.Prep.key calls En ch st.coins { st.prep with listed := some (l, 0) } l 1 with z | ⟨z, d⟩ <;>
      simp only [e', Ends] at hy <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (block_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inr (.inl ⟨by rfl, rfl, rfl⟩)) hy.1
        (by rw [if_pos p]; exact hy.2.2.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, hy.2.1.1, a.params, a.key, a.file, a.coins, a.task, rfl, early, hy.2.1, ?_, ?_, hR.2⟩, rfl⟩
      · show ∀ x ∈ z.listed, _
        rw [hy.2.2.2.2.1]; rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
      · simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
    · exact (spec_ok _).2 hy
  · rename_i p
    refine spec_bind (block_open w a B (by exact ⟨h1, rfl⟩) (.inr (.inl ⟨by rfl, rfl, rfl⟩)) rfl (by rw [if_neg p]; rfl))
      fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, h1, a.params, a.key, a.file, a.coins,
        a.task, rfl, early, ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, ?_, hb, hR.2⟩, rfl⟩
    rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
theorem multiply_went (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep) (hb : Began t₀.placement.layout s.prep.program (begun ch st.prep))
    (ph : st.phase = .key) (hl : Heard ch (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length) L l) :
    block.Block.multiply J eighteen s r L ⦃ x => Gone B s ch x (st.next calls En run ch l) ⦄ := by
  unfold block.Block.multiply Blocking.next
  simp only [ph, a.chan.party]
  refine spec_bind (coin_spec w a.chan a.seated hl hp.2.1 (hp.2.2.2.2.2.1 le_rfl) ours rfl ⟨trivial, nofun, rfl⟩ (i := 1#u8)
    ⟨le_rfl, by rw [hrun.2.1]; decide, by decide⟩) fun o ho => ?_
  rw [show (1#u8).val = 1 from rfl] at ho
  rcases o with toss | o <;> rcases e₀ : st.prep.coin calls ch l 1 with z | z <;> simp only [e₀, Ends] at ho <;>
    simp only [asks, bind_tc_ok, ok_bind, err_bind]
  swap
  · exact (spec_ok _).2 ho
  subst ho
  split
  · rename_i p
    refine spec_bind (prep_multiply w B a.chan a.seated a.coins hl (ready p) p hp (by rw [hrun.2.1]; decide) ours rfl
      ⟨trivial, nofun, rfl⟩ List.prefix_rfl) fun ⟨y, p'⟩ hy => ?_
    rcases y with y | y <;> rcases e' : Wire.Prep.multiply calls En ch st.coins st.prep l with z | ⟨z, d⟩ <;>
      simp only [e', Ends] at hy <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · refine spec_bind (block_open w a B (by exact ⟨hy.2.1.1, rfl⟩) (.inr (.inr ⟨by rfl, rfl, rfl⟩)) hy.1
        (by rw [if_pos p]; exact hy.2.2.2.2.2.2)) fun R hR => (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, hy.2.1.1, a.params, a.key, a.file, a.coins, a.task, rfl, early, hy.2.1, ?_, ?_, rfl, hR.2⟩, rfl⟩
      · unfold Ours; rwa [hy.2.2.2.2.1]
      · simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
    · exact (spec_ok _).2 hy
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact spec_bind (block_open w a B (by exact ⟨h1, rfl⟩) (.inr (.inr ⟨by rfl, rfl, rfl⟩)) rfl (by rw [if_neg p]; rfl)) fun R hR =>
      (spec_ok _).2 ⟨hR.1, ⟨a.seated, a.alone, h1, a.params, a.key, a.file, a.coins, a.task, rfl,
        early, ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, rfl, hR.2⟩, rfl⟩
theorem final_went {x v} {i : Usize} (hy : ∃ y ∈ s.kept, BlockKeeps (roleOf ch) y x) (hl : Heard ch fs L l)
    (ours : Ours st.prep)
    (h : i.val = 0 ∧ PrepIs B ch 4 s.prep st.prep ∧ B.Weighed s.prep.program v ∨ ∃ j, i.val = j + 1 ∧ FinalIs B ch j v s.prep st.prep fs) :
    block.Block.final_check J eighteen s i r L ⦃ y => Gone B s ch y (st.final calls En ch l i.val x v) ⦄ := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  unfold block.Block.final_check Blocking.final
  split
  · rw [if_pos (by scalar_tac)]; exact load_went w a early.1 early.2 hy
  rw [if_neg (by scalar_tac)]
  refine spec_bind (prep_final w B a.chan a.seated a.coins hl ready (by rw [hrun.2.1]) ours (h.imp_right fun ⟨j, e, h⟩ =>
    ⟨j, e, by have := h.1; scalar_tac, h⟩)) fun ⟨o, p, c⟩ ho => (spec_ok _).2 ?_
  rcases o with R | R <;> rcases e' : st.prep.finalCheck calls En ch st.coins l v i.val with z | ⟨p', c', R'⟩ <;> simp only [e', Ends] at ho
  · exact ⟨ho.1, ⟨a.seated, a.alone, ho.2.2.1.2.1.1, a.params, a.key, a.file, ho.2.1, a.task,
      ⟨i, rfl, rfl⟩, early, ho.2.2.1, hy⟩, rfl⟩
  · exact ho
theorem run_went {t T} (ht : s.stages = some t) (hl : Heard ch fs L l) (ours : Ours st.prep) (hp : PrepIs B ch 4 s.prep st.prep)
    (h : Walks program.BlockProgram.stage (fun s p x => B.Weighed p x.2 ∧
      program.BlockProgram.keep s p ⦃ y => BlockKeeps (roleOf ch) y x.1 ⦄) T t s.prep.program) :
    block.Block.run_program J eighteen s r L ⦃ y => Gone B s ch y (st.proceed calls En ch l T) ⦄ := by
  unfold block.Block.run_program
  simp only [ht, asks, bind_tc_ok, Std.uncurry_apply_pair]
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind h fun ⟨o, t', p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false]
    exact spec_bind h2 fun y hy => final_went w hrun ready (s := { s with prep := { s.prep with program := p }, stages := none, kept := some y })
      { a with } early ⟨y, rfl, hy⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening w a.chan a.seated (p := { s.prep with program := p }) h2 h1).2 fun R hR => (spec_ok _).2
      ⟨hR, ⟨a.seated, a.alone, a.layout, a.params, a.key, a.file, a.coins, a.task, rfl, early,
        hp, ours, _, rfl, h1, t', rfl, h3⟩, rfl⟩
theorem start_went (hp : PrepIs B ch 3 s.prep st.prep) (ours : Ours st.prep) (hb : Began t₀.placement.layout s.prep.program (begun ch st.prep))
    {toss} (ht : s.toss = some toss) (ph : st.phase = .products (coinOf toss)) (hl : Heard ch (En.fields .multiply σ.signers.length) L l) :
    block.Block.start_program J eighteen s { t₀ with crs := r } L ⦃ x => Gone B s ch x (st.next calls En run ch l) ⦄ := by
  unfold block.Block.start_program Blocking.next
  simp only [ph]
  refine spec_bind (prep_products w B a.chan a.seated (i := 0#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    program.BlockProgram.new p t₀.placement t₀.mixer toss s.params ⦃ r => match r.1 with
      | .Err a => run (coinOf toss) mine (l.values P 0) = .done (.error a)
      | .Ok s => Walks program.BlockProgram.stage (fun s p x => B.Weighed p x.2 ∧ program.BlockProgram.keep s p ⦃ y =>
          BlockKeeps (role mine) y x.1 ⦄) (run (coinOf toss) mine (l.values P 0)) s r.2 ⦄) fun s' y z e h =>
      hrun.2.2 _ toss _ _ y z _ a.params ?_ h) fun ⟨o, p⟩ ho => ?_
  · have : s'.fresh = st.prep.fresh := by
      unfold Wire.Prep.takeProducts at e
      split_ifs at e
      · rcases e1 : due st.prep.engine with _ | x <;> simp only [e1, ok_bind, err_bind, reduceCtorEq] at e
        rcases e2 : En.projected x l (0#usize).val with _ | x <;> simp only [e2, ok_bind, err_bind, reduceCtorEq] at e
        cases e; rfl
      · cases e; rfl
    unfold begun at hb; unfold started; split_ifs at hb ⊢ <;> simpa [this] using hb
  rw [show (0#usize).val = 0 from rfl] at ho
  rcases o with o | o <;> rcases e' : st.prep.takeProducts En ch l 0 with z | s' <;> simp only [e', Ends] at ho <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, ht]
  swap
  · exact (spec_ok _).2 ho
  refine spec_bind ho.2.1 fun ⟨o', p'⟩ h => ?_
  rcases o' with t | b <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair] <;> dsimp only at h
  · have er : role (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none) = roleOf ch := by
      unfold role roleOf; split_ifs with p <;> simp [p]
    rw [er] at h
    exact run_went w hrun ready (s := { s with prep := { p with program := p' }, toss := none, stages := some t })
      (st := { st with prep := { s' with products := [] }, phase := .products (coinOf toss) }) { a with layout := ho.1.1 } early rfl hl
      (by unfold Ours at ours ⊢; rwa [← ho.2.2.2] at ours) ho.1 h
  · rw [h]; exact (spec_ok _).2 rfl
end Refine.MoulinBlock
