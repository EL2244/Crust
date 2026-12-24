import Refine.GlazeEngine.Proof.Pads
import Refine.GlazeEngine.Proof.Ending
import Refine.MoulinUnaided.Proof.KeygenEarly
import Refine.MoulinUnaided.Proof.BatchCode
/-! # The rounds of src/pool.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs Runs)
open Refine.Mldsa (read)
variable [X : glaze_engine.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement}

/-! ## How the code's state reads -/
section
variable (a : Ask) (B : Box I pl.layout En σ) (run : Run ω)
abbrev Keeps (party : Bool) (s : gates.Gates) (p : program.Program) (x : Kept × ω) : Prop :=
  B.Weighed p x.2 ∧ (party → gates.Gates.keep s p ⦃ y => CoinsAre y.val pl.attempts.val x.1 ⦄)
/-- The gates before the products. -/
def Staged (g : gates.Gates) : Prop := ∀ mine p y z o, Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o →
  program.Program.take_products p y z ⦃ p => Walks gates.Gates.impl.stage (Keeps B mine.isSome) (run mine o) g p ⦄
/-- A member's number, pair keys and request. -/
def OwnIs (ch : Chan) (o : Option pool.Own) (own : Option (ℕ × List Bytes)) : Prop := ch.party → ∃ x ∈ o, ∃ pairs,
  own = some (a.set[ch.place]!, pairs) ∧ askOf x.request = a ∧ ByPlace (bytes (alloc.vec.Vec.val x.pairs)) a.set ch.place pairs
def PoolIs (s : pool.Pool E) (ch : Chan) (st : Pooling ε ω) (fs : List Field) : Prop :=
  let m := σ.signers.length
  Seated ch σ ∧ ¬ ch.parties.reshare ∧ s.prep.layout = pl.layout ∧ st.ask = a ∧ OwnIs a ch s.own st.own ∧ CoinsIs s.coins st.coins ∧ match st.phase with
  | .nonces => s.phase = .Engine 0#usize ∧ Staged B run s.gates ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧
      Began pl.layout s.prep.program none ∧ (ch.party → st.coins.st ≠ none) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload => s.phase = .Engine 1#usize ∧ Staged B run s.gates ∧ PrepIs B ch 1 s.prep st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = commitments 3 .signers .signers :: En.fields .upload m
  | .key => s.phase = .Engine 2#usize ∧ Staged B run s.gates ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = tossing' 1 .signers .signers :: En.fields .jointKey m
  | .products => s.phase = .Engine 3#usize ∧ Staged B run s.gates ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = En.fields .multiply m
  | .program next => s.phase = .Program ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ c, fs = [.values c] ∧
      Pends gates.Gates.impl.stage (Keeps B ch.party) next c (some s.gates) s.prep.program
  | .final r x w => (∃ i, s.phase = .Check i ∧ i.val = r) ∧ FinalIs B ch r w s.prep st.prep fs ∧ (ch.party → CoinsAre s.kept.val pl.attempts.val x)
  | _ => False
/-- A call that gives the next round. -/
def Gone (ch : Chan) (x : core.result.Result channel.Round Abort × pool.Pool E) (z : Except Abort (Next × Chan × Pooling ε ω)) : Prop :=
  Wire.Ends (fun R z => ∃ y, z.1 = .round y ∧ z.2.1 = ch ∧ ChannelIs x.2.channel ch ∧ RoundIs R ch y ∧ PoolIs a B run x.2 ch z.2.2 y.fields) x.1 z
end
/-- What holds in each phase. -/
structure At (a : Ask) (σ : Seat) (pl : place.Placement) (s : pool.Pool E) (ch : Chan) (st : Pooling ε ω) : Prop where
  (seated : Seated ch σ) (alone : ¬ ch.parties.reshare) (layout : s.prep.layout = pl.layout) (ask : st.ask = a) (own : OwnIs a ch s.own st.own)
  (coins : CoinsIs s.coins st.coins) (chan : ChannelIs s.channel ch) (task : ch.task = none)

variable {a : Ask} {B : Box I pl.layout En σ} {run : Run ω} {s : pool.Pool E} {ch : Chan} {st : Pooling ε ω} {L : channel.Landed} {l : Landed}
  {fs : List Field} {r : crs.Crs}
theorem count_spec {c} (hc : ChannelIs c ch) (alone : ¬ ch.parties.reshare) :
    parties.Parties.count c.parties ⦃ n => n.val = ch.parties.signers.length ⦄ := by
  have h := PartiesAre.mk hc.parties hc.fine
  have e := h.signers; have e' := h.new; have := h.fine.1; have := h.fine.2.2 alone; have := usize_big
  unfold parties.Parties.count
  step as ⟨n, hn⟩
  scalar_tac
theorem plain_fields (B : Box I pl.layout En σ) (e) : ∀ f ∈ En.fields e σ.signers.length, f.route ≠ .handed := fun f hf => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := ((B.shape e).2 i f hi).2.2
  split_ifs at this
  · rw [this.1]; nofun
  · rcases this with h | h <;> rw [h] <;> nofun
variable (w : Wide) (three : pl.layout.tosses.val = 3) (begins : Begins pl.layout B.nf) (ready : ch.party → B.Ready r) (h : At a σ pl s ch st)
include w h
/-- The end of a round of the engine. -/
theorem opening (B : Box I pl.layout En σ) {p : prep.Prep E} (hp : p.layout = pl.layout) {u : alloc.vec.Vec wire.Field} {lu A e} (eu : u.val = lu)
    (hu : FieldsAre lu ch.parties A) (two : A.length ≤ 2) (plain : ∀ f ∈ A, f.route ≠ .handed) {d : alloc.vec.Vec _} {x} (hd : owned d.val = x)
    (hx : if ch.party then Lengths x (A ++ En.fields (stepOf e) σ.signers.length) else x = []) {i j : Usize} (hj : i + 1#usize = ok j)
    {β} {k : Usize → channel.Round → Result β} {Q}
    (go : ∀ R, RoundIs R ch (withFirst (A ++ En.fields (stepOf e) σ.signers.length) x) → k j R ⦃ Q ⦄) :
    (do let l ← prep.Prep.impl.layout I p; let c ← parties.Parties.count s.channel.parties
        let fields ← rounds.around I u e l c (alloc.vec.Vec.new wire.Field); let j ← i + 1#usize
        let R ← channel.Round.with_first fields d; k j R) ⦃ Q ⦄ := by
  have old := h.seated.old
  simp only [prep.Prep.impl.layout, bind_tc_ok, hp, hj]
  refine spec_bind (count_spec h.chan h.alone) fun c hc => spec_bind (around_spec w h.chan.fine B (m := c) ⟨hc.trans (by rw [old.2.2.1]), hc.symm⟩
    eu (lb := []) rfl hu .nil (T := A ++ En.fields (stepOf e) σ.signers.length) (by rw [hc, old.2.2.1, List.append_nil]) ⟨two, by simp⟩)
    fun v hv => spec_bind (first_round w hv hd ?_ fun p => ?_) go
  · split_ifs at hx
    · simpa using (congrArg List.length hx).le
    · simp [hx]
  · rw [if_pos p] at hx
    exact sized_of old.1 hx fun f hf => (List.mem_append.1 hf).elim (plain f) (plain_fields B _ f)
omit w h X in
theorem next_ok : 0#usize + 1#usize = ok 1#usize ∧ 1#usize + 1#usize = ok 2#usize ∧ 2#usize + 1#usize = ok 3#usize := by
  have := usize_big
  refine ⟨size_ok ?_, size_ok ?_, size_ok ?_⟩ <;> exact spec_mono (Usize.add_spec (by simp; omega)) fun _ h => h
include three
section
include begins ready
theorem upload_gone (g : Staged B run s.gates) (hp : PrepIs B ch 0 s.prep st.prep) (new : st.prep.listed = none)
    (hb : Began pl.layout s.prep.program none) (hs : ch.party → st.coins.st ≠ none) (ph : st.phase = .nonces) :
    pool.Pool.engine I s r 0#usize L ⦃ x => Gone a B run ch x (st.step calls En run ch l) ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, show (0#usize).val = 0 from rfl, show ¬ 0#usize = 1#usize by decide, if_false, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc,
    h.chan.party, old.2.2.1]
  refine spec_bind (commitments_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  split
  · rename_i p
    refine spec_bind (derive_spec h.coins (hs p) _) fun c ⟨C, e, hC, _⟩ => ?_
    rw [h.chan.sid] at e
    refine spec_bind (prep_upload w B h.chan h.seated hC (ready p) p begins (by omega) hp new) fun ⟨y, p'⟩ ho => ?_
    simp only [three] at ho
    rcases ho.split with ⟨z, e0, e1⟩ | ⟨d, ⟨z, d'⟩, e0, e1, hy⟩ <;> obtain rfl : y = _ := e0 <;>
      simp only [e, e1, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    exact opening w h B hy.2.1.1 (listed_val _ _) hf (by simp) (by simp [commitments, plain]) hy.1 (by rw [if_pos p]; exact hy.2.2.2) next_ok.1
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.own, hC, h.task, rfl, g, hy.2.1, hy.2.2.1, rfl⟩
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    exact opening w h B h1 (listed_val _ _) hf (by simp) (by simp [commitments, plain]) rfl (by rw [if_neg p]; rfl) next_ok.1
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.own, h.coins, h.task, rfl, g,
        ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, by rwa [begun, if_neg p], rfl⟩
end
theorem key_gone (g : Staged B run s.gates) (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (ph : st.phase = .upload) (hl : Heard ch (commitments 3 .signers .signers :: En.fields .upload σ.signers.length) L l) :
    pool.Pool.engine I s r 1#usize L ⦃ x => Gone a B run ch x (st.step calls En run ch l) ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, show (1#usize).val = 1 from rfl, if_true, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc, old.2.2.1]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (toss_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
  simp only [bind_tc_ok, Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine spec_bind (tosses_keep w h2 hl (i := 0#usize) (by rw [three]; rfl) fun _ => .inl old.1) fun t ht => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
  have ours : Ours { st.prep with listed := some (l, 0) } := by rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
  simp only [bind_tc_ok, h.chan.party]
  split
  · rename_i p
    refine spec_bind (prep_key w B h.chan h.seated h.coins hl (i := 1#usize) p hp' nofun (by omega) List.prefix_rfl) fun ⟨y, p'⟩ ho => ?_
    rw [show (1#usize).val = 1 from rfl] at ho
    rcases ho.split with ⟨z, e0, e1⟩ | ⟨d, ⟨z, d'⟩, e0, e1, hy⟩ <;> obtain rfl : y = _ := e0 <;>
      simp only [e1, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    refine opening w h B hy.2.1.1 (listed_val _ _) hf (by simp) (by simp [tossing', plain]) hy.1 (by rw [if_pos p]; exact hy.2.2.2.2.2) next_ok.2.1
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.own, h.coins, h.task, rfl, g, hy.2.1, ?_, ?_, rfl⟩
    · show ∀ x ∈ z.listed, _; rw [hy.2.2.2.2.1]; exact ours
    · dsimp only at hy; simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
  · rename_i p
    exact opening w h B (p := { s.prep with tosses := t }) h1 (listed_val _ _) hf (by simp) (by simp [tossing', plain]) rfl (by rw [if_neg p]; rfl)
      next_ok.2.1 fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.own, h.coins, h.task, rfl, g,
        ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, rfl⟩
include ready
theorem multiply_gone (g : Staged B run s.gates) (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep)
    (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ph : st.phase = .key)
    (hl : Heard ch (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length) L l) :
    pool.Pool.engine I s r 2#usize L ⦃ x => Gone a B run ch x (st.step calls En run ch l) ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, show (2#usize).val = 2 from rfl, show ¬ 2#usize = 1#usize by decide, if_false, bind_tc_ok, Std.uncurry_apply_pair,
    h.chan.party, old.2.2.1]
  split
  · rename_i p
    refine spec_bind (prep_multiply w B h.chan h.seated h.coins hl (ready p) p hp (by omega) ours rfl ⟨trivial, nofun, rfl⟩ List.prefix_rfl)
      fun ⟨y, p'⟩ ho => ?_
    rcases ho.split with ⟨z, e0, e1⟩ | ⟨d, ⟨z, d'⟩, e0, e1, hy⟩ <;> obtain rfl : y = _ := e0 <;>
      simp only [e1, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    refine opening w h B hy.2.1.1 (lu := []) rfl .nil (by simp) nofun hy.1 (by rw [if_pos p]; exact hy.2.2.2.2.2.2) next_ok.2.2
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.own, h.coins, h.task, rfl, g, hy.2.1, ?_, ?_, rfl⟩
    · unfold Ours; rwa [hy.2.2.2.2.1]
    · dsimp only at hy; simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact opening w h B h1 (lu := []) rfl .nil (by simp) nofun rfl (by rw [if_neg p]; rfl) next_ok.2.2
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.own, h.coins, h.task, rfl, g,
        ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, rfl⟩
/-- A round of the final check, from a state with this preprocessing p and these coins. -/
theorem final_gone {x v p c} {i : Usize} {kept : alloc.vec.Vec _} (g) (hc : ChannelIs c ch) (hy : ch.party → CoinsAre kept.val pl.attempts.val x)
    (hl : Heard ch fs L l) (ours : Ours st.prep)
    (at' : i.val = 0 ∧ PrepIs B ch 4 p st.prep ∧ B.Weighed p.program v ∨ ∃ j, i.val = j + 1 ∧ j < 4 ∧ FinalIs B ch j v p st.prep fs) :
    prep.Prep.final_check I p i r c s.coins L ⦃ y => Gone a B run ch
      (y.1, { s with channel := c, coins := y.2.2, prep := y.2.1, gates := g, phase := .Check i, kept := kept }) (st.final calls En ch l i.val x v) ⦄ := by
  unfold Pooling.final
  refine spec_mono (prep_final w B hc h.seated h.coins hl ready three.ge ours at') fun ⟨o, p', c'⟩ ho => ?_
  rcases ho.split with ⟨z, e, e'⟩ | ⟨R, ⟨p'', c'', R'⟩, e, e', k⟩ <;> obtain rfl : o = _ := e <;> rw [e']
  · rfl
  · exact ⟨_, rfl, rfl, hc, k.1, h.seated, h.alone, k.2.2.1.2.1.1, h.ask, h.own, k.2.1, h.task, ⟨i, rfl, rfl⟩, k.2.2.1, hy⟩
theorem program_gone {T} (hl : Heard ch fs L l) (ours : Ours st.prep) (hp : PrepIs B ch 4 s.prep st.prep)
    (walk : Walks gates.Gates.impl.stage (Keeps B ch.party) T s.gates s.prep.program) :
    pool.Pool.program I s r L ⦃ y => Gone a B run ch y (st.proceed calls En ch l T) ⦄ := by
  unfold pool.Pool.program
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind walk fun ⟨o, g, p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false]
    refine spec_bind (Pₘ := fun y : Bool × alloc.vec.Vec _ => y.1 = ch.party ∧ (ch.party → CoinsAre y.2.val pl.attempts.val x)) ?_
      fun ⟨b, own⟩ ⟨eb, hy⟩ => ?_
    · rw [h.chan.party]
      split
      · exact spec_bind (h2 ‹_›) fun y hy => (spec_ok _).2 ⟨Eq.symm ‹_›, fun _ => hy⟩
      · exact (spec_ok _).2 ⟨by simp [*], fun c => absurd c ‹_›⟩
    simp only [Std.uncurry_apply_pair]
    exact spec_bind (final_gone w three ready h (p := { s.prep with program := p }) (c := { s.channel with is_party := b }) g
      { h.chan with party := eb } hy hl ours (.inl ⟨rfl, hp, h1⟩)) fun ⟨_, _, _⟩ hz => (spec_ok _).2 hz
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening w h.chan h.seated (p := { s.prep with program := p }) h2 h1).2 fun R hR => (spec_ok _).2
      ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h.layout, h.ask, h.own, h.coins, h.task, rfl, hp, ours, _, rfl, h1, g, rfl, h3⟩
end Refine.GlazeEngine
