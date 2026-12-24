import Refine.GlazeJoined.Proof.Pool.Start
import Refine.MoulinUnaided.Proof.KeygenEarly
import Refine.MoulinUnaided.Proof.BatchCode
/-! # The rounds of the engine in src/pool.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp P)
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Abort Left le cut
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs
variable [X : glaze_joined.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement}

/-! ## How the code's state reads -/
section
variable (B : Box I pl.layout En σ) (run : Run ω) (a : Ask)
/-- The gates before the products. -/
def Staged (g : pool.Steps) : Prop := ∃ t, g = .Kinds t ∧ ∀ mine p y z o, Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o →
  program.Program.take_products p y z ⦃ p => Walks gates.Gates.impl.stage (Leaves B a.quartets mine.isSome) (run mine o) t p ⦄
/-- The values v of the links are weighed. -/
def Weighs' (p : program.Program) (f : List Fp → ω) : Prop := ∀ (y : Slice U64) v, Holding y.val v → v.length = 4 * a.quartets →
  program.Program.receive p y ⦃ p => B.Weighed p (f v) ⦄
def Links (g : pool.Steps) (p : program.Program) (x : Left ω) : Prop := ∃ t, g = .Kinds t ∧ ∀ lam : Columns, Words (lam.val.flatMap (·.val)) →
  gates.Gates.links t p lam ⦃ p => Weighs' B a p (x.weighed (columnsOf lam)) ⦄
end
/-- A member has its state, and the coordinator has none. -/
def OwnIs (a : Ask) (ch : Chan) (R : pool.Own → Member → Prop) (o : Option pool.Own) (own : Option Member) : Prop :=
  if ch.party then ∃ x m, o = some x ∧ own = some m ∧ ch.place = m.place a ∧ R x m else o = none ∧ own = none
def Early (a : Ask) (x : pool.Own) (m : Member) : Prop := Fresh a x.lister m ∧ ByPlace a.set (m.place a) m.key.pairs (bytes (alloc.vec.Vec.val x.pairs))
def ownAt (a : Ask) : Phase ω → pool.Own → Member → Prop
  | .list _ => fun x => AtToss a x.lister | .toss _ => fun x => AtLink a x.lister | .link _ => fun x => AtSettle a x.lister
  | .final .. | .done .. => fun x => AtReady a x.lister | _ => Early a
section
variable (a : Ask) (B : Box I pl.layout En σ) (run : Run ω)
def PoolIs (s : pool.Pool E) (ch : Chan) (st : Pooling ε ω) (fs : List Field) : Prop :=
  let m := σ.signers.length
  Seated ch σ ∧ ¬ ch.parties.reshare ∧ s.prep.layout = pl.layout ∧ st.ask = a ∧ SettingIs a s.setting ∧ OwnIs a ch (ownAt a st.phase) s.own st.own ∧
  CoinsIs s.coins st.coins ∧ match st.phase with
  | .nonces => s.phase = .Engine 0#usize ∧ Staged B run a s.gates ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧
      Began pl.layout s.prep.program none ∧ (ch.party → st.coins.st ≠ none) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload => s.phase = .Engine 1#usize ∧ Staged B run a s.gates ∧ PrepIs B ch 1 s.prep st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = commitments 3 .signers .signers :: En.fields .upload m
  | .key => s.phase = .Engine 2#usize ∧ Staged B run a s.gates ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = tossing' 1 .signers .signers :: En.fields .jointKey m
  | .products => s.phase = .Engine 3#usize ∧ Staged B run a s.gates ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = En.fields .multiply m
  | .program next => s.phase = .Program ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ c t, fs = [.values c] ∧ s.gates = .Kinds t ∧
      Pends gates.Gates.impl.stage (Leaves B a.quartets ch.party) next c (some t) s.prep.program
  | .list x => s.phase = .List ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ Links B a s.gates s.prep.program x ∧ fs = [listed a.entry]
  | .toss x => s.phase = .Toss ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ Links B a s.gates s.prep.program x ∧ fs = [listed a.secret]
  | .link f => s.phase = .Link ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ Weighs' B a s.prep.program f ∧ fs = [.values (4 * a.quartets), listed a.tied]
  | .final r w => (∃ i, s.phase = .Check i ∧ i.val = r) ∧ FinalIs B ch r w s.prep st.prep fs
  | _ => False
/-- A call that gives the next round. -/
def Gone (ch : Chan) (x : core.result.Result channel.Round Abort × pool.Pool E) (z : Except Abort (Next × Chan × Pooling ε ω)) : Prop :=
  Wire.Ends (fun R z => ∃ y, z.1 = .round y ∧ z.2.1 = ch ∧ ChannelIs x.2.channel ch ∧ RoundIs R ch y ∧ PoolIs a B run x.2 ch z.2.2 y.fields) x.1 z
end
/-- What holds in each phase. -/
structure At (a : Ask) (σ : Seat) (pl : place.Placement) (R : pool.Own → Member → Prop) (s : pool.Pool E) (ch : Chan) (st : Pooling ε ω) : Prop where
  (seated : Seated ch σ) (alone : ¬ ch.parties.reshare) (layout : s.prep.layout = pl.layout) (ask : st.ask = a) (setting : SettingIs a s.setting)
  (own : OwnIs a ch R s.own st.own) (coins : CoinsIs s.coins st.coins) (chan : ChannelIs s.channel ch) (task : ch.task = none)
omit X in
theorem sure_run {α : Type} (x : Except Abort α) : (liftM x : Go α).run = some x := rfl

variable {a : Ask} {B : Box I pl.layout En σ} {run : Run ω} {s : pool.Pool E} {ch : Chan} {st : Pooling ε ω} {L : channel.Landed} {l : Landed}
  {fs : List Field} {r : crs.Crs} {R : pool.Own → Member → Prop}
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
variable (w : Wide) (three : pl.layout.tosses.val = 3) (begins : Begins pl.layout B.nf) (ready : ch.party → B.Ready r) (h : At a σ pl R s ch st)
include w h
/-- The end of a round of the engine. -/
theorem opening (B : Box I pl.layout En σ) {p : prep.Prep E} (hp : p.layout = pl.layout) {u : alloc.vec.Vec wire.Field} {lu A e} (eu : u.val = lu)
    (hu : FieldsAre lu ch.parties A) (two : A.length ≤ 2) (plain : ∀ f ∈ A, f.route ≠ .handed) {d : alloc.vec.Vec _} {x} (hd : owned d.val = x)
    (hx : if ch.party then Wire.Lengths x (A ++ En.fields (stepOf e) σ.signers.length) else x = []) {i j : Usize} (hj : i + 1#usize = ok j)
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
omit h
include three
section
include begins ready
theorem upload_gone (h : At a σ pl (Early a) s ch st) (g : Staged B run a s.gates) (hp : PrepIs B ch 0 s.prep st.prep) (new : st.prep.listed = none)
    (hb : Began pl.layout s.prep.program none) (hs : ch.party → st.coins.st ≠ none) (ph : st.phase = .nonces) :
    pool.Pool.engine I s r 0#usize L ⦃ x => ∃ z, (st.step cshake calls En run ch l).run = some z ∧ Gone a B run ch x z ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, sure_run, Option.some.injEq, exists_eq_left', show (0#usize).val = 0 from rfl, show ¬ 0#usize = 1#usize by decide, if_false, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc,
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
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.setting, h.own, hC, h.task, rfl, g, hy.2.1, hy.2.2.1, rfl⟩
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    exact opening w h B h1 (listed_val _ _) hf (by simp) (by simp [commitments, plain]) rfl (by rw [if_neg p]; rfl) next_ok.1
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.setting, h.own, h.coins, h.task, rfl, g,
        ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, by rwa [begun, if_neg p], rfl⟩
end
theorem key_gone (h : At a σ pl (Early a) s ch st) (g : Staged B run a s.gates) (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (ph : st.phase = .upload) (hl : Heard ch (commitments 3 .signers .signers :: En.fields .upload σ.signers.length) L l) :
    pool.Pool.engine I s r 1#usize L ⦃ x => ∃ z, (st.step cshake calls En run ch l).run = some z ∧ Gone a B run ch x z ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, sure_run, Option.some.injEq, exists_eq_left', show (1#usize).val = 1 from rfl, if_true, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc, old.2.2.1]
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
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.setting, h.own, h.coins, h.task, rfl, g, hy.2.1, ?_, ?_, rfl⟩
    · show ∀ x ∈ z.listed, _; rw [hy.2.2.2.2.1]; exact ours
    · dsimp only at hy; simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
  · rename_i p
    exact opening w h B (p := { s.prep with tosses := t }) h1 (listed_val _ _) hf (by simp) (by simp [tossing', plain]) rfl (by rw [if_neg p]; rfl)
      next_ok.2.1 fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.setting, h.own, h.coins, h.task, rfl, g,
        ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, rfl⟩
include ready
theorem multiply_gone (h : At a σ pl (Early a) s ch st) (g : Staged B run a s.gates) (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep)
    (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ph : st.phase = .key)
    (hl : Heard ch (tossing' 1 .signers .signers :: En.fields .jointKey σ.signers.length) L l) :
    pool.Pool.engine I s r 2#usize L ⦃ x => ∃ z, (st.step cshake calls En run ch l).run = some z ∧ Gone a B run ch x z ⦄ := by
  have old := h.seated.old
  unfold pool.Pool.engine Pooling.step
  simp only [ph, sure_run, Option.some.injEq, exists_eq_left', show (2#usize).val = 2 from rfl, show ¬ 2#usize = 1#usize by decide, if_false, bind_tc_ok, Std.uncurry_apply_pair,
    h.chan.party, old.2.2.1]
  split
  · rename_i p
    refine spec_bind (prep_multiply w B h.chan h.seated h.coins hl (ready p) p hp (by omega) ours rfl ⟨trivial, nofun, rfl⟩ List.prefix_rfl)
      fun ⟨y, p'⟩ ho => ?_
    rcases ho.split with ⟨z, e0, e1⟩ | ⟨d, ⟨z, d'⟩, e0, e1, hy⟩ <;> obtain rfl : y = _ := e0 <;>
      simp only [e1, asks, bind_tc_ok, ok_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    refine opening w h B hy.2.1.1 (lu := []) rfl .nil (by simp) nofun hy.1 (by rw [if_pos p]; exact hy.2.2.2.2.2.2) next_ok.2.2
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, hy.2.1.1, h.ask, h.setting, h.own, h.coins, h.task, rfl, g, hy.2.1, ?_, ?_, rfl⟩
    · unfold Ours; rwa [hy.2.2.2.2.1]
    · dsimp only at hy; simpa only [hy.2.2.1, begun, hy.2.2.2.1] using hb
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact opening w h B h1 (lu := []) rfl .nil (by simp) nofun rfl (by rw [if_neg p]; rfl) next_ok.2.2
      fun R hR => (spec_ok _).2 ⟨_, rfl, rfl, h.chan, hR, h.seated, h.alone, h1, h.ask, h.setting, h.own, h.coins, h.task, rfl, g,
        ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩, ours, hb, rfl⟩

end Refine.GlazeJoined.Pooled.Sn
