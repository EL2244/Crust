import Refine.GlazeJoined.Proof.Pool.Turns
import Refine.GlazeJoined.Proof.Pool.Driver
/-! # The steps of a pool meet those of the text -/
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
variable [X : glaze_joined.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement} {a : Ask}
  {B : Box I pl.layout En σ} {run : Run ω} {s : pool.Pool E} {ch : Chan} {st : Pooling ε ω} {fs : List Field} (w : Wide) (ok' : Sane a)

theorem PoolIs.absorb (h : PoolIs a B run s ch st fs) (sid d) : PoolIs a B run s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨ask, own, c, p, ph⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | exact h
/-- With no member each step has a value. -/
theorem free_step (h : st.own = none) (ch l) : (st.step cshake calls En run ch l).run ≠ none := by
  have go (s : Pooling ε ω) (h : s.own = none) (T) : (s.proceed cshake calls ch T).run ≠ none := by
    rcases T with (e | x) | ⟨x, next⟩ <;> simp only [Pooling.proceed, h] <;> nofun
  obtain ⟨ask, own, c, p, ph⟩ := st
  obtain rfl : own = none := h
  cases ph <;> simp only [Pooling.step]
  case products =>
    cases p.takeProducts En ch l 0
    exacts [nofun, go _ rfl _]
  case program => exact go _ rfl _
  all_goals nofun
include w
theorem hand_spec {g : Gather} {x : Slice U64} (h : PoolIs a B run s ch st g.fields) (hc : ChannelIs s.channel ch) (hp : g.parties = ch.parties)
    (hx : nats x.val = g.products) : Hands g (En.handOut ch.parties.signers.length g.products) ∧ (code I).hand_out s x ⦃ v =>
      List.Forall₂ (fun x y => Holding x.val y) v.val (En.handOut ch.parties.signers.length g.products) ⦄ := by
  obtain ⟨ask, own, c, p, ph⟩ := st
  obtain ⟨h1, h2, h3, -, -, -, -, h⟩ := h
  have old := h1.old
  obtain ⟨m, em, e⟩ := spec_imp_exists (count_spec hc h2)
  have := prep_hand_out w B (g := g) (m := m) h3 (by rw [e, old.2.2.1]) (by omega) (e ▸ hc.fine.1) hx (by rw [e, hp]) fun f hf a b ef => ?_
  · rw [e] at this
    refine ⟨this.1, ?_⟩
    show pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.hand_out I s x ⦃ _ ⦄
    unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.hand_out
    rw [em, bind_tc_ok]; exact this.2
  rw [e, old.2.2.1]
  have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    have := ((B.shape e).2 i f hi).2.2
    rw [if_neg (by simp [he]), ef] at this; simp at this
  have one {fs : List Field} (e : g.fields = fs) : f ∈ fs := e ▸ hf
  cases ph
  · have := one h.2.2.2.2.2.2; simp [nonces, plain] at this; subst this; cases ef
  · rcases List.mem_cons.1 (one h.2.2.2.2.2) with rfl | c
    exacts [(nomatch ef), absurd c (no _ nofun)]
  · rcases List.mem_cons.1 (one h.2.2.2.2.2.2) with rfl | c
    exacts [(nomatch ef), absurd c (no _ nofun)]
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (one h.2.2.2.2.2.2)
    have := ((B.shape _).2 i f hi).2.2
    rcases Nat.eq_zero_or_pos i with rfl | c
    · exact hi
    · rw [if_neg (by omega), ef] at this; simp at this
  · obtain ⟨_, _, e, -⟩ := h.2.2.2.2
    cases List.mem_singleton.1 (one e); cases ef
  · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
  · cases List.mem_singleton.1 (one h.2.2.2.2.2); cases ef
  · rcases List.mem_pair.1 (one h.2.2.2.2.2) with rfl | rfl <;> cases ef
  · have := one h.2.2.2.2.2.2.2
    unfold Prep.checkFields at this
    split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
  · exact h.2.elim
section
variable {r : crs.Crs} {L : channel.Landed} {l : Landed} {R : pool.Own → Member → Prop}
omit w in
variable (a B run r) in
/-- What a step leaves. -/
def Post (ch : Chan) (x : core.result.Result session.Next Abort × pool.Pool E) (z : Except Abort (Next × Chan × Pooling ε ω)) : Prop :=
  After (·.channel) (PoolIs a B run) (code I) ((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)) (Gave a)
    (fun p x => (bytes p.sid.val, bytes p.last.val, nats p.set.val, p.blocks.val) = x) ch x z
omit w in
theorem arm {f : Result (core.result.Result channel.Round Abort × pool.Pool E)} {z}
    (h : Runs f z fun x y => Gone a B run ch x y) {k : _ → Result (core.result.Result session.Next Abort × pool.Pool E)}
    (yes : ∀ R s, k (.Ok R, s) = ok (.Ok (.Round R), s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair])
    (no : ∀ e s, k (.Err e, s) = ok (.Err e, s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]) :
    Runs (f >>= k) z (Post a B run r ch) := by
  rw [← Option.map_id' (x := z)]
  refine Runs.map h fun ⟨o, s⟩ z _ ho => ?_
  rcases Wire.Ends.split ho with ⟨y, e, rfl⟩ | ⟨R, ⟨n, ch', st'⟩, e, rfl, y, e', e'', k1, k2, k3⟩ <;> obtain rfl : o = _ := e
  · rw [no]; exact (spec_ok _).2 rfl
  · obtain rfl : n = _ := e'
    obtain rfl : ch' = _ := e''
    rw [yes]; exact (spec_ok _).2 ⟨_, rfl, k1, rfl, k2, k3⟩
omit w in
variable (a B run r ch st l) in
/-- The step of the session, or none if it is stuck. -/
def Stepped (x : Result (core.result.Result session.Next Abort × pool.Pool E)) : Prop :=
  Runs x (if Stocks r pl.layout σ.crs σ.signers ∧ (st.step cshake calls En run ch l).run = none then none else
    some (((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)).step ch st l)) (Post a B run r ch)
variable (h : At a σ pl R s ch st) (lent : ch.party → Stocks r pl.layout σ.crs σ.signers → B.Ready r)
include h lent
/-- The test of the reference string at the head of a step. -/
theorem guard {rest : Bool → Result _} {stop : Bool → pool.Pool E}
    (go : (ch.party → B.Ready r) → Runs (rest s.channel.is_party) (st.step cshake calls En run ch l).run (Post a B run r ch)) :
    Stepped a B run ch st r l (do
        let y ← prep.Prep.impl.layout I s.prep
        let held ← crs.Crs.holds r s.channel.crs_seed (alloc.vec.Vec.deref s.channel.parties.signers) y
        let (b, held) ← if s.channel.is_party then ok (true, held) else ok (false, true)
        let t ← error.check .Task held
        let cf ← core.result.Result.Insts.CoreOpsTry.branch t
        match cf with
        | .Continue _ => rest b
        | .Break residual => do
          let e ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual session.Next
            (core.convert.FromSame error.Abort) residual
          ok (e, stop b)) := by
  have old := h.seated.old; have hc := h.chan
  unfold Stepped
  simp only [prep.Prep.impl.layout, bind_tc_ok, h.layout]
  refine Runs.step (spec_mono (holds_spec' w r _ _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simp [← old.2.2.1, ← hc.parties, partiesOf])) fun b hb => ?_)
  rw [hc.crs, show ch.crs = σ.crs from congrArg Seat.crs h.seated.1] at hb
  refine Runs.step (spec_mono (P₀ := fun y : Bool × Bool => y.1 = s.channel.is_party ∧ (y.2 = true ↔ (ch.party → Stocks r pl.layout σ.crs σ.signers))) ?_
    fun ⟨_, b'⟩ ⟨eb, hb'⟩ => ?_)
  · rw [hc.party]
    split
    · exact (spec_ok _).2 ⟨Eq.symm ‹_›, hb.trans ⟨fun h _ => h, fun h => h ‹_›⟩⟩
    · exact (spec_ok _).2 ⟨(Bool.eq_false_iff.2 ‹_›).symm, fun _ c => absurd c ‹_›, fun _ => rfl⟩
  obtain rfl : _ = s.channel.is_party := eb
  simp only [Std.uncurry_apply_pair, check_is, bind_tc_ok, hb']
  rw [show Session.step _ ch st l = (Wire.check .Task (ch.party → Stocks r pl.layout σ.crs σ.signers) >>= fun _ =>
    (st.step cshake calls En run ch l).run.getD (.error .Draw)) from rfl, Wire.check]
  by_cases stocked : ch.party → Stocks r pl.layout σ.crs σ.signers
  · simp only [if_pos stocked, asks, bind_tc_ok]
    have go := go fun p => lent p (stocked p)
    have free : ¬ ch.party → (st.step cshake calls En run ch l).run ≠ none := fun p => free_step ((if_neg p).mp h.own).2 _ _
    rcases e : (st.step cshake calls En run ch l).run with _ | z <;> rw [e] at go
    · rwa [if_pos ⟨stocked (by_contra fun p => free p e), rfl⟩]
    · rwa [if_neg (by simp)]
  · simp only [if_neg stocked, asks, bind_tc_ok]
    rw [if_neg fun q => stocked fun _ => q.1]; exact Runs.ok rfl
theorem engine_step {i : Usize} (ph : s.phase = .Engine i) (lt : i < 3#usize) (go : (ch.party → B.Ready r) →
      pool.Pool.engine I { s with phase := .Engine i } r i L ⦃ x => ∃ z, (st.step cshake calls En run ch l).run = some z ∧ Gone a B run ch x z ⦄) :
    Stepped a B run ch st r l ((code I).step s r L) := by
  show Stepped a B run ch st r l (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step I s r L)
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
  refine guard w h lent fun rd => ?_
  simp only [ph, lt, if_true]
  obtain ⟨x, e, z, ez, hz⟩ := spec_imp_exists (go rd)
  exact arm (by rw [ez]; exact e ▸ Runs.ok hz)
end
section
variable {r : crs.Crs} {L : channel.Landed} {l : Landed} (lent : ch.party → Stocks r pl.layout σ.crs σ.signers → B.Ready r) (three : pl.layout.tosses.val = 3)
include lent ok'
theorem products_step (h : At a σ pl (Early a) s ch st) (ph : s.phase = .Engine 3#usize) (g : Staged B run a s.gates) (hp : PrepIs B ch 3 s.prep st.prep)
    (ours : Ours st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ph' : st.phase = .products)
    (hl : Heard ch (En.fields .multiply σ.signers.length) L l) : Stepped a B run ch st r l ((code I).step s r L) := by
  obtain ⟨t, eg, g⟩ := g
  show Stepped a B run ch st r l (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step I s r L)
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', show ¬ 3#usize < 3#usize by decide, if_false, Pooling.step]
  refine Runs.step (spec_mono (prep_products w B h.chan h.seated (i := 0#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    Walks gates.Gates.impl.stage (Leaves B a.quartets mine.isSome) (run mine (l.values P 0)) t p)
    fun s' y z e k => g _ _ y z _ (started_eq e ▸ hb) k) fun ⟨o, q⟩ ho => ?_)
  rw [show (0#usize).val = 0 from rfl] at ho
  rcases ho.split with ⟨z, e, e'⟩ | ⟨_, s', e, e', k⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair, go_ok, go_err]
  · exact Runs.ok rfl
  have walk := k.2.1
  have some' : (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none).isSome = ch.party := by cases ch.party <;> rfl
  simp only [some'] at walk
  exact arm (program_gone w ok' (s := { s with phase := .Engine 3#usize, prep := q }) (st := ⟨st.ask, st.own, st.coins, { s' with products := [] }, .products⟩)
    { h with layout := k.1.1 } (by unfold Ours at ours ⊢; rwa [← k.2.2.2] at ours) k.1 eg walk)
theorem program_step (h : At a σ pl (Early a) s ch st) {next m t} (ph : s.phase = .Program) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep)
    (eg : s.gates = .Kinds t) (pends : Pends gates.Gates.impl.stage (Leaves B a.quartets ch.party) next m (some t) s.prep.program) (ph' : st.phase = .program next)
    (hl : Heard ch [.values m] L l) : Stepped a B run ch st r l ((code I).step s r L) := by
  obtain ⟨few, _, ⟨⟩, walk⟩ := pends
  show Stepped a B run ch st r l (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step I s r L)
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', Pooling.step]
  refine Runs.step (spec_mono (values_of w hl (i := 0#usize) rfl (fun _ => .inl h.seated.old.1) few) fun v ⟨hv, hn⟩ => ?_)
  rw [show (0#usize).val = 0 from rfl] at hv hn
  exact Runs.step (spec_mono (walk _ _ (by simpa using hv) hn) fun p' hp' => arm (program_gone w ok'
    (s := { s with phase := .Program, prep := { s.prep with program := p' } }) (st := ⟨st.ask, st.own, st.coins, st.prep, .program next⟩) { h with } ours hp eg hp'))
include three
theorem final_step (h : At a σ pl (fun x => AtReady a x.lister) s ch st) {i v} (ph : s.phase = .Check i)
    (hp : FinalIs B ch i.val v s.prep st.prep fs) (ph' : st.phase = .final i.val v) (hl : Heard ch fs L l) : Stepped a B run ch st r l ((code I).step s r L) := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  have := hp.1; have := usize_big; have hc := h.chan
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  have hj : j.val = i.val + 1 := by simpa using hj
  show Stepped a B run ch st r l (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step I s r L)
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', Pooling.step, ej, bind_tc_ok, sure_run]
  split
  · rw [if_pos (by scalar_tac)]
    refine Runs.ok ⟨_, rfl, hc, rfl, ?_⟩
    simp only [Wire.Left]
    split_ifs with q
    · obtain ⟨o, m, e1, e2, -, fr⟩ := (if_pos q).mp h.own
      show pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.party_result I _ ⦃ _ ⦄
      unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.party_result
      simp only [e1, asks, bind_tc_ok, Std.uncurry_apply_pair, Session.guarded, pooling, e2, ← hc.dg]
      exact spec_bind (ready_spec w ok' fr _) fun ⟨_, _⟩ ⟨p, e, hp⟩ => (spec_ok _).2 (by dsimp only at e ⊢; rw [e]; exact hp)
    · show pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.coordinator_result I _ ⦃ _ ⦄
      unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.coordinator_result
      rw [Wire.vec_clone _ _ fun _ => rfl, bind_tc_ok]
      exact (spec_ok _).2 (by simp only [Session.guarded, pooling, Wire.Ends, hc.sid, hc.dg, h.setting.set, h.setting.blocks, h.ask])
  · rw [if_neg (by scalar_tac), ← hj]
    refine Runs.some (spec_bind (final_gone (run := run) w three rd h hl hp.2.2.1 (.inr ⟨_, hj, by scalar_tac, hp⟩)) fun ⟨o, p', c'⟩ ho => ?_)
    rcases Wire.Ends.split ho with ⟨y, e, e'⟩ | ⟨R, ⟨nx, ch', st'⟩, e, e', y, e1, e2, g1, g2, g3⟩ <;> obtain rfl : o = _ := e <;>
      simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    · obtain rfl : nx = _ := e1
      obtain rfl : ch' = _ := e2
      exact (spec_ok _).2 ⟨_, rfl, g1, rfl, g2, g3⟩
end
include ok'
theorem pool_follows (three : pl.layout.tosses.val = 3) (begins : Begins pl.layout B.nf) (r) (ok'' : Prop) (lent : ok'' → Stocks r pl.layout σ.crs σ.signers → B.Ready r) :
    Follows (·.channel) (fun s c => { s with channel := c }) (fun s ch st fs => PoolIs a B run s ch st fs ∧ (ch.party → ok'')) (code I)
      ((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)) r (Gave a)
      (fun p x => (bytes p.sid.val, bytes p.last.val, nats p.set.val, p.blocks.val) = x)
      fun ch st l => Stocks r pl.layout σ.crs σ.signers ∧ (st.step cshake calls En run ch l).run = none where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  keep s ch st fs c h := by
    obtain ⟨ask, own, c, p, ph⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨ask, own, c, p, ph⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := hand_spec w h.1 hc hp hx
  free s ch st l h p q := free_step ((if_neg p).mp h.1.2.2.2.2.2.1).2 _ _ q.2
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, -⟩ := absorb_eq calls ch l
    obtain ⟨h, yes⟩ := h
    replace h := h.absorb sid d
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h
    have lent : (ch.absorb calls l).party → Stocks r pl.layout σ.crs σ.signers → B.Ready r := fun p => lent (yes (hp ▸ p))
    suffices go : Stepped a B run (ch.absorb calls l) st r l ((code I).step s r L) by
      unfold Stepped at go
      refine Runs.mono (R := Post a B run r (ch.absorb calls l)) (by convert go) fun x z _ hx => ?_
      rcases z with _ | ⟨n, ch', st'⟩
      · exact hx
      obtain ⟨N, e, c, p, left⟩ := hx
      have no : ch'.party → ok'' := fun q => yes (hp ▸ p ▸ q)
      refine ⟨N, e, c, p.trans hp, ?_⟩
      cases N <;> cases n <;> simp only [Wire.Left] at left ⊢
      exacts [⟨left.1, left.2, no⟩, ⟨left.1, left.2.1, left.2.2, no⟩, ⟨left.1, fun q => ⟨left.2 q, no⟩⟩, left]
    generalize ch.absorb calls l = ch at *
    obtain ⟨ask, own, cn, p, ph⟩ := st
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ := h
    have at' : At a σ pl (ownAt a ph) s ch ⟨ask, own, cn, p, ph⟩ := ⟨h1, h2, h3, h4, h5, h6, h7, hc, ht⟩
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := h
      exact engine_step w at' lent k1 (by decide) fun rd => upload_gone w three begins rd (s := { s with phase := _ }) { at' with } k2 k3 k4 k5 k6 rfl
    · obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      exact engine_step w at' lent k1 (by decide) fun _ => key_gone w three (s := { s with phase := _ }) { at' with } k2 k3 k4 rfl (k5 ▸ hl)
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      exact engine_step w at' lent k1 (by decide) fun rd => multiply_gone w three rd (s := { s with phase := _ }) { at' with } k2 k3 k4 k5 rfl (k6 ▸ hl)
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      exact products_step w ok' lent at' k1 k2 k3 k4 k5 rfl (k6 ▸ hl)
    · obtain ⟨-, k1, k2, k3, m, t, k6, k7, k8⟩ := h
      exact program_step w ok' lent at' k1 k2 k3 k7 k8 rfl (k6 ▸ hl)
    all_goals try
      obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      show Stepped a B run ch _ r l (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step I s r L)
      unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
      refine guard w at' lent fun rd => ?_
      simp only [k1]
      first
        | exact arm (toss_gone w ok' (s := { s with phase := _ }) { at' with } k2 k3 k4 rfl (k5 ▸ hl))
        | exact arm (link_gone w ok' (s := { s with phase := _ }) { at' with } k2 k3 k4 rfl (k5 ▸ hl))
        | exact arm (settle_gone w ok' three rd (s := { s with phase := _ }) { at' with } k2 k3 k4 rfl (k5 ▸ hl))
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2⟩ := h
      exact final_step w ok' lent three at' k1 k2 rfl hl
    · exact h.2.elim

end Refine.GlazeJoined.Pooled.Sn
