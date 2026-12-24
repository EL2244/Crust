import Refine.GlazeEngine.Proof.Rounds
/-! # The steps of a pool meet those of the text -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs Runs)
open Refine.Mldsa (read)
variable [X : glaze_engine.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement} {a : Ask}
  {B : Box I pl.layout En σ} {run : Run ω} {s : pool.Pool E} {ch : Chan} {st : Pooling ε ω} {fs : List Field} (w : Wide)

theorem PoolIs.absorb (h : PoolIs a B run s ch st fs) (sid d) : PoolIs a B run s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨ask, own, c, p, g, ph⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | exact h
/-- The draws of pads do not end. -/
def Stuck (x : Option Glaze.Coins × Given) : Prop := x.1 = none
include w
/-- The coins of a member after the final check. -/
theorem result_runs (up : a.set.IsChain (· < ·)) (few : a.set.length ≤ 128) (n : pl.attempts.val = a.attempts) (seat : ch.place < a.set.length)
    (hc : ChannelIs s.channel ch) (p : ch.party) (ask : st.ask = a) (own : OwnIs a ch s.own st.own) {x} (ph : st.phase = .done x ch.sid ch.dg)
    (hx : CoinsAre s.kept.val pl.attempts.val x) (ready : Prop) :
    Results (code I) ((pooling cshake calls En run).guarded ready) Made Stuck s st := by
  obtain ⟨o, eo, pairs, e, ea, keys⟩ := own p
  have es : nats o.request.set.val = a.set := congrArg Ask.set ea
  have len : o.request.set.val.length = a.set.length := by rw [← es]; simp [nats]
  have at' : ((pooling cshake calls En run).guarded ready).atParty st = .ok (padded cshake a a.set[ch.place]! pairs x ch.sid ch.dg, st.given) := by
    simp only [Session.guarded, pooling, ph, e, ask]
  have go : Runs ((code I).party_result s) (padded cshake a a.set[ch.place]! pairs x ch.sid ch.dg) fun r y =>
      ∃ c, r.1 = .Ok c ∧ y = coinsOf c ∧ ∀ z ∈ c.shares.val, Glaze.CoinWords z := by
    show Runs (pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.party_result I s) _ _
    unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.party_result padded
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, Std.uncurry_apply_pair, show s.own = some o from eo]
    refine Runs.step (spec_mono (pool_id_spec w _) fun id hid => ?_)
    simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    have := pad_runs w (coins := s.kept.slice) hx (keys := alloc.vec.Vec.deref o.pairs) (own := s.channel.place)
      (set := alloc.vec.Vec.deref o.request.set) (pairs := pairs) (by simpa [es] using up) (by simpa [len] using few)
      (by simpa [len, hc.place] using seat) (by simpa [es, hc.place] using keys) id s.channel.sid
    simp only [deref_val, es, hc.place, hc.sid, hid, hc.dg, n] at this
    refine Runs.bind this fun v y _ hv => ?_
    rw [vec_at _ (by rw [len, hc.place]; exact seat), vec_clone _ _ fun _ => rfl]
    simp only [bind_tc_ok, glaze.session.Coins.new]
    refine Runs.ok ⟨_, rfl, ?_, hv.2⟩
    rw [← hv.1, ← ea]
    simp only [coinsOf, askOf, hid, hc.dg, hc.place, nats]
    congr 1
    rw [getElem!_pos (o.request.set.val.map _) _ (by simpa [len] using seat), getElem!_pos _ _ (by simpa [len] using seat), List.getElem_map]
  unfold Results
  rw [at']
  cases e' : padded cshake a a.set[ch.place]! pairs x ch.sid ch.dg <;> rw [e'] at go
  · rw [if_pos ⟨_, rfl, rfl⟩]; exact go
  · rw [if_neg (by rintro ⟨_, ⟨⟩, ⟨⟩⟩)]
    exact spec_mono go fun r ⟨c, e1, e2, e3⟩ => by dsimp only; rw [e1]; exact ⟨congrArg _ e2, e3⟩
omit w in
variable (a B run) in
/-- What a step leaves. -/
def Post (T : Session (Pooling ε ω) (Option Glaze.Coins × Given) Bytes) (ok' : Prop) (ch : Chan) (z : Except Abort (Next × Chan × Pooling ε ω))
    (x : core.result.Result session.Next Abort × pool.Pool E) : Prop := match z with
  | .error e => x.1 = .Err e
  | .ok (n, ch', st') => ∃ N, x.1 = .Ok N ∧ ChannelIs x.2.channel ch' ∧ ch'.party = ch.party ∧
    Left (fun s ch st fs => PoolIs a B run s ch st fs ∧ (ch.party → ok')) (halted (code I)) (haltedText T) (Results (code I) T Made Stuck)
      (bytes ·.val = ·) x.2 ch' st' N n
omit w in
theorem arm {T} {ok' : Prop} (lent : ch.party → ok') {f : Result (core.result.Result channel.Round Abort × pool.Pool E)} {z}
    (h : f ⦃ x => Gone a B run ch x z ⦄) {k : _ → Result (core.result.Result session.Next Abort × pool.Pool E)}
    (yes : ∀ R s, k (.Ok R, s) = ok (.Ok (.Round R), s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair])
    (no : ∀ e s, k (.Err e, s) = ok (.Err e, s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]) :
    (f >>= k) ⦃ x => Post a B run T ok' ch z x ⦄ := by
  refine spec_bind h fun ⟨o, s⟩ ho => ?_
  rcases Wire.Ends.split ho with ⟨y, e, rfl⟩ | ⟨R, ⟨n, ch', st'⟩, e, rfl, y, e', e'', k1, k2, k3⟩ <;> obtain rfl : o = _ := e
  · rw [no]; exact (spec_ok _).2 rfl
  · obtain rfl : n = _ := e'
    obtain rfl : ch' = _ := e''
    rw [yes]; exact (spec_ok _).2 ⟨_, rfl, k1, rfl, k2, k3, lent⟩
theorem hand_spec {g : Gather} {x : Slice U64} (h : PoolIs a B run s ch st g.fields) (hc : ChannelIs s.channel ch) (hp : g.parties = ch.parties)
    (hx : nats x.val = g.products) : Hands g (En.handOut ch.parties.signers.length g.products) ∧ (code I).hand_out s x ⦃ v =>
      List.Forall₂ (fun x y => Holding x.val y) v.val (En.handOut ch.parties.signers.length g.products) ⦄ := by
  obtain ⟨ask, own, c, p, gv, ph⟩ := st
  obtain ⟨h1, h2, h3, -, -, -, h⟩ := h
  have old := h1.old
  obtain ⟨m, em, e⟩ := spec_imp_exists (count_spec hc h2)
  have := prep_hand_out w B (g := g) (m := m) h3 (by rw [e, old.2.2.1]) (by omega) (e ▸ hc.fine.1) hx (by rw [e, hp]) fun f hf a b ef => ?_
  · rw [e] at this
    refine ⟨this.1, ?_⟩
    show pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.hand_out I s x ⦃ _ ⦄
    unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.hand_out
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
  · obtain ⟨_, e, -⟩ := h.2.2.2.2
    cases List.mem_singleton.1 (one e); cases ef
  · have := one h.2.2.1.2.2.2.2.2
    unfold Prep.checkFields at this
    split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
  · exact h.2.elim
section
variable {r : crs.Crs} {L : channel.Landed} {l : Landed}
omit w in
variable (a B run r ch st l) in
/-- What the step of the session leaves. -/
def Stepped (x : core.result.Result session.Next Abort × pool.Pool E) : Prop :=
  let T := (pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)
  Post a B run T (Stocks r pl.layout σ.crs σ.signers → B.Ready r) ch (T.step ch st l) x
variable (h : At a σ pl s ch st) (lent : ch.party → Stocks r pl.layout σ.crs σ.signers → B.Ready r)
include h lent
/-- The test of the reference string at the head of a step. -/
theorem guard {rest : Bool → Result _} {stop : Bool → pool.Pool E} (go : (ch.party → B.Ready r) → rest s.channel.is_party ⦃ Post a B run
      ((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)) (Stocks r pl.layout σ.crs σ.signers → B.Ready r) ch
      (st.step calls En run ch l) ⦄) :
    (do let y ← prep.Prep.impl.layout I s.prep
        let held ← crs.Crs.holds r s.channel.crs_seed (alloc.vec.Vec.deref s.channel.parties.signers) y
        let (b, held) ← if s.channel.is_party then ok (true, held) else ok (false, true)
        let t ← error.check .Task held
        let cf ← core.result.Result.Insts.CoreOpsTry.branch t
        match cf with
        | .Continue _ => rest b
        | .Break residual => do
          let e ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual session.Next
            (core.convert.FromSame error.Abort) residual
          ok (e, stop b)) ⦃ Stepped a B run ch st r l ⦄ := by
  have old := h.seated.old; have hc := h.chan
  simp only [prep.Prep.impl.layout, bind_tc_ok, h.layout]
  refine spec_bind (holds_spec' w r _ _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simp [← old.2.2.1, ← hc.parties, partiesOf])) fun b hb => ?_
  rw [hc.crs, show ch.crs = σ.crs from congrArg Seat.crs h.seated.1] at hb
  refine spec_bind (Pₘ := fun y : Bool × Bool => y.1 = s.channel.is_party ∧ (y.2 = true ↔ (ch.party → Stocks r pl.layout σ.crs σ.signers))) ?_
    fun ⟨_, b'⟩ ⟨eb, hb'⟩ => ?_
  · rw [hc.party]
    split
    · exact (spec_ok _).2 ⟨Eq.symm ‹_›, hb.trans ⟨fun h _ => h, fun h => h ‹_›⟩⟩
    · exact (spec_ok _).2 ⟨(Bool.eq_false_iff.2 ‹_›).symm, fun _ c => absurd c ‹_›, fun _ => rfl⟩
  obtain rfl : _ = s.channel.is_party := eb
  unfold Stepped
  simp only [Std.uncurry_apply_pair, Wire.check_eq, bind_tc_ok, hb']
  rw [show Session.step _ ch st l = (check .Task (ch.party → Stocks r pl.layout σ.crs σ.signers) >>= fun _ => st.step calls En run ch l) from rfl, check]
  split_ifs with stocked <;> simp only [asks, bind_tc_ok]
  · exact go fun p => lent p (stocked p)
  · exact (spec_ok _).2 rfl
theorem engine_step {i : Usize} (ph : s.phase = .Engine i) (lt : i < 3#usize) (go : (ch.party → B.Ready r) →
      pool.Pool.engine I { s with phase := .Engine i } r i L ⦃ x => Gone a B run ch x (st.step calls En run ch l) ⦄) :
    (code I).step s r L ⦃ Stepped a B run ch st r l ⦄ := by
  show pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step I s r L ⦃ _ ⦄
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
  refine guard w h lent fun rd => ?_
  simp only [ph, lt, if_true]
  exact arm lent (go rd)
variable (three : pl.layout.tosses.val = 3)
include three
theorem products_step (ph : s.phase = .Engine 3#usize) (g : Staged B run s.gates) (hp : PrepIs B ch 3 s.prep st.prep) (ours : Ours st.prep)
    (hb : Began pl.layout s.prep.program (begun ch st.prep)) (ph' : st.phase = .products) (hl : Heard ch (En.fields .multiply σ.signers.length) L l) :
    (code I).step s r L ⦃ Stepped a B run ch st r l ⦄ := by
  show pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step I s r L ⦃ _ ⦄
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', show ¬ 3#usize < 3#usize by decide, if_false, Pooling.step]
  refine spec_bind (prep_products w B h.chan h.seated (i := 0#usize) hp hl List.prefix_rfl (Q := fun s' p =>
    let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
    Walks gates.Gates.impl.stage (Keeps B mine.isSome) (run mine (l.values P 0)) s.gates p)
    fun s' y z e k => g _ _ y z _ (started_eq e ▸ hb) k) fun ⟨o, q⟩ ho => ?_
  rw [show (0#usize).val = 0 from rfl] at ho
  rcases ho.split with ⟨z, e, e'⟩ | ⟨_, s', e, e', k⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind]
  · exact (spec_ok _).2 rfl
  have walk := k.2.1
  have some' : (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none).isSome = ch.party := by cases ch.party <;> rfl
  simp only [some'] at walk
  exact arm lent (program_gone w three rd (s := { s with phase := .Engine 3#usize, prep := q })
    (st := ⟨st.ask, st.own, st.coins, { s' with products := [] }, _, .products⟩) { h with layout := k.1.1 } hl
    (by unfold Ours at ours ⊢; rwa [← k.2.2.2] at ours) k.1 walk)
theorem program_step {next m} (ph : s.phase = .Program) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep)
    (pends : Pends gates.Gates.impl.stage (Keeps B ch.party) next m (some s.gates) s.prep.program) (ph' : st.phase = .program next)
    (hl : Heard ch [.values m] L l) : (code I).step s r L ⦃ Stepped a B run ch st r l ⦄ := by
  obtain ⟨few, t, e, walk⟩ := pends
  obtain rfl : s.gates = t := Option.some.inj e
  show pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step I s r L ⦃ _ ⦄
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', Pooling.step]
  refine spec_bind (values_of w hl (i := 0#usize) rfl (fun _ => .inl h.seated.old.1) few) fun v ⟨hv, hn⟩ => ?_
  rw [show (0#usize).val = 0 from rfl] at hv hn
  exact spec_bind (walk _ _ (by simpa using hv) hn) fun p' hp' => arm lent (program_gone w three rd
    (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { h with } hl ours hp hp')
theorem final_step (up : a.set.IsChain (· < ·)) (n : pl.attempts.val = a.attempts) (sg : σ.signers = a.indices) {i x v} (ph : s.phase = .Check i)
    (hp : FinalIs B ch i.val v s.prep st.prep fs) (hx : ch.party → CoinsAre s.kept.val pl.attempts.val x) (ph' : st.phase = .final i.val x v)
    (hl : Heard ch fs L l) : (code I).step s r L ⦃ Stepped a B run ch st r l ⦄ := by
  have five : prep.CHECK_ROUNDS.val = 5 := by unfold prep.CHECK_ROUNDS; rfl
  have := hp.1; have := usize_big; have old := h.seated.old; have hc := h.chan
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  have hj : j.val = i.val + 1 := by simpa using hj
  show pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step I s r L ⦃ _ ⦄
  unfold pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832.step
  refine guard w h lent fun rd => ?_
  simp only [ph, ph', Pooling.step, ej, bind_tc_ok]
  split
  · rw [if_pos (by scalar_tac)]
    refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
    simp only [Left]
    split_ifs with q
    · have len : a.set.length = ch.parties.signers.length := by rw [old.2.2.1, sg]; simp [Ask.indices]
      exact (spec_ok _).2 (result_runs w (s := { s with phase := .Check i }) (st := { st with phase := .done x ch.sid ch.dg }) up
         (len ▸ hc.fine.1) n (len ▸ old.2.1) hc q h.ask h.own rfl (hx q) _)
    · exact spec_bind (pool_id_spec w _) fun id hid => (spec_ok _).2 (hid.trans (by rw [hc.dg]))
  · rw [if_neg (by scalar_tac), ← hj]
    refine spec_bind (final_gone (a := a) (run := run) w three rd h s.gates hc hx hl hp.2.2.1 (.inr ⟨_, hj, by scalar_tac, hp⟩)) fun ⟨o, p', c'⟩ ho => ?_
    rcases Wire.Ends.split ho with ⟨y, e, e'⟩ | ⟨R, ⟨nx, ch', st'⟩, e, e', y, e1, e2, g1, g2, g3⟩ <;> obtain rfl : o = _ := e <;>
      simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    · obtain rfl : nx = _ := e1
      obtain rfl : ch' = _ := e2
      exact (spec_ok _).2 ⟨_, rfl, g1, rfl, g2, g3, lent⟩
end
theorem pool_meets (up : a.set.IsChain (· < ·)) (n : pl.attempts.val = a.attempts) (sg : σ.signers = a.indices) (three : pl.layout.tosses.val = 3)
    (begins : Begins pl.layout B.nf) (r) : Meets (·.channel) (fun s c => { s with channel := c })
      (fun s ch st fs => PoolIs a B run s ch st fs ∧ (ch.party → Stocks r pl.layout σ.crs σ.signers → B.Ready r)) (halted (code I)) calls
      (haltedText ((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers))) r
      (Results (code I) ((pooling cshake calls En run).guarded (Stocks r pl.layout σ.crs σ.signers)) Made Stuck) (bytes ·.val = ·) where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  keep s ch st fs c h := by
    obtain ⟨ask, own, c, p, g, ph⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨ask, own, c, p, g, ph⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := hand_spec w h.1 hc hp hx
  step s ch st L l h hc hL hF := by
    obtain ⟨sid, d, e, -⟩ := absorb_eq calls ch l
    obtain ⟨h, lent⟩ := h
    replace h := h.absorb sid d
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at lent ⊢
    generalize ch.absorb calls l = ch at *
    obtain ⟨ask, own, cn, p, gv, ph⟩ := st
    obtain ⟨h1, h2, h3, h4, h5, h6, h⟩ := h
    have at' : At a σ pl s ch ⟨ask, own, cn, p, gv, ph⟩ := ⟨h1, h2, h3, h4, h5, h6, hc, ht⟩
    refine spec_mono (P₀ := Stepped a B run ch ⟨ask, own, cn, p, gv, ph⟩ r l) ?_ fun x hx => by
      simp only [Stepped] at hx
      dsimp only [haltedText]
      generalize Session.step _ ch _ l = z at hx ⊢
      rcases z with _ | ⟨_, _, _⟩ <;> exact hx
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := h
      exact engine_step w at' lent k1 (by decide) fun rd => upload_gone w three begins rd (s := { s with phase := _ }) { at' with } k2 k3 k4 k5 k6 rfl
    · obtain ⟨-, k1, k2, k3, k4, k5⟩ := h
      exact engine_step w at' lent k1 (by decide) fun _ => key_gone w three (s := { s with phase := _ }) { at' with } k2 k3 k4 rfl (k5 ▸ hl)
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      exact engine_step w at' lent k1 (by decide) fun rd => multiply_gone w three rd (s := { s with phase := _ }) { at' with } k2 k3 k4 k5 rfl (k6 ▸ hl)
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      exact products_step w at' lent three k1 k2 k3 k4 k5 rfl (k6 ▸ hl)
    · obtain ⟨-, k1, k2, k3, m, k6, k7⟩ := h
      exact program_step w at' lent three k1 k2 k3 k7 rfl (k6 ▸ hl)
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2, k3⟩ := h
      exact final_step w at' lent three up n sg k1 k2 k3 rfl hl
    · exact h.2.elim
end Refine.GlazeEngine
