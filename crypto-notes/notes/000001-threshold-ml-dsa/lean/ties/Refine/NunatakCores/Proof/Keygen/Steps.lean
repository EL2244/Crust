import Refine.NunatakCores.Proof.Keygen.Engine
/-! # The steps of a holder -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

/-- The claims on the calls of a run. -/
structure Engine : Prop where
  joins : Joins
  takes : TakesReplies
  finishes : Batch.Finishes
  sends : SendsMessages
  gifts : TakesGifts
  tells : Tells
/-- The code holds the points of s₁ and s₂. -/
def Polys (g : keygen.Keygen) (x : Holder) : Prop := (g.s1.val.length = 5 ∧ AllRed g.s1.val 5 ∧ vq g.s1.val 5 = x.s₁) ∧
  g.s2.val.length = 6 ∧ AllRed g.s2.val 6 ∧ vq g.s2.val 6 = x.s₂
theorem nats_res {l : List U32} (h : Red l) : (l.map res).map ZMod.val = nats l := by
  rw [List.map_map, nats]
  exact List.map_congr_left fun x hx => by show ((x.val : ℕ) : Fq).val = _; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h x hx)]
theorem digits_length {good : Fq → Prop} {point : ℕ → Fq} {l : List ℕ} {n : ℕ} {y : List Fq}
    (e : digitPoints good point l n = .ok y) : y.length = n := by
  unfold digitPoints at e
  split_ifs at e
  cases h : (List.range n).mapM (pick l n) <;> rw [h] at e <;> cases e
  have len : ∀ {a : List ℕ} {b : List ℕ}, a.mapM (pick l n) = some b → b.length = a.length := by
    intro a
    induction a with
    | nil => intro b h; cases h; rfl
    | cons x a ih =>
      intro b h
      rw [List.mapM_cons] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, hz, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      simp [ih hz]
  simpa using len h
section
variable {r : seed_engine.run.Run} {y : Party} (h : Runs r y) {ring : Ring} {c w : ℕ}
include h
theorem point_has (hw : IsWire y.plan w ring c) (t : (y.mem.points w).There) (hz : ∀ n, ring ≠ .Z n := by exact nofun) :
    (y.mem.points w).Has ring c := by
  have := ((h.store.point hw.1).has t (.inr (hw.2.1 ▸ hz))).2; rwa [hw.2.1, hw.2.2] at this
theorem value_has (hw : IsWire y.plan w ring c) (t : (y.mem.values w).There) : (y.mem.values w).Has ring c := by
  have := ((h.store.value hw.1).has t).2; rwa [hw.2.1, hw.2.2] at this
theorem public_has (hw : IsShown y.plan w ring c) (t : (y.mem.publics w).There) : (y.mem.publics w).Has ring c := by
  have := ((h.store.publics.at hw.1 hw.2.2.2).has t).2; rwa [hw.2.1, hw.2.2.1] at this
omit h in
theorem as_q {v : Vec} {s : Slice U32} (hv : v.Has .Residue c) (a : AsResidues v s) : Red s.val ∧ s.val.map res = v.qs := by
  rw [hv.1] at a; exact a
end

variable (W : Words64) (E : Engine) {g : keygen.Keygen} {P : Plan} {x x' : Holder} {r : seed_engine.run.Run} {y : Party}
  (F : Facts g.profile g.terms P (names g.layout)) (ok : RunOk P)
/-- The run of the code after parts or side. -/
def Given (P : Plan) (a : core.result.Result Unit Abort) (r : seed_engine.run.Run) : Except Abort Party → Prop
  | .ok y => a = .Ok () ∧ Runs r y ∧ y.plan = P
  | .error e => a = .Err e
include W E F ok
theorem parts_spec {o} (hr : Runs r y) (hy : y.plan = P) (hp : Polys g x) (e : parts (names g.layout) x y = .ok (o, x')) :
    keygen.Keygen.parts g r ⦃ a g' r' => Given P a r' o ∧ (∃ s1 s2, g' = { g with s1, s2 }) ∧ Polys g' x' ∧
      x'.waiting = x.waiting ∧ x'.run = x.run ⦄ := by
  subst hy
  obtain ⟨u, n, e⟩ := bind_ok e
  obtain ⟨t1, t2, t3, may⟩ := need_ok n
  obtain ⟨-, -, -, -, tell⟩ := E.tells W r y ok hr
  have l1 := point_has hr F.a.1 t1
  have l2 := point_has hr F.squares.1 t2
  have l3 := public_has hr F.cubes.1 t3
  unfold keygen.Keygen.parts
  rcases hL : g.layout.trits with ⟨a, b, c⟩
  have ea : (names g.layout).a = a := by simp [names, hL]
  have eb : (names g.layout).squares = b := by simp [names, hL]
  have ec : (names g.layout).cubes = c := by simp [names, hL]
  have Fa := F.a.1.1; have Fb := F.squares.1.1; have Fc := F.cubes.1.1
  rw [ea] at l1 e Fa; rw [eb] at l2 e Fb; rw [ec] at l3 e Fc
  dsimp only
  refine spec_bind ((tell a).1 Fa).2.2.1 fun s k => spec_bind ((tell b).1 Fb).2.2.1 fun s1 k1 => ?_
  refine spec_bind ((tell c).2.1 Fc).2.1 fun s2 k2 => ?_
  obtain ⟨⟨rs, es⟩, ⟨rs1, es1⟩, rs2, es2⟩ := And.intro (as_q l1 k) (And.intro (as_q l2 k1) (as_q l3 k2))
  replace l1 := l1.2
  replace l2 := l2.2
  replace l3 := l3.2
  have hP : keygen.PLACES.val = 2816 := by unfold keygen.PLACES; rfl
  have := @usize_big
  step as ⟨i, hi⟩
  dsimp only at e
  rw [← es, ← es1, ← es2, nats_res rs, nats_res rs1, nats_res rs2] at e
  rw [← es, List.length_map] at l1; rw [← es1, List.length_map] at l2; rw [← es2, List.length_map] at l3
  refine spec_bind (Roots.trits_spec s s1 s2 i (by omega) (by omega) (by omega) rs (by omega) rs1) fun z hz => ?_
  rw [show i.val = 5632 by omega] at hz
  cases ht : trits (nats s.val) (nats s1.val) (nats s2.val) 5632 <;> rw [ht] at hz e <;> cases z <;> try exact hz.elim
  · cases e; cases hz
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
    exact ⟨rfl, ⟨_, _, rfl⟩, hp, trivial, trivial⟩
  rename_i l z
  cases e
  simp only [Roots.branch_ok, bind_tc_ok]
  refine spec_bind (parts_loop_spec _ _ z hp.1.1 hp.2.1 hz (digits_length ht)) fun ⟨v, v1⟩ ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ => ?_
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.vector_ntt_spec _ 5#usize a2) fun s4 ⟨c1, c2, c3⟩ => ?_
  refine spec_bind (Mldsa.vector_ntt_spec _ 6#usize b2) fun s6 ⟨d1, d2, d3⟩ => ?_
  have c2 : vq s4.val 5 = (polys 5 (coefficients l)).map ntt := by rw [← a3]; exact c2
  have d2 : vq s6.val 6 = (polys 6 ((coefficients l).drop 1280)).map ntt := by rw [← b3]; exact d2
  refine spec_bind (scaled_spec _ _ (by rw [deref_val]; exact c1) (by rw [deref_val]; exact d1)) fun v4 ⟨r4, e4⟩ => ?_
  rw [deref_val, deref_val, show vq (⟨s4⟩ : alloc.vec.Vec _).val 5 = _ from c2, show vq (⟨s6⟩ : alloc.vec.Vec _).val 6 = _ from d2] at e4
  have l4 : v4.val.length = 256 := by simpa [elsF] using congrArg List.length e4
  refine spec_bind (((E.gifts W r y ok hr g.layout.scaled 256).2.2.2.2.2.1 v4 l4 r4).1 may) fun r' h' => (spec_ok _).2 ?_
  rw [e4] at h'
  exact ⟨⟨rfl, h', rfl⟩, ⟨_, _, rfl⟩, ⟨⟨c3.1.trans a1, c1, c2⟩, d3.1.trans b1, d1, d2⟩, trivial, trivial⟩

theorem side_spec {o} (hr : Runs r y) (hy : y.plan = P) (hp : Polys g x) (e : side (names g.layout) x y = .ok (o, x')) :
    keygen.Keygen.side g r ⦃ a r' => Given P a r' o ∧ x' = x ⦄ := by
  subst hy
  obtain ⟨u, n, e⟩ := bind_ok e
  obtain ⟨t1, may⟩ := need_ok n
  obtain ⟨-, -, -, -, tell⟩ := E.tells W r y ok hr
  obtain ⟨a1, a2, a3, -⟩ : IsShown y.plan g.layout.rho.val .Bit 256 := F.rho.1
  unfold keygen.Keygen.side
  refine spec_bind ((tell _).2.1 a1).1 fun s hs => ?_
  rw [AsBits, if_pos ⟨a2, t1⟩, a3] at hs
  refine spec_bind (seed_of_spec s (by simpa using hs.words)) fun ρ hρ => ?_
  have eρ : bytes ρ.val = seed (y.mem.publics (names g.layout).rho.val) := by rw [hρ, ← seed_planes ok.plain.degree hs]; rfl
  refine spec_bind (Mldsa.try_expand_a_spec .MlDsa65 ρ) fun ⟨A, b⟩ ⟨_, m2, m1⟩ => ?_
  rw [← eρ] at e
  replace m2 : b = true ↔ (expandA ml65 real used (bytes ρ.val)).isSome := m2
  replace m1 : ∀ M ∈ expandA ml65 real used (bytes ρ.val), IsMatrix A M := m1
  cases hM : expandA ml65 real used (bytes ρ.val) <;> rw [hM] at e m1 m2 <;> cases e
  · obtain rfl : b = false := by simpa using m2
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨rfl, trivial⟩
  obtain rfl : b = true := by simpa using m2
  replace m1 := m1 _ rfl
  simp only [Std.uncurry_apply_pair, if_true]
  step as ⟨s2, back, h2, hback⟩
  refine spec_bind (Mldsa.times_ntt_spec (k := 6) (l := 5) A _ _ s2 m1 (by rw [deref_val]; exact hp.1.2.1) (by simp [h2])) fun s3 ⟨c1, c2, c3⟩ => ?_
  have l3 : s3.val.length = 6 := by rw [c3.1, h2]; simp
  have e3 : (back s3).val = s3.val := by rw [hback]; exact Array.from_slice_val _ _ l3
  refine spec_bind (side_loop_spec W _ (back s3) _ hp.2.2.1 (e3 ▸ c1) rfl) fun ⟨t, v⟩ ⟨d1, d2, d3⟩ => ?_
  rw [e3, c2, deref_val, hp.1.2.2, hp.2.2.2] at d3
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Mldsa.zeroize_polys_spec t) fun _ _ => ?_
  rcases hL : g.layout.t with ⟨w, p⟩
  have ew : (names g.layout).side = w := by simp [names, hL]
  rw [ew] at may ⊢
  simp only [Std.uncurry_apply_pair, and_true]
  refine spec_bind (((E.gifts W r y ok hr w 1536).2.1 v d1 d2).1 may) fun r' h' => (spec_ok _).2 ?_
  rw [d3] at h'
  exact ⟨rfl, h', rfl⟩

/-- The state after join or round. After a refusal its run is not read. -/
def Went (g : keygen.Keygen) (P : Plan) (e : Except Abort Bytes) (x : Holder) (a : core.result.Result (alloc.vec.Vec U8) Abort)
    (g' : keygen.Keygen) : Prop := Matches Same a e ∧ (∃ run s1 s2, g' = { g with run, s1, s2 }) ∧ Polys g' x ∧ x.waiting = none ∧
  ∀ b, e = .ok b → ∃ r y, g'.run = some r ∧ x.run = some y ∧ Runs r y ∧ y.plan = P
variable [X : nunatak_cores.Ext] {aes : Cipher} (A : Aes X.toExt aes) (L : Aligns X.toExt) {k : Keys} (hk : Either k)
include A L hk
omit F in
theorem send_spec {d} (hr : Runs r y) (hy : y.plan = P) (hp : Polys g x) (hw : x.waiting = none) (e : y.send aes k = .ok d) :
    (do
      let (r3, val3) ← seed_engine.run.Run.send r k
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val4 => Result.ok (core.result.Result.Ok val4, { g with run := some val3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec Std.U8)
          (core.convert.FromSame seed_engine.Abort) residual
        Result.ok (r4, g)) ⦃ a g' => Went g P d.1 { x with run := some d.2 } a g' ⦄ := by
  subst hy
  obtain ⟨o, y'⟩ := d
  refine spec_bind (E.sends W X.toExt aes A L r y k o y' ok hr hk e) fun ⟨a, r'⟩ ⟨h1, h2⟩ => ?_
  cases a <;> cases o <;> try exact h1.elim
  · simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok, spec_ok]
    exact ⟨h1, ⟨_, _, _, rfl⟩, hp, hw, fun _ _ => ⟨_, _, rfl, rfl, h2, (send_stays aes k y _ e).1⟩⟩
  · simp only [Std.uncurry_apply_pair, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
    exact ⟨h1, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩

theorem round_spec (b : Slice U8) {o} (hg : g.run = some r) (hr : Runs r y) (hy : y.plan = P) (hp : Polys g x) (hw : x.waiting = none)
    (e : round aes k (names g.layout) x y (bytes b.val) = .ok (o, x')) : keygen.Keygen.round g k b ⦃ a g' => Went g P o x' a g' ⦄ := by
  obtain ⟨⟨o1, y1⟩, e1, e⟩ := bind_ok e
  have p1 : y1.plan = P := (take_stays aes k y _ _ e1).1.1.trans hy
  unfold keygen.Keygen.round
  simp only [hg, core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_ok]
  refine spec_bind (E.takes W X.toExt aes A L r y k b o1 y1 (hy ▸ ok) hr hk e1) fun ⟨a, r1⟩ ⟨h1, h2⟩ => ?_
  cases a <;> cases o1 <;> try exact h1.elim
  swap
  · cases e; cases h1
    simp only [Std.uncurry_apply_pair, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
    exact ⟨rfl, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩
  simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok]
  have done := (E.tells W r1 y1 (p1 ▸ ok) h2).2.2.1
  dsimp only at e
  refine spec_bind done fun i hi => ?_
  split
  · rename_i c
    rw [if_pos (by rw [← hi, c]; rfl)] at e
    obtain ⟨⟨o2, x2⟩, e2, e⟩ := bind_ok e
    refine spec_bind (parts_spec W E (g := { g with run := none }) F ok h2 p1 hp e2) fun ⟨a, g2, r2⟩ ⟨h3, ⟨s1, s2, eg⟩, h4, h5, _⟩ => ?_
    subst eg
    cases o2 with
    | error e' =>
      cases e; cases h3
      simp only [Std.uncurry_apply_pair, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
      exact ⟨rfl, ⟨_, _, _, rfl⟩, h4, h5.trans hw, fun _ e => nomatch e⟩
    | ok y2 =>
      obtain ⟨rfl, h6, h7⟩ := h3
      obtain ⟨d, e3, e⟩ := bind_ok e
      cases e
      simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok]
      refine spec_mono (send_spec W E ok A L hk h6 h7 h4 (h5.trans hw) e3) ?_
      rintro ⟨a, g'⟩ ⟨q1, ⟨_, _, _, rfl⟩, q⟩
      exact ⟨q1, ⟨_, _, _, rfl⟩, q⟩
  rename_i c
  rw [if_neg fun e : y1.done = 2 => c (UScalar.eq_of_val_eq (hi.trans e))] at e
  refine spec_bind done fun j hj => ?_
  split
  · rename_i c
    rw [if_pos (by rw [← hj, c]; rfl)] at e
    obtain ⟨⟨o2, x2⟩, e2, e⟩ := bind_ok e
    refine spec_bind (side_spec W E (g := { g with run := none }) F ok h2 p1 hp e2) fun ⟨a, r2⟩ ⟨h3, h4⟩ => ?_
    subst h4
    cases o2 with
    | error e' =>
      cases e; cases h3
      simp only [Std.uncurry_apply_pair, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
      exact ⟨rfl, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩
    | ok y2 =>
      obtain ⟨rfl, h6, h7⟩ := h3
      obtain ⟨d, e3, e⟩ := bind_ok e
      cases e
      simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok]
      refine spec_mono (send_spec W E (g := { g with run := none }) ok A L hk h6 h7 hp hw e3) ?_
      rintro ⟨a, g'⟩ ⟨q1, ⟨_, _, _, rfl⟩, q⟩
      exact ⟨q1, ⟨_, _, _, rfl⟩, q⟩
  · rename_i c
    rw [if_neg fun e : y1.done = 3 => c (UScalar.eq_of_val_eq (hj.trans e))] at e
    obtain ⟨d, e3, e⟩ := bind_ok (m := y1.send aes k) e
    cases e
    refine spec_mono (send_spec W E (g := { g with run := none }) ok A L hk h2 p1 hp hw e3) ?_
    rintro ⟨a, g'⟩ ⟨q1, ⟨_, _, _, rfl⟩, q⟩
    exact ⟨q1, ⟨_, _, _, rfl⟩, q⟩

omit F A L X in
theorem join_spec (s : seed_engine.name.Salt) (b : Slice U8) (hp : Polys g x) (hw : x.waiting = none) :
    keygen.Keygen.join g k s P b ⦃ a g' => Went g P (join k x s P (bytes b.val)).1 (join k x s P (bytes b.val)).2 a g' ⦄ := by
  unfold keygen.Keygen.join join
  refine spec_bind (decodeRequest_spec b) fun q hq => ?_
  cases q with
  | Err e =>
    rw [request, dif_neg hq.2, hq.1]
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
    exact ⟨rfl, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩
  | Ok q =>
    obtain ⟨h1, h2⟩ := hq
    have ex : ∃ r, Formed r ∧ requestBytes r = bytes b.val := ⟨q, h1, h2⟩
    rw [request, dif_pos ex, (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 h1 (by rw [ex.choose_spec.2, h2])).1]
    simp only [Roots.branch_ok, bind_tc_ok]
    step as ⟨c, hc⟩
    split
    · rename_i c1
      have nil : q.body.val = [] := by simpa [c1] using hc
      rw [if_neg (by simpa using nil)]
      step as ⟨z, hz⟩
      refine spec_bind (E.joins W k s q z P hk ok h1.1) fun a ha => ?_
      rw [hz, show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty]] at ha
      cases e : Batch.start k s q [] P <;> rw [e] at ha <;> cases a <;> try exact ha.elim
      · cases ha
        simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
        exact ⟨rfl, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩
      · rename_i a a'
        obtain ⟨r, out⟩ := a'
        simp only [Roots.branch_ok, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
        exact ⟨ha.2, ⟨_, _, _, rfl⟩, hp, hw, fun _ _ => ⟨_, _, rfl, rfl, ha.1, (start_plan k e).1⟩⟩
    · rename_i c1
      rw [if_pos (by simpa [c1] using hc)]
      exact (spec_ok _).2 ⟨rfl, ⟨_, _, _, rfl⟩, hp, hw, fun _ e => nomatch e⟩

omit F in
theorem step_spec (b : Slice U8) {o} (H : Stands g P x) (e : step aes k (names g.layout) x (bytes g.setup.val) (bytes b.val) = .ok (o, x')) :
    keygen.Keygen.step g k b ⦃ r g' => Matches Same r o ∧ Keeps g g' ∧ Stands g' P x' ⦄ := by
  have F := H.plan.1.facts
  have last {o1 : Except Abort Bytes} {x1 : Holder} {a g1} (h : Went { g with waiting := none } P o1 x1 a g1)
      (e : ends (o1, x1) = (o, x')) :
      (do let b1 ← core.result.Result.is_err a
          if b1 then Result.ok (a, { g1 with run := none }) else Result.ok (a, g1)) ⦃ r g' =>
        Matches Same r o ∧ Keeps g g' ∧ Stands g' P x' ⦄ := by
    obtain ⟨h1, ⟨run, s1, s2, rfl⟩, h2, h3, h4⟩ := h
    cases a <;> cases o1 <;> try exact h1.elim
    · cases e
      obtain ⟨r, y, q1, q2, q3, q4⟩ := h4 _ rfl
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
      exact ⟨h1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, H.plan, ⟨h3.symm, fun w hw => by rw [h3] at hw; cases hw⟩,
        ⟨by rw [q1, q2]; exact .some q3, fun z hz => by rw [q2] at hz; cases hz; exact q4⟩, h2.1, h2.2⟩
    · cases e
      simp only [core.result.Result.is_err, bind_tc_ok, if_true, spec_ok]
      exact ⟨h1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, H.plan, ⟨h3.symm, fun w hw => by rw [h3] at hw; cases hw⟩,
        ⟨.none, fun z hz => nomatch hz⟩, h2.1, h2.2⟩
  have hp : Polys { g with waiting := none } { x with waiting := none, run := none } := ⟨H.s₁, H.s₂⟩
  unfold keygen.Keygen.step
  simp only [core.option.Option.take, Std.uncurry_apply_pair]
  refine spec_bind (Sealed.delta_spec W hk.fit.by hk.marks.1) fun z hz => ?_
  step as ⟨a, ha⟩
  have full (d : Array U8 64#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) d ()
    = .ok d.to_slice := rfl
  rw [full, bind_tc_ok, full, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun c hc => ?_
  have hc : c = true ↔ Seal.delta k = bytes g.setup.val := by rw [hc, ← hz, ← ha, bytes_inj, to_slice_val, to_slice_val]
  obtain ⟨⟨o1, x1⟩, e1, e⟩ := map_ok e
  cases c
  · rw [if_pos fun e => Bool.noConfusion (hc.2 e)] at e1
    cases e1
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair]
    exact last (o1 := .error .Order) ⟨rfl, ⟨_, _, _, rfl⟩, hp, rfl, fun _ e => nomatch e⟩ e
  rw [if_neg (not_not.2 (hc.1 rfl))] at e1
  simp only [if_true, H.waiting.1]
  cases hw : x.waiting with
  | some w =>
    obtain ⟨salt, Q⟩ := w
    obtain rfl : Q = P := (H.waiting.2 _ hw).1
    rw [hw] at e1
    have e1 : join k { x with waiting := none, run := none } salt Q (bytes b.val) = (o1, x1) := Except.ok.inj e1
    simp only [Std.uncurry_apply_pair, bind_assoc_eq]
    exact spec_bind (join_spec W E ok hk salt b hp rfl) fun ⟨a, g1⟩ h => by
      simp only [Std.uncurry_apply_pair, bind_tc_ok]
      exact last (by rwa [e1] at h) e
  | none =>
    rw [hw] at e1
    simp only [bind_assoc_eq]
    have hr := H.run.1
    cases hy : x.run <;> cases hg : g.run <;> rw [hy, hg] at hr <;> cases hr <;> rw [hy] at e1
    · cases e1
      unfold keygen.Keygen.round
      simp only [core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_err, Roots.residual]
      exact last (o1 := .error .Order) ⟨rfl, ⟨_, _, _, rfl⟩, hp, rfl, fun _ e => nomatch e⟩ e
    · rename_i y r hr
      rw [← hg]
      exact spec_bind (round_spec W E (g := { g with waiting := none }) F ok A L hk b hg hr (H.run.2 y hy) hp rfl e1) fun ⟨a, g1⟩ h => by
        simp only [Std.uncurry_apply_pair, bind_tc_ok]
        exact last h e

omit F A L hk X in
theorem waits_spec (H : Stands g P x) : keygen.Keygen.waits_for_verdict g ⦃ r => (r = true ↔ ∃ y ∈ x.run, y.stage = .Verdict) ⦄ := by
  unfold keygen.Keygen.waits_for_verdict
  have hr := H.run.1
  cases hy : x.run <;> cases hg : g.run <;> rw [hy, hg] at hr <;> cases hr
  · simp
  · rename_i y r hr
    exact spec_mono (E.tells W r y (H.run.2 y hy ▸ ok) hr).2.2.2.1 fun b h => by simpa using h

end Refine.NunatakCores.Keygen
