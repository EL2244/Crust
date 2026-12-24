import Refine.Serac.Proof.Party.Spend
import Refine.Serac.Proof.View
import Refine.Mldsa.Proof.Wipe
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
/-- What a flight keeps, whatever step was sent. -/
structure Armed (p : Profile) (S : ℕ) (x : pool.Flight) : Prop where
  view : FitView p S x.view
  rest : x.rest.val.length = 1536 ∧ Red x.rest.val
  kit : ∀ y ∈ x.kit, FitKit p y.2.1 ∧ y.2.1.signers.val = S ∧ IsStatistic y.2.2 p.scale.val (chal (shown x.view).c)
  values : x.point.val < wideP ∧ Red x.own.1.val
/-- The message more was appended, or the call refused. -/
def Wrote (out : Bytes) : Except Abort Bytes → core.result.Result Unit Abort → Bytes → Prop
  | .ok more, r, o => r = .Ok () ∧ o = out ++ more ∧ more.length ≤ 8192
  | .error e, r, _ => r = .Err e
omit X G in
theorem whole_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () = ok v.deref := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, ok.injEq]
  exact Slice.ext _ _ (deref_val v).symm
omit X G in
theorem wipe_ok (z : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) z ⦃ _ => True ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  obtain ⟨m, e⟩ := Mldsa.each_returns _ Mldsa.u32_returns z.val
  simp only [e, bind_tc_ok]; exact (spec_ok _).2 trivial

theorem released_spec (W : Words64) {Q : Party} (h : FitParty Q) {secrets} (hs : DrawsSecrets Q secrets) {i : Usize} {a : pool.Open}
    (ha : Q.pool.attempts.val[i.val]? = some a) {g : pool.Flight} (hg : Armed Q.share.group.profile a.signers.val g) {n κ t}
    (hk : g.kit = some (n, κ, t)) (spent : Option pool.Held) (hx : ∀ x ∈ spent, FitItem Q.share.group.profile Q.share.me.val x.item)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 57) {x}
    (e : Signing.released Q secrets (stateOf Q false) (openedOf flying a) (flying g) (nameId n, κ) (spent.map (·.item)) = some x) :
    Party.released Q i g spent out ⦃ r o => Wrote (bytes out.val) x r (bytes o.val) ⦄ := by
  obtain ⟨h1, h2, h3, -⟩ := h.opened ha
  obtain ⟨k1, k2, k3⟩ := hg.kit _ hk
  have sg := h.signer h1 (deref_val Q.layer.val)
  have L := G.lengths Q.share (Signing.layer Q) a.signers.val (bytes g.d.val) h.share h1
  unfold Party.released
  unfold Signing.released at e
  simp only [hk, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole_eq, vec_get _ _ ha, kindEq_eq, bind_tc_ok, uncurry_apply_pair,
    decide_eq_true_eq]
  split
  · rename_i c
    rw [if_pos c] at e
    obtain ⟨more, e', rfl⟩ := Option.map_eq_some_iff.1 e
    replace e := e'
    refine spec_mono (G.releases W Q.share Q.keys _ Q.limits ⟨a.signers, g.d⟩ g.view a.data g.rest.deref g.point κ
      (secrets a.signers.val (bytes g.d.val) κ.slot.val) out more sg c hg.view h2 (by simpa using hg.rest.1) (by simpa using hg.rest.2)
      hg.values.1 k1 (by omega) (hs c _ _ κ.slot h1 (by simp) k1.slot) (by simp only [deref_val]; exact e)) ?_
    rintro ⟨r, o⟩ ⟨e1, e2⟩
    exact ⟨e1, e2, (L.2.2.2.2.2.1 _ _ _ _ _ _ h2 _ e).trans_le ((sentBytes_le h.row _ _).trans (by omega))⟩
  rename_i c
  rw [if_neg c] at e
  have first : Q.share.group.profile.kind = .First := (kind_cases _).resolve_right c
  have t5 := (h.row.first first).2.2.2
  obtain ⟨m, hm⟩ : ∃ m, a.names.val[(0#usize).val]? = some m := ⟨_, List.getElem?_eq_getElem (show 0 < _ by omega)⟩
  have em : (openedOf flying a).names[0]! = nameId m := by
    have : a.names.val[0]? = some m := hm
    simp [openedOf, List.getElem!_eq_getElem?_getD, this]
  simp only [vec_get _ _ hm, bind_tc_ok]
  have A := G.answers W Q.share Q.layer.val.deref Q.limits ⟨(n.batch, n.index), (m.batch, m.index)⟩ κ g.d out (k2 ▸ sg) first k1 (by omega)
  have answer : (match Both.parse (1, 1) (flying g).opened with
      | some e => Except.ok <$> answerMessage Q.share (Signing.layer Q) κ (nameId n) (flying g).d (flying g).opened e
        (response Q.share a.signers.val (flying g).view.c a.data)
      | none => some (.error .Malformed)) = some x → (do
        let z ← sign.Step.response { signers := a.signers, d := g.d } Q.share g.view a.data
        let (result, out1) ← answer.send_answer (Q.share, Q.layer.val.deref, Q.limits)
          { kit := (n.batch, n.index), nonce := (m.batch, m.index) } κ g.d g.opened.deref z.deref out
        let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) z
        ok (result, out1)) ⦃ r o => Wrote (bytes out.val) x r (bytes o.val) ⦄ := fun e => by
    refine spec_bind ((G.sends W Q.share _ Q.limits ⟨a.signers, g.d⟩ g.view out sg hg.view (by omega)).1 a.data h2).2.1 fun z ⟨z1, z2⟩ => ?_
    have lz : z.val.length = 1280 := by
      have := congrArg List.length z2
      simpa [resQ, response, NunatakCores.shifted, h2.y.1] using this
    have B := A.2 g.opened.deref z.deref (by simpa using lz) (by simpa using z1)
    simp only [deref_val, z2] at B
    change (match Both.parse (1, 1) (bytes g.opened.val) with | some e => _ | none => _) = _ at e
    cases c : Both.parse (1, 1) (bytes g.opened.val) with
    | none =>
      rw [c] at e B; cases e
      refine spec_bind B ?_
      rintro ⟨r, o⟩ ⟨rfl, rfl⟩
      exact spec_bind (wipe_ok z) fun _ _ => (spec_ok _).2 rfl
    | some y =>
      rw [c] at e B
      obtain ⟨more, e', rfl⟩ := Option.map_eq_some_iff.1 e
      replace e := e'
      refine spec_bind (B more e) ?_
      rintro ⟨r, o⟩ ⟨e1, e2⟩
      refine spec_bind (wipe_ok z) fun _ _ => (spec_ok _).2 ⟨e1, e2, ?_⟩
      rw [(L.2.2.2.2.2.2 κ _ k2).2 _ _ _ ((congrArg List.length z2).symm.trans (by simpa [resQ] using lz)) _ e, answerBytes, bothBytes]
      dsimp only; omega
  cases spent with
  | none => exact answer e
  | some y =>
    have fy := hx y rfl
    dsimp only [Option.map_some] at e ⊢
    cases c : y.item with
    | Block _ => rw [c] at e; exact answer e
    | Nonce u _ =>
      rw [c] at e fy
      dsimp only at e ⊢
      refine spec_bind ((G.pools W _ flying Q.pool Q.limits).2.1 n.batch) fun o ho => ?_
      dsimp only [stateOf, nameId] at e
      rw [← ho] at e
      cases o with
      | none => cases e; exact (spec_ok _).2 rfl
      | some j =>
        have hj : j.val < Q.pool.pools.val.length := by
          have := List.mem_of_getLast? ho.symm
          simpa [memory] using List.mem_range.1 (List.mem_filter.1 this).1
        have ej := List.getElem?_eq_getElem hj
        generalize Q.pool.pools.val[j.val] = y at ej
        obtain ⟨d, S, β⟩ := y
        have ek {φ : Type} (ρ : pool.Flight → φ) : (memory ρ Q.pool).pools[j.val]? = some (bytes d.val, S.val, β) := by simp [memory, ej]
        simp only [Option.map_some, Option.bind_some, ek, em] at e
        obtain ⟨more, e', rfl⟩ := Option.map_eq_some_iff.1 e
        replace e := e'
        simp only [vec_get _ _ ej, bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (A.1 t _ g.view.d β u.u.deref more k3 hg.view.d (h.pool.pools _ (List.mem_of_getElem? (ek id))).2
          (by simpa using fy.1.u.1) (by simpa using fy.1.u.2) (by simp only [deref_val]; exact e)) fun o eo => (spec_ok _).2 ⟨rfl, eo, ?_⟩
        rw [(L.2.2.2.2.2.2 κ _ k2).1 _ _ _ _ _ _ e]; omega

theorem release_spec (W : Words64) {Q : Party} (h : FitParty Q) {secrets} (hs : DrawsSecrets Q secrets) {i : Usize} {a : pool.Open}
    (ha : Q.pool.attempts.val[i.val]? = some a) {g : pool.Flight} (hg : Armed Q.share.group.profile a.signers.val g)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 57) (hu : Q.used.2.val + 1 < 2 ^ 64) {x σ}
    (e : Signing.release Q secrets (stateOf Q false) i.val (openedOf flying a) (flying g) = some (x, σ)) :
    Party.release Q i g out ⦃ r Q' o => Moved Q Q' false ∧ Q'.pool.attempts = Q.pool.attempts ∧ stateOf Q' false = σ ∧
      Q'.used.2.val ≤ Q.used.2.val + 1 ∧ Wrote (bytes out.val) x r (bytes o.val) ⦄ := by
  have big := @usize_big
  have st := h.row.stages
  unfold Party.release
  unfold Signing.release at e
  cases hk : g.kit with
  | none =>
    simp only [flying, hk, Option.map_none, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, Nat.le_succ _, rfl⟩
  | some y =>
    obtain ⟨n, κ, t⟩ := y
    have ek : (flying g).kit = some (nameId n, κ) := by simp [flying, hk]
    have es : (flying g).sent = g.sent.val := rfl
    simp only [ek, es] at e
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    step as ⟨s1, e1⟩
    split
    · rw [if_neg (by scalar_tac)] at e
      obtain ⟨x, e', ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      refine spec_bind (released_spec W h hs ha hg hk none (by simp) out ho e') ?_
      rintro ⟨r, o⟩ d
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, Nat.le_succ _, d⟩
    rw [if_pos (by rw [show g.sent.val = s1.val by simpa using ‹¬ (g.sent != s1) = true›]; exact e1)] at e
    refine spec_bind (spend_spec W h ha 0#usize (by simp)) ?_
    rintro ⟨r, Q1⟩ d
    change (match (memory flying Q.pool).spend i.val (0#usize).val with | none => _ | some (h, m) => _) = _ at e
    cases c : (memory flying Q.pool).spend i.val (0#usize).val with
    | none =>
      rw [c] at e d
      obtain ⟨rfl, rfl⟩ := d
      cases e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, rfl, Nat.le_succ _, rfl⟩
    | some y =>
      obtain ⟨y, m⟩ := y
      rw [c] at e d
      obtain ⟨z, v, rfl, rfl, rfl, rfl, f1, f2⟩ := d
      obtain ⟨x, e', ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      rcases hu' : Q.used with ⟨u1, u2⟩
      simp only [hu'] at hu ⊢
      step as ⟨u3, e3⟩
      have f3 : FitParty { Q with pool := { Q.pool with items := v }, used := (u1, u3) } :=
        ⟨f1.share, f1.keys, f1.layer, f1.limits, f1.named, f1.noise, f1.salt, f1.pool, f1.work, f1.count⟩
      refine spec_bind (released_spec W f3 (secrets := secrets) hs ha hg hk (some z) (by simpa using f2) out ho e') ?_
      rintro ⟨r, o⟩ d
      have base : Moved Q { Q with pool := { Q.pool with items := v }, used := (u1, u3) } false ∧ Q.pool.attempts = Q.pool.attempts ∧
          stateOf { Q with pool := { Q.pool with items := v }, used := (u1, u3) } false =
            ⟨memory flying { Q.pool with items := v }, u2.val + 1, false⟩ ∧ u3.val ≤ u2.val + 1 :=
        ⟨⟨by simp only [hu']; rfl, f3⟩, rfl, by simp only [stateOf, e3], e3.le⟩
      cases x with
      | ok more =>
        obtain ⟨rfl, d⟩ := d
        simp only [uncurry_apply_pair, bind_tc_ok, erase_eq]
        exact (spec_ok _).2 ⟨base.1, rfl, by simpa only [stateOf, hu'] using base.2.2.1, base.2.2.2, rfl, d⟩
      | error why =>
        cases d
        simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact (spec_ok _).2 ⟨base.1, rfl, by simpa only [stateOf, hu'] using base.2.2.1, base.2.2.2, rfl⟩

end Refine.Serac.Proof
