import Refine.Serac.Proof.Party.Release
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

/-- The state with another flight at attempt i. -/
def reflown (σ : Signing.State) (i : ℕ) (o : Option Flying) : Signing.State := { σ with mem := refly σ.mem i o }
section
variable (P : Party) (s : ℕ → Bytes → ℕ → Secrets) (σ : Signing.State) (i : ℕ) (o : Option Flying) (a : Opened Flying) (x : Flying)
theorem close_reflown : Signing.close (reflown σ i o) i = Signing.close σ i := by simp only [Signing.close, reflown, refly_close]
theorem fly_reflown : Signing.fly (reflown σ i o) i x = Signing.fly σ i x :=
  congrArg (fun m => ({ σ with mem := m } : Signing.State)) (refly_refly σ.mem i o (some x))
theorem takeKit_reflown (b : Bytes) :
    Signing.takeKit P (reflown σ i o) i a x b = (Signing.takeKit P σ i a x b).map fun y => (y.1, reflown y.2 i o) := by
  unfold Signing.takeKit
  have e : (reflown σ i o).mem.bound i 0 = σ.mem.bound i 0 := refly_bound ..
  rw [e]
  rw [show (reflown σ i o).mem.kit = σ.mem.kit from rfl, show (reflown σ i o).mem.kits = σ.mem.kits from rfl,
    show (reflown σ i o).mem.items = σ.mem.items from rfl]
  cases need (10 ≤ b.length) Abort.Malformed with
  | error _ => rfl
  | ok _ =>
  cases orElse Abort.Used (σ.mem.kit (b.take 8) (number ((b.drop 8).take 2))) with
  | error _ => rfl
  | ok j =>
  simp only [ok_then]
  cases orElse Abort.Used σ.mem.kits[j]? with
  | error _ => rfl
  | ok κ =>
  simp only [ok_then]
  split
  · rename_i y named _
    cases need (κ.2.signers.val = a.signers ∧ ∀ g ∈ named, bytes g.val = κ.1.1) Abort.Used <;> rfl
  · rfl
theorem stage_reflown : Signing.stage P (reflown σ i o) i a x = (Signing.stage P σ i a x).map fun y => (y.1, reflown y.2 i o) := by
  unfold Signing.stage
  have e : (reflown σ i o).mem.spend i x.sent = _ := refly_spend ..
  rw [e]
  rcases σ.mem.spend i x.sent with _ | ⟨⟨_, y | _, _⟩, m⟩
  · rfl
  · simp only [Option.map_some, Option.bind_eq_bind, Option.map_bind, Option.pure_def, Function.comp_def]
    congr; ext1; split <;> split <;> simp [Option.map_bind, reflown]
  · rfl
theorem release_reflown : Signing.release P s (reflown σ i o) i a x = (Signing.release P s σ i a x).map fun y => (y.1, reflown y.2 i o) := by
  unfold Signing.release
  have e : (reflown σ i o).mem.spend i 0 = _ := refly_spend ..
  rw [e]
  cases x.kit with
  | none => rfl
  | some κ =>
    dsimp only
    split
    · rcases σ.mem.spend i 0 with _ | ⟨h, m⟩
      · rfl
      · simp only [Option.map_some, Option.map_eq_map, Option.map_map]; rfl
    · simp only [Option.map_eq_map, Option.map_map]; rfl
theorem advance_reflown (b : Bytes) : Signing.advance P s (reflown σ i o) i a x b = Signing.advance P s σ i a x b := by
  unfold Signing.advance
  dsimp only
  split
  · rw [release_reflown, Option.map_map]
    congr; ext1 ⟨_ | _, _⟩ <;> simp only [Function.comp_def, close_reflown, fly_reflown]
  have e : (if x.sent + 1 = stages P.share.group.profile then Signing.takeKit P (reflown σ i o) i a { x with sent := x.sent + 1, waits := true } b
      else .ok ({ x with sent := x.sent + 1, waits := true }, reflown σ i o)) = (if x.sent + 1 = stages P.share.group.profile then
        Signing.takeKit P σ i a { x with sent := x.sent + 1, waits := true } b else .ok ({ x with sent := x.sent + 1, waits := true }, σ)).map
        fun y => (y.1, reflown y.2 i o) := by
    split
    exacts [takeKit_reflown .., rfl]
  rw [e]
  generalize (if x.sent + 1 = stages P.share.group.profile then _ else _ : Except Abort (Flying × Signing.State)) = z
  rcases z with _ | ⟨y, τ⟩
  · simp only [Except.map, close_reflown]
  · simp only [Except.map, stage_reflown, Option.map_map]
    congr; ext1 ⟨_ | _, _⟩ <;> simp only [Function.comp_def, close_reflown, fly_reflown]
end

theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (g : α → Option β) :
    (if c then a.bind g else b.bind g) = (if c then a else b).bind g := by split <;> rfl
theorem ten_eq (b : Bool) : ∃ n, (10#usize * UScalar.cast_fromBool .Usize b : Result Usize) = ok n ∧ n.val = if b then 10 else 0 := by
  have := @usize_big
  have v : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by cases b <;> simp
  refine (spec_imp_exists (Usize.mul_spec (x := 10#usize) (y := UScalar.cast_fromBool .Usize b) (by rw [v]; split <;> scalar_tac))).imp fun n e => ⟨e.1, ?_⟩
  rw [e.2, v]; split <;> rfl

variable [X : serac.Ext] [G : Given]
theorem stage_then {β : Type} (W : Words64) {Q : Party} (h : FitParty Q) {S : U32} (hS : Signs Q.share.group.profile Q.share.me.val S.val)
    (d : Array U8 64#usize) {v : view.View} (hv : FitView Q.share.group.profile S.val v) {rest : alloc.vec.Vec U32}
    (hr : rest.val.length = 1536 ∧ Red rest.val) {m n : Usize} (hm : 1 ≤ m.val ∧ m.val ≤ stages Q.share.group.profile)
    (hn : n.val = block Q.share.group.profile.cores) {y : attempts.Block} (hy : FitBlock Q.share.group.profile y) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 57) {sums : Bytes}
    (e : stageMessage Q.share (Signing.layer Q) S.val (bytes d.val) y.stage.val (restOf Q.share (shown v).c y) = some sums)
    (k : (Slice U32 → alloc.vec.Vec U32) → Slice U32 → alloc.vec.Vec U8 → Result β) (post : β → Prop)
    (hk : ∀ back s o, (back s).val.length = 1536 ∧ Red (back s).val → resQ (back s).val = (resQ rest.val).take ((m.val - 1) * n.val) ++
      restOf Q.share (shown v).c y ++ (resQ rest.val).drop (m.val * n.val) → bytes o.val = bytes out.val ++ sums → sums.length ≤ 5000 →
      k back s o ⦃ post ⦄) :
    (do let i1 ← m - 1#usize
        let i2 ← i1 * n
        let i3 ← m * n
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) rest { start := i2, «end» := i3 }
        let (s1, o) ← sign.Step.stage { signers := S, d } Q.share Q.layer.val.deref Q.limits v y s out
        k back s1 o) ⦃ post ⦄ := by
  have big := @usize_big
  obtain ⟨b1, -, -, b2, -⟩ := h.row.cores.block_eq
  rw [← hn] at b1 b2
  have up : m.val * n.val ≤ 1536 := b1 ▸ Nat.mul_le_mul_right _ hm.2
  have split : m.val * n.val = (m.val - 1) * n.val + n.val := by rw [← Nat.succ_mul]; congr; omega
  step as ⟨i1, e1⟩
  refine spec_bind (Usize.mul_spec (by rw [e1]; scalar_tac)) fun i2 e2 => spec_bind (Usize.mul_spec (by scalar_tac)) fun i3 e3 => ?_
  rw [e1] at e2
  refine spec_bind (alloc.vec.Vec.index_mut_Range_spec rest ⟨i2, i3⟩ (by scalar_tac) (by scalar_tac)) ?_
  rintro ⟨s, back⟩ ⟨-, ls, hb⟩
  have ls : s.val.length = block Q.share.group.profile.cores := by simp only [Slice.length] at ls; omega
  refine spec_bind ((G.sends W Q.share _ Q.limits ⟨S, d⟩ v out (h.signer hS (deref_val _)) hv (by omega)).2.1 y s sums hy ls
    (by simp only [deref_val]; exact e)) ?_
  rintro ⟨s1, o⟩ ⟨r1, r2, r3⟩
  have lr : (restOf Q.share (shown v).c y).length = block Q.share.group.profile.cores := by simp [restOf, NunatakCores.shifted, hy.points.1]
  have l1 : s1.val.length = n.val := by rw [hn, ← lr, ← r2, resQ, List.length_map]
  have eb : (back s1).val = rest.val.take i2.val ++ s1.val ++ rest.val.drop (m.val * n.val) := by
    rw [hb, split, ← e2]
    show (rest.slice.setSlice! i2.val s1.val).val = _
    rw [Slice.setSlice!_val, show rest.slice.val = rest.val from rfl]
    simp only [List.setSlice!, l1, hr.1]
    rw [Nat.min_eq_left (by omega), List.take_of_length_le l1.le]
  refine hk back s1 o ⟨by simp only [eb, List.length_append, List.length_take, List.length_drop]; omega, fun z hz => ?_⟩ ?_ r3 ?_
  · rw [eb] at hz
    simp only [List.mem_append] at hz
    rcases hz with (c | c) | c
    exacts [hr.2 z (List.mem_of_mem_take c), r1 z c, hr.2 z (List.mem_of_mem_drop c)]
  · rw [eb, ← r2, ← e2]; simp only [resQ, List.map_append, List.map_take, List.map_drop]
  · have := sentBytes_le (S := S.val) h.row 1 Q.share.me.val
    rw [sentBytes_eq, bare, if_neg one_ne_zero, if_pos h.row.stages.1] at this
    rw [(G.lengths Q.share _ _ _ h.share hS).2.2.1 _ _ lr _ e]; omega

theorem advance_core (W : Words64) {Q : Party} (h : FitParty Q) {secrets} (hs : DrawsSecrets Q secrets) (i : Usize) (b : Slice U8)
    (out : alloc.vec.Vec U8) {a : pool.Open} {f : pool.Flight} (ha : Q.pool.attempts.val[i.val]? = some a)
    (hf : FitFlight Q.share.group.profile a.signers.val f) (ho : out.val.length < 2 ^ 57) (hu : Q.used.2.val + 1 < 2 ^ 64) {o : Signing.Outcome}
    (e : Signing.advance Q secrets (stateOf Q false) i.val (openedOf flying a) (flying f) (bytes b.val) = some o) :
    Party.next Q i f b out ⦃ r Q' g out' =>
      Moved Q Q' false ∧ Q'.pool.attempts = Q.pool.attempts ∧ Q'.used.2.val ≤ Q.used.2.val + 1 ∧ match o.1 with
      | .ok (len, more) => (∃ n, r = .Ok n ∧ n.val = len) ∧ len ≤ b.val.length ∧ bytes out'.val = bytes out.val ++ more ∧ more.length ≤ 8192 ∧
        if g.sent.val = lastStep Q.share.group.profile then o.2 = Signing.close (stateOf Q' false) i.val
        else FitFlight Q.share.group.profile a.signers.val g ∧ o.2 = Signing.fly (stateOf Q' false) i.val (flying g)
      | .error e => r = .Err e ∧ o.2 = Signing.close (stateOf Q' false) i.val ⦄ := by
  have big := @usize_big
  have st := h.row.stages
  obtain ⟨h1, h2, -, -⟩ := h.opened ha
  obtain ⟨f1, f2, f3, ⟨f4, f5⟩, f6⟩ := hf
  have last : stages Q.share.group.profile < lastStep Q.share.group.profile ∧ lastStep Q.share.group.profile ≤ 5 := by
    unfold lastStep; split <;> omega
  obtain ⟨m, em, hm⟩ := NunatakCores.Pool.succ_eq f.sent (n := 5) (by omega) (by omega)
  have arm : Armed Q.share.group.profile a.signers.val { f with sent := m, waits := true } := ⟨f1, f3, f5, f6⟩
  have ef : ({ flying f with sent := (flying f).sent + 1, waits := true } : Flying) = flying { f with sent := m, waits := true } := by
    simp only [flying, hm]
  obtain ⟨n, en, hn⟩ := spec_imp_exists (NunatakCores.Proof.block_spec' h.row.cores)
  have room := reserve_eq W f.view.parts.deref m Q.share.me out h.row h.limits (by simpa using f1.parts) h.me_lt (by omega)
  unfold Party.next
  unfold Signing.advance at e
  simp only [ef] at e
  rw [show (flying f).sent + 1 = m.val from hm.symm] at e
  simp only [vec_get _ _ ha, em, bind_tc_ok, en, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole_eq, erase_eq, lift, kindEq_eq]
  split
  · have c : stages Q.share.group.profile < m.val := by scalar_tac
    rw [if_pos c] at e
    obtain ⟨⟨x, σ⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind (release_spec W h hs ha arm out ho hu e') ?_
    rintro ⟨r, Q', o⟩ ⟨d1, d2, rfl, d4, d5⟩
    cases x with
    | error why =>
      cases d5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨d1, d2, d4, rfl, rfl⟩
    | ok more =>
      obtain ⟨rfl, d5, d6⟩ := d5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨d1, d2, d4, ⟨_, rfl, rfl⟩, Nat.zero_le _, d5, d6, ?_⟩
      dsimp only
      split
      · rfl
      · exact ⟨⟨f1, by dsimp only; omega, f3, ⟨⟨fun _ => c.le, fun _ => f4.2 (by omega)⟩, f5⟩, f6⟩, rfl⟩
  have c : ¬ stages Q.share.group.profile < m.val := by scalar_tac
  rw [if_neg c] at e
  split
  · have c' : m.val = stages Q.share.group.profile := by scalar_tac
    rw [if_pos c'] at e
    refine spec_bind (take_kit_spec W h ha _ arm.view b) ?_
    rintro ⟨r, Q1, g⟩ d
    generalize Signing.takeKit Q _ _ _ _ _ = z at e d
    rcases z with why | ⟨x, σ⟩
    · obtain ⟨rfl, rfl⟩ := d
      cases e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl, rfl⟩
    obtain ⟨rfl, rfl, l, ⟨v, rfl⟩, rfl, q1, d, y, point, rfl, k1, k2, k3, k4⟩ := d
    obtain ⟨⟨x, σ⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (spend_spec W q1 ha m c'.le) ?_
    rintro ⟨r, Q2⟩ u
    unfold Signing.stage at e'
    dsimp only [stateOf, flying] at e'
    generalize Memory.spend _ _ _ = z at e' u
    rcases z with _ | ⟨z, mm⟩
    · obtain ⟨rfl, rfl⟩ := u
      cases e'
      simp only [bind_tc_ok, uncurry_apply_pair, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨⟨rfl, q1⟩, rfl, Nat.le_succ _, rfl, rfl⟩
    obtain ⟨⟨nm, item, s⟩, w, rfl, rfl, rfl, rfl, q2, u⟩ := u
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases item with
    | Nonce _ _ =>
      cases e'
      exact (spec_ok _).2 ⟨⟨rfl, q2⟩, rfl, Nat.le_succ _, rfl, rfl⟩
    | Block y' =>
      simp only [keptOf, c', if_true, true_and, Option.bind_eq_bind, ite_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨sums, e1, mask, e2, tags, e3, rfl, rfl⟩ := e'
      simp only [room, bind_tc_ok, uncurry_apply_pair]
      refine stage_then W q2 h1 d f1 f3 ⟨by omega, c'.le⟩ hn u out ho e1 _ _ fun back s o r1 r2 r3 r4 => ?_
      have lo : o.val.length < 2 ^ 57 + 5001 := by have := congrArg List.length r3; simp only [bytes_length, List.length_append] at this; omega
      have S := fun o => G.sends W Q.share _ Q.limits ⟨a.signers, d⟩ f.view o (h.signer h1 (deref_val _)) f1
      have L := G.lengths Q.share (Signing.layer Q) a.signers.val (bytes d.val) h.share h1
      refine spec_bind ((S o (by omega)).2.2 point mask k1 (by simp only [deref_val]; exact e2)) fun o1 r5 => ?_
      have l2 := L.2.2.2.1 _ _ e2
      rw [r3, List.append_assoc] at r5
      refine spec_bind (sealed_spec W (h.signer h1 (deref_val _)) m r5 (by omega) (by rw [List.length_append]; omega)) fun o2 r5 => ?_
      have l3 := L.1 m.val (sums ++ mask)
      have := sealBytes_le h.row m.val
      rw [List.length_append] at l3
      rw [deref_val, c'] at r5
      rw [c'] at l3 this
      have lo2 : o2.val.length < 2 ^ 57 + 5520 := by
        have := congrArg List.length r5
        rw [bytes_length, List.length_append, bytes_length] at this
        exact (this.trans (congrArg _ l3)).trans_lt (by omega)
      refine spec_bind (Pₘ := fun z : pool.Pool × alloc.vec.Vec U32 × (seed_engine.fq.F × seed_engine.k.K) × alloc.vec.Vec U8 =>
        z.1 = { Q.pool with items := w, kits := v } ∧ z.2.1 = back s ∧ NunatakCores.IsPair z.2.2.1 tags.2 ∧
          bytes z.2.2.2.val = bytes o2.val ++ tags.1 ∧ tags.1.length ≤ 1024) ?_ ?_
      · by_cases k : Q.share.group.profile.kind = .First
        · rw [if_pos k] at e3
          simp only [k, decide_true, if_true, vec_get _ _ ha, bind_tc_ok]
          refine spec_bind (((S o2 (by omega)).1 a.data h2).2.2 tags.1 tags.2 k (by simp only [deref_val]; exact e3)) ?_
          rintro ⟨own, o3⟩ ⟨r6, r7⟩
          have := h.row.sizes
          exact (spec_ok _).2 ⟨rfl, rfl, r6, r7, by rw [L.2.2.2.2.1 _ _ _ e3]; omega⟩
        · rw [if_neg k] at e3
          cases e3
          simp only [k, decide_false, Bool.false_eq_true, if_false]
          exact (spec_ok _).2 ⟨rfl, rfl, ⟨⟨f6.2, rfl⟩, rfl⟩, by simp, by simp⟩
      rintro ⟨pl, rest, own, o3⟩ ⟨rfl, rfl, r6, r7, r8⟩
      obtain ⟨ten, e0, et⟩ := ten_eq true
      simp only [uncurry_apply_pair, e0, bind_tc_ok]
      refine (spec_ok _).2 ⟨⟨rfl, q2⟩, rfl, Nat.le_succ _, ⟨_, rfl, by simpa [flying, c'] using et⟩, by simpa [flying, c'] using l, by rw [r7, r5, List.append_assoc]; rfl, by rw [List.length_append]; exact (congrArg (· + _) l3).trans_le (by omega), ?_⟩
      rw [if_neg (by dsimp only; omega)]
      refine ⟨⟨f1, by dsimp only; omega, r1, ⟨by simp [c'], ?_⟩, k1, r6.1.1⟩, ?_⟩
      · rintro _ ⟨⟩; exact ⟨k2, k3, k4⟩
      · simp only [stateOf, flying, r2, r6.1.2, r6.2, hn, c']
  · have c' : ¬ m.val = stages Q.share.group.profile := by scalar_tac
    rw [if_neg c'] at e
    obtain ⟨⟨x, σ⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind (spend_spec W h ha m (by omega)) ?_
    rintro ⟨r, Q2⟩ u
    unfold Signing.stage at e'
    dsimp only [stateOf, flying] at e'
    generalize Memory.spend _ _ _ = z at e' u
    rcases z with _ | ⟨z, mm⟩
    · obtain ⟨rfl, rfl⟩ := u
      cases e'
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl, rfl⟩
    obtain ⟨⟨nm, item, s⟩, w, rfl, rfl, rfl, rfl, q2, u⟩ := u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    cases item with
    | Nonce _ _ =>
      cases e'
      exact (spec_ok _).2 ⟨⟨rfl, q2⟩, rfl, Nat.le_succ _, rfl, rfl⟩
    | Block y' =>
      simp only [keptOf, c', if_false, false_and, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
        Option.bind_some] at e'
      obtain ⟨sums, e1, rfl, rfl⟩ := e'
      simp only [room, bind_tc_ok, uncurry_apply_pair]
      refine stage_then W q2 h1 f.d f1 f3 ⟨by omega, Nat.le_of_not_lt c⟩ hn u out ho e1 _ _ fun back s o' r1 r2 r3 r4 => ?_
      refine spec_bind (sealed_spec W (h.signer h1 (deref_val _)) m r3 (by omega) (by omega)) fun o r3 => ?_
      have l3 := (G.lengths Q.share (Signing.layer Q) a.signers.val (bytes f.d.val) h.share h1).1 m.val sums
      have := sealBytes_le h.row m.val
      obtain ⟨zero, e0, et⟩ := ten_eq false
      simp only [e0, bind_tc_ok]
      refine (spec_ok _).2 ⟨⟨rfl, q2⟩, rfl, Nat.le_succ _, ⟨_, rfl, by simpa [c'] using et⟩, by simp [c'], by rw [r3]; simp [Signing.layer, openedOf], by simp only [List.append_nil]; exact l3.trans_le (by omega), ?_⟩
      rw [if_neg (by dsimp only; omega)]
      refine ⟨⟨f1, by dsimp only; omega, r1, ⟨⟨fun k => by have := f4.1 k; dsimp only; omega, fun k => by dsimp only at k; omega⟩, f5⟩, f6⟩, ?_⟩
      simp only [stateOf, flying, r2, hn]

theorem advance_spec (W : Words64) {P : Party} (h : FitParty P) {secrets} (hs : DrawsSecrets P secrets) (i : Usize) (b : Slice U8)
    (out : alloc.vec.Vec U8) {a : pool.Open} {f : pool.Flight} (ha : P.pool.attempts.val[i.val]? = some a) (hf : a.flight = some f)
    (ho : out.val.length < 2 ^ 57) (hu : P.used.2.val + 1 < 2 ^ 64) {o : Signing.Outcome}
    (e : Signing.advance P secrets (stateOf P false) i.val (openedOf flying a) (flying f) (bytes b.val) = some o) :
    Party.next { P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := none } } } i f b out ⦃ r Q g out' =>
      Moved P Q false ∧ Q.pool.attempts.val[i.val]? = some { a with flight := none } ∧ Q.used.2.val ≤ P.used.2.val + 1 ∧ match o.1 with
      | .ok (len, more) => (∃ n, r = .Ok n ∧ n.val = len) ∧ len ≤ b.val.length ∧ bytes out'.val = bytes out.val ++ more ∧ more.length ≤ 8192 ∧
        if g.sent.val = lastStep P.share.group.profile then o.2 = Signing.close (stateOf Q false) i.val
        else FitFlight P.share.group.profile a.signers.val g ∧ o.2 = Signing.fly (stateOf Q false) i.val (flying g)
      | .error e => r = .Err e ∧ o.2 = Signing.close (stateOf Q false) i.val ⦄ := by
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have ga : (P.pool.attempts.set i { a with flight := none }).val[i.val]? = some { a with flight := none } := by simp [hi]
  have q := h.refly ha none (by simp)
  have es : stateOf { P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := none } } } false =
      reflown (stateOf P false) i.val none := by simp only [stateOf, reflown, memory_refly flying ha, Option.map_none]
  refine spec_mono (advance_core W q (secrets := secrets) hs i b out ga ((h.opened ha).2.2.2 f hf) ho hu (o := o) ?_) ?_
  · rw [es, advance_reflown]; exact e
  · rintro ⟨r, Q, g, o'⟩ ⟨d1, d2, d⟩
    exact ⟨d1, d2 ▸ ga, d⟩

end Refine.Serac.Proof
