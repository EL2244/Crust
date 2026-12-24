import Refine.GlazeLevers.Proof.Signer.Blocks
import Refine.GlazeLevers.Proof.Use.Pool
/-! # Start, the rounds of the session, resume and retire -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises Seed orElse lift_ok lift_error ok_bind error_bind check_eq on_check on_outcome test_ok)
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open glaze_lasting.error (Abort)

variable [Ext]
/-- What a start leaves. -/
theorem started {Γ κ l a t n u ρ m} (h : Pool.start Γ κ l a t n u = .ok (ρ, m)) (hk : κ.Serves Γ → κ.id ∈ κ.set) : κ.Serves Γ ∧ a.sn = Γ.sn ∧ a.set = κ.set ∧
    a.row = rowOf Γ ∧ ρ.ask = a ∧ a.set[ρ.place]? = some κ.id ∧ ρ.toss = none ∧ ρ.Due ∧ ρ.session = none := by
  simp only [Pool.start, Member.of, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, exists_const] at h
  obtain ⟨_, ⟨s, -, -, rfl⟩, -, ⟨-, a1, a2, -⟩, a3, -, _, -, -, _, -, rfl, -⟩ := h
  exact ⟨s, a1, a2, a3, rfl, by simp [Pairs.of, a2, List.getElem?_idxOf (hk s)], rfl, nofun, rfl⟩
theorem fresh_spec (n : Usize) : sign.Signer.start_loop ⟨0#usize, n⟩ (alloc.vec.Vec.with_capacity sign.Block n) ⦃ r => r.val = .replicate n.val .Fresh ⦄ := by
  unfold sign.Signer.start_loop
  refine index_loop _ (fun k r => r.val = .replicate k .Fresh) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx h
    simp only [sign.Signer.start_loop.body, nx, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec r _ (by rw [h]; scalar_tac)) fun x ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ex, h, List.replicate_succ']
  · rintro it it' r nx h
    simp only [sign.Signer.start_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- A step of the session keeps what the blocks read. -/
theorem PoolIs.moved {Γ κ p} {P : Pool} (G : PoolIs Γ κ p P) {r ρ} (R : Pool.RunIs r ρ) (k : P.run.Keeps ρ)
    {W : Option Waiting} (tn : if W = some .multiply then ρ.Owes else ¬ ρ.Over → ρ.Due) {w} (hw : Option.Rel (WaitingIs Γ P.run.ask) w W) :
    PoolIs Γ κ { p with run := r, waiting := w } { P with run := ρ, waiting := W } := by
  obtain ⟨k1, -, k3, -, k5, k6⟩ := k
  refine ⟨R, by simpa only [k1, k3] using G.key, k1 ▸ G.blocks, k1 ▸ G.state, k1 ▸ G.called, k1 ▸ hw, fun e => G.seeded ?_,
    fun b x => (k6 b (G.ready b x)).1 ▸ G.ready b x, tn⟩
  by_contra c
  have := (Prod.mk.inj (Prod.mk.inj (k5 c)).2).1
  exact c (this ▸ e)

variable [Load.Laws] [Early.Laws] [Strings.Laws] [Pool.Starts] {S : Pool.Fns} [Pool.Laws S] {O : GlazeSamples.Prover.Fns} {C : Check.Fns} [Check.Laws C] [T : Late.Laws O C]
  {g : keys.Group} {A Φ} {K : keys.Key} {s : sign.Signer} {σ : Signer} {L : glaze_lasting_samples.store.Loaded} {l : Loaded} (h : Premises g A Φ K)
  (I : SignerIs g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l)
include h I hL on
theorem start_call {q a} (hq : Pool.RequestIs q a) (per : a.sn = (setting g A Φ).sn → a.L.per = (setting g A Φ).per) (t : Slice U8) (n u) :
    Runs (s.start L q t n u) (σ.step cshake S C O (setting g A Φ) (keyOf g A K) l (.start a (bytes t.val) n.val (bytes u.val))) (Sent g A Φ K L) := by
  unfold sign.Signer.start
  simp only [I.group, I.key, arc, bind_tc_ok, Signer.step]
  refine rb (Pool.Starts.start K _ t n u h.1 h.2.1 h.2.2 hL hq) fun r hr => ?_
  simp only [keyOf]
  generalize e : Pool.start _ _ _ _ _ _ _ = y at hr
  rcases r with ⟨ρ', m'⟩ | x <;> rcases y with x' | ⟨ρ, m⟩ <;> simp only [Alike] at hr
  swap
  · subst hr; simp only [branch_err, residual, bind_tc_ok]; exact no hL _ _ I on
  obtain ⟨a1, a2, a3, a4, rfl, a6, a7, a9, a10⟩ := started e fun x => List.mem_map_of_mem (h.2.1 x)
  have f := hq.layout.fields
  have b1 : q.layout.blocks.val = ρ.ask.L.blocks := f.2.1
  have b2 : q.layout.groups.val = ρ.ask.L.groups := f.2.2.1
  simp only [branch_ok, bind_tc_ok]
  refine rb (fresh_spec _) fun v hv => rb (alloc.vec.from_elem_spec _ _ _ rfl) fun c ⟨hc, _⟩ => Glaze.Runs.ok ⟨hr.2, ?_, hL, by rintro _ ⟨⟩ - n; exact absurd a10 n⟩
  have := I.holding (p := ⟨ρ', v, c, none⟩) (P := ⟨ρ, .replicate ρ.ask.L.blocks .fresh, .replicate ρ.ask.L.groups false, none⟩)
    ⟨hr.1, ⟨a1, a3, a6, per a2, a4⟩, ⟨by simp [hv, b1], by simp⟩, fun b hb => ?_, ⟨by rw [hc, b2], by simp⟩, .none,
      fun _ x hx => List.eq_of_mem_replicate hx, fun b x => by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate] at x; split at x <;> exact x.elim, fun _ => a9⟩
  · simpa only [I.group, I.key] using this
  · have hb' : b < ρ.ask.L.blocks := by simpa [hv, b1] using hb
    simp [hv, hb', BlockIs]

omit h in
theorem retire_call (b : Usize) : Runs (s.retire b) (σ.step cshake S C O (setting g A Φ) (keyOf g A K) l (.retire b.val))
    fun r y => Told (fun _ => none) g A Φ K r.1 r.2 L y := by
  obtain ⟨sg, sk, sp, sl⟩ := s
  obtain ⟨σp, σl⟩ := σ
  unfold sign.Signer.retire
  simp only [Signer.step]
  cases I.pool with
  | none => exact no hL _ _ I on
  | @some p P G =>
    have t : p.run.toss.isSome = P.run.toss.isSome := by rw [← G.run.1.toss]; simp
    have w : p.waiting.isNone = P.waiting.isNone := by simp only [← Option.not_isSome, G.waits]
    have lt : b < p.state.len ↔ b.val < P.state.length := by rw [← G.len]; scalar_tac
    simp only [core.option.Option.is_some, core.option.Option.is_none, t, w, lt]
    by_cases c : b.val < P.state.length ∧ P.run.toss.isSome ∧ P.waiting.isNone
    · rw [if_pos c, if_pos c.1, if_pos c.2.1, if_pos c.2.2]
      have ts : P.run.toss ≠ none := Option.isSome_iff_ne_none.1 c.2.1
      refine rb (vec_mut _ b (G.len ▸ c.1)) ?_
      rintro ⟨_, back⟩ ⟨-, hv⟩
      exact rb (Early.Laws.wipe b (G.put _ _ .Spent .spent (hv _) trivial ts nofun) ts (by simpa [Pool.put] using c.1)) fun q r1 =>
        Glaze.Runs.ok ⟨trivial, I.holding r1, hL, by rintro _ ⟨⟩; exact on P rfl⟩
    · rw [if_neg c]
      split_ifs <;> first | exact no hL _ _ I on | exact absurd ⟨‹_›, ‹_›, ‹_›⟩ c

theorem round_call (y : Slice U8) (ly : y.length < 2 ^ 31) : Runs (s.round L y) (σ.round S (keyOf g A K) l (bytes y.val)) fun r y => Told some g A Φ K r.1 r.2.1 r.2.2 y := by
  unfold sign.Signer.round
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no' hL _ e J o) fun p P e _ G o n _ => ?_
  obtain ⟨ov, eo, ho⟩ := spec_imp_exists (Pool.Starts.names G.run).2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, eo]
  cases ov with
  | true => simpa [ho.1 rfl] using no' hL _ _ I on
  | false =>
    have c : ¬ P.run.Over := mt ho.2 nofun
    have tn := G.turn
    rw [n, if_neg nofun] at tn
    simp only [c, Bool.false_eq_true, if_false, sign.Pool.round, bind_assoc, I.key, ← I.last]
    refine Glaze.Runs.map (Pool.Laws.take K _ s.last y ly G.run (tn c) hL o fun v hv => ((h.2.2 G.key.1).kappa v hv).trans (by norm_num)) ?_
    rintro ⟨r, ρ', L'⟩ z - ⟨h1, h2⟩
    rcases r with x | x <;> rcases z with x' | ⟨nx, ρ, l'⟩ <;> simp only [Alike] at h1
    swap
    · obtain rfl : L' = L := h2 _ rfl
      subst h1
      simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok, sign.Signer.or_end, core.result.Result.is_err, if_true, spec_ok]
      exact ⟨rfl, I.key ▸ I.ended, hL, on_ended⟩
    obtain ⟨a1, a2, a3, a4, a6, a5⟩ := h1
    have sid : bytes ρ'.channel.sid.val = ρ.sid := by simpa [pool.Run.sid] using (Pool.Starts.names a2).1
    have pw : p.waiting = none := by simpa [n] using G.waits
    cases x <;> cases nx <;> simp only [Pool.NextIs] at a1 <;>
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, sign.Signer.or_end, core.result.Result.is_err, Bool.false_eq_true, if_false, pw, pool.Run.sid] <;>
      refine (spec_ok _).2 (And.elim (fun (x : PoolIs _ _ _ _) y => ⟨a1, ⟨I.group, rfl, .some x, congrArg some sid⟩, a3, on_holding (σ := ⟨none, _⟩) x y⟩) ⟨?_, a6⟩)
    · exact G.moved a2 a4 (W := none) (fun _ => a5.1) .none
    · exact G.moved a2 a4 (W := some .multiply) ((if_pos rfl).mpr a5.1) (.some trivial)
    · exact G.moved a2 a4 (W := none) (fun x => absurd a5.1 x) .none

theorem resume_call (w64 : Words64) : Runs (s.resume L) (σ.resume cshake S C (setting g A Φ) (keyOf g A K) l) (Sent g A Φ K L) := by
  unfold sign.Signer.resume
  obtain ⟨own, ho, hw⟩ : ∃ own, s.waits = ok own ∧ ∀ p P, s.pool = some p → PoolIs (setting g A Φ) (keyOf g A K) p P → own = P.waiting.isSome := by
    cases e : s.pool with
    | none => exact ⟨false, by simp only [sign.Signer.waits, e], fun _ _ x => nomatch x⟩
    | some p => exact ⟨p.waiting.isSome, by simp only [sign.Signer.waits, e]; rfl, fun _ _ x G => by cases x; exact G.waits⟩
  rw [ho, bind_tc_ok]
  refine stored_runs I hL on (fun x c => ?_) (fun p P e G => ?_) fun p P e e' G o _ => ?_
  · cases own <;> simpa [marked_eq, c] using no hL _ x I on
  · rw [← hw p P e G]
    cases own <;> simpa [marked_eq] using no hL _ _ I.ended on_ended
  have mk : sign.marked (.Ok ()) = ok false := rfl
  simp only [uncurry_apply_pair, mk, bind_tc_ok, Bool.false_eq_true, if_false, branch_ok, check_eq, hw p P e G]
  obtain ⟨r, v, c, w⟩ := p
  obtain ⟨ρ, V, Cs, W⟩ := P
  have tn := G.turn
  have wt := G.waiting
  cases wt with
  | none => simpa using no hL _ .State I on
  | @some w W wt =>
    simp only [Option.isSome_some, if_true, branch_ok, bind_tc_ok, e, I.group, I.key, arc, bind_assoc, sign.Pool.resume]
    cases w <;> cases W <;> simp only [WaitingIs] at wt <;> simp only [core.option.Option.take, uncurry_apply_pair, bind_assoc]
    · replace tn : ρ.Owes := (if_pos rfl).mp tn
      refine Glaze.Runs.map (Pool.Laws.multiply G.run tn hL) ?_
      rintro ⟨x, r'⟩ z - h1
      rcases x with x | x <;> rcases z with x' | ⟨m, ρ'⟩ <;> simp only [Alike] at h1 <;>
        simp only [uncurry_apply_pair, sign.Signer.or_end, core.result.Result.is_err, bind_tc_ok, spec_ok, if_true, Bool.false_eq_true, if_false]
      · exact ⟨h1.1, I.again <| I.holding (G.moved h1.2.1 h1.2.2.1 (W := none) (fun _ => h1.2.2.2) .none), hL, by
          rintro _ ⟨⟩ - -
          obtain ⟨-, -, -, _, x, -⟩ := G.run.2.upload (by have := tn.2; have := Pool.Ask.multiply_le (a := ρ.ask); show 1 ≤ ρ.round; omega)
          exact on _ e' o.1 (by rw [show _ = some _ from x]; nofun)⟩
      · exact ⟨h1, I.again I.ended, hL, on_ended⟩
    · rename_i W _ _
      obtain ⟨⟨b, b2, b3⟩, b4⟩ := wt
      have G' : PoolIs (setting g A Φ) (keyOf g A K) ⟨r, v, c, none⟩ ⟨ρ, V, Cs, none⟩ :=
        ⟨G.run, G.key, G.blocks, G.state, G.called, .none, G.seeded, G.ready, (if_neg nofun).mp tn⟩
      have ss := G.run.1.session
      dsimp only at ss ⊢
      cases e1 : r.session <;> cases e2 : ρ.session <;> simp only [e1, e2, Option.rel_none_none, Option.rel_some_some, Option.not_rel_none_some,
        Option.not_rel_some_none] at ss <;> simp only [orElse, Option.elim, ok_bind, error_bind, bind_assoc, bind_tc_ok, uncurry_apply_pair]
      · simp only [sign.Signer.or_end, core.result.Result.is_err, bind_tc_ok, if_true]
        exact Glaze.Runs.ok ⟨rfl, I.again I.ended, hL, on_ended⟩
      refine on_outcome (Check.Laws.accept ss hL b4) (fun x hx => ?_) fun u hx => ?_
      · simp only [hx, bind_tc_ok, branch_err, residual, uncurry_apply_pair, sign.Signer.or_end, core.result.Result.is_err, if_true]
        exact Glaze.Runs.ok ⟨rfl, I.again I.ended, hL, on_ended⟩
      simp only [hx, bind_tc_ok, bind_assoc, branch_ok, zd]
      obtain ⟨y1, y2, y3⟩ := b2.y
      refine rb h.1.hash_bytes fun n ⟨en, hn⟩ => rb (array_to _ n (by simp; omega)) fun ct e4 =>
        rb (h.1.challenge w64 ct W.called.ct ⟨by rw [← b2.strings.2.1, e4, bytes_take, en], by simp [e4, ← en]; omega⟩) fun ch ⟨e5, sm⟩ =>
        rb (Strings.Laws.label _) fun lb e6 => rb (Early.Laws.response lb ch _ h G.key.1 sm (by simpa [← y1] using y2)
          (by rw [deref_val]; exact fun u hu => y3 _ (y1 ▸ List.mem_map_of_mem hu))) fun out e7 => ?_
      simp only [uncurry_apply_pair, sign.Signer.or_end, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
      refine Glaze.Runs.ok ⟨?_, I.again (I.holding G'), hL, on_holding G' o⟩
      show text out = _
      rw [e7, e6, e5, deref_val, y1, b3.1, Pool.respond]

end Refine.GlazeLevers.Sign
