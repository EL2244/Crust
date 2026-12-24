import Refine.GlazeLasting.Proof.Signer.Blocks
/-! # Start, the rounds of the session, resume and retire -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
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

theorem test_ok {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {v} : x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp [Bind.bind, Except.bind]
theorem need_ok {p : Prop} {e u} : need p e = .ok u ↔ p := by unfold need; split_ifs <;> simp [*]
variable [Ext]
/-- What a start leaves. -/
theorem started {Γ κ l a t n u ρ m} (h : Pool.start Γ κ l a t n u = .ok (ρ, m)) (hk : κ.Serves Γ → κ.id ∈ κ.set) : κ.Serves Γ ∧ a.sn = Γ.sn ∧ a.set = κ.set ∧
    (a.tossed ↔ κ.form.1 = 4) ∧ ρ.ask = a ∧ a.set[ρ.place]? = some κ.id ∧ ρ.toss = none ∧ ρ.record = none ∧ ρ.Due ∧ ρ.session = none := by
  simp only [Pool.start, Member.of, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, exists_const] at h
  obtain ⟨_, ⟨s, -, -, rfl⟩, -, ⟨-, a1, a2, -, -, a3⟩, -, _, -, -, -, _, -, rfl, -⟩ := h
  exact ⟨s, a1, a2, a3, rfl, by simp [Pairs.of, a2, List.getElem?_idxOf (hk s)], rfl, rfl, nofun, rfl⟩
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
theorem PoolIs.moved {O : Relation.Fns} {Γ κ p} {P : Pool O.Part} (G : PoolIs O Γ κ p P) (n : P.run.record = none) {r ρ} (R : Pool.RunIs r ρ) (k : P.run.Keeps ρ)
    {W : Option Waiting} (tn : match W with | none => ρ.record = none → ρ.Due | some .multiply => ρ.Owes | some (.answer ..) => ρ.record ≠ none)
    {w} (hw : Option.Rel (WaitingIs Γ P.run.ask) w W) (st : ρ.record ≠ none → ∀ σ ∈ ρ.session, σ.stage = 8) :
    PoolIs O Γ κ { p with run := r, waiting := w } { P with run := ρ, waiting := W } := by
  obtain ⟨k1, -, k3, -, k5⟩ := k
  refine ⟨R, by simpa only [k1, k3] using G.key, k1 ▸ G.blocks, k1 ▸ G.state, k1 ▸ G.called, k1 ▸ hw, fun e => G.seeded ?_, fun _ => G.ready n, st, tn⟩
  by_contra c
  have := (Prod.mk.inj (Prod.mk.inj (k5 c)).2).1
  exact c (this ▸ e)
theorem due_none {r ρ} (R : Pool.RunIs r ρ) (d : ρ.Due) : ρ.record = none := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 d
  exact (R.2.waiting w e).2
theorem owes_none {r ρ} (R : Pool.RunIs r ρ) (d : ρ.Owes) : ρ.record = none := by
  by_contra c
  have := R.2.record c
  have := d.2
  omega

variable [Store.Laws] [Early.Laws] [Pool.Starts] {S : Pool.Fns} [Pool.Laws S] {O : Relation.Fns} {C : Check.Fns} [Check.Laws C] [T : Late.Laws O C]
  {g : keys.Group} {A Φ} {K : keys.Key} {s : sign.Signer} {σ : Signer O.Part} {L : store.Loaded} {l : Loaded} (h : Premises g A Φ K)
  (I : SignerIs O g A Φ K s σ) (hL : IsLoaded L l) (on : σ.On (keyOf g A K) l)
include h I hL on
theorem start_call {q a} (hq : Pool.RequestIs q a) (per : a.sn = (setting g A Φ).sn → a.L.per = (setting g A Φ).per) (t : Slice U8) (n u) :
    Runs (s.start L q t n u) (σ.step cshake S C (setting g A Φ) (keyOf g A K) l (.start a (bytes t.val) n.val (bytes u.val))) (Sent O g A Φ K L) := by
  unfold sign.Signer.start
  simp only [I.group, I.key, arc, bind_tc_ok, Signer.step]
  refine rb (Pool.Starts.start K _ t n u h.1 h.2.1 h.2.2 hL hq) fun r hr => ?_
  simp only [keyOf]
  generalize e : Pool.start _ _ _ _ _ _ _ = y at hr
  rcases r with ⟨ρ', m'⟩ | x <;> rcases y with x' | ⟨ρ, m⟩ <;> simp only [Alike] at hr
  swap
  · subst hr; simp only [branch_err, residual, bind_tc_ok]; exact no hL _ _ I on
  obtain ⟨a1, a2, a3, a4, rfl, a6, a7, a8, a9, a10⟩ := started e fun x => List.mem_map_of_mem (h.2.1 x)
  have f := hq.layout.fields
  have b1 : q.layout.blocks.val = ρ.ask.L.blocks := by rw [f]
  have b2 : q.layout.groups.val = ρ.ask.L.groups := by rw [f]
  simp only [branch_ok, bind_tc_ok]
  refine rb (fresh_spec _) fun v hv => rb (alloc.vec.from_elem_spec _ _ _ rfl) fun c ⟨hc, _⟩ => Glaze.Runs.ok ⟨hr.2, ?_, hL, by rintro _ ⟨⟩ - n; exact absurd a10 n⟩
  have := I.holding (p := ⟨ρ', v, c, none⟩) (P := ⟨ρ, .replicate ρ.ask.L.blocks .fresh, .replicate ρ.ask.L.groups false, none⟩)
    ⟨hr.1, ⟨a1, a3, a6, per a2, a4.trans (by rw [← a1.2.1])⟩, ⟨by simp [hv, b1], by simp⟩, fun b hb => ?_, ⟨by rw [hc, b2], by simp⟩, .none,
      fun _ x hx => List.eq_of_mem_replicate hx, fun _ x hx => by rw [List.eq_of_mem_replicate hx]; nofun, fun n => absurd a8 n, fun _ => a9⟩
  · simpa only [I.group, I.key] using this
  · have hb' : b < ρ.ask.L.blocks := by simpa [hv, b1] using hb
    simp [hv, hb', BlockIs]

omit h in
theorem retire_call (b : Usize) : Runs (s.retire b) (σ.step cshake S C (setting g A Φ) (keyOf g A K) l (.retire b.val))
    fun r y => Told (fun _ => none) O g A Φ K r.1 r.2 L y := by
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

theorem round_call (y : Slice U8) : Runs (s.round L y) (σ.round S (keyOf g A K) l (bytes y.val)) fun r y => Told some O g A Φ K r.1 r.2.1 r.2.2 y := by
  unfold sign.Signer.round
  refine admitted_runs I hL on (fun e t τ J o => by simpa using no' hL _ e J o) fun p P e _ G o n => ?_
  have rc : p.run.record.isNone = !P.run.record.isSome := by rw [← G.records, Option.not_isSome]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, core.option.Option.is_none, rc]
  cases c : P.run.record with
  | some x => simpa using no' hL _ _ I on
  | none =>
    have tn := G.turn
    rw [n] at tn
    simp only [Option.isSome_none, Bool.not_false, if_true, Bool.false_eq_true, if_false, sign.Pool.round, bind_assoc, I.key, ← I.last]
    refine Glaze.Runs.map (Pool.Laws.take K _ s.last y G.run (tn c) hL o fun v hv => ((h.2.2 G.key.1).kappa v hv).trans (by norm_num)) ?_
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
      refine (spec_ok _).2 (And.elim (fun (x : PoolIs O _ _ _ _) y => ⟨a1, ⟨I.group, rfl, .some x, congrArg some sid⟩, a3, on_holding (σ := ⟨none, _⟩) x y⟩) ⟨?_, a6⟩)
    · exact G.moved c a2 a4 (W := none) (fun _ => a5.1) .none fun x => absurd (due_none a2 a5.1) x
    · exact G.moved c a2 a4 (W := some .multiply) a5.1 (.some trivial) fun x => absurd (owes_none a2 a5.1) x
    · exact G.moved c a2 a4 (W := none) (fun x => absurd x a5.1) .none fun _ => a5.2.2

theorem resume_call : Runs (s.resume L) (σ.resume cshake S C (setting g A Φ) (keyOf g A K) l) (Sent O g A Φ K L) := by
  unfold sign.Signer.resume
  obtain ⟨own, ho, hw⟩ : ∃ own, s.waits = ok own ∧ ∀ p P, s.pool = some p → PoolIs O (setting g A Φ) (keyOf g A K) p P → own = P.waiting.isSome := by
    cases e : s.pool with
    | none => exact ⟨false, by simp only [sign.Signer.waits, e], fun _ _ x => nomatch x⟩
    | some p => exact ⟨p.waiting.isSome, by simp only [sign.Signer.waits, e]; rfl, fun _ _ x G => by cases x; exact G.waits⟩
  rw [ho, bind_tc_ok]
  refine stored_runs I hL on (fun x c => ?_) (fun p P e G => ?_) fun p P e e' G o => ?_
  · cases own <;> simpa [marked_eq, c] using no hL _ x I on
  · rw [← hw p P e G]
    cases own <;> simpa [marked_eq] using no hL _ _ I.ended on_ended
  refine (congrArg (Runs · _ _) (?_ : _ = sign.Pool.resume p g K L >>= fun r => ok (r.1.1, { s with pool := if r.1.2 then none else some r.2 }))).mpr ?_
  · have mk : sign.marked (.Ok ()) = ok false := rfl
    simp only [uncurry_apply_pair, mk, bind_tc_ok, Bool.false_eq_true, if_false, branch_ok, ite_self, e, I.group, I.key, arc, bind_assoc]
    congr 1; funext ⟨⟨x, b⟩, q⟩
    cases b <;> simp
  obtain ⟨r, v, c, w⟩ := p
  obtain ⟨ρ, V, Cs, W⟩ := P
  have tn := G.turn
  have wt := G.waiting
  unfold sign.Pool.resume
  cases wt with
  | none => simp only [core.option.Option.take, uncurry_apply_pair, bind_tc_ok]; exact Glaze.Runs.ok ⟨rfl, ⟨I.group, I.key, e ▸ I.pool, I.last⟩, hL, on⟩
  | @some w W wt =>
    cases w <;> cases W <;> simp only [WaitingIs] at wt <;> simp only [core.option.Option.take, uncurry_apply_pair, bind_assoc]
    · refine Glaze.Runs.map (Pool.Laws.multiply G.run tn hL) ?_
      rintro ⟨x, r'⟩ z - h1
      rcases x with x | x <;> rcases z with x' | ⟨m, ρ'⟩ <;> simp only [Alike] at h1 <;>
        simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, spec_ok, if_true, Bool.false_eq_true, if_false]
      · exact ⟨h1.1, I.holding (G.moved (owes_none G.run tn) h1.2.1 h1.2.2.1 (W := none) (fun _ => h1.2.2.2) .none fun x => absurd (due_none h1.2.1 h1.2.2.2) x), hL, by
          rintro _ ⟨⟩ - -
          obtain ⟨-, -, -, _, x, -⟩ := G.run.2.upload (by have := tn.2; omega)
          exact on _ e' o.1 (by rw [show _ = some _ from x]; nofun)⟩
      · exact ⟨h1, I.ended, hL, on_ended⟩
    · obtain ⟨rfl, b1, b2, b3, b4, rfl, b6⟩ := wt
      have G' : PoolIs O (setting g A Φ) (keyOf g A K) ⟨r, v, c, none⟩ ⟨ρ, V, Cs, none⟩ :=
        ⟨G.run, G.key, G.blocks, G.state, G.called, .none, G.seeded, G.ready, G.stage, fun x => absurd x tn⟩
      have ss := G.run.1.session
      dsimp only at ss ⊢
      cases e1 : r.session <;> cases e2 : ρ.session <;> simp only [e1, e2, Option.rel_none_none, Option.rel_some_some, Option.not_rel_none_some,
        Option.not_rel_some_none] at ss <;> simp only [orElse, Option.elim, ok_bind, error_bind, bind_assoc, bind_tc_ok, uncurry_apply_pair]
      · exact Glaze.Runs.ok ⟨rfl, I.ended, hL, on_ended⟩
      refine on_outcome (Check.Laws.accept ss hL b4) (fun x hx => ?_) fun u hx => ?_
      · simp only [hx, bind_tc_ok]; exact Glaze.Runs.ok ⟨rfl, I.ended, hL, on_ended⟩
      simp only [hx, bind_tc_ok, bind_assoc, ← e1]
      have := Late.Laws.respond _ (alloc.vec.Vec.deref ‹alloc.vec.Vec U8›) h G' b1 b2 b3 (by simpa [text] using b6)
      rw [deref_val] at this
      refine Glaze.Runs.map this ?_
      rintro x y - rfl
      refine (spec_ok _).2 ⟨?_, I.holding G', hL, on_holding G' o⟩
      cases x <;> exact rfl

end Refine.GlazeLasting.Sign
