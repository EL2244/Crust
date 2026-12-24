import Refine.Serac.Proof.Party.Joins
import Refine.Serac.Proof.Party.Pass
import Refine.Serac.Proof.Pool.Knows
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get tryBranch)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
theorem fail_spec (W : Words64) {P : Party} (h : FitParty P) :
    pool.Pool.fail P.pool P.limits ⦃ pl => memory id pl = (memory id P.pool).fail ∧ FitParty { P with work := none, pool := pl } ⦄ :=
  spec_mono (G.pools W _ id P.pool P.limits).2.2.2.2.2.1 fun _ e => ⟨e, h.idle.sub (e ▸ fail_sub _)⟩
theorem abandon_spec (W : Words64) {P : Party} (h : FitParty P) : Party.abandon P ⦃ Failed P ⦄ := by
  unfold Party.abandon
  exact spec_bind (fail_spec W h) fun pl e => (spec_ok _).2 ⟨rfl, e⟩

omit X G in
theorem signs_spec (S : U32) (j : Usize) (hj : j.val < 32) {β : Type} (f : U32 → Result β) (Q : β → Prop)
    (h : ∀ x : U32, (x = 1#u32 ↔ S.val.testBit j.val) → f x ⦃ Q ⦄) : (do let i ← S >>> j; let x ← lift (i &&& 1#u32); f x) ⦃ Q ⦄ := by
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  refine h _ ?_
  rw [UScalar.eq_equiv, UScalar.val_and, hi, Nat.testBit, Nat.and_comm]
  simp
omit X G in
theorem reversed_concat {α : Type} (l : List α) (x : α) : (l ++ [x]).zipIdx.reverse = (x, l.length) :: l.zipIdx.reverse := by
  simp [List.zipIdx_append]

omit X G in
theorem nonces_loop (g : Array U8 64#usize) (named) (made : alloc.vec.Vec items.Nonce) (pl : pool.Pool)
    (h : pl.items.val.length + made.val.length ≤ 8192) : Party.hold_nonces_loop made pl g named ⦃ r => memory id r =
      { memory id pl with items := (memory id pl).items ++ made.val.zipIdx.reverse.map fun x => ⟨(bytes g.val, x.2), .Nonce x.1 named, .free⟩ } ⦄ := by
  unfold Party.hold_nonces_loop
  have big := @usize_big
  refine loop.spec_decr_nat (fun y => y.1.val.length) (fun y => y.2.items.val.length + y.1.val.length ≤ 8192 ∧
    ({ memory id y.2 with items := (memory id y.2).items ++ y.1.val.zipIdx.reverse.map fun x => ⟨(bytes g.val, x.2), .Nonce x.1 named, .free⟩ } : Memory _) =
      { memory id pl with items := (memory id pl).items ++ made.val.zipIdx.reverse.map fun x => ⟨(bytes g.val, x.2), .Nonce x.1 named, .free⟩ })
    _ _ _ ?_ ⟨h, rfl⟩
  rintro ⟨v, q⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold Party.hold_nonces_loop.body
  step as ⟨o, w, e1, e2⟩
  rcases List.eq_nil_or_concat v.val with c | ⟨l, y, c⟩ <;> simp only [c, List.concat_eq_append] at * <;> subst e1
  · rw [← h2]; simp
  · simp only [List.getLast?_concat, List.dropLast_concat, List.length_append, List.length_singleton] at *
    step as ⟨u, hu⟩
    refine ⟨by simp [hu, e2]; omega, ?_, by simp [e2]⟩
    rw [← h2, reversed_concat, e2]
    simp [memory, hu, keptOf, nameId, stand, e2]
omit X G in
theorem kits_loop (g : Array U8 64#usize) (made : alloc.vec.Vec items.Kit) (pl : pool.Pool)
    (h : pl.kits.val.length + made.val.length ≤ 8192) : Party.hold_kits_loop made pl g ⦃ r _ => memory id r =
      { memory id pl with kits := (memory id pl).kits ++ made.val.zipIdx.reverse.map fun x => ((bytes g.val, x.2), x.1) } ⦄ := by
  unfold Party.hold_kits_loop
  have big := @usize_big
  refine loop.spec_decr_nat (fun y => y.1.val.length) (fun y => y.2.kits.val.length + y.1.val.length ≤ 8192 ∧
    ({ memory id y.2 with kits := (memory id y.2).kits ++ y.1.val.zipIdx.reverse.map fun x => ((bytes g.val, x.2), x.1) } : Memory _) =
      { memory id pl with kits := (memory id pl).kits ++ made.val.zipIdx.reverse.map fun x => ((bytes g.val, x.2), x.1) })
    _ _ _ ?_ ⟨h, rfl⟩
  rintro ⟨v, q⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold Party.hold_kits_loop.body
  step as ⟨o, w, e1, e2⟩
  rcases List.eq_nil_or_concat v.val with c | ⟨l, y, c⟩ <;> simp only [c, List.concat_eq_append] at * <;> subst e1
  · rw [← h2]; simp
  · simp only [List.getLast?_concat, List.dropLast_concat, List.length_append, List.length_singleton] at *
    step as ⟨u, hu⟩
    refine ⟨by simp [hu, e2]; omega, ?_, by simp [e2]⟩
    rw [← h2, reversed_concat, e2]
    simp [memory, hu, nameId, e2]
omit X G in
theorem voids_loop (L : view.Limits) (v : alloc.vec.Vec attempts.Attempt) : Party.end_loop ⟨0#usize, v.len⟩ L v ⦃ r => r = v ⦄ := by
  unfold Party.end_loop
  refine index_loop _ (fun _ r => r = v) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' w hi e c
    obtain rfl := c.symm
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Party.end_loop.body, e, bind_tc_ok, rule.TRUE_VOIDS, view.Limits.holds]
    refine spec_bind (NunatakCores.rule_ok _ (by decide) (by decide)) fun _ _ => ?_
    rw [NunatakCores.Pool.index_mut_eq v i hi, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, alloc.vec.Vec.ext _ _ (by simp; exact List.set_getElem_self hi)⟩
  · rintro it it' w e c
    simp [Party.end_loop.body, e, c]

theorem hold_nonces_spec (W : Words64) {P : Party} (h : FitParty P) {B o n named} (e : P.work = some (B, o)) (eo : o.task = .Nonces n named)
    (g : Array U8 64#usize) (l : alloc.vec.Vec items.Nonce) (hl : FitNonces P.share.group.profile P.share.me.val o l.val) {y}
    (hy : holdNonces P o.signers.val named (bytes g.val) l.val = some y) :
    Party.hold_nonces { P with work := none } g o.signers named l ⦃ v P' => Passed P y (.Ok v) P' ⦄ := by
  obtain ⟨-, ho, hc, hk⟩ := h.work _ e
  have hk := hk n named eo
  have cnt := h.count
  have len := hl.1
  have most := ho.count.2
  have me := h.share.me
  have := h.row.fields
  simp only [e, Option.elim, room, eo, Memory.count, countOf, kindOf, N] at cnt len most me
  unfold Party.hold_nonces
  unfold holdNonces at hy
  refine signs_spec _ _ (by dsimp only; omega) _ _ fun x hx => ?_
  split
  · have c := hx.1 ‹_›
    simp only [c, if_true, Option.some.injEq] at hy
    subst hy
    refine spec_bind (nonces_loop g named l P.pool (by simp only [memory, List.length_map] at cnt; omega)) fun pl e => (spec_ok _).2
      ⟨⟨_, rfl, rfl⟩, rfl, e, h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, ?_, fun _ c => (by cases c), ?_⟩
    · rw [e]
      refine ⟨fun k hk' => ?_, h.pool.kits, h.pool.pools, h.pool.attempts⟩
      rcases List.mem_append.1 hk' with d | d
      · exact h.pool.items k d
      obtain ⟨x, d', rfl⟩ := List.mem_map.1 d
      obtain ⟨f1, f2⟩ := hl.2 x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_reverse.1 d')))
      exact ⟨f1, f2 ▸ c, hk⟩
    · show (memory id pl).count + 0 ≤ 8192
      simp only [e, Memory.count, List.length_append, List.length_map, List.length_reverse, List.length_zipIdx]; omega
  have c := mt hx.2 ‹_›
  simp only [c, Bool.false_eq_true, if_false] at hy
  have same : Passed P ([], memory id P.pool) (.Ok (alloc.vec.Vec.new U8)) { P with work := none } := ⟨⟨_, rfl, rfl⟩, rfl, rfl, h.idle⟩
  cases named with
  | none => cases hy; exact (spec_ok _).2 same
  | some d =>
    refine spec_bind ((G.pools W _ id P.pool P.limits).2.1 d) ?_
    rintro (_ | i) hi <;> simp only [Option.bind_some, ← hi, Option.map_none, Option.bind_none, Option.map_some] at hy
    · cases hy; exact (spec_ok _).2 same
    obtain ⟨x, hx', ex⟩ := lastOf_some hi.symm
    rw [Option.mem_def.1 hx'] at hy
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
    have fit := h.pool.pools x (List.mem_of_getElem? hx')
    simp only [memory, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx'
    obtain ⟨⟨u, S, β⟩, hu, rfl⟩ := hx'
    simp only [vec_get _ _ hu, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (((G.deposits W).1 P.share P.limits P.layer.val.deref o.signers.val d β b h.share h.limits h.named (by simpa using h.layer_length) fit.1 fit.2).2
      g l.deref (by simpa [len] using most) (fun z hz => ⟨(hl.2 z (by simpa using hz)).1, congrArg _ (hl.2 z (by simpa using hz)).2⟩)
      (by rw [← ex]; simpa using hb)) fun v hv => (spec_ok _).2 ⟨⟨v, rfl, hv⟩, rfl, rfl, h.idle⟩

theorem hold_kits_spec (W : Words64) {P : Party} (h : FitParty P) {B o n} (e : P.work = some (B, o)) (eo : o.task = .Kits n)
    (g : Array U8 64#usize) (l : alloc.vec.Vec items.Kit) (β : items.Blinds) (hl : FitKits P.share.group.profile o l.val β) {y}
    (hy : holdKits P o.signers.val (bytes g.val) l.val β = some y) :
    Party.hold_kits { P with work := none } g o.signers l β ⦃ v P' => Passed P y (.Ok v) P' ⦄ := by
  obtain ⟨-, ho, hc, -⟩ := h.work _ e
  have cnt := h.count
  have len := hl.1
  have most := ho.count
  have me := h.share.me
  have := h.row.fields
  have big := @usize_big
  simp only [e, Option.elim, room, eo, Memory.count, countOf, kindOf, N] at cnt len most me
  have fits {m : Memory pool.Flight} {pl : pool.Pool} (e : memory id pl = m) (e1 : m.items = (memory id P.pool).items)
      (e2 : m.attempts = (memory id P.pool).attempts) (e3 : ∀ x ∈ m.kits, x ∈ (memory id P.pool).kits ∨ x.2 ∈ l.val ∧ o.signers.val.testBit P.share.me.val)
      (e4 : ∀ x ∈ m.pools, x ∈ (memory id P.pool).pools ∨ P.share.group.profile.kind = .First ∧ x.2.2 = β)
      (e5 : m.kits.length + m.pools.length ≤ (memory id P.pool).kits.length + (memory id P.pool).pools.length + n.val + 1) :
      With { P with work := none } { P with work := none, pool := pl } m := by
    refine ⟨rfl, e, h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, ?_, fun _ c => (by cases c), ?_⟩
    · rw [e]
      refine ⟨e1 ▸ h.pool.items, fun x hx => (e3 x hx).elim (h.pool.kits x) fun c => ?_, fun x hx => (e4 x hx).elim (h.pool.pools x) fun c => ?_,
        e2 ▸ h.pool.attempts⟩
      · exact ⟨(hl.2.2 _ c.1).1, (hl.2.2 _ c.1).2 ▸ c.2⟩
      · exact ⟨c.1, c.2 ▸ hl.2.1⟩
    · show (memory id pl).count + 0 ≤ 8192
      simp only [e, Memory.count, e1, e2]; omega
  have new : ∀ x ∈ l.val.zipIdx.reverse.map fun x => ((bytes g.val, x.2), x.1), x.2 ∈ l.val := fun x d => by
    obtain ⟨x, d', rfl⟩ := List.mem_map.1 d
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_reverse.1 d'))
  have push (pl : pool.Pool) (hp : pl.pools.val.length ≤ 8192) : alloc.vec.Vec.push pl.pools (g, o.signers, β) ⦃ v =>
      memory id { pl with pools := v } = { memory id pl with pools := (memory id pl).pools ++ [(bytes g.val, o.signers.val, β)] } ⦄ := by
    step as ⟨v, hv⟩
    simp [memory, hv]
  unfold Party.hold_kits
  unfold holdKits at hy
  simp only [kindEq_eq, bind_tc_ok, decide_eq_true_eq, alloc.vec.Vec.clear, alloc.vec.Vec.spare_capacity_mut,
    SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine signs_spec _ _ (by omega) _ _ fun x hx => ?_
  split
  · have c := hx.1 ‹_›
    simp only [c, if_true, Option.some.injEq] at hy
    subst hy
    refine spec_bind (kits_loop g l P.pool (by simp only [memory, List.length_map] at cnt; omega)) ?_
    rintro ⟨pl, _⟩ e
    simp only [uncurry_apply_pair] at e ⊢
    split
    · refine spec_bind (push pl (by have := congrArg (·.pools.length) e; simp only [memory, List.length_map] at this cnt; omega)) fun v ev => ?_
      refine (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, fits (by rw [ev, e]) rfl rfl (fun x d => (List.mem_append.1 d).imp_right fun d => ⟨new x d, c⟩)
        (fun x d => (List.mem_append.1 d).imp_right fun d => ⟨‹_›, by rw [List.mem_singleton.1 d]⟩) (by simp; omega)⟩
    · exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, fits e rfl rfl (fun x d => (List.mem_append.1 d).imp_right fun d => ⟨new x d, c⟩)
        (fun x d => .inl d) (by simp; omega)⟩
  have c := mt hx.2 ‹_›
  simp only [c, Bool.false_eq_true, if_false] at hy
  split
  · rename_i k
    simp only [k, if_true] at hy
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
    refine spec_bind (((G.deposits W).1 P.share P.limits P.layer.val.deref o.signers.val g β b h.share h.limits h.named (by simpa using h.layer_length) k hl.2.1).1
      l.deref (by rw [deref_val]; exact List.ne_nil_of_length_pos (by omega)) (by simpa [len] using most.2)
      (fun z hz => ⟨(hl.2.2 z (by simpa using hz)).1, congrArg _ (hl.2.2 z (by simpa using hz)).2⟩) (by simpa using hb)) fun out hv => ?_
    refine spec_bind (push P.pool (by simp only [memory, List.length_map] at cnt; omega)) fun v ev => ?_
    exact (spec_ok _).2 ⟨⟨out, rfl, hv⟩, fits ev rfl rfl (fun x d => .inl d)
      (fun x d => (List.mem_append.1 d).imp_right fun d => ⟨k, by rw [List.mem_singleton.1 d]⟩) (by simp; omega)⟩
  · rename_i k
    simp only [k, if_false, Option.some.injEq] at hy
    subst hy
    simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl, rfl, h.idle⟩

/-- verdict, from what end gives. -/
theorem verdict_of (W : Words64) {P : Party} (h : FitParty P) {B o} (e : P.work = some (B, o)) (b : Slice U8) :
    (∀ x, Party.end { P with work := none } B o b = .ok (.Err x, { P with work := none }) → Party.verdict P b ⦃ r P' => r = .Err x ∧ Failed P P' ⦄) ∧
    ∀ y, Party.end { P with work := none } B o b ⦃ r P' => Passed P y r P' ⦄ → Party.verdict P b ⦃ r P' => Passed P y r P' ⦄ := by
  simp only [Party.verdict, e, core.option.Option.take, uncurry_apply_pair]
  refine ⟨fun x c => ?_, fun y c => spec_bind c ?_⟩
  · simp only [c, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_err, if_true]
    exact spec_bind (fail_spec W h) fun pl e => (spec_ok _).2 ⟨rfl, rfl, e⟩
  · rintro ⟨r, P'⟩ ⟨⟨v, rfl, hv⟩, w⟩
    simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨⟨v, rfl, hv⟩, w⟩

omit X G in
theorem unknown_eq (P : Party) (g : Array U8 64#usize) :
    Party.unknown P g = .ok (if (memory id P.pool).Knows (bytes g.val) then .Err .Used else .Ok ()) := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (Pool.knows_spec P.pool g)
  unfold Party.unknown
  rw [e, bind_tc_ok]
  by_cases c : b = true
  · rw [if_pos c, if_pos (h.1 c)]
  · rw [if_neg c, if_neg (mt h.2 c)]

theorem rounds_of : Rounds := by
  intro W P b h
  refine ⟨abandon_spec W h, spec_mono (discard_spec h) fun _ c => c.1, fun e => ⟨?_, ?_, ?_⟩, fun B o e => ⟨?_, fun x B' => ?_, ?_⟩⟩
  · simp [Party.step, e]
  · cases P; cases e; simp [Party.verdict, core.option.Option.take]
  · simp [Party.waits_for_verdict, e]
  · cases B <;> simp [Party.waits_for_verdict, e, waitsOf]
  · obtain ⟨runs, rest⟩ := h.work _ e
    have cnt := h.count
    rw [e] at cnt
    have fin : Runs B' o.task → (do
        let c ← core.result.Result.is_err x
        if c then do let Q ← Party.abandon { P with work := some (B', o) }; ok (x, Q) else ok (x, { P with work := some (B', o) })) ⦃ r P' =>
          r = x ∧ match x with
          | .Ok _ => P' = { P with work := some (B', o) } ∧ FitParty P'
          | .Err _ => Failed P P' ⦄ := fun runs => by
      have h' : FitParty { P with work := some (B', o) } := ⟨h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, h.pool, fun w hw => by
        cases hw; exact ⟨runs, rest⟩, cnt⟩
      cases x with
      | Ok v => simpa [core.result.Result.is_err] using h'
      | Err y =>
        simp only [core.result.Result.is_err, bind_tc_ok, if_true]
        exact spec_bind (abandon_spec W h') fun P' f => (spec_ok _).2 ⟨rfl, f⟩
    intro hx
    cases B <;> obtain ⟨⟨x', B''⟩, c, hx⟩ := map_ok hx <;> cases hx <;> simp only [Party.step, e, uncurry_apply_pair, c, bind_tc_ok] <;>
      exact fin (by revert runs; cases o.task <;> exact id)
  obtain ⟨runs, ho, hc, -⟩ := h.work _ e
  obtain ⟨bad, good⟩ := verdict_of W h e b
  cases B <;> cases eo : o.task <;> simp only [eo, Runs] at runs <;> dsimp only at ho hc ⊢ <;> rintro (z | y) hx <;>
    try exact bad y (by simp [Party.end, eo, hx, tryBranch, NunatakCores.residual])
  · dsimp only
    split
    · exact bad _ (by simp [Party.end, eo, hx, tryBranch, NunatakCores.residual, unknown_eq, ‹Memory.Knows _ _›])
    rename_i new
    refine fun hm => good _ ?_
    obtain ⟨n, l, parts⟩ := parts_of ho eo
    obtain ⟨f1, f2⟩ := pass_fit h.pool ho hc eo hm
    have := h.row.fields
    have cnt := h.count
    have a := hm.blocks.1
    have c : (named o).length * stages P.share.group.profile ≤ 128 * 3 := Nat.mul_le_mul (by simpa [n, partsOf] using l) h.row.stages.2
    simp only [e, Option.elim] at cnt
    simp only [Party.end, eo, hx, tryBranch, bind_tc_ok, unknown_eq, if_neg new]
    refine spec_bind (voids_loop _ _) ?_
    rintro _ rfl
    refine spec_bind (((G.pools W _ id P.pool P.limits).2.2.2.2.2.2.2 _ o.signers (by simpa using l) fun a ha => ?_).2 z
      (by simpa [n, partsOf] using hm.attempts.1) (by omega)) fun pl d => ?_
    · have := parts a (by simpa using ha); simp only [stages] at this; omega
    rw [deref_val, ← n] at d
    exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl, d, h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, d ▸ f1, fun _ c => (by cases c), by
      show (memory id pl).count + 0 ≤ 8192
      rw [d]; omega⟩
  · obtain ⟨g, l⟩ := z
    dsimp only
    split
    · exact bad _ (by simp [Party.end, eo, hx, tryBranch, NunatakCores.residual, unknown_eq, ‹Memory.Knows _ _›])
    rename_i new
    rintro hm n named y ⟨⟩ hy
    refine good _ ?_
    simp only [Party.end, eo, hx, tryBranch, bind_tc_ok, uncurry_apply_pair, unknown_eq, if_neg new]
    exact spec_bind (hold_nonces_spec W h e eo g l hm hy) fun ⟨v, P'⟩ c => (spec_ok _).2 c
  · obtain ⟨g, l, β⟩ := z
    dsimp only
    split
    · exact bad _ (by simp [Party.end, hx, tryBranch, NunatakCores.residual, unknown_eq, ‹Memory.Knows _ _›])
    rename_i new
    refine fun hm y hy => good _ ?_
    simp only [Party.end, hx, tryBranch, bind_tc_ok, uncurry_apply_pair, unknown_eq, if_neg new]
    exact spec_bind (hold_kits_spec W h e eo g l β hm hy) fun ⟨v, P'⟩ c => (spec_ok _).2 c

end Refine.Serac.Proof
