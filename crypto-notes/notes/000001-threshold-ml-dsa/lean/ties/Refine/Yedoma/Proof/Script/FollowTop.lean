import Refine.Yedoma.Proof.Script.FollowFetch
/-! # Top and the start of a script follow their steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] {c : sign.Script} {t : Script}

omit X in
theorem top_le (p : Profile) (s : ℕ) (h : 1 ≤ p.slots) : (p.top s).2 ≤ 1536 := by
  have : upTo 1536 p.slots ≤ 1536 := by
    unfold upTo
    exact Nat.div_le_of_le_mul (by have := Nat.le_mul_of_pos_left 1535 h; omega)
  simp only [Profile.top]; split <;> omega
theorem piece_follows (h64 : Words64) (hv : (Profile.of c.p).Valid) (ho : 0 < card c.online) (i pieces : Usize) (U : U32)
    (hi : i.val < pieces.val) (hp : pieces.val < 32) : sign.Script.piece c i pieces U c.p.fixed ⦃ r =>
      (r.1.val, r.2.1.val, r.2.2.1.val, r.2.2.2) = (Script.of c).piece i.val pieces.val U ⦄ := by
  have hs : 1 ≤ c.p.slots.val := hv.slots.1
  have hf : c.p.f.val ≤ 12 := hv.sizes.2.1
  unfold sign.Script.piece
  step as ⟨j, hj⟩
  step with top_spec c.p hv j (by rw [hj]; exact Nat.mod_lt _ hs) as ⟨a, n, hn⟩
  have en : n.val = ((Profile.of c.p).top (i.val % c.p.slots.val)).2 := by rw [← hj, ← hn]
  have := top_le (.of c.p) (i.val % c.p.slots.val) hs
  step as ⟨k, hk⟩
  have ek : k.val = 4 * ((Profile.of c.p).top (i.val % c.p.slots.val)).2 := by rw [hk, en]
  have hl : k.val < lanes := by simp only [lanes]; omega
  rw [profile_sealed, bind_tc_ok, show ∀ b : Bool, (if b = true then ok c.online else ok U : Result U32) = ok (if b then c.online else U) from
    fun b => by cases b <;> rfl, bind_tc_ok]
  unfold Script.piece
  split
  · next hc =>
    have := cut_le k.val i.val pieces.val hi
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨a2, ha2⟩
    rw [hi1] at ha2
    step as ⟨d, hd⟩
    step as ⟨f1, hf1⟩
    step with panel_spec h64 c.online i f1 (.inr ho) (by omega) as ⟨V, hV⟩
    have : (Script.of c).p.slots < pieces.val := by simpa [Script.of, Profile.of] using hc
    simp only [if_pos this]
    simp [hd, ha1, ha2, hV, hf1, ek, Script.of, Profile.of]
  · next hc =>
    have : ¬ (Script.of c).p.slots < pieces.val := by simpa [Script.of, Profile.of] using hc
    simp only [if_neg this]
    cases hx : c.p.fixed <;> cases hy : c.p.approval <;> cases hz : c.p.seals <;> simp [ek, Script.of, Profile.of, hx, hy, hz]

/-- One piece of Top. -/
def topPiece (s : Script) (a pieces : ℕ) (approvers : U32) (i : ℕ) : Grows Public := do
  let (slot, first, n, senders) := s.piece i pieces approvers
  on (Build.turnTo slot)
  let w ← want .Bit n (.top a slot first n)
  on (Build.open [] (some w) senders 0)
theorem keeps_topPiece (s a pieces U i) : Keeps (topPiece s a pieces U i) :=
  (Keeps.on _).bind fun _ => (keeps_want ..).bind fun _ => .on _
theorem topPiece_follows (h64 : Words64) (hv : (Profile.of c.p).Valid) (ho : 0 < card c.online) (a i pieces : Usize) (U : U32)
    (hi : i.val < pieces.val) (hp : pieces.val < 32) : Follows (sign.Script.top_piece c a i pieces U c.p.fixed)
      (topPiece (.of c) a.val pieces.val U i.val (.of c)) Eq IsScript := by
  intro u t h
  obtain ⟨⟨slot, first, n, V⟩, er, hr⟩ := spec_imp_exists (piece_follows h64 hv ho i pieces U hi hp)
  unfold topPiece at h
  rw [← hr] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := turn_call e rfl; obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨w, _, e, h⟩ := h
  replace e := want_call (w := .Top a slot first n) e rfl rfl; obtain ⟨-, p1, v1, ew, rfl⟩ := e
  dsimp only at h ew
  obtain ⟨p2, e2, rfl⟩ := open_call (r := 0#usize) h rfl
  dsimp only at e2
  simp [sign.Script.top_piece, er, ep, ew, form_linear, e2]

theorem openTop_follows (h64 : Words64) (hv : (Profile.of c.p).Valid) (ho : 0 < card c.online) (hn : c.tries.val.length < lanes)
    (f : sign.Facts) (U : U32) : Moves (sign.Script.open_top c f U c.p.fixed) (openTop U (.of f) (.of c)) IsScript := by
  intro t h
  unfold openTop at h; rw [get_bind] at h
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := named_call (a := c.tries.len) (i := sign.OPEN) e (by simp [Script.of]) (by simp [sign.OPEN]); obtain ⟨p, ep, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := pack_call e; obtain ⟨p1, ep1, rfl⟩ := e
  dsimp only at h ep1
  replace h := run_bind.1 h; obtain ⟨top, t1, e, h⟩ := h
  obtain ⟨pieces, es, hs⟩ : ∃ k : Usize, (if (c.p.approval && decide (c.p.slots = 1#usize)) = true then ok c.p.t else ok c.p.slots) = ok k ∧
      k.val = if (Script.of c).p.approval ∧ (Script.of c).p.slots = 1 then (Script.of c).p.t else (Script.of c).p.slots := by
    have key : (c.p.approval && decide (c.p.slots = 1#usize)) = true ↔ (Script.of c).p.approval ∧ (Script.of c).p.slots = 1 := by
      rw [Bool.and_eq_true, decide_eq_true_iff]
      exact and_congr Iff.rfl ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
    split
    · next h => exact ⟨_, rfl, by rw [if_pos (key.1 h)]; rfl⟩
    · next h => exact ⟨_, rfl, by rw [if_neg (mt key.2 h)]; rfl⟩
  have h32 : pieces.val < 32 := by
    have h1 := hv.sizes; have h2 := hv.slots
    rw [hs]; split <;> simp only [Script.of] <;> omega
  unfold sign.Script.open_top
  simp only [ep, pack_word, ep1, es, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => x.1.val = top ∧ IsScript x.2 t1 ∧ x.2.tries.val.length < lanes) ?_ ?_
  · rw [← hs] at e
    refine map_follows _ (topPiece (.of c) c.tries.len.val pieces.val U) (List.range pieces.val)
      (fun (x : sign.Script × alloc.vec.Vec Public) y s => x.2.val = y ∧ IsScript x.1 s ∧ Same (.of c) s) _ pieces _ (by simp)
      (by rw [show c.tries.len.val = (Script.of c).tries.length by simp [Script.of]]; exact e) ⟨rfl, rfl, same_rfl⟩ ?_ ?_
    · rintro i it it' ⟨c', out⟩ _ _ z s hi e hl ⟨rfl, rfl, hs⟩ run
      obtain ⟨e1, e2, -⟩ := hs.code
      simp only [List.getElem_range, List.length_range] at run hi
      have run' : topPiece (.of c') c.tries.len.val pieces.val U i.val (.of c') = some (z, s) := by
        rw [← run]; simp only [topPiece, Script.piece, hs.p, hs.online]
      obtain ⟨⟨z', c2⟩, e3, hz, h2⟩ := spec_imp_exists (topPiece_follows h64 (e1 ▸ hv) (e2 ▸ ho) c.tries.len i pieces U hi h32 _ _ run')
      obtain rfl : z = z' := hz.symm
      obtain ⟨v, ev, hv⟩ := vec_push out z (by simp only [lanes] at hl ⊢; omega)
      rw [e1] at e3
      simp only [sign.Script.top_pieces_loop.body, e, e3, ev, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hv, h2, hs.trans (keeps_topPiece _ _ _ _ _ run)⟩
    · rintro it it' ⟨c', out⟩ e0 ⟨rfl, rfl, hs⟩
      have := hs.length
      simp only [sign.Script.top_pieces_loop.body, e0, bind_tc_ok, uncurry_apply_pair, spec_ok]
      simp only [Script.of, List.length_map] at this
      exact ⟨_, rfl, rfl, rfl, this ▸ hn⟩
  rintro ⟨v, c1⟩ ⟨rfl, rfl, hn⟩
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  replace e := pack_call e; obtain ⟨p2, ep2, rfl⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  obtain ⟨rl, erl, hrl⟩ := spec_imp_exists rules.2.2.2.1
  replace e := tagged_call e hrl (by norm_num); obtain ⟨p3, ep3, rfl⟩ := e
  dsimp only at h ep3 hn
  cases h
  have hd : ∃ x, sign.Places.Insts.CoreDefaultDefault.default = ok x ∧ Places.of x = default := by
    refine spec_imp_exists ?_
    simp [sign.Places.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, Places.of, nats]
    rfl
  obtain ⟨x, ex, hx⟩ := hd
  obtain ⟨w, ew, hw⟩ := vec_push c1.tries ⟨f, v, Array.repeat 6#usize (Array.repeat 256#usize 0#u32), Array.repeat 64#usize 0#u8,
    Array.repeat 256#usize 0#u32, Array.make 3#usize [x, x, x], true⟩ hn
  simp only [uncurry_apply_pair, ep2, erl, ep3, ex, ew, bind_tc_ok, spec_ok]
  have z1 : flat (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).val = .replicate 1536 0 := by
    simp only [flat, nats, Array.repeat_val, List.flatMap_replicate, List.map_replicate, List.flatten_replicate_replicate]; rfl
  have z2 : bytes (Array.repeat 64#usize 0#u8).val = .replicate 64 0 := by simp only [bytes, Array.repeat_val, List.map_replicate]; rfl
  have z3 : nats (Array.repeat 256#usize 0#u32).val = .replicate 256 0 := by simp only [nats, Array.repeat_val, List.map_replicate]; rfl
  simp only [IsScript, Script.of, hw, List.map_append, List.map_cons, List.map_nil, Try.of, z1, z2, z3, Array.make_val, hx]
  rfl

theorem openTop_keeps {U x s u} (h : openTop U x s = some (u, t)) : t.p = s.p ∧ t.online = s.online ∧ t.tries.length = s.tries.length + 1 := by
  unfold openTop at h; rw [get_bind] at h
  obtain ⟨_, _, e1, h⟩ := run_bind.1 h
  obtain ⟨_, _, e2, h⟩ := run_bind.1 h
  obtain ⟨_, _, e3, h⟩ := run_bind.1 h
  obtain ⟨_, _, e4, h⟩ := run_bind.1 h
  obtain ⟨_, _, e5, h⟩ := run_bind.1 h
  have k := (((Keeps.on _ e1).trans (Keeps.on _ e2)).trans (Keeps.mapM (keeps_topPiece s _ _ U) _ e3)).trans
    ((Keeps.on _ e4).trans (keeps_tagged _ e5))
  cases h
  exact ⟨k.p, k.online, (List.length_append ..).trans (by rw [k.length]; rfl)⟩
theorem new_follows (h64 : Words64) (g : key.Group) (terms) (r : sign.Request) (facts : Slice sign.Facts) (limits)
    (hv : (Profile.of g.profile).Valid) (ho : 0 < card r.online) (hn : facts.val.length ≤ 16) :
    Tells (sign.Script.new g terms r facts limits)
      (Script.new (.of g.profile) terms r.online r.approvers (bytes r.mu.val) r.gates.val.length (facts.val.map .of) limits)
      (Matches fun a b => IsScript a.1 b.1 ∧ a.2 = b.2) := by
  intro o h
  simp only [Script.new, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, ep, ⟨plan, s⟩, h, rfl⟩ := h
  replace ep := returns_eq_some.1 ep
  replace h := run_bind.1 h; obtain ⟨_, t0, e0, h⟩ := h
  replace h := run_bind.1 h; obtain ⟨_, t1, e, h⟩ := h
  obtain ⟨p0, ep0, rfl⟩ : ∃ q, (if (Profile.of g.profile).Sealed then
      yedoma.seed_engine.program.sealed.Program.guard p r.online false else ok p) = ok q ∧
      t0 = ⟨q, .of g.profile, limits, r.online, bytes r.mu.val, r.gates.val.length, 0, none, .top, [], 0, 0, [], [], [], .closed, [], [], false⟩ := by
    rw [guarded, get_bind, run_ite] at e0
    split at e0
    · next q =>
      obtain ⟨x, e1, e2⟩ := run_on.1 e0
      exact ⟨x, (if_pos q).trans (run_changes.1 e1).2, e2⟩
    · next q => cases e0; exact ⟨p, if_neg q, rfl⟩
  obtain ⟨rl, erl, -⟩ := spec_imp_exists rules.2.2.2.2.2.1
  obtain ⟨_, eh, rfl⟩ := spec_imp_exists (holds_spec limits rl)
  unfold sign.Script.new
  have ep' : yedoma.seed_engine.program.runs.Program.run terms r.online g.profile.fixed (decide ¬g.profile.flat = true) = ok p := by
    rw [← ep]; simp [Profile.of, yedoma.seed_engine.program.runs.Program.run]
  simp only [erl, eh, not_true, decide_false, Bool.or_false, ep', profile_sealed, decide_eq_true_eq, ep0, bind_tc_ok]
  refine spec_bind (Pₘ := fun c' => IsScript c' t1) ?_ ?_
  · rw [forM_as_fold] at e
    refine list_follows _ _ (facts.val.map Facts.of) (fun k x _ s => IsScript x s ∧ x.p = g.profile ∧ x.online = r.online ∧ x.tries.val.length = k)
      _ 0#usize _ _ (by simp) e ⟨by simp [IsScript, Script.of, Stage.of, Tally.of, nats, ints], rfl, rfl, by simp⟩ ?_
      fun it it' x e h => by
        simp only [sign.Script.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]; exact ⟨_, rfl, h.1⟩
    rintro i it it' x _ _ _ s - hi e ⟨rfl, e1, e2, e3⟩ hl run
    have hi' : i.val < facts.val.length := by simpa using hi
    obtain ⟨c2, e4, rfl⟩ := spec_imp_exists (openTop_follows h64 (e1 ▸ hv) (e2 ▸ ho) (by simp only [lanes]; omega) facts.val[i.val] r.approvers s
      (by simpa using run))
    rw [e1] at e4
    simp only [sign.Script.new_loop.body, e, slice_get _ _ hi', e4, bind_tc_ok, uncurry_apply_pair, spec_ok]
    obtain ⟨k1, k2, k3⟩ := openTop_keeps run
    exact ⟨_, rfl, rfl, (Profile.of_inj k1).trans e1, k2.trans e2, by simpa [Script.of, e3] using k3⟩
  rintro c1 rfl
  obtain ⟨p2, e, rfl⟩ := run_on.1 h
  obtain ⟨o, _, e, e'⟩ := run_map.1 e
  cases e'
  replace e : yedoma.seed_engine.program.runs.Program.grow c1.program = _ := (run_answers.1 e).2
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  cases o <;> simp [core.result.Result.Insts.CoreOpsTry.branch, outcome, Matches, Except.map, IsScript, Script.of,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Yedoma.Sign
