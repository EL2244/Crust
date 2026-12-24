import Refine.Serac.Proof.Keygen.Steps
/-! # The pass of a holder -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open Refine.Mldsa (used)
open Fips204 (ml65 real expandA)
variable {r r' : run.Run} {g : keygen.Keygen} {y : State} {α β : Type}

theorem joinedF {l : List α} {f : α → Turn (store.Data × ℕ)} {call n z} {k : List F → Turn β} (hf : ∀ a, Reads (f a))
    (hc : ∀ a x v, f a r = some (.ok x, r) → x.1 = .F v → call a = ok v.deref) (e : (joined l (fun x => do overF (← f x)) n >>= k) r = some z) :
    ∃ all, Cat call l all ∧ RedF all ∧ all.length = n ∧ k (elsF all) r = some z := by
  have rd (a) : Reads (do overF (← f a) : Turn (List F)) := (hf a).then reads_overF
  obtain ⟨ys, e1, e⟩ := (reads_joined rd).bind e
  obtain ⟨all, c, h, n⟩ := joined_cat (call := call) (good := fun x => Red x.val) (g := elF) rd (fun a y h => by
    obtain ⟨x, h1, h⟩ := (hf a).bind h
    obtain ⟨v, b, -, -, d, rfl⟩ := overF_some h
    exact ⟨_, hc a x v h1 b, by rw [deref_val]; exact ⟨d, rfl⟩⟩) e1
  exact ⟨all, c, h.1, n, by rwa [← h.2] at e⟩
theorem joinedK {l : List α} {f : α → Turn (store.Data × ℕ)} {call n z} {k : List K → Turn β} (hf : ∀ a, Reads (f a))
    (hc : ∀ a x v, f a r = some (.ok x, r) → x.1 = .K v → call a = ok v.deref) (e : (joined l (fun x => do overK (← f x)) n >>= k) r = some z) :
    ∃ all, Cat call l all ∧ all.length = n ∧ k (elsK all) r = some z := by
  have rd (a) : Reads (do overK (← f a) : Turn (List K)) := (hf a).then reads_overK
  obtain ⟨ys, e1, e⟩ := (reads_joined rd).bind e
  obtain ⟨all, c, h, n⟩ := joined_cat (call := call) (good := fun _ => True) (g := elK) rd (fun a y h => by
    obtain ⟨x, h1, h⟩ := (hf a).bind h
    obtain ⟨v, b, -, -, rfl⟩ := overK_some h
    exact ⟨_, hc a x v h1 b, by rw [deref_val]; exact ⟨fun _ _ => trivial, rfl⟩⟩) e1
  exact ⟨all, c, n, by rwa [← h.2] at e⟩
theorem own_tag_spec (L : keygen.program.Layout) (j : Usize) {a b} (ha : Cat (fun x => run.Run.known_f r x.1) L.tags.val[j.val]?.toList a)
    (hb : Cat (fun x => run.Run.known_k r x.2) L.tags.val[j.val]?.toList b) : keygen.own_tag r L j ⦃ x y => x.val = a ∧ y.val = b ⦄ := by
  unfold keygen.own_tag
  dsimp only
  split
  · have hj : j.val < L.tags.val.length := by scalar_tac
    rw [List.getElem?_eq_getElem hj] at ha hb
    obtain ⟨s, e1, a1, -⟩ := ha.left.next (by simp)
    obtain ⟨t, e2, b1, -⟩ := hb.left.next (by simp)
    simp only [vec_at L.tags j hj, bind_tc_ok, Std.uncurry]
    erw [e1, bind_tc_ok]
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v hv => ?_
    erw [e2, bind_tc_ok]
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun w hw => (spec_ok _).2 ⟨hv.trans (Left.done a1), hw.trans (Left.done b1)⟩
  · rw [List.getElem?_eq_none (by scalar_tac)] at ha hb
    exact (spec_ok _).2 ⟨ha.left.done, hb.left.done⟩

variable [X : serac.Ext]
theorem finish_spec (W : Words64) (b : Slice U8) {x a} (H : Holds g y) (shut : g.shut = false) (hx : g.run = some x)
    (e : pass (made g.profile g.me.val g.layout) x b = ok (some a)) :
    keygen.Keygen.finish g b ⦃ o => Matches (fun sh v => IsShare g (bytes v.1.val) v.2 sh) o a ⦄ := by
  obtain ⟨⟨o, r⟩, e1, e⟩ := NunatakCores.Proof.bind_ok e
  obtain ⟨row, me, sh, -⟩ := H.fixed
  have := Keys.tagged_le row
  have := row.sizes
  unfold keygen.Keygen.finish
  rw [if_neg (by simp [shut])]
  simp only [hx, core.option.Option.take, core.option.Option.ok_or, Roots.branch_ok, bind_tc_ok, Std.uncurry, e1]
  cases o with
  | Err err =>
    cases Result.ok_injective e
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  | Ok d =>
  obtain ⟨z, e0, ez⟩ := Option.map_eq_some_iff.1 (Result.ok_injective e)
  subst ez
  clear e
  obtain ⟨ρ, a1, e⟩ := (reads_seed _).bind e0
  obtain ⟨t, a2, e⟩ := (reads_joined fun _ => (reads_told _).then reads_residues).bind e
  obtain ⟨s, b1, sp⟩ := seed_some a1
  obtain ⟨T, c2, h2, l2⟩ := joined_cat (call := fun x => run.Run.public_residues r x.2) (good := (·.val < q)) (g := res)
    (fun _ => (reads_told _).then reads_residues) (fun a y h => by
      obtain ⟨x, h1, h⟩ := (reads_told _).bind h
      obtain ⟨v, b, -, -, d, rfl⟩ := residues_some h
      exact ⟨_, public_residues_eq h1 b, by rw [deref_val]; exact ⟨d, rfl⟩⟩) a2
  simp only [Roots.branch_ok, bind_tc_ok, run.Run.impl.plan, seed_engine.program.Plan.impl.terms, b1]
  refine spec_bind (replies_spec (a := T) _ (by rwa [deref_val]) (by omega)) fun v hv => spec_bind (group_spec _ _ s _ row rfl sp (by simp [hv, l2])
    (by rw [deref_val, hv]; exact h2.1)) fun o ho => ?_
  cases o with
  | none =>
    replace ho : expandA ml65 real used ρ = none := ho
    dsimp only at e
    rw [ho] at e
    cases e
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  | some G =>
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := ho
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 g0
  dsimp only at e
  rw [hM] at e
  rcases refuses_bind e with ⟨_, c, -⟩ | ⟨_, -, e⟩
  · cases c
  obtain ⟨t1, c1, r1, l1, e⟩ := joinedF (fun _ => reads_point _) (fun _ _ _ a b => f_eq a b) e
  obtain ⟨t2, c2, l2', e⟩ := joinedK (fun _ => reads_point _) (fun _ _ _ a b => k_eq a b) e
  obtain ⟨t3, c3, r3, l3, e⟩ := joinedF (fun _ => reads_point _) (fun _ _ _ a b => f_eq a b) e
  obtain ⟨ev, a4, e⟩ := (reads_moved _).bind e
  have rd (w) := (reads_point w).then fun x => (reads_ring (NunatakCores.deg g.profile.cores) 17 x).then fun u => (reads_need (u.length = 1280)).then fun _ =>
    reads_pure ((List.range (NunatakCores.deg g.profile.cores)).flatMap fun c =>
      List.zipWith (fun (a : ℤ) b => (coordsG (NunatakCores.deg g.profile.cores) 17 (a - b))[c]!) ev u)
  obtain ⟨ring, a5, e⟩ := (Reads.mapM fun w _ => rd w).bind e
  obtain ⟨lr, e⟩ := need_bind e
  obtain ⟨t4, c4, r4, l4, e⟩ := joinedF (fun _ => reads_value _) (fun _ _ _ a b => known_f_eq a b) e
  obtain ⟨t5, c5, l5, e⟩ := joinedK (fun _ => reads_value _) (fun _ _ _ a b => known_k_eq a b) e
  replace e := plan_bind e
  obtain ⟨s5, Γ, a6, hΓ, lΓ, e⟩ := gamma_bind e
  cases pure_some e
  simp only [Roots.branch_ok, bind_tc_ok]
  refine spec_bind (all_tags_spec _ c1 c2 c3 (sh.tags.2.trans sh.tags.1.symm) (by rw [sh.tags.1]; omega) (by omega)) fun ⟨⟨u1, u2⟩, u3⟩ ⟨k1, k2, k3⟩ => ?_
  refine spec_bind (to_vec' _ NunatakCores.Keygen.clonePoly _) fun v1 n1 => spec_bind (to_vec' _ NunatakCores.Keygen.clonePoly _) fun v2 n2 => ?_
  obtain rfl : g.s1 = v1 := alloc.vec.Vec.ext _ _ (by simpa using n1.symm)
  obtain rfl : g.s2 = v2 := alloc.vec.Vec.ext _ _ (by simpa using n2.symm)
  refine spec_bind (rings_spec _ row.cores.degree.1 a4 (by omega) (mapM_reads (fun w _ => rd w) a5)) fun v3 ⟨n3, n3'⟩ => ?_
  simp only [a6, bind_tc_ok]
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v4 n4 => spec_bind (own_tag_spec _ _ c4 c5) fun ⟨w1, w2⟩ ⟨k4, k5⟩ => ?_
  dsimp only at k1 k2 k3 k4 k5
  subst k1 k2 k3 k4 k5
  have fit (own d) : FitShare ⟨G, g.me, own, g.s1, g.s2, v3, v4, (w1, w2), (u1, u2), u3, .Run, d⟩ :=
    ⟨g1, g2 ▸ me, ⟨H.s₁.1, H.s₁.2.1⟩, ⟨H.s₂.1, H.s₂.2.1⟩, g2 ▸ ⟨by rw [← lr, ← n3, List.length_map], n3'⟩,
      n4 ▸ ⟨hΓ.length.trans lΓ, hΓ.1⟩, g2 ▸ ⟨l4, r4, l5⟩, g2 ▸ ⟨l1, r1, l2'⟩, g2 ▸ ⟨l3, r3⟩⟩
  refine spec_bind (draw_own_spec W _ _ (fit _ _)) fun sh ⟨p1, p2⟩ => ?_
  simp only [NunatakCores.Proof.Keys.full_slice, bind_tc_ok]
  refine spec_bind (bind_spec W sh .Run _ (p1 ▸ fit _ _)) fun u ⟨q1, q2⟩ => (spec_ok _).2 ?_
  rw [to_slice_val] at q2
  rw [q1, p1] at q2 ⊢
  exact ⟨⟨fit _ _, g2, g3, g4, g5, g6, by rw [← h2.2, ← hv]; simpa using g7⟩, ⟨rfl, p2, rfl, q2⟩, ⟨rfl, rfl, n3, n4 ▸ hΓ⟩, rfl, rfl, rfl⟩

theorem steps : Keygen.Steps := fun W g y b H => by
  refine ⟨?_, fun k hk => ⟨fun h => step_keys W k hk b (fun _ => rfl) fun c => ?_, fun h => ⟨fun s P q hw hq => ?_, fun x a hw hx e => ?_⟩⟩, fun h => ?_,
    fun x a shut hx e => finish_spec W b H shut hx e⟩
  · unfold keygen.Keygen.waits_for_verdict
    cases g.run with
    | none => simp
    | some x => simpa using waits_spec x
  · obtain ⟨hw, hr⟩ := h.resolve_left (not_not.2 c)
    simp [hw, keygen.Keygen.round, hr, core.option.Option.take, core.option.Option.ok_or, Roots.branch_err, Roots.residual]
  · have nil : Array.to_slice (Std.Array.empty U8) = nothing := Slice.ext _ _ (by simp [nothing, Std.Array.empty])
    cases q with
    | Err err =>
      refine step_keys W k hk b (fun c => (c h).elim) fun _ => ?_
      simp only [hw, keygen.Keygen.join, hq, Roots.branch_err, Roots.residual, bind_tc_ok, Std.uncurry, spec_ok]
    | Ok q =>
      dsimp only
      split
      · refine step_keys W k hk b (fun c => (c h).elim) fun _ => ?_
        simp [hw, keygen.Keygen.join, hq, Roots.branch_ok, Roots.branch_err, Roots.residual, alloc.vec.Vec.is_empty, *]
      · intro a ha
        refine step_keys W k hk b (fun c => (c h).elim) fun _ => ?_
        have : q.body.val = [] := not_not.1 ‹_›
        cases a <;> simp [hw, keygen.Keygen.join, hq, Roots.branch_ok, Roots.branch_err, Roots.residual, alloc.vec.Vec.is_empty, this, lift, nil, ha,
          Std.uncurry]
  · refine step_keys W k hk b (fun c => (c h).elim) fun _ => ?_
    simp only [hw]
    refine spec_bind (round_spec (g := { g with waiting := none }) k b ⟨H.fixed, H.bits, H.nodes, H.s₁, H.s₂⟩ hx e) fun ⟨o, g'⟩ m => ?_
    cases a with
    | error err => simp only [matches_err m, Std.uncurry, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
    | ok v =>
      obtain ⟨u, rfl, m⟩ := matches_ok m
      simp only [Std.uncurry, Roots.branch_ok, bind_tc_ok, spec_ok]
      exact m
  · cases c : g.shut
    swap
    · simp [keygen.Keygen.finish, c]
    simp [keygen.Keygen.finish, c, h.resolve_left (by simp [c]), core.option.Option.take, core.option.Option.ok_or, Roots.branch_err, Roots.residual]

end Refine.Serac.Proof.Keygen
