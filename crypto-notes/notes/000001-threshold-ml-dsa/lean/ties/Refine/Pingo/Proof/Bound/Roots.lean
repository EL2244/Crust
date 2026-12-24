import Refine.Pingo.Proof.Bound.Roots.Tree
/-! # Roots -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
open Refine.Pingo.Signer (sizes kappaWidths)
open ControlFlow
variable {Γ : Family} [Keys] [Kind] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

/-- The part of Roots after the engine has passed. -/
def planting (K : Signer Γ) (root : Bytes → ℕ → P (Bytes × Held)) (pid : Bytes) (c : List ℕ × Bytes) : P (Bytes × State) := do
  let κ ← (List.range (min K.blocks Γ.turns)).mapM fun n => if Γ.Active n K.j then do
      let part ← orElse .Refused (K.part n)
      let v (t : Fin 128) := part.2 t + value (without K.j (K.kappaPieces pid n K.j t))
      need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
      pure (putSigned (Signer.kappaWidths Γ) (List.ofFn v))
    else pure []
  let y ← (List.range K.blocks).mapM (root pid)
  let out := κ.flatten ++ (y.map (·.1)).flatten
  pure (out, .rooted ⟨pid, c.2, c.1, .replicate K.blocks .idle, .replicate K.blocks false⟩ out, y.map (·.2))

/-- The code's root computes the step root on each block. -/
def Rooting (K : Signer Γ) (O : Outside) (key : pingo.key.Key) (root : Bytes → ℕ → P (Bytes × Held)) : Prop :=
  ∀ {p : session.bound.Pool}, p.plain.key.val = key → IsLayout K p.plain.layout → p.late = Kind.late → ∀ (pid : Digest) (b : Usize) (out : alloc.vec.Vec U8),
    out.length < 2 ^ 60 → ∀ m, Runs (session.bound.Pool.root p pid b out) (root (bytes pid.val) b.val m).run fun r y => ∃ v, y = .ok (v, m) ∧
      bytes r.2.val = bytes out.val ++ v.1 ∧ v.1.length ≤ 64 ∧ ∀ tr, HeldIs K O (bytes pid.val) tr b.val r.1 v.2
theorem plant_runs {root} (hr : Rooting K O key root) {p : session.bound.Pool} (h0 : Stands K O live key p (.ended, [])) (pid : Digest)
    (coins : engine.Coins) (hc : coins.masked.length = K.blocks * K.size) (m : Bytes) :
    Runs (session.bound.Pool.plant p pid coins) ((planting K root (bytes pid.val) (nats coins.masked.val, bytes coins.digest.val) m).run.map
      fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended, [])) (Gave (Stands K O live key)) := by
  obtain ⟨hk, hl, -⟩ := h0.1
  have mx := c.words.max
  have tn := c.turns
  have bl := c.blocks
  have b1 := hl.1
  unfold session.bound.Pool.plant planting
  simp only [arc_deref, bind_tc_ok, hk]
  refine Runs.step (spec_mono (roots_len_spec c.words c.row p.plain.layout (by omega) K.j key.place c.isKey.set.2) fun n _ => ?_)
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ key.group.val.d.row.active (clone_new _)) fun v ⟨hv, lv⟩ => ?_)
  refine Runs.step (spec_mono (turns_len_spec c.row p.plain.layout) fun t ht => ?_)
  have cl := clone_all (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone) v fun x hx => by
    rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact clone_new _
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ v t cl) fun v1 ⟨hv1, lv1⟩ => ?_)
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, lift,
    alloc.vec.Vec.deref_mut, run_bind]
  have m0 : Masked' K (bytes pid.val) 0 [] v1.val := ⟨rfl, by rw [hv1, List.length_replicate, ht, b1],
    fun z hz => by rw [hv1] at hz; rw [List.eq_of_mem_replicate hz, lv, c.row.1.active], fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  rw [Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (mask_all_runs c hk pid v1.slice m0 _ rfl m) ?_
  rintro ⟨r, ka, o⟩ (e | ⟨ys, s⟩) - h
  · cases (show r = .Err e from h)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨rfl, h0⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_assoc]
  have lp : Runs (session.bound.Pool.plant_loop ⟨0#usize, p.plain.layout.blocks⟩ p.plain.key p.plain.layout.blocks p.plain.layout.attempts p.plain.stage
      p.blocks p.late p.waiting pid o (alloc.vec.Vec.with_capacity _ p.plain.layout.blocks) (alloc.vec.Vec.with_capacity _ p.plain.layout.blocks))
      ((List.range K.blocks).mapM (root (bytes pid.val)) s).run fun r y => ∃ zs, y = .ok (zs, s) ∧ zs.length = K.blocks ∧
        bytes r.1.val = ys.flatten ++ (zs.map (·.1)).flatten ∧ r.1.length < 2 ^ 32 ∧ r.2.1.length = K.blocks ∧ r.2.2.val = .replicate K.blocks .Idle ∧
        ∀ b, ∀ u ∈ r.2.1.val[b]?, ∀ tr, HeldIs K O (bytes pid.val) tr b u (zs.map (·.2))[b]! := by
    unfold session.bound.Pool.plant_loop
    rw [← b1]
    refine mapM_loop _ _ (fun zs s' (x : alloc.vec.Vec U8 × alloc.vec.Vec session.bound.Block × alloc.vec.Vec session.Block) => s' = s ∧
      bytes x.1.val = ys.flatten ++ (zs.map (·.1)).flatten ∧ x.1.val.length ≤ 2 ^ 16 + 64 * zs.length ∧ x.2.1.val.length = zs.length ∧
      x.2.2.val = .replicate zs.length .Idle ∧
      ∀ b, ∀ u ∈ x.2.1.val[b]?, ∀ tr, HeldIs K O (bytes pid.val) tr b u (zs.map (·.2))[b]!) _ _ _ _
      ⟨rfl, by simpa using h3, h4, rfl, rfl, fun b u hu => by cases hu⟩ ?_ ?_
    · rintro k it it' ⟨o1, bs, is⟩ zs s' hk' e zl ⟨rfl, g1, g2, g3, gi, g4⟩
      dsimp only at g1 g2 g3 gi g4
      simp only [session.bound.Pool.plant_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      have rr := hr (p := ⟨⟨p.plain.key, ⟨p.plain.layout.blocks, p.plain.layout.attempts⟩, p.plain.stage⟩, p.blocks, p.late, p.waiting⟩) hk hl
        h0.2.1 pid k o1 (by show o1.val.length < _; omega) s'
      rcases hy : (root (bytes pid.val) k.val s').run with _ | y <;> rw [hy] at rr
      · rw [show session.bound.Pool.root _ pid k o1 = div from rr]; show _ = _; simp
      refine Runs.step (spec_mono rr ?_)
      rintro ⟨u, o2⟩ ⟨z, rfl, f1, f2, f3⟩
      dsimp only at f1 f3
      refine Runs.some ?_
      simp only [uncurry_apply_pair]
      have li : is.val.length = zs.length := by rw [gi, List.length_replicate]
      step as ⟨bs1, hb⟩
      step as ⟨is1, hi⟩
      have lo := congrArg List.length f1
      rw [List.length_append, bytes_length, bytes_length] at lo
      refine ⟨_, rfl, by simp [f1, g1], by rw [List.length_append, List.length_singleton]; dsimp only; omega, by simp [hb, g3],
        by simp [hi, gi, List.replicate_succ'], fun b w hw tr => ?_⟩
      rw [hb] at hw
      rcases lt_or_ge b bs.val.length with q | q
      · rw [List.getElem?_append_left q] at hw
        have := g4 b w hw tr
        rwa [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), ← getElem!_pos (zs.map (·.2)) b (by simp; omega)]
      · have : b = bs.val.length := by have := (List.getElem?_eq_some_iff.1 hw).1; simp at this; omega
        subst this
        rw [List.getElem?_concat_length] at hw
        cases hw
        rw [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
        simpa [g3, zl] using f3 tr
    · rintro it it' ⟨o1, bs, is⟩ zs s' e zl ⟨rfl, g1, g2, g3, gi, g4⟩
      simp only [session.bound.Pool.plant_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, zs, rfl, zl, g1, by dsimp only at g2; show o1.val.length < _; omega, g3.trans zl, zl ▸ gi, g4⟩
  refine Runs.bind lp ?_
  rintro ⟨o2, bs, is⟩ y - ⟨zs, rfl, zl, g1, g2, g3, gi, g4⟩
  dsimp only at g1 g2 g3 gi g4
  simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ p.plain.layout.blocks (clone_new _)) fun ah ⟨ha, la⟩ => ?_)
  rw [vec_clone, bind_tc_ok]
  have idle {b : ℕ} (hb : b < K.blocks) : (List.replicate K.blocks Block.idle)[b]! = .idle := by
    rw [getElem!_pos _ _ (by simpa using hb), List.getElem_replicate]
  refine Runs.ok ⟨g1, ⟨hk, hl, fun tr => ⟨rfl, rfl, rfl, by simpa [nats] using hc, by simp [gi], List.length_replicate, la.trans b1,
    List.length_replicate, h5.2.1, h5.2.2.1, fun b u hu => ?_⟩, g1, by rw [← g1]; simpa using g2, fun s0 m0 s' hm => ?_⟩, h0.2.1, h0.2.2.1,
    fun tr => ⟨g3, by simp [zl], fun b u hu => ⟨g4 b u hu tr, .inl (idle (g3 ▸ (List.getElem?_eq_some_iff.1 hu).1))⟩⟩⟩
  · dsimp only at hu ⊢
    rw [gi] at hu
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have hb : b < K.blocks := by simpa using hb
    rw [idle hb, List.getElem_replicate]
    refine ⟨.inr trivial, .inr fun w hw => ?_⟩
    rw [ha] at hw
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    rw [getElem!_pos _ _ (by simpa using hb), List.getElem_replicate, List.getElem_replicate]
    rfl
  · have e : m0.1 = (List.range (min K.blocks Γ.turns)).map (ownKappa K (bytes pid.val)) := by
      rw [run_within, h5.1, Signer.readRoots, run_bind, read_back c.row.bounds.extra.1 K.j _ _
        (fun n hn => (h5.2.2.2 n (List.mem_range.1 hn)).1) (fun n hn => if_neg hn)] at hm
      simp only [Option.bind_eq_bind, Option.bind_some, run_bind] at hm
      revert hm
      generalize ExceptT.run ((List.mapM (fun b => if Γ.Active b K.j then take 64 else pure (.replicate 64 0)) (List.range K.blocks) : P _) _) = z
      rcases z with _ | _ | z <;> simp only [Option.bind_some, Option.bind_none, run_pure,
        Option.map_some, Option.map_none] <;> intro hm
      any_goals cases hm
      split at hm <;> cases hm
      rfl
    intro n hn a h' w hw u hu
    rw [e, getElem!_pos _ _ (by simpa using hn), List.getElem_map, List.getElem_range]
    exact (h5.2.2.2 n hn).2 a h' w hw u hu

/-- Roots, on the step root. -/
def rooting (K : Signer Γ) (O : Outside) (root : Bytes → ℕ → P (Bytes × Held)) (request : Bytes) (s : State) : Option (Except Abort Bytes × State) :=
  let f : Stage → P (Bytes × State)
    | .coins pid e => do
      need (O.verdict e = true) .Refused
      match ← ends (O.step e (← get)) with
      | .ok (.inr c) => planting K root pid c
      | .ok (.inl _) => throw .Refused
      | .error a => throw a
    | _ => throw .Refused
  (f s.1 request).run.map fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended, [])
theorem roots_on [Wait] {root} (hr : Rooting K O key root) {p s} (h : Stands K O live key p s) (x : Slice U8) :
    Runs (session.bound.Pool.roots p x) (rooting K O root (bytes x.val) s) (Gave (Free K O live key)) := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨hk, hl, this⟩ := h.1
  have en := ended h (q := { p.plain with stage := .Ended }) (v := alloc.vec.Vec.new _) rfl rfl rfl rfl
  have no (e : Abort) : Runs (ok (.Err e, { p with plain := { p.plain with stage := .Ended }, blocks := alloc.vec.Vec.new _, waiting := none }))
      (some (.error e, .ended, [])) (Gave (Free K O live key)) := Runs.ok ⟨rfl, en⟩
  unfold session.bound.Pool.roots
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  cases e : p.plain.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact no _ | skip
  rename_i pid e' _ _
  obtain ⟨rfl, rfl, lv⟩ := this
  simp only [c.meets.verdict, bind_tc_ok, rooting, run_bind, run_need, arc_deref, hk]
  cases hv : O.verdict e'
  · simp only [Bool.false_eq_true, if_false]; exact no _
  simp only [if_true, Option.bind_eq_bind, Option.bind_some, run_get, run_ends]
  have st := c.meets.step e' _ x lv
  rcases hy : O.step e' (bytes x.val) with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.step e' key x = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st fun r hr => ?_)
    rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | ⟨y1, y2⟩) <;> first | exact hr.elim | skip
    · rw [branch_ok, bind_tc_ok]; exact no _
    · obtain ⟨rfl, rfl, h3⟩ := hr
      rw [branch_ok, bind_tc_ok]
      exact plant_runs c hr en pid cs h3 _
    · cases (show a = a' from hr)
      rw [branch_err, bind_tc_ok]
      simp only [residual_err, bind_tc_ok]
      exact no _

end Bound
namespace Bound
theorem roots_step {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
    (x : Slice U8) : Runs (session.bound.Pool.roots p x) (roots K O (bytes x.val) s) (Gave (Stands K O live key)) :=
  roots_on c (root := rootOf K O) (root_runs c) h x

end Bound
end Refine.Pingo
